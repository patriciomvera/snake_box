import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s41013 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 7453367386077380771848) (lf 90117)) (node (lf 10847144912192706764806) (lf 900803493189976088) (lf 936859785516154954) (lf 10847144912192706764806)) (node (lf 100344827939109294114947140) (lf 105558753935418) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 101165002874900) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869320014209030) (lf 9060024331) (lf 747678904554274836) (lf 79791760605869320014209030)) (node (lf 1369121227708629008) (lf 8486529178191163850776) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8265082710607389065360) (lf 1144019866924777536) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2023655) (lf 1130512369127571492) (lf 2023655) (lf 2023655))) (node (node (lf 5570207763) (lf 1144008872412823596) (lf 7674755343157132083220) (lf 5570207763)) (node (lf 69823350956063) (lf 1035947767908483112) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 9371954907919625748556) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 134705074077790) (lf 3195139) (lf 3195139))) (node (node (lf 253979) (lf 1035937874518523976) (lf 7674755346455666966554) (lf 253979)) (node (lf 1026932878448541828) (lf 9150611975841031946284) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 137997836271624) (lf 15906676901) (lf 15906676901)) (node (lf 3391789) (lf 8781316786604770230280) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1204359) (lf 3457381) (lf 828743704692031500) (lf 1204359)) (node (lf 1333091880732491784) (lf 819738700702728216) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8707854109071898132676) (lf 1144024264971190330) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958125) (lf 134701314785302) (lf 1958125) (lf 1958125))) (node (node (lf 3020005381) (lf 900803497418096664) (lf 7231817312605183361044) (lf 3020005381)) (node (lf 20669825044) (lf 1008900880973791272) (lf 20669825044) (lf 20669825044)) (node (lf 1531274456545656852) (lf 1116998268758081600) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 2056411) (lf 1103489671985922086) (lf 2056411) (lf 2056411))) (node (node (lf 5704458261) (lf 100064887128118) (lf 91262686642198) (lf 5704458261)) (node (lf 9371810785588483047582) (lf 8043600165833586163756) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 140202833862875) (lf 1026943867054456916) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211529) (lf 1103496271069052996) (lf 3211529) (lf 3211529))) (node (node (lf 794655) (lf 1144026464867303500) (lf 936849888569327652) (lf 794655)) (node (lf 44535120437257) (lf 1116992771199549494) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 1103490769484300296) (lf 16577847527) (lf 16577847527)) (node (lf 3408183) (lf 828747002958528520) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 999876089398607884) (lf 2483134469)) (node (lf 26941055131661) (lf 8412580072309605793816) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1035947767908483130) (lf 7449862223) (lf 7449862223)) (node (lf 13651140118577370775602) (lf 134705073340438) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1187979) (lf 9060171816) (lf 7305658332095684329492) (lf 1187979)) (node (lf 135802102669479) (lf 123151745237032) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711950489) (lf 8265123239698251857992) (lf 16711950489) (lf 16711950489)) (node (lf 1941693) (lf 1130511270018580522) (lf 1941693) (lf 1941693))) (node (node (lf 10256632915856606773254) (lf 125351036928011) (lf 891817184522125334) (lf 10256632915856606773254)) (node (lf 5033746499) (lf 864785693569187884) (lf 5033746499) (lf 5033746499)) (node (lf 6510321745) (lf 1008926170412744794) (lf 6510321745) (lf 6510321745)) (node (lf 3162391) (lf 1103503968053215306) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 1035947770391609434) (lf 7305793449980110340134) (lf 11476967587)) (node (lf 1646789) (lf 8265060179407863906358) (lf 1646789) (lf 1646789)) (node (lf 16711999689) (lf 1103472078054785036) (lf 16711999689) (lf 16711999689)) (node (lf 3440961) (lf 8781388844198808289288) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3219847) (lf 747674507178983436) (lf 1105927)) (node (lf 1062952877763674276) (lf 1008889885857841176) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 101553310987325458780586000) (lf 1144050653250650170) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9224480056518695862450) (lf 1130514567479771162) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140957193) (lf 9329000488) (lf 882806691967041556) (lf 1140957193)) (node (lf 1116998273120780440) (lf 109958276907048) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 104576584825607806998102042) (lf 1117002666804592712) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445881521099734106334) (lf 138002265882672) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 50031738740763) (lf 981890281211904064) (lf 828752501724708890) (lf 50031738740763)) (node (lf 55530236715075) (lf 1026915279752036396) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789635) (lf 9150621011627589025888) (lf 15369789635) (lf 15369789635)) (node (lf 3244321) (lf 7453115184498247565320) (lf 3244321) (lf 3244321))) (node (node (lf 6778298373) (lf 1144039658134208523) (lf 891820483057057840) (lf 6778298373)) (node (lf 113813212455107) (lf 9371927874227233570870) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261412394) (lf 1130517865075179532) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457357) (lf 882780298319101960) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155659) (lf 3162463) (lf 8191246156226359771144) (lf 155659)) (node (lf 127005875364007) (lf 83569997578264) (lf 8191264203610218119236) (lf 127005875364007)) (node (lf 114912724082885) (lf 1035933474257109050) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291535) (lf 1103489670777962516) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 900803497552822404) (lf 105562176487435) (lf 882786895388655636) (lf 900803497552822404)) (node (lf 450611) (lf 1035911484293300248) (lf 450611) (lf 450611)) (node (lf 6107586579) (lf 981890278997311552) (lf 6107586579) (lf 6107586579)) (node (lf 25233924214) (lf 1130517866685792292) (lf 25233924214) (lf 25233924214))) (node (node (lf 3422773267) (lf 864791188308672523) (lf 738675003700232214) (lf 3422773267)) (node (lf 11732696719620923899934) (lf 1026943867054456872) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 14832853197) (lf 1035940071595622476) (lf 14832853197) (lf 14832853197)) (node (lf 3260675) (lf 1130511271360757822) (lf 3260675) (lf 3260675))) (node (node (lf 2080595991) (lf 1117002668079775816) (lf 7674593222366639472676) (lf 2080595991)) (node (lf 56630151028807) (lf 1116987273641803820) (lf 56630151028807) (lf 56630151028807)) (node (lf 61029808365607) (lf 1130493675550572552) (lf 61029808365607) (lf 61029808365607)) (node (lf 3178801) (lf 74770012094472) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3408231) (lf 7453151215494289850380) (lf 1335435)) (node (lf 58827831861283) (lf 9371765728147973521432) (lf 58827831861283) (lf 58827831861283)) (node (lf 8707854107422429315212) (lf 1026932871938015290) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105553) (lf 16844718102) (lf 2105553) (lf 2105553))) (node (node (lf 112711552868493) (lf 1008889888475185176) (lf 8781343814799604269076) (lf 112711552868493)) (node (lf 30239992635415) (lf 1116987273641295912) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023647) (lf 8043699260418551283784) (lf 2023647) (lf 2023647)) (node (lf 2105595) (lf 1103492970520854566) (lf 2105595) (lf 2105595))) (node (node (lf 696341) (lf 105557411708939) (lf 936839987327189014) (lf 696341)) (node (lf 175926223028272) (lf 9371765739143089799212) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862863) (lf 1144037459110920276) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326217) (lf 1103512763743715396) (lf 3326217) (lf 3326217))) (node (node (lf 794641) (lf 125353386082388) (lf 828755801064947750) (lf 794641)) (node (lf 114912455614661) (lf 864791189650931766) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 1103496267042521096) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 7453178234893030866952) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3391859) (lf 6272586616372495335436) (lf 4630814725)) (node (lf 26941055082509) (lf 7527172385566955733016) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 1026943867054456890) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 1130493676758532122) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 109955994943499) (lf 8781397857995132813332) (lf 1695889)) (node (lf 1107989974287311026) (lf 139646432919592) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 52233044189211) (lf 9150566955237920948296) (lf 52233044189211) (lf 52233044189211)) (node (lf 69826975227999) (lf 1130517867088445482) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1677910025) (lf 9060565050) (lf 909834881834975254) (lf 1677910025)) (node (lf 6644392003) (lf 8043681230626878980140) (lf 6644392003) (lf 6644392003)) (node (lf 15101321425) (lf 9150612001129799385178) (lf 15101321425) (lf 15101321425)) (node (lf 3293463) (lf 1130525566220091472) (lf 3293463) (lf 3293463))) (node (node (lf 12013854883) (lf 1144034161448697946) (lf 7674737338654227218470) (lf 12013854883)) (node (lf 14027399305) (lf 9371864823832450269238) (lf 14027399305) (lf 14027399305)) (node (lf 2040009) (lf 1103475376589717516) (lf 2040009) (lf 2040009)) (node (lf 3162439) (lf 7010510420318724866056) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3441021) (lf 7453232280287582666764) (lf 581639)) (node (lf 1062952877763625100) (lf 1116976278525345816) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396644407632368042000) (lf 8412616123096857378880) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523817079) (lf 1103473179177041956) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 819749699509993516) (lf 999900282278887444) (lf 3288473609)) (node (lf 34638576050203) (lf 1026932871938015272) (lf 34638576050203) (lf 34638576050203)) (node (lf 9224371956933029675162) (lf 1008918473160163404) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9408965512754617893054) (lf 138003608223792) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119857371897994) (lf 105560230330379) (lf 765696602269892634) (lf 119857371897994)) (node (lf 55531042054213) (lf 1144008871808499756) (lf 55531042054213) (lf 55531042054213)) (node (lf 1035953273856082082) (lf 1117018059967381604) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227943) (lf 666607513118081032) (lf 3227943) (lf 3227943))) (node (node (lf 94569074278532) (lf 1117019160485757030) (lf 936859778536783920) (lf 94569074278532)) (node (lf 927853687049044106) (lf 8486529194683838267446) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742821) (lf 134700106694676) (lf 7315742821) (lf 7315742821)) (node (lf 3244369) (lf 999873890375565320) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 8191291192222633558024) (lf 548883)) (node (lf 1035927981531652230) (lf 774702704428941336) (lf 8191291226307494019142) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 918844280247222330) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114718439) (lf 1103496267847827476) (lf 17114718439) (lf 17114718439))) (node (node (lf 221195) (lf 123154362793995) (lf 999880487445118996) (lf 221195)) (node (lf 3959840787) (lf 9372062965723380514840) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 8486511185782886891584) (lf 1728659) (lf 1728659)) (node (lf 2040055) (lf 1130496976098770982) (lf 2040055) (lf 2040055))) (node (node (lf 14161191059) (lf 100064886947894) (lf 909811792090447894) (lf 14161191059)) (node (lf 140200686117039) (lf 1117018059967332392) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701915) (lf 1144026463994724428) (lf 69825498701915) (lf 69825498701915)) (node (lf 3350935) (lf 1103496270666399806) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 112159514853452) (lf 882795691481890852) (lf 6375596055)) (node (lf 12027736546106405347334) (lf 900819985864540214) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 61029808136231) (lf 134699301601288) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326257) (lf 891787497707847688) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597603) (lf 3391851) (lf 693631310174011404) (lf 1597603)) (node (lf 10994736881380117200906) (lf 83568521330712) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5436465223) (lf 119852807913530) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 134703328296982) (lf 974931) (lf 974931))) (node (node (lf 7527046280383705464964) (lf 1035911486239457304) (lf 828752501322055700) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 1026920777309929512) (lf 65424633159703) (lf 65424633159703)) (node (lf 135254830104774) (lf 9150503904843137646664) (lf 135254830104774) (lf 135254830104774)) (node (lf 2105589) (lf 1103503965637296166) (lf 2105589) (lf 2105589))) (node (node (lf 83572884127876) (lf 5637619719) (lf 12348424214) (lf 83572884127876)) (node (lf 1153027620231151800) (lf 981879282807029804) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967070879) (lf 126450951569492) (lf 14967070879) (lf 14967070879)) (node (lf 3293453) (lf 1103496271203270726) (lf 3293453) (lf 3293453))) (node (node (lf 1335331) (lf 9329000532) (lf 936839987327270950) (lf 1335331)) (node (lf 14027399367) (lf 864791191127326774) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 1103512759717183496) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522875) (lf 6125057697579801018376) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 7231817308207136849932) (lf 13221568645)) (node (lf 11068532857727317475340) (lf 8412616101106624823320) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966972615) (lf 1144037459110920250) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 134702523695130) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 119856096297000) (lf 7305676346494193844244) (lf 1302663)) (node (lf 106115288719513) (lf 1026926274868150312) (lf 106115288719513) (lf 106115288719513)) (node (lf 52232909905995) (lf 1008916274808094792) (lf 52232909905995) (lf 52232909905995)) (node (lf 14093884496544902529118) (lf 16845832240) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416393365) (lf 136348770959418) (lf 936857579513495574) (lf 12416393365)) (node (lf 15235326147) (lf 9371846803936382615596) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564942032) (lf 9371981937213971415130) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3293467) (lf 5460866824533992112136) (lf 3293467) (lf 3293467))) (node (node (lf 8338730055520019054755) (lf 123154631311456) (lf 101166478655530) (lf 8338730055520019054755)) (node (lf 50032947060803) (lf 1035927976699134006) (lf 50032947060803) (lf 50032947060803)) (node (lf 59930565173323) (lf 134702523580428) (lf 59930565173323) (lf 59930565173323)) (node (lf 3293511) (lf 7674593206973476683784) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 3359103) (lf 882782497342357516) (lf 1122313)) (node (lf 12819226791) (lf 981868288764755992) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 8265060184905422045248) (lf 14027432137) (lf 14027432137)) (node (lf 8523800631) (lf 134701180649508) (lf 8523800631) (lf 8523800631))) (node (node (lf 5436219409) (lf 94567328809004) (lf 7453367392674450538516) (lf 5436219409)) (node (lf 11585104751532957843482) (lf 123151745450024) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810525) (lf 1117004865827668044) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 138001461477438) (lf 17249067201) (lf 17249067201))) (node (node (lf 221197) (lf 1144019866924613643) (lf 882790193923751962) (lf 221197)) (node (lf 125907571876035) (lf 981879283881033772) (lf 125907571876035) (lf 125907571876035)) (node (lf 1603340847750594596) (lf 9372063008604333998182) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3408169) (lf 666607514862911496) (lf 3408169) (lf 3408169))) (node (node (lf 1026915284114751620) (lf 136347495776267) (lf 909834889216999492) (lf 1026915284114751620)) (node (lf 1679437) (lf 1035927976967716918) (lf 1679437) (lf 1679437)) (node (lf 7315693613) (lf 1103472078591655956) (lf 7315693613) (lf 7315693613)) (node (lf 3375445) (lf 909828288926007304) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 6051198665889813790732) (lf 1138821)) (node (lf 26940786663433) (lf 774702705905336344) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301325) (lf 1026930672914726970) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718383) (lf 1130534358286712852) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269899) (lf 819738704125280280) (lf 6272586620770541846548) (lf 1269899)) (node (lf 3422855189) (lf 900814488306286632) (lf 3422855189) (lf 3422855189)) (node (lf 46734814781461) (lf 1026926275271098432) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007723) (lf 101166210834470) (lf 1007723) (lf 1007723))) (node (node (lf 1220629) (lf 1026920777309929483) (lf 891802890870751254) (lf 1220629)) (node (lf 864796144030826654) (lf 139646433312808) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12913153249393756454942) (lf 1035947767908483156) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3514795) (lf 1103490773510832196) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 1026932874287022156) (lf 855785095276511268) (lf 14966841503)) (node (lf 1646665) (lf 1008906378532044854) (lf 1646665) (lf 1646665)) (node (lf 13208400238163494748198) (lf 1103486371437723656) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3473717) (lf 1071931485487022088) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3539307) (lf 882782497342144524) (lf 1409359877)) (node (lf 94569476931722) (lf 1143997876692008984) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989323) (lf 136347495596090) (lf 6375989323) (lf 6375989323)) (node (lf 1007667) (lf 134703730999318) (lf 1007667) (lf 1007667))) (node (node (lf 647185) (lf 94560953106443) (lf 6272640663966070390804) (lf 647185)) (node (lf 105015777091763) (lf 109955995090984) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040009) (lf 1035937872303784008) (lf 2040009) (lf 2040009)) (node (lf 2007277) (lf 134701583302698) (lf 2007277) (lf 2007277))) (node (node (lf 30238650343447) (lf 119856096297018) (lf 104465953177622) (lf 30238650343447)) (node (lf 1597507) (lf 1116987273641410604) (lf 1597507) (lf 1597507)) (node (lf 17114587295) (lf 139646433312852) (lf 17114587295) (lf 17114587295)) (node (lf 3244303) (lf 1103512763877933126) (lf 3244303) (lf 3244303))) (node (node (lf 3422871587) (lf 139647305891924) (lf 909828290939273254) (lf 3422871587)) (node (lf 13490512009) (lf 900819986669961270) (lf 13490512009) (lf 13490512009)) (node (lf 16711999717) (lf 134699569823756) (lf 16711999717) (lf 16711999717)) (node (lf 3309887) (lf 7231862342004387381256) (lf 3309887) (lf 3309887)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 6272631652368769122316) (lf 11074183301)) (node (lf 103915460059277) (lf 8412634115505134338072) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412365) (lf 126450951569466) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056371) (lf 1130511268944838682) (lf 2056371) (lf 2056371))) (node (node (lf 1695903) (lf 126452897726504) (lf 909808493555744788) (lf 1695903)) (node (lf 105565532897432) (lf 109956800512040) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584825608357357961290) (lf 9150611991234194735176) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 141304358756543) (lf 138001863180336) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 3959676955) (lf 105558753935367) (lf 999913472794427414) (lf 3959676955)) (node (lf 14161633475) (lf 918828889097732140) (lf 14161633475) (lf 14161633475)) (node (lf 6778806339) (lf 1026943867457142880) (lf 6778806339) (lf 6778806339)) (node (lf 3490077) (lf 6124949611188743929864) (lf 3490077) (lf 3490077))) (node (node (lf 3020234789) (lf 1144037459110920203) (lf 108863999754288) (lf 3020234789)) (node (lf 99739700883462732043010058) (lf 8265123229802647207990) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076604459) (lf 1130512367516958732) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162443) (lf 7453250292487068925960) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40134926082057) (lf 3473791) (lf 909828289194442764) (lf 40134926082057)) (node (lf 35737416605737) (lf 8486511163792654336024) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027432081) (lf 1026926274868314176) (lf 14027432081) (lf 14027432081)) (node (lf 16712130743) (lf 1103486373316771876) (lf 16712130743) (lf 16712130743))) (node (node (lf 114358941221000) (lf 94567060553772) (lf 7453376399873705295892) (lf 114358941221000)) (node (lf 1564735) (lf 136347495596072) (lf 1564735) (lf 1564735)) (node (lf 761947) (lf 981896876067078220) (lf 761947) (lf 761947)) (node (lf 2105537) (lf 134703731900490) (lf 2105537) (lf 2105537))) (node (node (lf 172045) (lf 109956800512011) (lf 936849887898239002) (lf 172045)) (node (lf 1026932878649893058) (lf 1008900881645305900) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15369789637) (lf 1103463281693196296) (lf 15369789637) (lf 15369789637)) (node (lf 3195179) (lf 7305577260705321746440) (lf 3195179) (lf 3195179))) (node (node (lf 56628540153895) (lf 1144050654123114616) (lf 909835988728627270) (lf 56628540153895)) (node (lf 59928551710789) (lf 1144014369366818870) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941677) (lf 1130496974890811412) (lf 1941677) (lf 1941677)) (node (lf 3490133) (lf 7231979435594699227144) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 7674728314962298044424) (lf 155653)) (node (lf 10847144912192639614982) (lf 83568521183256) (lf 999910180299456586) (lf 10847144912192639614982)) (node (lf 100344827939109294114947084) (lf 981890277923356730) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324327) (lf 138001058529300) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 684626317392527492) (lf 100064886702087) (lf 765693303332192276) (lf 684626317392527492)) (node (lf 1369129474381414416) (lf 1026904285038542872) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728595) (lf 8265123235300205346880) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 1103492970386636836) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 1144008872681259052) (lf 8191264177221939052564) (lf 1812127763)) (node (lf 69823216705591) (lf 119853881704488) (lf 69823216705591) (lf 69823216705591)) (node (lf 761941) (lf 1026932872340865100) (lf 761941) (lf 761941)) (node (lf 3219847) (lf 138003608961118) (lf 3219847) (lf 3219847))) (node (node (lf 253975) (lf 109958276907015) (lf 828753601907441700) (lf 253975)) (node (lf 1026932878649892996) (lf 9371972904725949218860) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15369543845) (lf 1103466580228128776) (lf 15369543845) (lf 15369543845)) (node (lf 3440941) (lf 693629111150755848) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1335431) (lf 3506533) (lf 7010429357724455305228) (lf 1335431)) (node (lf 1400875) (lf 8043600154838469885976) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 112155823800378) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2105583) (lf 137999849668630) (lf 2105583) (lf 2105583))) (node (node (lf 5167751181) (lf 83571944095768) (lf 7305604288900155785236) (lf 5167751181)) (node (lf 1499191) (lf 1026915279751708712) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 1144019866924957760) (lf 1827027) (lf 1827027)) (node (lf 1007725) (lf 1130511269750145062) (lf 1007725) (lf 1007725))) (node (node (lf 5704458261) (lf 1116992772475125814) (lf 101166210138134) (lf 5704458261)) (node (lf 1144019320927797406) (lf 8412535047308448284716) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321423) (lf 1035951066443415636) (lf 15101321423) (lf 15101321423)) (node (lf 3227913) (lf 1130517868833275972) (lf 3227913) (lf 3227913))) (node (node (lf 204817) (lf 119852807913483) (lf 1071957877390688292) (lf 204817)) (node (lf 1477224663142154308) (lf 1144014369366425654) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16040911047) (lf 1130512367248523272) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 7010456377123196321800) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 1071933684510277644) (lf 4630618117)) (node (lf 59926672416811) (lf 864774698452910104) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027448523) (lf 119853881704506) (lf 14027448523) (lf 14027448523)) (node (lf 2023669) (lf 138003608223766) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 9328607272) (lf 7453232284685629177876) (lf 1187975)) (node (lf 105015642841255) (lf 125351036928040) (lf 105015642841255) (lf 105015642841255)) (node (lf 136354475868312) (lf 8412697192288196706376) (lf 136354475868312) (lf 136354475868312)) (node (lf 1810621) (lf 1130512369530224682) (lf 1810621) (lf 1810621))) (node (node (lf 1253401) (lf 125353654517818) (lf 936853181466918934) (lf 1253401)) (node (lf 5570617411) (lf 9371810775139363586092) (lf 5570617411) (lf 5570617411)) (node (lf 1585320401457348688) (lf 9150593986731289870426) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211543) (lf 1130525565817438282) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 119856096428122) (lf 7453367402570055188518) (lf 12013838499)) (node (lf 13490495625) (lf 8412634131997808754742) (lf 13490495625) (lf 13490495625)) (node (lf 2040037) (lf 1130493675819008012) (lf 2040037) (lf 2040037)) (node (lf 3522881) (lf 6272640657369000624136) (lf 3522881) (lf 3522881)))) (node (node (node (lf 73735) (lf 3375485) (lf 828753600296828940) (lf 73735)) (node (lf 1062944631225090188) (lf 1026904284635758616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396576851988690042896) (lf 900825484228100160) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2040053) (lf 1130517866014703642) (lf 2040053) (lf 2040053))) (node (node (lf 139277) (lf 136348502523944) (lf 891813891221798932) (lf 139277)) (node (lf 136352328261784) (lf 1117002666804314152) (lf 136352328261784) (lf 136352328261784)) (node (lf 122610245066955) (lf 1144024264971468872) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099734106302) (lf 134704133701680) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 50031738707987) (lf 1026926277217255488) (lf 7305649328194964455450) (lf 50031738707987)) (node (lf 55530505150531) (lf 1035922479140995116) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 1117015860944126048) (lf 15369789603) (lf 15369789603)) (node (lf 3277089) (lf 7674476113383164837896) (lf 3277089) (lf 3277089))) (node (node (lf 88255274378863047984037892) (lf 126452897759334) (lf 909834881834975280) (lf 88255274378863047984037892)) (node (lf 120410416455883) (lf 1008906379203444790) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288167125515646877738) (lf 1103503963892465676) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490125) (lf 891787497708060680) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 7674755336560062316552) (lf 286731)) (node (lf 819750800901554310) (lf 1116976278524985368) (lf 8191291225207982391364) (lf 819750800901554310)) (node (lf 121510062301387) (lf 105560230330426) (lf 121510062301387) (lf 121510062301387)) (node (lf 1648378493627318350) (lf 1103490770289606676) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 900803498022609030) (lf 112159246352395) (lf 891794094777614356) (lf 900803498022609030)) (node (lf 483379) (lf 9150620972045170425880) (lf 483379) (lf 483379)) (node (lf 12470404363979179180050) (lf 9150566950839874437184) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 25233924214) (lf 1130525563267301412) (lf 25233924214) (lf 25233924214))) (node (node (lf 5570256915) (lf 900819990092513334) (lf 101165404733462) (lf 5570256915)) (node (lf 106115691372719) (lf 123152416636968) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101305037) (lf 9150621000632472748108) (lf 15101305037) (lf 15101305037)) (node (lf 3293443) (lf 1103490773108179006) (lf 3293443) (lf 3293443))) (node (node (lf 4228112411) (lf 1144024265575612488) (lf 828755800930730020) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 1144008871808679980) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 56631493189671) (lf 1103473177297993736) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211569) (lf 101164196741128) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3424615) (lf 7674512144379207122956) (lf 1597579)) (node (lf 10994520700901422022666) (lf 864774695634288664) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898083468) (lf 112157300195386) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140753462198480) (lf 16443179030) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 112711552835717) (lf 1008889885857349643) (lf 6125057704176870785044) (lf 112711552835717)) (node (lf 34638307581975) (lf 1144008871808172072) (lf 34638307581975) (lf 34638307581975)) (node (lf 2023623) (lf 8412634141893413404744) (lf 2023623) (lf 2023623)) (node (lf 2056429) (lf 1130514568285077542) (lf 2056429) (lf 2056429))) (node (node (lf 83572884127876) (lf 105562444922938) (lf 999890383049900054) (lf 83572884127876)) (node (lf 106115691421881) (lf 864785690750566444) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202833862815) (lf 125351439925332) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178765) (lf 1130534361507938372) (lf 3178765) (lf 3178765))) (node (node (lf 794689) (lf 126452897726548) (lf 101166210220070) (lf 794689)) (node (lf 13490512069) (lf 8043645207327418089526) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 1130517864806744072) (lf 15503777959) (lf 15503777959)) (node (lf 3440955) (lf 7674539163777948139528) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9463472261) (lf 3424627) (lf 693631311650439180) (lf 9463472261)) (node (lf 59926672416805) (lf 900803493995544600) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 1035951066443415610) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 1130494776270176282) (lf 2007219) (lf 2007219))) (node (node (lf 1302667) (lf 9060384808) (lf 765693303735009300) (lf 1302667)) (node (lf 1107986675685277862) (lf 105558753935400) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 51133398278219) (lf 9371927884122838220872) (lf 51133398278219) (lf 51133398278219)) (node (lf 69826975227967) (lf 1130525563669954602) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1677893641) (lf 7114014731) (lf 936856480001851414) (lf 1677893641)) (node (lf 13356277955) (lf 8412616112101741101100) (lf 13356277955) (lf 13356277955)) (node (lf 17248821471) (lf 9371972930014716657754) (lf 17248821471) (lf 17248821471)) (node (lf 3326231) (lf 1130534362313244752) (lf 3326231) (lf 3326231))) (node (node (lf 15235080355) (lf 1026943869403299936) (lf 7674755353052736733222) (lf 15235080355)) (node (lf 14027399305) (lf 981884780365381686) (lf 14027399305) (lf 14027399305)) (node (lf 136354878750920) (lf 1130496974353940492) (lf 136354878750920) (lf 136354878750920)) (node (lf 3211591) (lf 7231871349203642138632) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 3473789) (lf 828755799320117260) (lf 1122439)) (node (lf 11745452199) (lf 1143997876692221976) (lf 11745452199) (lf 11745452199)) (node (lf 14027448525) (lf 8486403099391829803072) (lf 14027448525) (lf 14027448525)) (node (lf 8121147495) (lf 1130494776941264932) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 94567328596012) (lf 1071957876316946452) (lf 5435957257)) (node (lf 32439015923739) (lf 112157300195368) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 1026932871938080844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249067257) (lf 134706147213360) (lf 17249067257) (lf 17249067257))) (node (node (lf 119857170497674) (lf 1116998268757737479) (lf 828755800259641370) (lf 119857170497674)) (node (lf 55531042086981) (lf 8265123224305089069100) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1144039658134257764) (lf 1876069) (lf 1876069)) (node (lf 3260711) (lf 5682263782215928414216) (lf 3260711) (lf 3260711))) (node (node (lf 125355869642914) (lf 1117019160754192486) (lf 999913472794427440) (lf 125355869642914)) (node (lf 981897982156300426) (lf 1026920777712959542) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742797) (lf 137998641578004) (lf 7315742797) (lf 7315742797)) (node (lf 3342673) (lf 855785093397463048) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 8781650052977196253192) (lf 548899)) (node (lf 8486322024707295297670) (lf 8043555118842196099096) (lf 8191291228506517274698) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 109956800512058) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 936830094608564244) (lf 16040911055) (lf 16040911055))) (node (node (lf 352267) (lf 126452897726475) (lf 1071938082556788756) (lf 352267)) (node (lf 12282388643) (lf 819749693805658152) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 1008911876761583680) (lf 14698569923) (lf 14698569923)) (node (lf 2039993) (lf 134701314867238) (lf 2039993) (lf 2039993))) (node (node (lf 12013756563) (lf 981884783653765174) (lf 936833390257324054) (lf 12013756563)) (node (lf 140200686117023) (lf 1144039658134208552) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825498701903) (lf 9372062994310682837068) (lf 69825498701903) (lf 69825498701903)) (node (lf 3416479) (lf 1130517868430622782) (lf 3416479) (lf 3416479))) (node (node (lf 6375858207) (lf 981896878281670732) (lf 891802890870849572) (lf 6375858207)) (node (lf 12027736546106338197510) (lf 918834384642457654) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 65427854647335) (lf 137997836484616) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375413) (lf 909801896485765128) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 738667307118805004) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 1026904284635545624) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6376005711) (lf 123151745450042) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 138001863180310) (lf 974899) (lf 974899))) (node (node (lf 918828891648401546) (lf 1116976279532273688) (lf 7305649324896429572116) (lf 918828891648401546)) (node (lf 11437512784544503578662) (lf 1035927976698888232) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843401) (lf 981894675970031688) (lf 1843401) (lf 1843401)) (node (lf 2105581) (lf 1130525563401519142) (lf 2105581) (lf 2105581))) (node (node (lf 10000416900) (lf 5637619723) (lf 107756703318038) (lf 10000416900)) (node (lf 140750441922748) (lf 1008900880973905964) (lf 140750441922748) (lf 140750441922748)) (node (lf 140202699612367) (lf 1117019159478976596) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326221) (lf 1130517868967493702) (lf 3326221) (lf 3326221))) (node (node (lf 2617548835) (lf 136347495596043) (lf 855785095410728998) (lf 2617548835)) (node (lf 114912455614601) (lf 9150449851752004452406) (lf 114912455614601) (lf 114912455614601)) (node (lf 135805189808295) (lf 1130534357481406472) (lf 135805189808295) (lf 135805189808295)) (node (lf 3162431) (lf 6272631650169745866760) (lf 3162431) (lf 3162431)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 7305604284502109274124) (lf 10000375941)) (node (lf 11068532859376786243596) (lf 900803495471939608) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 125351439925306) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 138001058578458) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 123154362794024) (lf 101165002260500) (lf 1433735)) (node (lf 136902151184567) (lf 105560230330408) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909905947) (lf 9150593976835685220424) (lf 52232909905947) (lf 52232909905947)) (node (lf 14093884496544902529086) (lf 134702925594672) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393353) (lf 139646432919563) (lf 999907975236206614) (lf 12416393353)) (node (lf 13624729795) (lf 918828887621337132) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1117012562409242714) (lf 1859683) (lf 1859683)) (node (lf 3375389) (lf 630578716099051528) (lf 3375389) (lf 3375389))) (node (node (lf 1351717) (lf 1117015861950873696) (lf 909828291207708714) (lf 1351717)) (node (lf 58829979623499) (lf 100062672355382) (lf 58829979623499) (lf 58829979623499)) (node (lf 59930565173291) (lf 1130507969470382092) (lf 59930565173291) (lf 59930565173291)) (node (lf 3342663) (lf 8191102041038283653128) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 891789696731316236) (lf 40133852209157)) (node (lf 16040452263) (lf 9150566928849641881624) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 9150503900445091135552) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798647) (lf 137999715532836) (lf 7986798647) (lf 7986798647))) (node (node (lf 9731940489) (lf 981879286095626284) (lf 7674728321559367811092) (lf 9731940489)) (node (lf 11585104749883086422042) (lf 125351037141032) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321755) (lf 1144026463994544204) (lf 6510321755) (lf 6510321755)) (node (lf 2105593) (lf 134703329247300) (lf 2105593) (lf 2105593))) (node (node (lf 761883) (lf 918844284206678088) (lf 891797393312710682) (lf 761883)) (node (lf 125907840311491) (lf 9150566939844758159404) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 1144050653250650218) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457321) (lf 828743704423596040) (lf 3457321) (lf 3457321))) (node (node (lf 125355869642884) (lf 136348770959466) (lf 936856486981271620) (lf 125355869642884)) (node (lf 44535388921925) (lf 9150620988537844842550) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 1130493676355878932) (lf 7315497005) (lf 7315497005)) (node (lf 3391829) (lf 936849886690279432) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3375461) (lf 6124985642184786214924) (lf 1204357)) (node (lf 26940786647049) (lf 9150359763266782461976) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 1035937872303685690) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452495) (lf 137999044263958) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1400971) (lf 819738704393715736) (lf 693635709696950292) (lf 1400971)) (node (lf 20669939748) (lf 918828887084204072) (lf 20669939748) (lf 20669939748)) (node (lf 1531274456545771588) (lf 9150611986836148224064) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 1007707) (lf 138001058676774) (lf 1007707) (lf 1007707))) (node (node (lf 172051) (lf 1035927978913873974) (lf 936838887815544854) (lf 172051)) (node (lf 1144019871287656622) (lf 1144050653250650152) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 12913288357932668928030) (lf 119853881704532) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3547567) (lf 1130512371275055172) (lf 3547567) (lf 3547567))) (node (node (lf 122058542669978) (lf 1035940073810214988) (lf 882806693040783396) (lf 122058542669978)) (node (lf 44535120453701) (lf 1026920777309962294) (lf 44535120453701) (lf 44535120453701)) (node (lf 13208400242012120989734) (lf 1130507969201946632) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506485) (lf 6051225685288554807304) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 891789696731103244) (lf 2483101701)) (node (lf 95668988559498) (lf 7379562404179991855128) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731147) (lf 139646433132602) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 138002265882646) (lf 811091) (lf 811091))) (node (node (lf 253963) (lf 94567328481320) (lf 747678905225494548) (lf 253963)) (node (lf 101717107957927) (lf 112155286781992) (lf 101717107957927) (lf 101717107957927)) (node (lf 1646745) (lf 109958277005384) (lf 1646745) (lf 1646745)) (node (lf 2007261) (lf 138000118186026) (lf 2007261) (lf 2007261))) (node (node (lf 84022336846697872777953286) (lf 123151745236999) (lf 107764488110102) (lf 84022336846697872777953286)) (node (lf 4765294659) (lf 1144008871808286764) (lf 4765294659) (lf 4765294659)) (node (lf 9371954918371161129118) (lf 1144050653250650196) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260687) (lf 1130534361642156102) (lf 3260687) (lf 3260687))) (node (node (lf 3422904355) (lf 1008926169741606923) (lf 936849888703545382) (lf 3422904355)) (node (lf 14027399365) (lf 8043681236124437119030) (lf 14027399365) (lf 14027399365)) (node (lf 15504023753) (lf 137998104707084) (lf 15504023753) (lf 15504023753)) (node (lf 3350935) (lf 7453223270889304653832) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 738667307924226060) (lf 13221666949)) (node (lf 103915460010125) (lf 918817893981454360) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 1117019159478976570) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 1103490770692259866) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 126450682626059) (lf 936830091722620948) (lf 1695919)) (node (lf 136352328261814) (lf 981894675969933352) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 9371972920119112007752) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310388959) (lf 134703462531120) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 3959644179) (lf 105558753935371) (lf 6125057707475405668378) (lf 3959644179)) (node (lf 15235375299) (lf 9150503889449974857772) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 9150612004428334268512) (lf 7181492323) (lf 7181492323)) (node (lf 3522845) (lf 630578717843881992) (lf 3522845) (lf 3522845))) (node (node (lf 55528357437477) (lf 125351439925259) (lf 111063023042608) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 8486484158687564480566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 58830516477995) (lf 1103492968776024076) (lf 58830516477995) (lf 58830516477995)) (node (lf 3195211) (lf 7674611221371986198536) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79790579942186610048679940) (lf 3506559) (lf 936849886958714892) (lf 79790579942186610048679940)) (node (lf 26941055115281) (lf 1008889886529028120) (lf 26941055115281) (lf 26941055115281)) (node (lf 15101206729) (lf 1035933474257272896) (lf 15101206729) (lf 15101206729)) (node (lf 17114783975) (lf 1130507971080994852) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 94567328989228) (lf 7674737328758622568468) (lf 1204243)) (node (lf 35738356244535) (lf 139646433132584) (lf 35738356244535) (lf 35738356244535)) (node (lf 6510321749) (lf 9150566957436944203852) (lf 6510321749) (lf 6510321749)) (node (lf 17248821441) (lf 138002266783818) (lf 17248821441) (lf 17248821441))) (node (node (lf 761877) (lf 981894678989979720) (lf 7305793443383040573466) (lf 761877)) (node (lf 918844288368394372) (lf 9150593961442522431532) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15369789605) (lf 666607519896076296) (lf 15369789605) (lf 15369789605)) (node (lf 3244331) (lf 7453151213295266594824) (lf 3244331) (lf 3244331))) (node (node (lf 56628540137507) (lf 774702701744554008) (lf 936857586492899398) (lf 56628540137507)) (node (lf 42336231399437) (lf 9372062982216054931510) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 134700106907668) (lf 15906676941) (lf 15906676941)) (node (lf 3539285) (lf 7453340364479616499720) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 8191237149027105013768) (lf 286725)) (node (lf 127005338427555) (lf 1008889885857480728) (lf 999913478834339920) (lf 127005338427555)) (node (lf 100344827939107644646129676) (lf 1008911876090232890) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 61030076833871) (lf 1103486372243030036) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7379382255801213173892) (lf 100064618266635) (lf 81367081861140) (lf 7379382255801213173892)) (node (lf 1369129474381381648) (lf 9150611964845915668504) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 6107603027) (lf 8412697187890150195264) (lf 6107603027) (lf 6107603027)) (node (lf 2023607) (lf 1130514568150859812) (lf 2023607) (lf 2023607))) (node (node (lf 3422740499) (lf 100059450884107) (lf 8781559987581718446100) (lf 3422740499)) (node (lf 11732417495893935570974) (lf 1117012562409111592) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 761933) (lf 9150611993433217990732) (lf 761933) (lf 761933)) (node (lf 3227907) (lf 134706147819630) (lf 3227907) (lf 3227907))) (node (node (lf 516127) (lf 109960223342664) (lf 7231871364596804927524) (lf 516127)) (node (lf 1630279) (lf 9150620983040286703660) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 1130488177992351752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457325) (lf 738665108095549448) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597575) (lf 3539301) (lf 7231790286609372577804) (lf 1597575)) (node (lf 32438613270563) (lf 8264961083723387158552) (lf 32438613270563) (lf 32438613270563)) (node (lf 8707800064226900869260) (lf 981896874993221690) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958097) (lf 138000118136854) (lf 1958097) (lf 1958097))) (node (node (lf 81000834017446539126980612) (lf 83568521052171) (lf 7674539170375017906196) (lf 81000834017446539126980612)) (node (lf 34638307680295) (lf 1035922479140667432) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 9372062987713613070400) (lf 1728711) (lf 1728711)) (node (lf 893021) (lf 1103490771497566246) (lf 893021) (lf 893021))) (node (node (lf 172037) (lf 105557411708935) (lf 882796790993436694) (lf 172037)) (node (lf 1581121) (lf 819749697295401004) (lf 1581121) (lf 1581121)) (node (lf 17114603743) (lf 123152416637012) (lf 17114603743) (lf 17114603743)) (node (lf 3260681) (lf 1103503967650562116) (lf 3260681) (lf 3260681))) (node (node (lf 532505) (lf 119856096297044) (lf 8781541981979301953572) (lf 532505)) (node (lf 1477224663142154248) (lf 7379562420672666271798) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040911015) (lf 1103492968507588616) (lf 16040911015) (lf 16040911015)) (node (lf 3522871) (lf 7231817306008113594376) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 6051225687487578062860) (lf 2483200005)) (node (lf 24741897609229) (lf 9150449835259330035736) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 1117012562409111610) (lf 14027448519) (lf 14027448519)) (node (lf 2056437) (lf 134706147213334) (lf 2056437) (lf 2056437))) (node (node (lf 1302673) (lf 105562176487464) (lf 7674593213570546450452) (lf 1302673)) (node (lf 855785096552530086) (lf 7114014760) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1794139) (lf 8486484168583169130568) (lf 1794139) (lf 1794139)) (node (lf 9445858999802391134396) (lf 1130514568553513002) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 1677910037) (lf 126450682773515) (lf 999903577189629974) (lf 1677910037)) (node (lf 6644359235) (lf 7527172396562072010796) (lf 6644359235) (lf 6644359235)) (node (lf 15101321437) (lf 9371954915616207143002) (lf 15101321437) (lf 15101321437)) (node (lf 3227927) (lf 1103512764146368586) (lf 3227927) (lf 3227927))) (node (node (lf 15235063971) (lf 1117012562409111563) (lf 7674728331454972461094) (lf 15235063971)) (node (lf 13490495625) (lf 918834386655871030) (lf 13490495625) (lf 13490495625)) (node (lf 1876169) (lf 1103473177566429196) (lf 1876169) (lf 1876169)) (node (lf 3547567) (lf 747672308155727880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 188423) (lf 3391869) (lf 7231871351402665394188) (lf 188423)) (node (lf 1062952877763674252) (lf 1035911484024717336) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12396644407632502292496) (lf 8043681241621995257920) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007269) (lf 1130525562596212762) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 136348770959400) (lf 909828289731313684) (lf 3288473613)) (node (lf 34638576115755) (lf 112155823800360) (lf 34638576115755) (lf 34638576115755)) (node (lf 122610245001371) (lf 9372062992111659581512) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099733975230) (lf 138002668585008) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 85232590957989897410068490) (lf 1035933476472012864) (lf 828753601236353050) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 94565114216492) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 9372063005305799114848) (lf 15504007363) (lf 15504007363)) (node (lf 3195173) (lf 8190984947447971807240) (lf 3195173) (lf 3195173))) (node (node (lf 125905692565667) (lf 126453166194790) (lf 936856480001851440) (lf 125905692565667)) (node (lf 120410282221763) (lf 9150593966940080570422) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288176132714901618730) (lf 1130525561656688652) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3178833) (lf 909801896485978120) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 8191264170624869285896) (lf 548875)) (node (lf 1035923583015338118) (lf 1143997876691861528) (lf 7674755370644922777670) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 1116998268757737530) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648386740300103758) (lf 1130512368053829652) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 1138699) (lf 9060384779) (lf 909808493555531796) (lf 1138699)) (node (lf 417811) (lf 1116976278525526040) (lf 417811) (lf 417811)) (node (lf 1794259) (lf 9371927879724791709760) (lf 1794259) (lf 1794259)) (node (lf 25233924214) (lf 1130534359360454692) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094675) (lf 918834388870463542) (lf 882790193923571734) (lf 10403094675)) (node (lf 106115691372703) (lf 1117015860944044072) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160135155916) (lf 9371981929517390020684) (lf 123160135155916) (lf 123160135155916)) (node (lf 3318163) (lf 1130512370872401982) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 112159246417996) (lf 7231889378995314442276) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 9372062976718496792620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65428391780423) (lf 1130494775062216712) (lf 65428391780423) (lf 65428391780423)) (node (lf 3244337) (lf 855758700152012808) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3457383) (lf 8191020978444014092300) (lf 1335443)) (node (lf 10994736873683535806474) (lf 900803493190123544) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1695823) (lf 1117004865827602490) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 16845832214) (lf 1007735) (lf 1007735))) (node (node (lf 774698310208405636) (lf 1026904286984699928) (lf 6272631656766815633428) (lf 774698310208405636)) (node (lf 65425170161703) (lf 100059450884136) (lf 65425170161703) (lf 65425170161703)) (node (lf 14967005383) (lf 8486421118188385828936) (lf 14967005383) (lf 14967005383)) (node (lf 2056413) (lf 1103496269055787046) (lf 2056413) (lf 2056413))) (node (node (lf 83572884127876) (lf 109960223064122) (lf 882798990016725014) (lf 83572884127876)) (node (lf 106115624304824) (lf 900814488306401324) (lf 106115624304824) (lf 106115624304824)) (node (lf 14967070927) (lf 1117018059967332436) (lf 14967070927) (lf 14967070927)) (node (lf 3195149) (lf 1103492972668338246) (lf 3195149) (lf 3195149))) (node (node (lf 6510092313) (lf 126450682986507) (lf 882796790993518630) (lf 6510092313)) (node (lf 13490512069) (lf 8265006136212335362102) (lf 13490512069) (lf 13490512069)) (node (lf 131407143526599) (lf 1103503963624030216) (lf 131407143526599) (lf 131407143526599)) (node (lf 3473723) (lf 8191047997842755108872) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10000343173) (lf 3473779) (lf 828747003226963980) (lf 10000343173)) (node (lf 59926403915789) (lf 8043681219631762702360) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972619) (lf 123152416636986) (lf 14966972619) (lf 14966972619)) (node (lf 2056439) (lf 1130496975293464602) (lf 2056439) (lf 2056439))) (node (node (lf 1433739) (lf 9328820264) (lf 828755799856988180) (lf 1433739)) (node (lf 1107989974287311014) (lf 981890277923356712) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 51133398278171) (lf 8412724213885960978504) (lf 51133398278171) (lf 51133398278171)) (node (lf 69826975096895) (lf 1130534359763107882) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 101715094446217) (lf 9329000506) (lf 999906875724562454) (lf 101715094446217)) (node (lf 13624713411) (lf 8486403088396713525292) (lf 13624713411) (lf 13624713411)) (node (lf 15101305041) (lf 1035947768177016922) (lf 15101305041) (lf 15101305041)) (node (lf 3195163) (lf 1103512765488545886) (lf 3195163) (lf 3195163))) (node (node (lf 12013887651) (lf 1035951068658057312) (lf 8781559997477323096102) (lf 12013887651)) (node (lf 1646729) (lf 1008906378532257846) (lf 1646729) (lf 1646729)) (node (lf 61030211084363) (lf 134699570036748) (lf 61030211084363) (lf 61030211084363)) (node (lf 3227975) (lf 7305658325498614562824) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368199) (lf 3506557) (lf 7453250294686092181516) (lf 1368199)) (node (lf 12819226795) (lf 8265123213309972791320) (lf 12819226795) (lf 12819226795)) (node (lf 15101206735) (lf 900825485704495168) (lf 15101206735) (lf 15101206735)) (node (lf 8121147447) (lf 1103475378200330276) (lf 8121147447) (lf 8121147447))) (node (node (lf 401425) (lf 918828891312324652) (lf 7305766418486741418004) (lf 401425)) (node (lf 11585104751532957909034) (lf 1117004865827602472) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224362949183415074970) (lf 1035940071327039564) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2105599) (lf 138004682096688) (lf 2105599) (lf 2105599))) (node (node (lf 981871590588432522) (lf 1116998269764829248) (lf 7305676349792728727578) (lf 981871590588432522)) (node (lf 55530505150469) (lf 8412697176895033917484) (lf 55530505150469) (lf 55530505150469)) (node (lf 59930162274341) (lf 9372063007504822370404) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309863) (lf 6051198663690790535176) (lf 3309863) (lf 3309863))) (node (node (lf 1026915284114751620) (lf 1144040757645852683) (lf 999903583229689918) (lf 1026915284114751620)) (node (lf 981896882577490058) (lf 9150611981338590085174) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315742765) (lf 1103466581033435156) (lf 7315742765) (lf 7315742765)) (node (lf 3277139) (lf 882806691161735176) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 666609712141336588) (lf 77978150488493595035746308)) (node (lf 26940786663461) (lf 8264916047727113371672) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510062301381) (lf 981894675969933370) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 1130517865612050452) (lf 16040911023) (lf 16040911023))) (node (node (lf 614411) (lf 83571943735320) (lf 6051225691885624573972) (lf 614411)) (node (lf 12282388627) (lf 94561892663336) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 9150593972437638709312) (lf 14698569875) (lf 14698569875)) (node (lf 2056315) (lf 137999849750566) (lf 2056315) (lf 2056315))) (node (node (lf 14161240211) (lf 1008906378532012043) (lf 101166075904022) (lf 14161240211)) (node (lf 140200551833775) (lf 1117019159478976552) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451407) (lf 1008926169741606996) (lf 69825364451407) (lf 69825364451407)) (node (lf 3449251) (lf 1130525565012131902) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 1008918473160097803) (lf 909817289648767012) (lf 12819095707)) (node (lf 15503794375) (lf 100061195747382) (lf 15503794375) (lf 15503794375)) (node (lf 13208400242012121219142) (lf 134702523547656) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391797) (lf 936823494652641288) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3457387) (lf 747674506507763724) (lf 1089541)) (node (lf 783720904639398026) (lf 83569997725720) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 125351037141050) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 134703462531094) (lf 1007715) (lf 1007715))) (node (node (lf 918828891447050372) (lf 1143997877296545816) (lf 7674584206371291693076) (lf 918828891447050372)) (node (lf 11437512784544503578646) (lf 100062672109608) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040033) (lf 1008916274136907848) (lf 2040033) (lf 2040033)) (node (lf 2105565) (lf 1103512761730449446) (lf 2105565) (lf 2105565))) (node (node (lf 10201768068) (lf 9328820282) (lf 114354578391062) (lf 10201768068)) (node (lf 140750441922744) (lf 1026915279751823404) (lf 140750441922744) (lf 140750441922744)) (node (lf 140202699612319) (lf 1144040757645852756) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162383) (lf 1103503967784779846) (lf 3162383) (lf 3162383))) (node (node (lf 2885984291) (lf 136348770959444) (lf 882806693175001126) (lf 2885984291)) (node (lf 1646791) (lf 9371810780636921724982) (lf 1646791) (lf 1646791)) (node (lf 9076870067985174806694) (lf 1103463281961631756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244351) (lf 738665108900970504) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 7674539165976971395084) (lf 11074117765)) (node (lf 103915460059301) (lf 9150485864056349065240) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040845519) (lf 1117018059967332410) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1130507970409906202) (lf 2056419) (lf 2056419))) (node (node (lf 1695879) (lf 123151745089547) (lf 882786895388868628) (lf 1695879)) (node (lf 136901614297241) (lf 1116998268757737512) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 8486529204579442917448) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 138001460478000) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 101165338624136) (lf 139647305891898) (lf 936859778536783894) (lf 101165338624136)) (node (lf 14161600707) (lf 8043699245025388494892) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 1144034160576118874) (lf 6913040483) (lf 6913040483)) (node (lf 3391773) (lf 5682227753418909384712) (lf 3391773) (lf 3391773))) (node (node (lf 2751766563) (lf 1117015860944044043) (lf 104465953177648) (lf 2751766563)) (node (lf 58829979639883) (lf 1116992771199762486) (lf 58829979639883) (lf 58829979639883)) (node (lf 59930564976683) (lf 1103489670241091596) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457353) (lf 765686706665242632) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40134925950981) (lf 3408255) (lf 855785093665898508) (lf 40134925950981)) (node (lf 16040583343) (lf 9371927857734559154200) (lf 16040583343) (lf 16040583343)) (node (lf 15101206733) (lf 981890277923520576) (lf 15101206733) (lf 15101206733)) (node (lf 17114800375) (lf 134702523777060) (lf 17114800375) (lf 17114800375))) (node (node (lf 14026940557) (lf 1008900880973791243) (lf 8191237155624174780436) (lf 14026940557)) (node (lf 12953559213) (lf 126450682986536) (lf 12953559213) (lf 12953559213)) (node (lf 6241869909) (lf 8265123241897275113548) (lf 6241869909) (lf 6241869909)) (node (lf 17249018049) (lf 134703463465030) (lf 17249018049) (lf 17249018049))) (node (node (lf 1812111373) (lf 109956800512007) (lf 882806692369694746) (lf 1812111373)) (node (lf 125907840344261) (lf 8412724198492798189612) (lf 125907840344261) (lf 125907840344261)) (node (lf 13134568224772871192612) (lf 1103458883646619656) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522857) (lf 7010429355525432049672) (lf 3522857) (lf 3522857))) (node (node (lf 1368103) (lf 139646433312779) (lf 999906881764573252) (lf 1368103)) (node (lf 51132727140427) (lf 9371981917422762115126) (lf 51132727140427) (lf 51132727140427)) (node (lf 1941733) (lf 1103473178103300116) (lf 1941733) (lf 1941733)) (node (lf 3424597) (lf 999900281473581064) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3391845) (lf 6272559594774731063308) (lf 1335429)) (node (lf 1333091880732508196) (lf 819738698957897752) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121509793800333) (lf 109958276907066) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773452463) (lf 134701180551190) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1663115) (lf 83566776221707) (lf 828747003763834900) (lf 1663115)) (node (lf 20669939732) (lf 94563637493800) (lf 20669939732) (lf 20669939732)) (node (lf 1531274456545771540) (lf 9371972915721065496640) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 1007675) (lf 1103486373450989606) (lf 1007675) (lf 1007675))) (node (node (lf 5704425491) (lf 100064618692662) (lf 999889283538255894) (lf 5704425491)) (node (lf 1144019871287656606) (lf 7527091331768779194412) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 12913288357382577569822) (lf 1117012562409111636) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3383707) (lf 1103492972534120516) (lf 3383707) (lf 3383707))) (node (node (lf 253977) (lf 112159515033676) (lf 891813892295540772) (lf 253977)) (node (lf 40136939708425) (lf 1035927976698921014) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007367) (lf 1103489669972656136) (lf 15504007367) (lf 15504007367)) (node (lf 3522869) (lf 6125012661583527231496) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3244399) (lf 909804095509020684) (lf 4630585349)) (node (lf 1417261) (lf 864774696976515096) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1008926169741606970) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 134704133701654) (lf 811059) (lf 811059))) (node (node (lf 647199) (lf 100064618266664) (lf 828753600833699860) (lf 647199)) (node (lf 105015777091751) (lf 5637619752) (lf 105015777091751) (lf 105015777091751)) (node (lf 2039961) (lf 1117002666804412488) (lf 2039961) (lf 2039961)) (node (lf 2007229) (lf 138001058709546) (lf 2007229) (lf 2007229))) (node (node (lf 10256524826167014998022) (lf 123154362794042) (lf 108863999754262) (lf 10256524826167014998022)) (node (lf 5033730115) (lf 864785692092792876) (lf 5033730115) (lf 5033730115)) (node (lf 1843297) (lf 8412724223781565628506) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 1103496271471706186) (lf 3293455) (lf 3293455))) (node (node (lf 6644129827) (lf 1008926172627337306) (lf 999900283486847014) (lf 6644129827)) (node (lf 14027399365) (lf 8412616117599299239990) (lf 14027399365) (lf 14027399365)) (node (lf 2040039) (lf 1103466580496564236) (lf 2040039) (lf 2040039)) (node (lf 3375425) (lf 7674584199774221926408) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 828752500785184780) (lf 13221798021)) (node (lf 130303739076749) (lf 9150503878454858579992) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 136347495776314) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 1130512368456482842) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 7113867271) (lf 1071938082557001748) (lf 7600842271574581133446)) (node (lf 1116998273120780440) (lf 1008916274136809512) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 104576584825608357357895706) (lf 1035937872572366920) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140204310257855) (lf 138001997414448) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6107127827) (lf 105562445086784) (lf 6272631660065350516762) (lf 6107127827)) (node (lf 8338874188302428700867) (lf 981879282807242796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181459491) (lf 9371972933313251541088) (lf 7181459491) (lf 7181459491)) (node (lf 3178785) (lf 828739306377019400) (lf 3178785) (lf 3178785))) (node (node (lf 6778331173) (lf 1117018059967332363) (lf 114361557975088) (lf 6778331173)) (node (lf 99740291233317385855918090) (lf 981884781439172662) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 109412288176133265261609034) (lf 1130514566540247052) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3293515) (lf 101164196954120) (lf 3293515) (lf 3293515)))) (node (node (node (lf 79791760533807327459983364) (lf 3539327) (lf 7305766414088694906892) (lf 79791760533807327459983364)) (node (lf 35737416572945) (lf 9150593950447406153752) (lf 35737416572945) (lf 35737416572945)) (node (lf 14027399313) (lf 105560230494272) (lf 14027399313) (lf 14027399313)) (node (lf 2089207) (lf 1103489671851704356) (lf 2089207) (lf 2089207))) (node (node (lf 1543675923) (lf 1116987274648551468) (lf 8191246162823429537812) (lf 1543675923)) (node (lf 69823350956091) (lf 1008926169741606952) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321741) (lf 8412724216084984234060) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 134704134553680) (lf 3162371) (lf 3162371))) (node (node (lf 1279072873453092876) (lf 1008916276754251848) (lf 7453376403172240179226) (lf 1279072873453092876)) (node (lf 8412634141899923931268) (lf 8486529189186280128556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 125909316706469) (lf 1130484879457419272) (lf 125909316706469) (lf 125909316706469)) (node (lf 3309867) (lf 7674512142180183867400) (lf 3309867) (lf 3309867))) (node (node (lf 10846928731713944436742) (lf 83566776352792) (lf 999907981276201030) (lf 10846928731713944436742)) (node (lf 59928551710733) (lf 900825483422728250) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906676909) (lf 137998641790996) (lf 15906676909) (lf 15906676909)) (node (lf 3359067) (lf 7674701293364533772296) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 7453376393276635529224) (lf 548869)) (node (lf 127005875298467) (lf 1026904284635398168) (lf 8191246189211708604484) (lf 127005875298467)) (node (lf 100344827939109294114897932) (lf 1026926274868150330) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438324303) (lf 1130507970007253012) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 900799099506311300) (lf 9328607239) (lf 101165002047508) (lf 900799099506311300)) (node (lf 1466419) (lf 9371972893730832941080) (lf 1466419) (lf 1466419)) (node (lf 6107586627) (lf 8486484164185122619456) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 1103496268921569316) (lf 2039929) (lf 2039929))) (node (node (lf 5570224147) (lf 100064886734902) (lf 8191291198819703324692) (lf 5570224147)) (node (lf 11732696719620923932702) (lf 1144034160575987752) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 15101305051) (lf 9371972922318135263308) (lf 15101305051) (lf 15101305051)) (node (lf 3252619) (lf 138004682702958) (lf 3252619) (lf 3252619))) (node (node (lf 778271) (lf 1117002667811340360) (lf 7305658340891777351716) (lf 778271)) (node (lf 56629748359235) (lf 9371981911925203976236) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892455) (lf 1103472077786349576) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 747672307484508168) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1204363) (lf 3359079) (lf 7305577262904345001996) (lf 1204363)) (node (lf 58827831877675) (lf 819738702179123224) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132620) (lf 1008918473160097850) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941713) (lf 16442064918) (lf 1941713) (lf 1941713))) (node (node (lf 112709673787525) (lf 981868287690473483) (lf 8191048004439824875540) (lf 112709673787525)) (node (lf 34638307680279) (lf 94565113888808) (lf 34638307680279) (lf 34638307680279)) (node (lf 1827015) (lf 918844280784126024) (lf 1827015) (lf 1827015)) (node (lf 208915397443676) (lf 1130512369261789222) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 5704425477) (lf 105562176487482) (lf 891803990382395414) (lf 5704425477)) (node (lf 4362592305) (lf 9150404810258172526636) (lf 4362592305) (lf 4362592305)) (node (lf 15101321375) (lf 1117015860944044116) (lf 15101321375) (lf 15101321375)) (node (lf 3293449) (lf 1130525565414785092) (lf 3293449) (lf 3293449))) (node (node (lf 794649) (lf 123154631229524) (lf 8781587017975575740452) (lf 794649)) (node (lf 1477224663142137864) (lf 7527136373262611120182) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 16577781959) (lf 1130514566271811592) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 7305604282303086018568) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3359091) (lf 6125012663782550487052) (lf 4630683653)) (node (lf 59926403964941) (lf 9371810764144247308312) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966989007) (lf 1144034160575987770) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 138004682096662) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 109960223064104) (lf 8191102047635353419796) (lf 1433745)) (node (lf 9076653869361651925158) (lf 136347495383080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52233044189259) (lf 981894677043822664) (lf 52233044189259) (lf 52233044189259)) (node (lf 2089087) (lf 1103496269324222506) (lf 2089087) (lf 2089087))) (node (node (lf 13745439023113) (lf 126453166161978) (lf 891820483057057814) (lf 13745439023113)) (node (lf 5570650179) (lf 900814489111822380) (lf 5570650179) (lf 5570650179)) (node (lf 123710025212113) (lf 1026940568922259546) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277079) (lf 1130534361910591562) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 1117012563684425818) (lf 8781532975879558823974) (lf 11476983971)) (node (lf 1712329) (lf 9150503894947532996662) (lf 1712329) (lf 1712329)) (node (lf 16711983305) (lf 1130494775330652172) (lf 16711983305) (lf 16711983305)) (node (lf 3195205) (lf 828753600028393480) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3416479) (lf 7305658327697637818380) (lf 319495)) (node (lf 8707709974640019669132) (lf 83569997938712) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396644407632502259728) (lf 8265042170506912530496) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 1130534358689366042) (lf 2023543) (lf 2023543))) (node (node (lf 139273) (lf 139646432772107) (lf 936849887495585812) (lf 139273)) (node (lf 34638576115739) (lf 1008918473160097832) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956933029675210) (lf 981896874993287244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099197104318) (lf 134705073340464) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 86871821664394) (lf 1035933476740448320) (lf 7305658335394219212826) (lf 86871821664394)) (node (lf 55530505183301) (lf 1116987273641623596) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 9150621013826612281444) (lf 15504007331) (lf 15504007331)) (node (lf 3162407) (lf 8781280757807751200776) (lf 3162407) (lf 3162407))) (node (node (lf 125905692565637) (lf 1117019159478976519) (lf 936857579513495600) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 9371954895824997842998) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 1130534357749841932) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 936823494652854280) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 8781559980984648679432) (lf 286739)) (node (lf 1035927981061849222) (lf 774702702684110872) (lf 8191264204709729747014) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 1144019866924613690) (lf 121509793849541) (lf 121509793849541)) (node (lf 1648386740300070990) (lf 1130514567077117972) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 106507) (lf 119855827861515) (lf 936830091722407956) (lf 106507)) (node (lf 3959873587) (lf 1143997876692402200) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 8412724209487914467392) (lf 1728707) (lf 1728707)) (node (lf 3080313) (lf 1103475378334548006) (lf 3080313) (lf 3080313))) (node (node (lf 12013707411) (lf 100061195714571) (lf 891797393312530454) (lf 12013707411)) (node (lf 140200686117047) (lf 1144037459110920232) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826911) (lf 1117004865827848268) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 1130514569895690302) (lf 3326211) (lf 3326211))) (node (node (lf 4228112407) (lf 112155823800331) (lf 101166076002340) (lf 4228112407)) (node (lf 12027736542807803314182) (lf 864791188308705334) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 65428391780391) (lf 1130496974085505032) (lf 65428391780391) (lf 65428391780391)) (node (lf 3309873) (lf 882780298318888968) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3359083) (lf 8781316788803793485836) (lf 1597587)) (node (lf 10994736881380184383498) (lf 918817891968040984) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 5436465227) (lf 1144026463994478650) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 138001460477974) (lf 974947) (lf 974947))) (node (node (lf 918813498284261508) (lf 1026904284635267083) (lf 738671705970737172) (lf 918813498284261508)) (node (lf 65425170161687) (lf 100061195714600) (lf 65425170161687) (lf 65425170161687)) (node (lf 16577716423) (lf 918844282260521032) (lf 16577716423) (lf 16577716423)) (node (lf 2056381) (lf 1130517866820010022) (lf 2056381) (lf 2056381))) (node (node (lf 10201768082) (lf 112159514787898) (lf 936842186350477334) (lf 10201768082)) (node (lf 1153027620231151800) (lf 94563637608492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 17114587355) (lf 1144039658134208596) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 1130514570432561222) (lf 3244301) (lf 3244301))) (node (node (lf 10625756967207314849808) (lf 126453166162004) (lf 891803990382477350) (lf 10625756967207314849808)) (node (lf 14027399367) (lf 8412580088802280210486) (lf 14027399367) (lf 14027399367)) (node (lf 127008828350631) (lf 1130525561388253192) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506491) (lf 8781343808202534502408) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 7010456379322219577356) (lf 11074084997)) (node (lf 11068532859376786292772) (lf 8265042148516679974936) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714443) (lf 1117015860944044090) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 137999044444186) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 119855827861544) (lf 7231889370199221420052) (lf 1695883)) (node (lf 1107989974220161190) (lf 1008911876090232872) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 51133398212635) (lf 8486511190180933402696) (lf 51133398212635) (lf 51133398212635)) (node (lf 69826438225983) (lf 16443179056) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10268876937) (lf 136347495383051) (lf 1071964470836232214) (lf 10268876937)) (node (lf 14161584323) (lf 9150485875051465343020) (lf 14161584323) (lf 14161584323)) (node (lf 17248821457) (lf 9150621008329054142554) (lf 17248821457) (lf 17248821457)) (node (lf 3244315) (lf 1130534363252768862) (lf 3244315) (lf 3244315))) (node (node (lf 15235113123) (lf 123152416636939) (lf 8191291208715307974694) (lf 15235113123)) (node (lf 1663051) (lf 1026920777310175286) (lf 1663051) (lf 1663051)) (node (lf 61030211084331) (lf 137998104920076) (lf 61030211084331) (lf 61030211084331)) (node (lf 3260743) (lf 7453232278088559411208) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630343) (lf 3539325) (lf 101164465389580) (lf 1630343)) (node (lf 16040452267) (lf 8412697165899917639704) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 918839882737614912) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800679) (lf 1130496975964553252) (lf 8523800679) (lf 8523800679))) (node (node (lf 663569) (lf 94563637493771) (lf 7305793440084505690132) (lf 663569)) (node (lf 11585104751532957909018) (lf 119852807913512) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956382669815962) (lf 112157300260940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249067233) (lf 134702926594110) (lf 17249067233) (lf 17249067233))) (node (node (lf 221205) (lf 1116998270033264704) (lf 8191120065332397817882) (lf 221205)) (node (lf 97926681079912863791333380) (lf 8486484153190006341676) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1603340847750594628) (lf 1117019159479009382) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3326247) (lf 6124985639985762959368) (lf 3326247) (lf 3326247))) (node (node (lf 125355399856260) (lf 136348502524010) (lf 891820490707484740) (lf 125355399856260)) (node (lf 981897982089117834) (lf 9371972910223507357750) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693645) (lf 1130488178797658132) (lf 7315693645) (lf 7315693645)) (node (lf 3342675) (lf 891813890416492552) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 5682263784414951669772) (lf 1106053)) (node (lf 22542605918217) (lf 8412490000317058220056) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 1008916274136809530) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718415) (lf 1103512760522489876) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155211) (lf 83565568262155) (lf 6125012668180596998164) (lf 1155211)) (node (lf 100067571941522) (lf 864785690750451752) (lf 100067571941522) (lf 100067571941522)) (node (lf 51132995625029) (lf 9371954901322555981888) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040507) (lf 134702523793446) (lf 1040507) (lf 1040507))) (node (node (lf 945853788618653843) (lf 1008906381418037302) (lf 882795691481792534) (lf 945853788618653843)) (node (lf 140200551833759) (lf 136347495776296) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364451359) (lf 1026940568519524436) (lf 69825364451359) (lf 69825364451359)) (node (lf 3482023) (lf 1130534361105285182) (lf 3482023) (lf 3482023))) (node (node (lf 14966579355) (lf 1008918476045942860) (lf 936838887815643172) (lf 14966579355)) (node (lf 8486430125394151096454) (lf 981884780365168694) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13208400242012121219110) (lf 138001058430984) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424565) (lf 999873890375352328) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3506539) (lf 76969035350028) (lf 872488965)) (node (lf 95669055742090) (lf 1116976278525132824) (lf 95669055742090) (lf 95669055742090)) (node (lf 5302214727) (lf 7114227770) (lf 5302214727) (lf 5302214727)) (node (lf 1007699) (lf 138001997414422) (lf 1007699) (lf 1007699))) (node (node (lf 253969) (lf 94560953106439) (lf 8191093040436098662420) (lf 253969)) (node (lf 11437512780695877238806) (lf 105557411708968) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843353) (lf 1026930672914825288) (lf 1843353) (lf 1843353)) (node (lf 2105533) (lf 1130534359494672422) (lf 2105533) (lf 2105533))) (node (node (lf 30238247673875) (lf 119852807700491) (lf 122052099309590) (lf 30238247673875)) (node (lf 140750441906360) (lf 94565114003500) (lf 140750441906360) (lf 140750441906360)) (node (lf 17114587343) (lf 136347495776340) (lf 17114587343) (lf 17114587343)) (node (lf 3211535) (lf 1130525565549002822) (lf 3211535) (lf 3211535))) (node (node (lf 2886000675) (lf 139646433132555) (lf 891813892429758502) (lf 2886000675)) (node (lf 13490512009) (lf 7527172402059630149686) (lf 13490512009) (lf 13490512009)) (node (lf 1892581) (lf 1130484879725854732) (lf 1892581) (lf 1892581)) (node (lf 3277119) (lf 828752500516749320) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 6125057699778824273932) (lf 13221601413)) (node (lf 95119232770189) (lf 918817892505059352) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 1144039658134208570) (lf 1712209) (lf 1712209)) (node (lf 2056403) (lf 1103489671180615706) (lf 2056403) (lf 2056403))) (node (node (lf 1433759) (lf 125353654517800) (lf 891794094777827348) (lf 1433759)) (node (lf 136902151184537) (lf 918844280247222312) (lf 136902151184537) (lf 136902151184537)) (node (lf 50033349713947) (lf 1026930673317609544) (lf 50033349713947) (lf 50033349713947)) (node (lf 14093884496544365527102) (lf 134703328297008) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1269787) (lf 900825487650652224) (lf 999910174259494934) (lf 1269787)) (node (lf 15235342531) (lf 8412634126500250615852) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 9372063002007264231514) (lf 7181475939) (lf 7181475939)) (node (lf 3440925) (lf 6051162634893771505672) (lf 3440925) (lf 3440925))) (node (node (lf 6778298403) (lf 1117015862219309152) (lf 107764488110128) (lf 6778298403)) (node (lf 58829979607107) (lf 1144014369366638646) (lf 58829979607107) (lf 58829979607107)) (node (lf 61030076801099) (lf 1103490769752735756) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490121) (lf 828755799051681800) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40134926016521) (lf 3441023) (lf 882806691430170636) (lf 40134926016521)) (node (lf 1071961176664260774) (lf 8412724187497681911832) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 123709085556881) (lf 1008911876090396736) (lf 123709085556881) (lf 123709085556881)) (node (lf 2040055) (lf 138001058660388) (lf 2040055) (lf 2040055))) (node (node (lf 14026940553) (lf 1035922481355735084) (lf 8781532965983954173972) (lf 14026940553)) (node (lf 12886450348) (lf 7114227752) (lf 12886450348) (lf 12886450348)) (node (lf 6241869901) (lf 8412697194487219961932) (lf 6241869901) (lf 6241869901)) (node (lf 2105569) (lf 138001998348358) (lf 2105569) (lf 2105569))) (node (node (lf 6241345549) (lf 109960223162440) (lf 909828290133966874) (lf 6241345549)) (node (lf 125907840311429) (lf 8486511174787770613804) (lf 125907840311429) (lf 125907840311429)) (node (lf 1603340847750348836) (lf 1130480481410842632) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3162411) (lf 7231790284410349322248) (lf 3162411) (lf 3162411))) (node (node (lf 30239321546787) (lf 139647305891946) (lf 1071964475802632260) (lf 30239321546787)) (node (lf 44535388921869) (lf 1116992771199942710) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941709) (lf 1130494775867523092) (lf 1941709) (lf 1941709)) (node (lf 3473749) (lf 1071957875511640072) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1597573) (lf 3424613) (lf 666609713886167052) (lf 1597573)) (node (lf 1333088032240467976) (lf 7084369463003828371480) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130305886822541) (lf 1117002666804314170) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712428351662) (lf 137999715434518) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1155085) (lf 864774695634010119) (lf 7010456383720266088468) (lf 1155085)) (node (lf 169328146415636) (lf 981879282806915112) (lf 169328146415636) (lf 169328146415636)) (node (lf 12544200348022960848916) (lf 9150620994035402981440) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2089211) (lf 1130507971215212582) (lf 2089211) (lf 2089211))) (node (node (lf 204821) (lf 100062672109579) (lf 1071946878649925654) (lf 204821)) (node (lf 1144019871287591070) (lf 819749695819005996) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101321435) (lf 1144034160575987796) (lf 15101321435) (lf 15101321435)) (node (lf 3178761) (lf 1130514570298343492) (lf 3178761) (lf 3178761))) (node (node (lf 532511) (lf 1117004867103031372) (lf 909828290805055524) (lf 532511)) (node (lf 44535120453641) (lf 100062672142390) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007335) (lf 1130511267736879112) (lf 15504007335) (lf 15504007335)) (node (lf 3359031) (lf 693629112627183624) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 936825693675896844) (lf 1409392645)) (node (lf 26941055131685) (lf 8043645190834743672856) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1026940568519524410) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 138002668584982) (lf 679987) (lf 679987))) (node (node (lf 9961593097067841011718) (lf 100059182333963) (lf 7231871355800711905300) (lf 9961593097067841011718)) (node (lf 135802505339063) (lf 119852807700520) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101141145) (lf 1144024264971288648) (lf 15101141145) (lf 15101141145)) (node (lf 1941725) (lf 1130507971483648042) (lf 1941725) (lf 1941725))) (node (node (lf 10256632915856673923078) (lf 123154631229498) (lf 114361557975062) (lf 10256632915856673923078)) (node (lf 5570601027) (lf 8412580083304722071596) (lf 5570601027) (lf 5570601027)) (node (lf 6510338129) (lf 8486511200076538052698) (lf 6510338129) (lf 6510338129)) (node (lf 3326223) (lf 1130517869235929162) (lf 3326223) (lf 3326223))) (node (node (lf 11208532131) (lf 1035947770123173978) (lf 1071957877524906022) (lf 11208532131)) (node (lf 114912455598217) (lf 918834385179476022) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892553) (lf 1130488178260787212) (lf 1892553) (lf 1892553)) (node (lf 3408193) (lf 8191093033839028895752) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7453223273088327909388) (lf 7231862348606289805445)) (node (lf 846771849111306380) (lf 981868287690965016) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750363153) (lf 139646433312826) (lf 53331750363153) (lf 53331750363153)) (node (lf 1728691) (lf 1103492969715548186) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 7113867275) (lf 855785094202769428) (lf 1187857)) (node (lf 136351858475160) (lf 1026930672914726952) (lf 136351858475160) (lf 136351858475160)) (node (lf 104576584816600607743361050) (lf 9150620998433449492552) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 140203773386943) (lf 134703730999344) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6107389979) (lf 981890277923356683) (lf 738675004505620506) (lf 6107389979)) (node (lf 1613893) (lf 1008900880974118956) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 1035951066711900256) (lf 15504023779) (lf 15504023779)) (node (lf 3211553) (lf 7231754255613330292744) (lf 3211553) (lf 3211553))) (node (node (lf 6778363941) (lf 1117018061242564708) (lf 130854232637488) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 9150566945342316298294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 109412288176133265261609002) (lf 1103496267310956556) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342667) (lf 855758700152225800) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760605864921497911300) (lf 83571943604235) (lf 738671705165316116) (lf 79791760605864921497911300)) (node (lf 11215908654132547092496) (lf 9371954879332323426328) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206673) (lf 1116998268757901376) (lf 15101206673) (lf 15101206673)) (node (lf 17114783927) (lf 1103490771363348516) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812111379) (lf 1116987274916986924) (lf 8781541973183208931348) (lf 1812111379)) (node (lf 69823350956087) (lf 1026940568519524392) (lf 69823350956087) (lf 69823350956087)) (node (lf 794717) (lf 9150593979034708475980) (lf 794717) (lf 794717)) (node (lf 3187075) (lf 138002669437008) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 1026930675263766600) (lf 7674737332057157451802) (lf 1302559)) (node (lf 1026930679425286276) (lf 1026915280154820652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 134699301388296) (lf 15906676933) (lf 15906676933)) (node (lf 3326251) (lf 8191020976244990836744) (lf 3326251) (lf 3326251))) (node (node (lf 10847144904496058220550) (lf 864774695634141208) (lf 1071965575314260038) (lf 10847144904496058220550)) (node (lf 44535388872717) (lf 918839882200645690) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 134702523645972) (lf 15906480301) (lf 15906480301)) (node (lf 3391835) (lf 8191210127429340741640) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p41013 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c3618e80c50d3e031c18f8eed064a4b1406480c1047a1abc35486a1015203d407983eb1e960cdc6d98f4725ba0af403180951d6e0864969530b90be1f22984c43100d20634983c0bf0e721c1c3e6838aa60b218439b431d863a3c1a97fc10300ca4bfa5a8c6af0d521a7c5a8431d9dda4b8c766831d047e3a341208de700aa025c35092dd25fa36cc05680c5258a05a415182bd1cce391c75b810325e706dc979530382064c0605f92ff8e721c1c3a2813ca5fb015404b80f301594bee0ca9294a5f3015405652f780ce07f43b386ff0e3e03a496e92f30292000c03d52f5829a020a979c0670292086409d81fd25e31d1c41f876aa5a304ec03d92cf8e820e9e42f871e863b3c1c77692cf063a0e9c34f81eb1d1a085475b92f1057a0c8a967d2cf25a14bc618e83a704e23adc776821503d63a32968c6a111e603140ca92d0a5c7026c97152ef881a0faa929c09d24a54bae386876ca59f1a8432b864d259d0c7635086570c9a2a7c18e92cf833206547a78e6709aa3d1c45dd26b09610c765538a9511764b8c7668229074e0c742f48557116e22e43508a9f0d3e2aac96e82f9259e0c6c18f82a304e23adc77681fd0ed21c1c39c92eb25db03b405f52eb8d2a4b2c1ea86d70bba4ba643a92e790ce20c2967c325154e22ec45b88b90d422a7c96e869f1dda4b4c0768f4b25b210b496583d5259e3d3c7a3853b08ee0faa972c76d017e1c3439e52e384da08da0f5c1eb003a07ca970c6a125bf02640b452dd8306391a96dc1b703f94b6613f92d7817e1e2496ac85f0e694b4e35080f104fe1e2437f8735017e10bc21892c8a59f1a8496781691ccd4b4673392cf82de05c470c8de7259b014c05652cb8d4210f421c92c99e7649ac7a352c782de3862962c69f258703140638322a57b01b447ec27110ef06fc105471580d602221d3c3a70d263c1a1d3c5c5074e1a7c5c68b890d2a0be447e8db3155216dc5c2855b0cde4af4415871510ee1b4a95ed2bd0b2d23f647e87170d5e1aa434f92c2874f1a7c34a82f90b820e9c33585b7170d4b0e044808702a603145a8c0c712030cdc18f47178d561954322804f00a216121d3c2f90d2a170434f85c516a22e2c48086ab0d521a2442888590e3a1c5c41387d50b6e2aac5c3855b0b2e4af49558db30d5619543228f4b074e03dc1af8087009e161295ec2191dd94aee00f803103d10efe02883bea55f1b4c956c8710e3a4aa643186a6a52b1a84910c09902d917063349220863b1a7c34a82f917060c745c086690da621c438e88510b814a4e15e8f068b831a7c95d431d896a1a845b6869f17062dd42888f4f0332170406d853a86370c7406b831a8f4b036418f479f89ea4a5236ec6ed0c221b8a2e0cb750a1e06649548b3506320c8c37886df16c214bc5b684850f3e2d2c2e086dd170117062428b230b8219cc949471b8e361e9294cc2ef0ffb4abc3d347a1a5321e9a389c1c9039619822e0cb3516460a3c34e82f90ffa2d2c2e08aa316fa07e415987a10e262124320855b16fd1ff659a879fa57a1a74408871d0ffa057c91146dd966a4aa4591828f05f22dd4287866d25864b14956871d0f3e211c55182b303ea07e45be86dd0dbe2cd49548b23051e1a74297839516da16d42a98641090a2d8238cc49d0ff21a3438c885aa55b2c8c33692aca58b2c8c3368b350d3a0be496252c3964619b459a869d05f2143c9618311258b2e0c95f92a0a5872d2c591866d0332143c19186d90dbe1a3442a8715102a4af627f854308ba4aac2fb8b56a5530be428792a917024af41878b83258319a495b92bfa55e21c295ecb7503562cfa95dd2a717054ae63358688a56f19a494e5285a50a1e9a95ac8532567219c3ca52b190aa1c543e08328a55f1c74956c8510d194aae22b862aa5532dd425e81a7142d4a9e334868ca54b070c01952a38e3a1ef2950c6710da94a7e439879ea53b1a5c36a529b90e24a6643987928f2f0a740e2c6a7038a1e5a94bc28905394a56242849ca52717045be52918bee1b12947c28903f20aca425c84b0c814a3623c862a8feb215c3fa528b8d3e19d437152898fe24a1e43987fca50b21cc428528389b64a06320880110ae212a93dd27b0cc149fe3ab927d90ae1e5a310c6210d8949ee016802f0ad108ce1368232a4f309ac11a52778a86215442b8814a4eb19c417f82b2a4e7006c017837aa4e3070412a8232a4df01ac936c3cd011148fe1a9923ea4d70274225835307dd49a614092678ece217c3c447b390be1eca932c69f0de2498e17a86c4a4c301bc3408396a4bf1f3c92ec83f0e8d496e037844b24b30e5c2ce85a70cc1495e06780d500654956353881f038b215c43441c3838607143305253889a0fba928c45501b9493e2858426a49b10bc232480990be2022925c50b0855492603592478796021a922c69f18bd490e3e4924190be1f9291fc09d08960f9a91ecda709aa36ba91cc09d069a48e291dc44500de0ea41a58396877f01ac07b83bf010d48e6204844307cd48de27b869b07a617ac91ac4d924671a9c3fe923190e6218a917c26f046d48b634585712457214c40ec867103948a628586c4a44f1a6c28a84e108761b42912c69b09ee0f4c26f522389e6136a910c68b0da6487e428921d90e621c290dc66d0d194866319829aa42f1a7414782fb05d948560e3826b0425) (ReplayFast.packedGroup 6 0x3cba9c8d33701491cb6430872ca71f4b5c140538d85464b6a9c5c6a11c9639842c8926b1cb948c632086a72462211a956d2ad0da94e2695692b68e3b1c74438929ca70f08f404a80670d3e1cdc39c87030e0e1f6c3b4820103fe0a8c00992c506460f6406683f1014602cc6e5538590c21de29a9d3530ed14e0e0339366a7033aac6d3936701d249a29bfc73510be1caa9bec05701614dee072824905014d1604b9344a5df110c9775379887610fc79747118fa602fc388873ea66b1d9c3b686ff0e1a1c7c3e89334a6ef1ce405f5375817e1cd439c86ff0e0e1c7c3e69335a66a01fa9b9c33b017e0e3439c9371909e1f329b7c76d101a1f429b6c78f05014dae03380691d4d4da60d8823aa6cf06dc0ff53658b224d82977c0970d424bba9b1c6af0d521a7c32c864d05960cdc18d536186820e4a9a7d29504da00b411d4f038d4210ec21f8eff9dc249ac76e4ebda4d63cda2ddc5bb262a4b8c18e8eff1e063af2998c0fb02064bec7264f03863a16ec77f827100da1abc354869f01264cc419b831b063e0a8c062817f033206547168f03269e050c0a28083009a380a9afce5d24d639829aec10326954d6e03d8003027549260279248a6b303c421a9348a6af1a7c5538aab116e181c96c532da65a10d46d553378e5a21843c55331863a16ec77f8ed0a65301340414f07813a110c06e4effa62a4b8c138806d0d421a7c15e831b258a0c8c1058325019603640bf8199032a007401881b1037e0fbc77f8f071c9e4bb60b88dce9e0f019499993191e0e4bb411f82411b853c1e0328e851cc23d0c78380ed08824cc498181451c1d4c666e5930d82e2393277fc0cb25c64ca471245bb84e201b477f81bf266e3bfc138831d0d5e1aa434f93190b7605fc0cc8195066e0c6c151930ca6ab4d5405f534ba69602fa9a8c84f0e894c3604b930d26663b449a8805500da020c0a18f039c5a394c032810301da04ec78193558e8a4d4e4278738a6a34ccc716934f9b2e01940748e531e060524081934b8e764d1e92e813a8b7709c498c8eff037e015404b930d00da1a7c18f80dd064a4b84995823d266608349a38ed1037e01b42d585bb269638b29a6c0bf0e721c1c3a28140a697019421686570c9a4cb422384b0a65b4cb49a4c0bf0e7a0a0c3c7c70d0f1d4d1e71681891ca54cee0c4818d1c854cd6003838c8b7716ec04353338122024c726532d81e203a46d5532b837e01540f44eff84e2025c986806d0d5e1aac34f86590cae0984999932b063e0c8c19282bd26320374970932d2676045c99a8e2d1da2394c0c48091085a025c32b865500ca4b6407880e91dfe365c0258443088a02c492b841706b94d0e72681891c494cd676893351ced4cee04b92cca66b08fc75e532f90be1d02996c69f04e20c8c15e932f00964cb2995d3330d5e1aac1388097261a0984036831d018a05fc0cc8195266a024c9a1933b04160af49959345809602b29a1c06d1ce6387c7248e8b01da11049818143028a05246f98d8900a6020a9a0c09702de02b40298df2a6770c741388097261a4ccc99a8093032a06640bf80c50d5e1aac13086a12676393c7148ee908824cfc6c9804b01624d0498180ef1dca103477085d909aa2c0a981c06526054d06036814301054cfe032803b01ce052499ec07b25ab02fc96a871ea6770c741388097261a4ccc99a819902fe01b411f933701da024c14087890dfe1cd4781ce2d1e06019422080bea67309c40369337857a082a99ac27100da082c15e8ebca6671abc3558271012e4c34130801d265e03140565331843608fc9768efb25ea369a976c0930876176411687790e061cdc976532f8d5e1aac1388097261a098434f8323057a4c64056532d9cee4cae768821b1b2d4ca601692fb00621a8406c819907de38a470f8e1b1c76390c11f85d909aa2dc298cc6af0d521a7c0628900a58f1a7c5538aab0c062a92783c0931dc23a147a1823f01da110496c431d8d5e1aac18e9319012e3c1c963932784e20984986c1c704754bfe2c38392a58f3c1c7469319261a3adc96382171b6601ac02592dd879a021a963d2dd1dda3c1c7468eb703664c6404b831d047a1abc355826104da08ec01692fb1cce024496380ed25254b1e1369319012e08ec011930d085a4b2c06e81991e9d4a4e033869f017e4b6439c83250e0e0c6c3b482a303f93c1e98c930d063a08f434f825700aa3b3477680931e0e03440bf8199032a3d3c7238e672596019407680bf0e721c1c3b492931d6e4b1c96c92db25ef0c94151831aa58f08646d9808302864bfa783c6af0d521a7c783827106460c7c15e83369e0f4c6418e8eed1e0e36cc07482571d9a3adc0db8067258e4b847338055261a025c0578093047a1a7c96e92f706360c9413f92d30f123d2c37f8417081a1bf43bb8f2b1e8e08ac01e833d02b600521d3c3a70ecd3c1e98c92e11cce01549868f06a58f4b8473393191dda015498692931d6e08646d98f079e0e01ac041814d258d4a4e0368271037e4a4c1055325831204ea991c271059516ee2dd81eea6431bfc3a0813ca5ef4c6418e8eed0432095c76681b705464bdc723531f84fe499c0fe531d90be1d9a98dc06b01054c6698a831ca62f21843a653158d5e1aac989c26504d2026c136930ea61b0c7435786ab0182031c9868265262309a4987c1c10475)) (q (ReplayFast.packedGroup 6 0x36340a493468113013404453c983e649b46f9934f275a09d497b92e326661a8434f831b06460c9406c81990c3e169471180ed1d6601949a493a3887a10e49d14b8784ea193434f8657170e01b415e8323042206649e1c5b109614eb693682750d3e065497d8323005a006c15e80891b1a07a410d8e6aa69f37cc0f9926d04ea1a7c4fd934f275a065497d832300360af40448e23029236329d6c6a1153e2a540af86ff275a03cc9a253ada75a36129c0c10d25f54d3e0f9926d01da046445b88b90d422a7c54a869f1556180417c869505160a743ce87930f8a21cc43e87a705de05849c785150dad37ce0f9926d04ea1a7c50980d9032a066430f8df325264d3c0b885a51c954d3e2d28dc6a527031406592cc9be7193432b84b10b622e1e9a78e4a8dff1bfc6db816f1b7d1bfe0bc81711bdd07ce0f981530dfd284e34f93c2941f1a7c16b82d506351bfe0f98b870dfe09d497180890036013402792fb01da283c6f99333042a284a6f9cdf3028a387a509d2e324d22a740908df8941f27ec10a8a0e811301ac34f8083011203242df861e941f283c3508a13009e057c72441f3970e1bfc97180ed03e6006c97d933327024a4c93482192762015402c8d7702f235f29c0c6ff04ea1a7c9c041f38dfe09d434f81f327034e049e1c32305a20c7a9c0c2750c9a1a7c32b80d90332187c98cc5a3096107ce971931925f64ccc37f827501da2e1c033929324d24ec434981f305c60c942db93578d3e187c2169348a68f1a84509815f141d4a4e6c78e25043205244fd526984ea019c34f81b7252610b430f858724d24d9a98cc6ff04ea03b45c381f500ce4b8c350869f005a009c0179347018a036430f83ef0b0e0654056933303d24ec498c86a1153e2a9c9c783d527014d1e0178027005a1bfc13a80ed170e07d403392e30d421a7c18f832503d24ec454f8aa711724b6421683d50c3e0fbc2c393811d892e1e350817f25be4bda37fc6ff25ee05fc94a802f01321a849a3831d25c61aa43558b870bb24d5c1f793c1888618aa9abc1831c754d1e37f86a116e22a9c59b821502c22cdc17c869525fb0a2c9d052f78306060470d4b8783063892383c5b524d64e0237fd35704320c7497180ed0dfe363c38393c08dff4d5c10a80ed25ee1bfc5c38143063a019c971814d25fa39bc70f8df3012606dc07e934727854bf697193c90126023c97e8dcaa79303b497b86ff02860c7403392e327923894998813b0e8e20fc39d80bf087610fc9e253c9809e1bfc0a680ed25ee2e1c0a1831d00ce1a840db92fd03d200a4016816b278620fc3a393c71bd605e46dd53c78276040c07e8deea787019c39d876b017e182410153578dfe2e1c18e8067154e22e4303932d81da4e3a97bc6ff170e0c7434f82a306360c9497b88b901da4d5a97bc69f05460c6c19292c500ce4b8c10a821903ee03b43bb8d8f1cde4bf49248dcb25ee3b22955c22d017e4c143bc47778126019c9a482830c0e1e24116885f0eed2e1e18e82f90d3e2aac59d8215170e2ca418d828f05ae2e34336939a970f1a7c5c58b3b0d2a0b545c6828b05361e743c987c510e6209442e87a70d160bb4317866b0b9e2e1c2b885b71705283635586a925551bfe50686fea5ef023c9ac4a0d8d561aa4381862a8e1b013c937470380d603dc1e5808a8dff0c7493686ff0e061c1e21d843f27551c0e18e926d0dfe03b40338a0d1b1e024c05f93bd0e6e1ce439e87030e0e1c343bc87db0ed2210497b93c1048235dc04b932ca783019c18e8093017e1ce438387690e6e1c0c3bc81b70d3e08b42ec93ab0b22080c1519349064a0c6a996d3b101261aac3548055265a369c2ec860b0b0e16446d1806f0c5603d422283b101620e5c1f8833907b54cb635586a925de18aa97bc1b70126019c34f823d262a08b42ec8da727564bbc2c8932d25ee080a506c09b04da08dc11d823d262a095c01681b127624bec94980911b091bfe07682190dfe026c136823704764c54011802d00624bec50693bf0122225c9d6c1491c352836350842d086a10ec22083ef1e7e3d0c07a819901b91bfe10c80ed00ce1a7c9e193c1085a10d421d843f278a4eb437f871f278e38ec0a48a0d0c0e28229e3c6a124d6376471b8037029201ea9e2c6a11d8a49ac76153c38126225c0a48e24a783086407680670d3e02fc39a87390dfe1c1c38f8769277a38940a4807b141a2824002860303fd4ef603380bf0e721c1c3b487350dfe1e249de53bf813609b411b823b047a06c494953bd8d3e4b6c151831b064a0a129ddc06725b608042c88ec2a7734d4c96d53b7909e1da29dac10326994ece7128df91b1e051c09d52c78b7a4b1a9d8c215043236229d7c84f0e454eb6033869f0e6a1d9c05f843b087e4eac10c93670c0a182458c53ab8d42369c9358da2a72f019c10c9396a69f05bc6fb526d8b764d3c0768e23030649b29a7c08d0122024c7258e91032a4d3a936c5bb1c46019418e93a5017e1ce4383874524d94e76151934ca4db4e740a18149028a36346fb806b009a49b29ced39d2753019409e53a78bb23aaa9d2c6a1087610fc9d1ceab24d63a9a9a6c06526994e7607d810327394e8614d87a105dd4e7e43987a6a73b4bec7254dd98d42027493583eb1bb21034799539b85364e6695a868aa72f00e403d53958f2a0a6a9c9ceab0b22) (q (ReplayFast.packedGroup 6 0x3ec0b54deba5c2022248fc8750f87219c3d446d5a6a21d82346c08909c237ac9e58a430d1a0ca410d932c8d1b28d434f8a8f0d2a1efc3e087c310ce215c3e287a910aa21f417786330daa247c3468a8c9bd7052c0a4934f1bd502260b484e10d5e1aa472793d30112361410c8e531c960af472a83331c3605249e54089a7a64f1c6f786a90d5601ac0268083018e03dc044862aa7ab214c433879510c54f4e9e38def02a2394a399c7eb0f761cca9e5c69f26511cc64068730a78f393c08c86ff01da05a49628e5302860a8c27081531c364bdc6c28065278e086c10c87411c92392c42f8055057a06fc3c48e5503d20c9c11e8282a7431a4c171532d8d2a1a7c5478a3514860bf497e5329951e28d417e8a42a64f071c135823aa5eb214c95352c5823e04a45335299873a3962922c68b1a8f1a9c429886710c92fe63cc8be3908a1dca4a4c5ab0961247600d816a91fb20fc39d47bd85160a4414e4777818a034499442918f3a1f1442e92a682d305a45a093d905f207ce35786a9066505a614881f31c5e3954350894d1de21ddc70381690d42310c92281971e2a14440a28c4d096e28d23bbc6a1188649140869295032e3c542888c4d02a212d416f41f3852213844a6894903e61ef46f78717825230da0f9c6af0d564e047298e4f0e2e39240ec821503e64c9c7254717a702393c96288fd00b2392c10c92f51b090a4634a829103a64bf2148cd470d3e0a4438b8777032a0c8c13684e10d5e1a543558261164a0a2c0ec93a08eef4b14490869f17f21384727891d04da09c413a8e4d13de06dc10a87771c91247696286a117ba1a7c5fc891d0646386c0cc8e650a222f8c25b84b3144e022c9e54d479de21c5c34f8bf90d2a0a2c17787a710e62144953869317ed1dde18e8e4f1c9a03b410c8d8525ee013c3bb823d048202b46df49efa4da3a523ffc8670ffd1c5e94c8671051e138434a932d05de1e9c3d587b110e6215c3e287930f4621f414d82b303ba085c0fc8d4713de35a436a93d305be3bc46cb92c50e2e020a6a3c6952542351c2dc86a11a9a144425a8d5e9a8f1a846a38511096a3562996c6710d2a1a2c42988670f52240294cc28f0d2a1a7c9968d730cda4a623dec6a10f794cb6147869f09c21a5417787a710e61e4c3498ef11ca6065419182711d364f6c768429189c21a5434f8291051e0bbc3d387b110e61f143c9885110fa4cb490d93d727aa0a6c0ee85c31ad54f5634a828f05de1eac42b87a30f4e21cc3c984e127aa49d49edc21505354f5e34a869f1ae64a849e9c69f1ae61a846a98511096e358a996c69f064a0c6c16c8ef0923f1a8434f8a8f14e2144425a8a7a85231a7c192831b1de2395404c8e2f0d420a4451382e1123e3c540cb816d021a0514703491f8d422f7434f8bf90a2212d45f142918d3e2fe448f84e1064a0c6c717869502864cb45fb866927a60bbc17881bb05224f5c3e0885710aa1a329ebc065065209e40c1822d02764d443bd53d38d3e2fe49e8c6690ff94cb6270869505160bbc3d388730f260a6c0ee85c317d52e2e42b88548daf1cf405f44e1958a1a7c58c86af0d52138417c82fd06062b4c55a833105a60b4458b866905161b5c46ed39905391b5e08f8a0889c31b5c27088e10d42386c3dec19502d11b5e3508b030d3e2c6436b87bd141206b40a28b0b096a2c5c57b8669116f1a3424284f510a612743f9c8670fe51ef6270869f0dae0c9418d82a3158a2c640c186a11606237c32c864d0d2a2e2c18f827105960b5445b8b170f4e1ec4334828b10e61f143c987bd10fa0a7419486d501fa03b446e4b8b8d422c0c34f8b19032a06645c58e648daf138456986d727a22824996887510ce1ea445b53d1828a394c9c08e02a65b1a84581869f163212f458b92b71717144425b8b0a8daf2b1445b87a70dae21cc58b8793141e28240a2886385160a7236bc69f16322b1434a87a710e6214436b8ab50ce24cb236bc2d3254e2c5a270ce551c5e060c3508b030d3e2c6446f86951daa03b4270823d26c63afc121934f1c0e03f445b87a70f6221cc3e2886310fa1a9c36b84f309ee180458593d115d5138676a80ed1caa38bc0c186a116061a7c58c88df0d2a4d3c70380fd116e1ec427087c510fa1b5a45bcac50d2a22da36bc6d30dae19c446ec515269913863d887c510fa201c3508b030d3e2c6434a88dd088210ec36a863109c1237646f88dd271d2d0619293d727a6491259bc69f166e2e2c17e8b40a7b3302c9ebc69f27ae0bec1818ca2a7af1a7c5fc82fd17614f5648092a386524a8c3d353d385fe2e7a9e8c6a90d564f3e23a862aa79b4b6c17f8284a79705246c253c985160a6a9e1cf0f08763c5a9b1c09926c54eb60ca8322a6c708e411b802d01ae4a529a7c099268f1a845a852c781321a8401c8e0716a304340b54901851e0c0c17748b785160bba0b0c2f90d421a5434f8901063a2d445558a95153e2a9c45c88b7258e181c554866902c24cb6145929882c305849964df39c9a17647304b51920216ec0f98e9b042a086473b8d971be603145a84df38d521aac924862a920307cc357869f0d5209d46f98900a47b48f46c2533182c2145c7324df384ea07cc326869f0cae03640cc861f27864d8a5c3c0651d964cc40c8814083e707cc93682751be64d3c9d68b8727920af47118e4b0112) (ReplayFast.packedGroup 6 0x39c0bf80c50196018c0cd93e51e264c8401a8037007a374c78480ad015e08f420893951e1e086421792d8a65b052407381f502fe031406580630d3e0c9499682a306364e041558e550122066c9f28f13264200d401b803d1ba63c240578411272a3c3c10c842f25aa0202990c1f51caa040c0a480e702fe018c99053e5833607d472a81030292039c0bf806327ca4c8603e93210e3d4f9606280cb006a00dc01e8dd327463c220cdc1f503364fa478993e51e120e749f353e9873e4f9e2538f0ca7cb07d472a80c5019605bc0b88e071ba6014c9d1c417015d4e06192869f265a0a8c18d81491d3e0bec17f8e9b147207d4725816f02a237da996c14901ce07d40bf806305ca392c04885150e8e20fc39d80bf27463acc0cc8e9f064e3a52965c14901ce086496849498b0e187a45dc1711b950b960a480e702fe018c17280910a2a1d1c41f873b0ed622ec10c821702fe036406b869f1ce606dc05f82031e06161c30f8eec91770524073817f25a10b960a480e702fe4b440fa82191c9d07d606b80cb0d42065c0fa88bb05ca3aca45dc19710e24cb445d894908824d6c96548bb8d42193432b8093012a22ec7624949a70205240738949270205fc06580630d4205ac07d934aa6d31cec05f532d90e225249c0819702fe018c76580e701264da405f8739109e1d149965369832e036406586a127c64da47a153e381b2035c34f843708763cdc7a793618b62187a4a4c949032e0a8c0fa8eb310e23b2c0ab81f301b2035c06880cb0d42082c018935b07de3d3c2ec8f42929307d406b80cb0d422524172d36105ca3a429b0c1f52746039c0ab81f302fe036406b80630d3e024c05f8739109e1f349f18eab0bb23adc30f858726c2168c75353e383ea4e8c06c80cb00c61a8493583ef1d4e0ce41a6838b073a3a8a9d1c6a127454f86193828492930a8c0cb80d701a2193432b8949042121de06b80d110ed4f7e2c3820ca7a714fc233538183ea388c4388e2502ae07cc06c80cb0d424d6c72385d91c764da61f7802f02d54d6e06c80d70d3e4b1e2d2861e9213035c06592db03fa4da471241f5832a4d6c71780e7258e196432681f5059e018c35786a9066638a410c832712124f4a9adc0e7258e055c0f9819702fe036406b806326b6086410b93811ce54d6e963817f02924b46031935b101a1db40fe800f000a4b429adc0630e4e1d249ad53dd88824b2a9a9d35304014e069c0883f27b92f86350869f17c20bf45cb53dd8e8e05fc9edc063029204fa9ebc83f0f6d4cb60bf80cb00c61a840a4932d02754b1e0ca93d705564b1c10c8ed4a7af065403186af0d3e1aa471780e706664e5410c832727a624a41818970a7a706547178327032e390c9a3817f278f02fc39a885f0f120a129a3c6a1087210f471d926b1c6d4b1e0ca806305564b1c073814900f61c7c42f8741268d0b96172823aa68f06540a4817f00c64d1c70380fd02794ece21c80bea68f032c9a353959daa0aac7145381836e024c34f873b0ed602fc10185870c0a187c9658f4ea6ff2d046055305802a02fc98287008efb20343be4e739ce63aec987c09b261d39be7378219029238a29b1c3ef1dc14ce60e08264a5f705c472552a386660b8a920c7bb0fa539be0a48e229bf34dfc05f4deb80aa095c0e081e899331cdc05f4c89817e119c9208734923b3aec1748ed490e3026c99347a9837e4ce23d3c1711b8d1a360b88dba8c8b4ebc3974515820604ea270c2e904550b96016816a843b024c11541f3811207cc3ca81690f4e07bc32c864d1bd6034406b8195059e16dc10641f38112087404c816900e21abc32c864d0d5607cc34682e5059e4c9c13042e58d5e1aac0ca8a1304da098210ec21d0a2a02240b484e100e21ea432281f30d1a0b4417282bd1cd6086473942e5a6c639bc73d8b371ce609e49538c0b10a60b9442ac86727291ea604481690f2a07a43d3c6590c9a00b40df92fb059d1e5604c86a11239145628a86448ebf0bf41944645843a05a40f9808900e21a3416a82d109c21a546508c5d05fa4a8a28ac4e103ba07640ea821b02d207cc04480710d1a0b4410e8063013219643268669254e1454428885505160a6443988571816314c43887c10652039c17c8185059e4c9c3d3934f1bf114562708169011201c40f9868d043a4a9c42a8857102a1f04428887310e2216442287d510a6219c3d487950cd207740ec81d50436074c168814300c6026415186450d42196432a864d0d2a1aac14e811901ce1d7c19482f9030a0bf41678c431296314c2c2835f078230743d38515017e1ce44278745264e389407e93b28a2b14543688435087e0e8a3d3c94b0d42310c34a822d0ef2218439b85b7017e316428a86090da11d7e32286a10caa1a5435589691912302c64c82f305de1614116818507821de463688610e6e1d7c05f81af0a2a13e422d85428ee71e743e2885d0d1d087634a84e102d2022403881f30d1a1a7c62f82d119464a8c32c864d27020b3c0fa828b064e1e9c14d8799108a1dcc10e47a78d2a13840b4808900e207cc346869f18be0b4465182d51ae64a8c14586af0d56074c0ec8b37278e21cc3d382f32797088c13053c790a21a3a951c28b25fa0bbc10d92a2a7031a5417c82bd25fa086c10b8e948d1b1964326815527020b220f9c0891bd606540f9868ca65b)))) (q (q (ReplayFast.packedGroup 6 0x2cc02b8420a59b3cfc21986ad0d3e1aac2138ddd014630bc28884609c1f0324067816f02e2383c9668ddca80713540c6809128065014a00d4012789500e79f8ec50866026c993823b27fe06c40e09402a81f009406e540da7d23a0476e940b847e0582a04c47901b9501e07a8268a80b026c137823b00621a8422783eea807018c34f8f2f1e7e3aac742845301d610cc10b861f0b0e1b22a00c625087a135404886ad0d421aac9ff809d089e0fac1f7803106720d34215809f2612372c137823aa6130244075839f26114ffe0318ec51e7e039c04d932704de08ec1cf8eab03823a1405f821700764ff639c93af00fd4fee6f292ef1e914fe66f392ef1e95372e7658dcb1d9213549778ec48337039c0cd53f79c8e3c5c08182e902c94fd679d8b43086a4f1a9f9ce2f1c760f5c9ba53f189f20ba434a869f0bb2135c1eb8dfd98be08bc11883db0d9637f29f7ce4309aa38ea9f6d3c508763b32964c6a125914fa63508f0d1e2a49ac26a8f0ea76b1b3c28e53a387e20faa09ec063029204f29c0c5b703dd4de60f98df39be6399a9bac5d907bd4d861c2935b8c9a4a4e32b84b0991305c46f24b379e964bbc0b88de68e7f1cfc05f41f58a7e32220cdc19b166e07d4781935b1dd937f60de81bb0be648c243bc69f26c10f5e1748011002605941eb823083eb07d40cd8871266605fc03180bf0e72213c3a281f5166e393c0cd887102fe018c35786ab1c520524081813b054605bc0b88dfd1b9e21dc1309292a61b018c9ba529986720d3494c838a854f0abc15392309c3f4ed47124b3783ea066c438933302fe035c06880630d5e1aa435593810b7618ac1998b37047a098413281bf25de083410585ab05462d0c05f93490e720c9c4278e551c5e1d146e1c1490a292d0e9bc8f3b086e3d1a59bc1f5033621c4999817f00c62d0c0a48e2f1c4a2cdc6e1823f1c3d370e1208b36968707d40cd8871266605fc03193411b864c341208b3702e2395259bc69f064e2cac59b93491686181c733530d83ea066c438930ca683018c01d821b00f61c8c427878d05024f8411f8ebe9b8707d406293a31c924d046e153a38336035c06893a2a6571cd405f4e1f833605246dd932b1c3d2cae19382e916554f1e0b88dd8a74706fc10685b703d54e069ad819a9cf702fc9c7873510be1e249f08ebf047e39ea9b1d3331c9a06dc364535f8d4210e421e935ea68f168c76e52f985d230f2972c6a1087210f4787926b1e193af675e8f429c6708f41404bab8e3e2eaa484c1711bb91d9e0b88dd2869306ac62842ad855a0a9491843478bb2310a0cdc767033607d40bf80d70196018c70d8e231c8602444849347068e389411d80310382387c10b8e331c8e0d2406c80d10b0e164471b83b5072d38ce0cd81f51c361d9c72180cb01b2035c1a38e250476388c0e08e1f042e4d1c484809102fe018c34f861f0b0e0d22364d2e503fd0d1e0cd87671c864d1c711890903ea386c048817f01b2035c031869f068e391c30f858725f20d260ff876d101a1cf405f80e91c510d1e0cd8e230ece390c9a3890903ea386c048817f00c61a8434a869f1c6638ec26a85d91aaa310c36482eb01ce02fc39b88610ef21f6c11683dd07be17cc1a3834902e648c2719c1f51c3602440bf80d90196018c350926b07de38dc19c834d0b2238cc1ce838d0f9a213c39c80e7017d1d9e0cd8e230ece4be610c8e288ecf066c0cc8e2f0ece0c9c71447678336388c48481990cb2193416780630ece07fc714890903ea386c04880e71c5e05fc03186af0d520ccc9ec8ed91c8e181497c490981ae032c0d881b7047638923b3c0630336066471781f51c36388c07389090ece217c3c48285272924260bf80d7019624243b3876910be213c3c487b5060a0ba47128237047a09fc714532d847a08da5f0cbe104014c662ec8ebea5f3018c07493c6a4db08fc6e992f91cf53b6606c80d70d3e187c2c381ff17c3499c1424bab872e0e6403f48498d260b723b0c8670e8f212432047318e621db23a0c6a10d3e2f8417d82ff188d0b96350869f175632341818c028337066c0cc932d05ca036406b869f1d2a49b430f864d0cae4c62172c1990292039c0fa817f01b2032c03186a105ca1d043b08763109e20fc38287230e8a1cec3a3807b043207dc7278ee90122040c05f801508720ce49b14747829205fc031800302791d060cc814901ce05fc03181af27021d043a3885f107e1c7c3c4873b27d201ec01a8037007a0a14774853f018a032c6e78ed927463b929f4c19901ce07d40bf80630432393c77480910a7e02fc7728f030c4a3bb29c0c17f02924fa4354869f05ca0a8c18d86af066e07d403193811c9204f407d80fd1bde01649f5c15102554fa60a480e703ea035c0658063042e4bec38f872310be213c3a0878d2702393c13f823d047e08dc726538182fe040c09e52fb80c6085c01d807a83374bec0cd82e4a5f7066c0fa932d0292039c0bf80631c963a7c28a92fb0e8a371c0b7884f1bee1ed494993811d224f961748304833707d432c864d059e4cb4073819b1c964bec6e3816f1bee4a4c0fa8e4b047a3a6c048817f00c61abc3548e9506660b6c9f28eb7274a4d229f2c0d901ae1a7c2de861ea70308f403182571d2a39ac10d803b04fe01ec990d3af0f194bee0fa92fa833707d41558e550122) (q (ReplayFast.packedGroup 6 0x3c540c08f4f252610fc0488063036e164496686c89e4f4c34048818b1e4d4c3607080eb27f53c9e7a786a124d63cdc21f809d00c602fc39a885f0e563ba45068f4925de110c78f8de48edb05740b18f4f0d42092c9358f37087e02740488ecb264e3acc2c8876d0e7a3c540c58f268edb058c3b64f27813a4c9c7598f270d4249ac79b930d259b08647744f278d4249ac79b839d073e3c9c91c8f488497058c125876d81d23ba2125c15d02c63d3c7a1843b04963c5439e8ecb0bb21db4949c5bb1d651db60b1873d1d9602440ab869f1dd2086458c93bd26622b1239ec0910336018c34f809b264e09b4759823b064606c40e082a31d16085c0fe876d101a1cf4921c181017d092e0ae81631e9e10ec0488063031602fc39b88610e9a1de43ed824b10e24fc4765424b82ba058c7a7843b0122062c03180bf0e6e21843bc8eb304963b2c2ec82e9036e08c2125c1631d6605747a7843b0122062c03184cf09ae3ba410c824a8b1f02fc39c884f0f9a4d922c4c5910725092e04d80bf0e72213c3b48695271e08f411c81b103821b240fe8e8b0b1e1624152824b24613c7e12093a305593c5ea0783ee9b870c7478b4b878e8a066c34f832305462e1c71241638c9a1a840b1926b25250c1e0318eb71e763bb47958219007a0e7403f42ad806e02920b1c4d502ba4f740c68091055a058c76283071e1e09c40739242860f13540b18ec502ba3d1c9ee818d0122018c17486cf1dc203a405f873b107e1edc1834163855a057426a8f4727ba0634048806304da3c3c77086cf01d202fc39d883f0f6e058c183c327060d058e0ae93dd01220634156806309aa3b8407480bf0e6e218438080cd264e3aac7a3826d1e1e1b3c06d80d3259a058c5d58587272648ec78f83b1007a0e5c19c801503f64d349f74bab817e1cf440688410c1d0ab60ae84d527ba06340488063055a4cec05f42ad82ba13541568ec5031a066c031869f0e72213c3a28dc30e7620fc3db8f47031a0ba43678307064e3b82156c15d09aa3d1c9ee818d01224cec1568baaa67703a477052cd82ba39ea921ceab1dc208649de4e7b8d521aac3154dc39e1e0c8c1518dc29757018c04d932704763aac01180310362070474280bf042e00ec39a86c910be161c5d593928993086477042ad819e057426a93dd031a02440cd80630d3e4c9c11d8eab0362070474280bf042e1ce4427876903fa0a8c19193ef05563c3a0aec0910336018c350815f0992057404e926b089e0faca0283ef1e6e0fc47658339069a3c9c01e839d055a3d249778de501c239ec1398ee91d6609040db8219045601fc9d7877a9cf7027422786a125990ab6048806301d610c4121827304ea3ba47598f150432062c9fe4243886203ac34f861f0b0e118c921930882bb18942648f43099e135c0af809100c61a547a480eb085e0574139827504de3ba47598f151d9608640db818b017e1cdc39c8861109e1de43b4938f04624b6c12185db055905762648f4902ba060434f861f0b0e13247a18e7b2676134e21780630682134a99dc5a31e6d4c2603184d3873e0e320aec4c91e863d2406780c908a63cdc1a0839f02ba3b2c99d839f09923d0c075815f0122018c21784d29cf73d0c21780eb0122018c3884dc39b864fba0aecf4901d60244031932704763acc0d881c11d16085c01d807f0e3e217c37e815d0029134e05f87350e6e217c43087e50ef2118c1f883d307e60fdc1178f271bca08f49be44c98c4a39ec13a80db019a135435084c927d23c3c789940907dd132673d827301b6033426484d309aa06340af809100c61a849a0940124d60fac1f783f106720d349848eaf1dca3ccc791821901d210f401e839d27fb4ff405f5309831a024403180eb08664c2405f8f1b0e6a0e84a01c85f0fca118aa00c0630d2a3cfc7708eab01d610cc0db8219017e1b2439a87370e72217c430884f0f121de43b48281046207f42f6855b05594d0673d826f09aa0634a004e7b8c4a39ea979c6a1268139ee73d815f03361ab4350869f0d521aaca0194070c3e4bcc04e926b07d60fbc0188025003e0d3406e842b015215442db85bf03da5034a0a839f073a3c8aa0ac69f1842144460b52f38d3e501c30f8e7b280613540c68f0f27de040c0cd869f06460a8c77085a525e63aaaa03c64d0cae114c258540389aa063404886a12806501c04e940507de3b249e2940986724c22a03cf0f1e7e3b14075843301364c9c7558ee104324efaa01c091019e10b42278f0f1e7e3b14075932704763aac0e08e85042e4efc7704e7b8c4a39ea9a0c09d259b0fbc01294089d03026c11d8023280d39ee17c819b0d5a1a8434f86ab2806088c966809d24d6113c1f583ef0c3e00c4012801f06720d3406e842b01be02a42d285b703da39ec7408e371dba05249a052cda80613540c6815f0122018c34f93ef1e7e03ac21980bf0e6a1cdc39c885f10c2213c3f287790f9a1da4966861f0b0e505479788771d560aac0db8202a59b3cfc21980eb019e03549664ddd9bba0994a0bc24116555026350809d28120faaa03c6af0d56026c11b823b01ba0704a034e7b831a0244031843d26123a247578ee5042e39eaa0ac4332827018c1cf8390a59b03242298f2f073e4f7c966822aa82300441c553df80c606c400981b7071a4f7c75552cd8d5a1aac11e92cd015a) (ReplayFast.packedGroup 6 0x3c4c7578ee51bfa0c7c10c838f064a1e423e9c58902ba1a8434f819b08d214ec0dd8063141a09d418f861f064a161c3128dfd1d5e3b941c982190f231f4c14287bb0f2137f619c834116863cfa506c5491e251626350815d0d3e066c234853b0a7a06ec50684c9873e10c4031858904ea13241c5833906822d0c787458988621a7c30f85870b111f2621f83850d421a7c0cd853b00c61f2419c834116864e4c2c6839096871a84418c09d07dd1f2621f86a10d3e066c29d806307261644a034589872213263e4885f0fca119a234c15d0d521aac22384550c5506ee07381ba845f111c2288f32837705740cd86af0d421a7c355858904460ba40dd83cf013a49ac22683eb0a7608bc41884691dba2cdc6ec84c91686027c12092c90c0e099459d4b378d3e10d49f492c888d30274350815d089a0fbc1a6926b1e361a7c0cd853b0a7a0fac1f88ea71dba4f1c10c803d00c60e8403f8723109e1fa42344831845e057434f81bb089a162421f8431166e4fa404e86a1089a0fbc1a683390d3e066c29d83eb08ea02440318eaf1dca3c8c0db8219007a0e7403f871f10be1bf400a81031c7d08be350815d0d3e066c0dd844d0a7614f404e83ef069a0ce41f583f124d616240c5809100c602fc39a873910be213c39587e50f9a08bc78d803d1dba20c46ec8241014920c61d08460845f018c751838b073a152479141bb82ba06ec1178dfd106121de13988769bfb05742c481bb045e0ba41ea8dfc899309cc2644dfd894e2d0e17c86af0d523b741998ac9864e302a264c69f0c3e11d42d18f32845f0e1421b843126822d0a0ddc589031605740488063017e1cdc430874d0ef21f6c0dd84c9045e20c62538f2e899306ec0ae84c915923164a078831049638ea62cc69f27d12b262538f3a90631a840ae869f0336132429d853d0b1202440c58063017e1cdc43087790e6a217c3f282e9281e06dc11883d30496391c92686251c7d1b2e03185870d9208649a3424b8316024412544c988a2115479d41bb8b1202440c58063017e1ce442787cd0e6e21843ed87790e9a0ba40ae850f03361a8434a869f106208bc0dd853b0b1a13241c5458d873e152479f44c98ef202440098343046213e42e7923483771624048818b00c602fc39b88610e9a1de43ed8831045e06ec0368739109e1f34174815d01b6111c79f839f27be08ac11e8e0e845f0ba40c580910d2a1a7c26b84cf07ae17646fe41bd8d9648c20ddc831070a1624048818b00c602fc39b88610fb61de43a681bb1d564e4c0db84c90d9106ee300864d070a19542da82e90316024434a84d7099e0f5c2ec83db0462316411785f3037a06ec2c692309063057434f883115923d1c22a93e895931624048818b00c602fc39c884f0f9a1cdc43087790e9a05740cd86a10d3e0f5ca0080db04e614ec1c5839f272120c62c480910316018c05f8739109e1da439b88610ef20ba40ae850f0d2a1a7c9fc8eab1dc206dc10c823104564d9c2f6855b0bba164c418886710ea1b4456453f98b1202440c58063017e1ce442787cd0e6e21843bc874d0e6a217c3c4822305f205741eb8ea327f209dc3128eaf1dca08649f054018b1202440c58063017e1ce442787cd0e6e21843bc874d02ba0f5c75193f98336018c350869f1e5614ec1c985870c3e4e462a48f4a9e57111c22a8f4a9d47018ca0045898316057404886a10b120f3c04e926b089a0fac1f783f100620d347519293264e501411c823d1e564b247538edd1e3610d410c803d1bb24e441404f2b8d4249ac21f84311e564fe4183803d0c8a0292949c3cf278a10c476492ef11753a8e350844d013a0fbc1a6833924d6018c9499327280a02fc39a873910be213c38f87cd060e3a8ca048ea69d47018c1c58393073a164475152938d42113404e83ef06720f3c03193c50e224a4a2c4c15d259a16242538b428b13062c0ae809100c602fc39c884f0f9a16244388ec5281a129c761540d90e2018c1a0940d2527066c03186a10d3e14ec1c5839f252550362238ec928030e7c1c54589a802057499d858902ba062c048940d281f129c753540d80c602fc253940981361ce442787690e6a217c3c480631dba0864140823d047206c40fe82ab1c6d1626048818b00c602fc39c884f0ed21f341c285891d564e4c770821903fe004c1c945898122018c05f8739109e1f340cd86a10d3e0d042c48e951cd6036c29d838b073e501e2a48eae9cd7026c39b88610e021cd442f871f0122018c11d801d005a06c40e08e6b0076086c00a807b01fe050c0988df68b130d0403180bf0e72213c3e68588a67702440c5933aa803057496682f90cb219347668f4701364c9c75b940107aa0b3c72382ab02be2e7aa00cecd01364c9c75b93ff831602441258e46a7f7111c9f8c5490a754b3634f8455259a4fa613992c6a59b4b3425393a2a77b0aac96853a3a6fa3cbc21786251e654df621b84312683189479f52cd88aa062c04880630d3e02fc39c884f0f9a1da496693411d864c341378948a68311540c5809126624cee748824b1c494cc634f826f0b46187a986c0631d4e3b0c76e809b04de08ec10c81b103fd4b36350869f0336115429d80630eda0d041c9838b0b0e0e7c30f826f25271524764476d8c4a4ffa125c10302c70aac9a6415d8d4205740b1824b24d63cdc3b6930d1e4e))) (q (ReplayFast.packedGroup 6 0xa8c0d88741047208f413f430783020244031810b017e1ce442787690e6e21843bc874d0e6a217c38f8291070a39ec264830705d23a7c6e182190b224d9a183c64d0caa16d40ae80910d421a7c6218c4712720594620800f01fe180c1158e19060e08f4120805b1bce1f2607a80ac8993042c0c082910122018c2648e9f1d7e370c10c809b0b221d1e36486cd836208e411e938e89930574084810b1cf606040488063017e1cec41f880b0e72213c3e6829109923adc74885890f9216369da8eb28b13036c2218e6b06823aaa264c15d0216193432a83850b6a06040488063017e1ce442787690e6a217c3c482910432132404d938f050a08f43a08239054606c40fe44c9870a1a8434f8ecd2776164462083031aa10d1e03180bf0e72213c3b4873510be1e2410c93cc8217042c3128291021205743508eaf09923c4a085c625052204247578ec91e26026c137823b046e062c0d8823d02150a46084815d03361a8434f8ee5068e162477685bb1d2a163476e83f5088a1b2c75d85d91886355458182eb042e3b441d88cc700f229c45078d5305220a6a365c26d1d0116362dd8e951dda1abc35086550c9a1aac1c285910b6a35346208b01042e163411185d9044e3b845b792ef04c9163675d826d1ce50d1e04880631daa062c2c480bf0e7620fc40583471dba3b54776818b02ba129c9da8ee8868f3b540c5809100c6162405f8739109e1f3439b88610fb60424772815d03361a8434f834710e23aec97c93fb1e4d0d1e7768ee5068e111c3e4458982121894772438f80b604c2084c15d0d4219643268109085a10c421a842f0fa64b2459b858907ea0e3c9358f0f1d561634966438f886a10c421792c902ba1a847538f0d1e5e0864a02838f252516361678e3b05d20aac5cb44c984320e3a1fac6a11dfd042622b86a90d56042431541bb843227ba085c09100c602fc39c884f0ed2057410c92d903fa0a8c3a041098376066c34f810904ea0c8c0858c59057a3bda085c10b0b12066c34f827506460a8c048806308aa114c7538f37043206349df80bf27723b0a085cedd08a621dc2c441098376057404880630d421a5434f84c910e2316422a844f08a63c6c7978f371e1a3b0c05f82e90e6e310c62388610baa176c366874d0ef21f6c1eb816507b2042c08483f489933c8c0dd84c90b1a0244031869f0e8e3c3474f933104323afc0db86cb0c3e0334063938f047a09049364747837618040ae809100c61a8434a869f017e1cdc430874d0e8e0ba46218c4702ca003c0858109129231042ad866f0b2a1d8441449498b461b2c75347478122018c0dd84c9017e1ce442787690b1a1d1c761935300de168c1cc83a1072e0d2c76047478d3e09bc998861f0b0e4c322c6c15d0122018c06780db08aa114c78d8ea71e1a086405f87350e72217c42787890ed24e3c142823d0e8208dc15192db1d851326300815d0122018c35086950d3e3b5476e818b24d6114c9988ee110ee3aec48e8e95036e310c62386cb017e176c62087370cde21842ca874d10520594433810b02121d1a0ddc4570d521aac0dd862a868f0e1432686550b6a1a8434f8ed51d2a3bb477486cf0b2235420ddd319073e057435086950d3e18040dd82f904ea187c2df85bd1996170466441bba63231640cd86a10d3e06ec0c58f1b0a7614f426441bb873e024403181bb017e1cd439b873910be2184427871f0e9a1f341a3894905d23a7c10c858d00fd25260ae809100c60594001807f1cde01f21a3c09100c602fc39c884f0f9a1cdc430874d0446057448e8a0c83770d1c98c839f0122018c34f80bf26a65014137894903754d4e0488063017e1ce442787690e6e21843a6873510be1e2438f815d1d223afc10c807f000600140b281fd05f60a121a3ced51d7650141a3531988ae1aa4355862b08aa4d8297cced526823bb2979c0db019e08ec11b81b1047a4c7a1c7c2e9157d0d1e1cf838e845f08bc97992f926324d1c9a08346a68f3c4c2228f0ca6831a8434f82e90d9e311a98cd2f31e96111479d52f99d92111476152f38892114c7995243817e2f8439b43478d423cdc7658f4f24d60ba41a38f429e4f05740488f4f1d963c9c91a8f429def114c77b523586824dd2791c18b031238ba78dc18b031a3c5275ec45308aa4d6a0ddc739109e1f3439b88610e9a134c98481bb1e1d1cf639e8eca9d474d4c05f4e0f8d42026c98c89c29bfb10b49fa47cb8f962f8643087da87d702741f54a0da82205923e9c6a1086610bc75e476d80c602fc39a885f0e3e01fc00286c887eb0fd491844698a7e4be21c7c09100c602fc03187370e722184427874d0f9a0e2c0ddc18b02ba0244008834102ca0ba43b6415d81ce06ec1c786a102ba1a7c0cd84690a7615242538f328f2318946e141bb88d21e4462c85bb03751e4622b86a90d5618ac234838f037616260cd80630d3e09d418f83230c3e0c9415185870b464d1c753821917c106ee1c7815d03764f9a1c7c15d0d421a7c0cd84690a7606ec2c4838f18b216ec506458d800e0e2a1c7c58908d206ec0ae809100c60e3c6e1843f0f921f34427873924850e3e2c486a102ba1a7c0cd84690a7606ec3e98437071e0e742c68a0d013a0fbc13a834d25e63c8a1c7c4690b121f4c21b81bb071e09d47898f0f25de1d9a1c7c19b00c61a7c30f85870c4a) (q (ReplayFast.packedGroup 6 0x10b421b88771e19051e08481470e7a39520a3c1bb028e21c40b681850d4249ac04e81090336193432b834707de39721a3c6a124d602740cd864d0cae0fbc08480631c9e4ccc73380e9087e02fc39c884f0f9a0d1c94c8b42868f1aa435593c082db113c62c4147830a1a840dd926b013a0f3c084819b068e0fd472e8ea701d205b410c810d028d0d1e0dd86a124d602740cd864d0cae0d1c1f7c16d005e0fbc22684b0868f0a941e7810900c6399c7278e4b271610fc0748219068e2d0c1a68e59073a1db499a800b03fd0d1e0848443089a134c73142a58d4249ac084819b00c6113ca028b43005e0d3494a8e591c9e39747259333007a0e74074821900fe1c7c42f8735017e10c43128e62837706ec15281bb0e7a042473387071c9e3984725809508760d1c0c78e1a868f0864074809b0212018c05f8739109e1da470d82ab0d9a07f2152c8710e7a1c1a121c58d1c8d07ce7708ebb0bb23bb20ddc10903363af412184c904863af40cd92e10375051e71b81471c1906ee0848e611cba392c25381091cba4cc472681b703e617542ed80951c9e086407480630d421a5434f81bb1cca4d7c36480bf068e1ce44278769271e4b6c1138673054a311c26884c72461090e0cd92e10485051e155814725a1090e75e81091cc231640848e4f03361abc35086590c9a1a7c3548e4b048614ec2a484b31c360b3c731833305560e7c1938ba4848704247258219048609bc72681b7086e025407481f300c61a8434f81bb017e1cd439c885f109e1e243f287690c4a0a0414281fd1cc6089c17f839f08c60f4c6234243868204240f986a10d3e187c2df86251cc60e7c12183d315b51cf60cd92e08e0f04249bc46cb81264d322c6c5d91c49134e0848e671c9616441c2864d0caa16d4075842d00c61a7c0dd8e650d9e27b405f8739109e1f34a0944c990ee4b8472e422fa6161c7a0ddc18f0326390a0aec0bf28061cd2085c063012a1c44269410981ce05740cd810b085a1324084831d0b761624383843f274a1b2c9f682190b1904263128109021613240dd842d017a057404886a11dca3164757821924d22afc1138b028377180417c842d033606ec3c8822e8993042c0ae86af0d421aa4264873d0b121d0417483330f930c9c601474182161cf435093c31b8649ac21f8dfc8e7b1894264810b085a04240ae86a10cb219347898c5905d23abc71f82ab059e2e5a172c74105c91326085815d0d5e1a8432c864d0d5213242c4873d087e10ec9f6809b264e37f4199926b059e3c3c3a3c32705c91cf635786a10d52370c766809b264e3adc1998219064e2b32383c10b02121a847a5843f087637f49358f3e8b133c0c77644c982160a4475f84c9278a0f3c21c92cd1d951326949937c852310b4a029331274506ee7728ebb04de3a02085c15d0522042c264831d0b7616240dd858d80c601c435086550c9a1a7c55f8b071606180c11385d90e0e2c022c4c10b099216ec18e82910212057404881570336018c35086550c9a1a7c11785890d963a4410c8b071606180c58085b5070a4f149a180bf270e4e3a2c4c1090522042c117809100c6111c2c480bf031a1cf22c4c19b0d3e042c06d832305460c7c1928109052208bc2228447099216ec39c884f170e16342c48ea68b1b018c10c92f2845f3b24136822e8993042c084819b0d3e09d419186250546024471f8307820606249a6422f83361a7c19182a3063e0c940318ec901364c9c971823b1d5e08f40d88219263d042e148810902ba024403186a10302042c43880bf0e6e21843a687790fb60c1c2648747045e3c4c6e18f0d24d63c3c70785d926ea0f7400983f1045a08f41208dd301ea02ca117c22f0302024435082e91272059473d800f01fe040c115823d048208fc6ec93f30b191d1e2648307021206040488063052202fc39b88610fb61cd442f872b02ba1a843a38f131b8648d4787809d25de110c78f8dd28e8f132418381810122018c14880bf0e72213c3e6873710c21de43a6815d0d421a7c1748c43188e24e40b28011001e03fc115823d048208fc73d858d0c060e4a2c6ce191bce3a3402c87c88993042c4388ebf0302057435786a909921d0419982e4899321c404882a31c3d0c1e08481810122018c148810b017e1cdc43087790e9a1a7c13984c90b1a0c1c789458d8212057404886a105d224e40b2800f01fe08ac11e8241047e189470a8de11d12316402c80c90159132613988710d3e3b24183c449258d042e08481810522057404880630d42042c05f87350e6e1ce442f8861109e1e243a687790fb61da418384c90b1a3c4c7868e9f1b8649ac10c8f0f26ce4dd42c3833d24763c222c6c15d0212088c117818101221a841748c4302ca003c11582411bb216349d38eb68b1b0604048815d05d21a8434f8c4700c608649b387d327ed132618381090302024403180bf0e7620fc405873710c21f6c39a885f0e3e0a440ae819b0d4213247898f0d268e3a7c75f926b1d02086478780c70b1a48ec784803d067a01fc1ec839907e21204253853d0a323c522c6c09b0b0e1d1a264c30703020244031810b017e1cec41f880b02ba132475b940f0b1913260c0809100c6042c05f873510be1e24148815d0d421a7c10c933b09924ffc58387d38d42180c62182fd0509132604d80bf0e6a217c3c48ea30d92) (ReplayFast.packedGroup 6 0xb920dec2e5099e135c34a869f037a4f620f9c6590c9a0b3c35486af066607cc172818b01220c9c07693d907aa090c03280bf0e7620fc3db82770bb2092c748427783163adc76682ab27c907ce0f9891d26fd08ae35486af06660a440c5809102121a8434f822b1b4e3aac7708f47064e03b413b83b31e86242402580f30fb610b445d43b39e8e1a8434f86cf191a057c60742779dc20c9c0848da700d61aa435783330d5609dc762873d05d2025c02580f30eda2492115c29104560fd41d98589098d06f62eb85cd171e06f45da458982121a8434f85891b1a012c07987db0d521aac3b4458981da0c9c0c580910d421a7c2c4843b0f4e012c07987db1177019c04d80db088e08dc11e825726b24b6410a8e888f4f03b421d8109049636022c4c3270316024408486a10d3e36cc02580f30fb6019c04d80db1e5608dc11e825725a6085474644c781da1e9c0b88de7087628321d9c6a90d5e0ccc148858911760ecc2638eb2876703cc02586a90d5e0ccc47e818b012203b4033843b017e1ce442787cd0d521abc19984c700d625241d98e7a929310ec03393651e6d23f632c864d1e9e13543a348bb82121a8434f8db3247a36bc19386cf1919162635486af0666131c64443f58d521abc199818b01220424350869f1b263a542c48eed098e3ba445d804b01e61f6c03381091b2601ac22384511dca3b741fa83410b221ce442787cd010e0e641c648bb9b9e038c1258e288f93026c35786ab262208da263c6590c9a27ba237c0bf11fa202a115c6a90d5e0ccc14886ab04ee11bc11583ef00d6131c04b80f30edb03743b4c4470c55131e14886a90d5e0ccc23786ab04ca22ec59586a90d5e0ccc3e443ef821236cc6c785d905d22b22115c2910d521abc1998a0f1292236c3a0822b07de3aca237c6590c9a07cc48e8c0b059e2d02148c46f04de026c11d81c1046e08f40c58091098e3aac7708e8500ce085419380ed05224b62263c46f013609bc11d81c10362008c00e869f098e031406c861f0e0e2c040848d8d01da4ec403383271db11c1e011801d02122c046c944c78d561abc04d826f046e08ec0e082690362008c11e818b0122042414884c708aa037407987071b25131e35486af0666062c04886ad0d421a3438380f301ba1124229855126d6131c757876d1d65131e048818b0fa61ce442787690d521abc19986590c9a0b3c17284d5098e3a2c10a81fc8e0f04246c680ed2762019c19392d88d1b042435686a10d3e1aa46c98ee901e6135406e84490aa23b9429f8c83187a0bf46a2446f88de1a340848da70d3e036406b861f018a034435786a9066627b439e468d8d3e11bc06c80d70c3e031406886af0cb219343548333059e1a3438382e913da2cda1d9c3b3010d2cde0848d8d1b26360419382ab171d1c1e31287068d1b196432682cf0c4a1a32595d4171b8d27b60258b009293252475984d513d92c062df8086941f1aa435783331d2225243c8446f88de3b1417481091b4e3b8435786a10d3e1aa419983270e7a03cc025892508aa1f6e29d806b0fb524963508c030d3e303c0848da700d63d0c28887db18091cf67628ee10d5e1aac6ee446f8e7a11240c5809102121abc350869f0d520ccc5078d8d1d223a5403580f705d20c9c07689251816300c1e983d509aa2ffc05f8eb30e6a14ec42f853d08de1d740d7816f02e2050c6fb8dc700a60212507c73d141e2522538c2610161283e35084490d3e4fc23e4c6af0d56099445d92ed05d21f2419380ed1656302c12083d5141b092c6dd494980ce1aa435783330316024446d894905d228344f6832701da302c1ea80bf0e7620fc3db84c727c927b635486af0666196432689ec941b19643268ee913df13544f6c2cf05c9252604f86a90d5e0ccc22b86590c9a3aec6e58747859e1d1a46dc6af0d56099445d82e925da1f2426a94171bc91f2635087c88e8304243508d8f1b2648f417487c88e7b252474882e91d2a1cf403586af0d421a7c35483330e8203cc02583271806135446d8eb292931cf403586af0d421a7c35483330e8203cc025822b11b7115429d87db896e12cc042422b81e6019c0c580910f220ba40db87d30e6e21843bc822b047a4d123e9c3f51dca3d2407693b287eb10bc1fa47918d521ab42a886a11d763b2c764876d864e135429f8c828e83196432682cf0d191cf60c58091021236346d58d8f1b26019c078842f017e1cec41f87b70316042419393e5055636021f7c4d526820fba383cec91d22389421780ef04951a3635686ab084e22ec17486ff0d1a0aac3d346ff8d422e7c5cb83d317251b363508b9d02be2f6a2edc0ef26990b9e011801d0772021a0dec2e70379163622380dc89a737e405244d1810e1326026804b0dfd131e26a93ef05563aca1f7cf4f0d5a1aa42a883ef1e9511a66f9808887eb03bc05f43ef8d4211a2152c10901de36aa0cdc4d5028f14fc28c410982121cf497b410983364b840cd814701ce0fd439e83ef0d4249ac0a3810900c619543268e4b1cba393c10c82a5063a16d421f859126c6236c9df43ef83364b840a383ef03360fd634f827106460af40848e5287df039c39e814705f204247278e611c960fbc21d842f0f22398a1f7c2190212398404a81470336018c34f80bf277e1ce43838e4d109e09d43b4938d06450d1e22a8c588377))))) (q (q (q (ReplayFast.packedGroup 6 0x1fb642288208f2b21cc3ca47eb90e620ba3ddc873104d122e3dd848a8fbf1eec42147db8f76203a3e9c7bb0fd51f3640688408e1f20fc3874763907e1d8a380c8610e011f1e43087c68ecb21843b246a790de1a9a3e4c86d0d4d1ee643286a68f6f21ac35347a790d21a9a320c84d0c811e56423864089171fbc245470f8fda122a00ac70f00291c2e38580148e131c2400a47058e0a0052380c70100291bf637e8014860b0ba40c583048f2309b411d478582060194992477981e6012c98d46dd8d3e1b723bbc09b24f108ce04d82328edb026c93843e7813a0f9a05ac097016902c604b80b0841701b410543e9813a0fa21f6c09d07d9084e0368212841f01b4107420d80da0832108c06d042108ee04d823a846b026c11a4237813608da11cc09b04711ba634f86e88dcf1a7c37346e38d3e1b8a370c69f0dc11b9634f86e489d31a8427444eb8d4213aa276c6a109d9139e35084e6872f01bc1cb408580d60212045c06b011502be04b80ae815b025c05640b3812e02ca2c2c6650b09021e035808682cf02640b3416b813205aa277c6a109dd1d9e08493aa8e9b03dc924474780da48523a2c1091b651d060848dae8e7b04246d5473b8212369a39cc1091b451cde0848d9e8e6b04246c947238212363a383c1091b191bfe0848d888d9b04246c04695821235f2346c1091aed181e0848d848baf04246cd45cd8dde1b122c4c5fb0d891456391884f0f1a0a1226bc25109a31e64267c8450f0913260749396898f0bd413044698bfe09821fac0ed064e09fa1f7c21505010cd60c5806705561452196c7e508c90b9629d848d09d907ce40687b882d31ad4361832e817f0cd435b832c81131eec3ef408381063bec0418ef10112020c1d980bf02ae196432682c902d21aa4357832f01321a840f9816b0f2a01ac016820b018e4b7205fc0890f2a01ac35686ab08d2031404383c907861082041c089021202fc0418e2f1b363c3c76a806503060b9404a80ed1c0e03f40a28469032e131c9804083811204241f7808901060fd2263c43927c511a6970808887eb02540848d9301da3604032818f269e35f407e814525c2065c6d78439260102fe0448109028e02fc7178d9b1e1e3b540c182e5012a03b470380fd028a4b840cb8f1525ca4c0205fc089021202fc1f7c0831b4d02fe04486590c9a0b3c35486af066602fc041c1530f2a01ac04180c525c10b96086814d0eee4a5205fc2e502ae05a41ea8095028e026408486a11b1a364c0768d810556063c05f8739109e1d141eb8b511af90f5e07e814502750ece0848d9683e70b941e98e2d03e60aac74d41f383e62e9a0cdc5c905b5051e03280671c45022604488710336398423481471cba10dc1a08871266639540c281471cba01a472780ed017e1ce442787cd064e09cc03683b3037e4bfc10643b39c9e051c72e806904e621c472693331c9208fc2d29356868f06fc0dec273037701b42d2820c833702240368109037a366c0cd80f709a204241e58d9a833706f4787808910e24ccc73d86250376060476a80ed028e3c3403480bf0e7620fc4058f1318b211540cd8f14837b1aa43578333011221c403681090d3e06f46d38ee11d8a1cf419382e9009603cc6078c0b124a0d1c7a38603160230220dec0890d521abc19981bd0766132407b806d248d0b860df81ee837b39ec04486a90d5e0ccc1d9806d037a132407b9246837b02240a382730d521abc19983b3031621c4999806d0d5a1aac62c80cf0192036422a88db0f2206f4346804b0fa61cdc39c8861109e1d343bc87cd07ae0b84043820d078a06fc2108a7085c321c40a381bd031601b42c382e10732021a170c2e1071a3cdc79980f103e90ece43881091b261d041a383ee85c310dc2178f32854f02fc39d883f10161462115c43908763d3a0dec6a90d5a15440348ec31e6e3ccc174853f1275051e22988768113051c72580671cc2025472a8e4f0d5e1aa4199818501da0224733843b017e1cd442f8789037a39ea044ce551c96022432c864d04560f543a3422b812a03b40c28067017e1cec41f87b70e6a217c3c4832727c24d2411e822b1c9a09de04d922e845704246c2806b0112089c12083051b7e07e407989ed181106f69f081091b0a03dc10a92491c91051e0de8f0f012206040a393c31daa03b474f8067017e1cdc43087791b8604246cd806b1cf603dc1e58277010e3afc00c822a84ef04246cd81b70bb208b411e824104ed08ae07b806b0d5e1aac1e59249010e007402582690471051e7788e9f0456051a148c26f0c3d090e035824284ef4d146e94243809e021a115c4550d521abc19981091b3601ac34f822b01ae031430f89ed0ecd08ae35086590c9a1a7c29d84b7096a0b3c17041478c4a06040488ed501da019c78a8439017e1cec41f880b09aa051c78941f38d3e1bfc17e8bc8837b0a440c580910d5e1964326869f0d520ccc11580cb01ae06f47558ee11e8e019c19380ed059e38ec9ec82ab171e2ed417486071d8a4cb49a441bd8456031406b80cb0d521abc199829103e608dc11d87c904ae08f432c864d059e0b9426784d70316024434a8243064e03b49ec83d504ee175c2e683b31c460a9c0de43b380ce4d2213bceb71d1a019c10a92d88487196432682cf0d3e3a547769395037a2d041218ba30c061c1c366424382be) (q (ReplayFast.packedGroup 6 0xbb20e6c1cd039e198290ac0930dad483e0df820c87bf10dc1a083930f960f7a37ec06703661bf26c0c34b1b01483621d8341238f16441c951ad87d220c48abc5091cdd3e8e04a8439101d3e3607480eb232d3d3e0ca81669e9719bc3694f49a1ce0e848704f47809e02127a1d22b0d1526662ab857492e73d0c4b9836913313d0e1b5836512fd3cfe1fb83f320493cde6a3921a9e671fd44194de19bc20e2a797c4530dc13cae25383570dc216b41cb4f2789aa0f62791c05902613c7e2ec83da9e3746b48e380e908763c3278ac5d90c193c4e04d826d01b93c3e07e8103202d3c3603293009e1301742c181ee9e071bbc3704eff85ea17fc05482649df706d411f822c9def036c064820d003a021a76cc44b1db13bc684884a721153bb60c18ee9a6aa04fa772c19504da0c6240ac4fb102a150a770c4b306f53b7693e87c09ca715542b849ad901a21ea09ac6f50d8904be09a801b025d25164a289ad0eb2394a4a2c7af128926b628189ac9db30d4c1cb4ed58eb605f2768c81710653b362fa86c487071a5c3db437986f2007c1c14ecb8de61b12764c05708223b161a6837a9d871fe43e44ec18252127a71bc5e91c6d3afe3f9881d0ade18ec24d42f185fa0bc275ec68509610ad614482ff05693aee3db880b0bc53ade08681669d671eac93e88629d5f1a141644eab8c7e0a72753c50f09d13a8e3fa87aa9d3f144426e4e958122025471484851d232004746c7f509393a2e136831e9d13214c3444e858df21b1240ac813102a1fcc740cb8b093a18c43444e739ce60a7273dc5630ac200ca739c6330d1139be24684e8928b024404989449c5313d47144e6b8c320372732c5250aa1398e094817c9cb319f43724e5590161eda729c091011e05f409489ac9c9f4e7c3a94e498d4e18b43444e438d3a02440498e429c8f1a74721d2a905164e7c1794e3f8a5e1b924a2c9451c770a2c1794e37812a024c7164e2f888e11fc06e4e2d8aae178a714c48509bd389613693ac8dd319f43744e2380ce1f449b892eb26ee002c0ff4e1f812a10ec4074e1b803607a270cc6c10d86108270ac50909d9383e02b80ae9c1b0fac418834d2495381e7038f8d03163e0a703c189031e3e8a6fec38d045e01fa6fbc66503dd37ce07283fb008602926f3c0e507f6010c2694de5807a0e741c68de1845e01f26cbc0e71b2d377602580ae9bb300849104dd38bfe10a26e7c67d0dc5372e0c782ab0275371e2c183c106f9370e24685070a3e139a6dfc16725be04542734dbb809e36ce1e680869b5f4db43a44dab807601fa6d3cda7086610f49064da7a42610c49074da3a2aa10cc8ab435586ae0d543304d9f8a1610826cdc445072d365e0718f609b27207c40084d89b1f185c3704d8d890a13626c4c23d03d50e9e0d992fb074e07f26c2c3b7010936061d683969afb10cc4074d778cca07aa6a6c67d0dde14943724d458e521f4c2334a71836e024c0339377276e29c2644c77b26a20cd262cc0db0901311e37886e2981306645da4bdb86760e2a5e4c34f06fd2ed613a925084034bc41004ba785160bb25d2c14324dd2e8e1e18714973f00c40f74b9da7522e5e92e8708970f111424046298c522dbe31386c484bb097412d86c496a303d420c80ae96834e7c95448bb91761c7a59bc2a305b52cae407873f0e3e490403f800707151b5636a93a896031b7c191494992920c62564c02303d102c611e80b094e307f41518318941f0bac9184a0da75e01fa4f7c45313db0d2c1cb494984ea1b8249dc33b0719249633e86e084c7062408193a884bf098c360825e923b0d2c1d6837e92131f9423049018b060dfa47ed28709b1236e192831891774cbc09e487786960dfa1a8d35127510d3e1a8834f0cc121ce377867d0a4a1b82437c2b310db4a7c3c9486b809a4c6a434c7c9101a150a433c76b24ba05023c2c1490f09219634282ce858b0b1432982cc90c34dbc1c644d3811e134a364c0670d91217e0338ea290af1a5c956484f80de4962085c4370215213603493349097060c99f484786a6496a270c09309c1211621993d290871a5c9c443d783060f5a420c06b13d920fe0358b00827b060c09e483b83064b2a41ac43126110ab604782ac905f1a7497e482d8d3a2402415c05903d1170634b85c0904f1a5c950407f80c601fa03dc06300f501f6031807c8103018c04045e58d3217922f0c6990bc1178e34c85e28bbf1a642ef45dd8d32177226ec69b09b9136634d84d883fb019c0fe40a5811e0292116c093045905960488164871b01a41c643db812a0f6a1c5c06907150e4e0348392872301a41c8420380ce080a0ffc06703fd08060338200828301940a0413f80ca04fa09dc06502750f6604a83d887bb02541ee4231812608c21efc09507bd1b4634b86d085db1a7417644df8d36137a26dc69b09b5208634d922285e71a7417942f18d3a0bc2177c69d05dd1b4e34b86d2903f215c425481990ae20aa3d1c8570f45205e42b881e8f73219c3dc478190ce1e023aac8670ea91c164278704901f217c99546fd90be1bf23ecc85f10751f1642f87d88f631f143d8479d8f8a1e723c3c7c50f0d1dd63e287748eb71f143ad480d9032205a402c81910091fe640c87f88fc720643f147d790321f5a3acc8190eb1202e42288348fdf211441647e1908a1f823eac8450fa9) (ReplayFast.packedGroup 6 0x25c2fb824d084e14244e3815f22d227ca126c4710499220e17c86dd8cf61b72421c2f90dc5093647f80cd005227cc113820b0136239412685b713d607e48d4424d91ca26244da88ff0056006404d802913be0dfc12645d3849241aa112c82b023a0f4411285c511ca267c4da88ff0056006401489df070207b41b581db233508964cf89b513ae033c060802b003208944c443d19056009c00c83d1097a04b4937815f004e006447984bd025a270a0b4c3412609049e08e8923024e05a21e8c6f510560334065925125261b0c1918330849b07b41b481db23190896240837b08ba0d948f94169922e12f444d41279056049c0af884311d1049e04e8912823b02742e9824d02d2245c48989110a0649b4441869d012e023404d809902be1a9c954875b250e38a447d890d01460f44824903102fa0894093811d172e0f5a47dc50b2131210e04d809922d6089c49041698ba609344158169108623ec4d389970a0a42644c84997844e17b414781cf16820c0c0af89b920b2269247dc2270bda0a3c04b809b0a062d040b8906a908709344e889b10ba620ac0b4809d012e02642819099133a17cc051904d2532416427589f7258e210a0b4c82b0ba623ec14784f1039e0be40b448fb8ba6093441589970a16141c4ce929911f5265e27889970a1226f40af89d122d30a3c2f692fe932f20ac4cb80a3012e026c04c906b22d241328bbc7f9093544262f992dc849b093488489109137069c44d48438a1e210a884c5d3049a44228bac8532435442633684ff0d3a49142f689b0849b174c415824ca13b1ee4429868e849b13fc84e87f90d3a025c0138019025204cc24e86310d1240841268852a13b1a7442d87c9243649b22e9c82b11d223c4281828f0cda1a742e9493fa13a05c481048fb813a025c0158019013241348bb83fb07ee45d48bc847b06f5174e04e809b0d12214c3dc92fd11da24fc3b088fb0ba2174c8e9493f813a026424184851c2a23ca36ac6d5035d20ae349910910564c0449f530d853a4c263ce885d24354c0649a930111d142662fb9098a6030a3c33688f10252237297ec5eb11f54b6e93e829ca59b180437149938a0a13e44c952a1812e006404d802903de099a92dc571209f1fb43cc493f905623ac49ac2f5125f025c04d92cc91af0a2408f829c90571a4c88492fd019a00a44158907041624bc46b893f09fe486c42987b90d322532497c5ed1299235e04e925b126a413c46b8dc31271235e46b86fb118608f400c802925421b14285892f014607a40ec8097013241140b7901891af006401486651bee235c0948df0a09f230c11e801900520cac0f4904f03b204a483f82ab21554a86461823d013a025c00c80290bea17dc4a6894303da24bc0ed905f81460f4c82f515b88762eaa825c7cd0dad3b5693e93c89bdb05c480c482b9056496c6f649e586061702468ced50d4d20ae11388d10d2644240668029041608f400c91692096456c0f6882b1242238496d81f90b6e27928b4c22709e21a7449092990cda14244ce85f32489457610b82151fa936f60e293c891a31a4c884823d25fa006401481e922d2457495086f911a217d446b8dbca543089c47081d9124219b491ac68922bf48d4429515d847a0064014915d209607a48ad515d847a025c04d809920924a848af915ca2d3025c04d809926124c048b4904b812e0264122823f20954c06195925b260237b2984c32b047a006401481e922b636f492d930185d2413a46bc1d903be235a97fc2271681426604e809708ea109a4e1c9c3044e37b282cc09d013214842754deda13205c484c8097013605bc80e4dbd812e026c0b8905891a3027400c809b00520264362864924b637dc2768dbd138623440ec82271cd936f604b809902be36f40bc8deca5fb0334065809d0d3e0c8c04152f9812e026c04c815f0146456c825823f20913a0627d87c90f4e1fe474052dd8bda2672489cdc3122544264a889232212057c4e389b5051e027404c8129053a1e4c90e9293091a27e4277830325b94bde1e985e2a5e71274976c29d25a71e743fd5169a092457e1249168a2b7025c04d8099208a4574120915ea21344248ad88e503b220ba884d15b12460334014809925a6082c47281d922114b4e11e92a1803200a40f4515b9246033400c802911fe0bd4976830313f2082c472915b03de17f495092d2a2b7025c04d809904ce17f44ef81dd2213456c1559108a5db0bd404b809b11ca20bc0e981dd04ce17f44ef52e5806e01ea970c6f10dc94b762878826a5b7025c04c909702f2411a5a0c69d16820bca969c2f5012e006404d802924ca37dc13352cd8bf20992965c7b70fda15ba84cc09701360264824817921314b2640585dea58f248418189f6a55b157c3304e559caa177a950c6c30d7e025c04d8264a533057c4e15293813a026493cc48d0a5e13ba938c69d0f71073e34e81cea46b4acc9e4504f812e026491a904ea4df025c04c904d02f2427238dc71b10b949b62f68920a4d30a2c3cb525b804e006409952598a22136a928c09d0132492624684eca0ab05e40b79054a48f0bd419b4e8d9d1a1e9a91ecec30935427e3618336a09f427c0bc904ea46b05bc0b89022a45f17bc922522b84d6071c106413ba59e04ea911caf315ca0d9c56c424da5661ee412682a0839f17b411392a9273e))) (q (ReplayFast.packedGroup 6 0x344010888b24423e92445c091260522161cf845b08ba117c1cc813900d6130c0a18885111a3fd47c5888b0a5e36344498fa0911b0e6409c845f08ba116c1cf88850cfa130c0a18025002e0dfc2c185b70af219947f4806d00d6054470384a30a5e19841438d8d111e3dbc7b48f6b111a224e0c19302911f0a1c012801707320dfc2c185b7073e116c22f806d00d615044498f871f0a223402281b3137e3e0c07f888e9b1b03446ec49bf81a201ac010818124423e0a447c06119321cfc3809241070e223a449c18311260344036806b004205bc9108f9c912703f4143888d1e19223e4d589e907261a3c1a08851250e36344df488d812a0244449888d111e38a42c585930d3612149404e0780d601847cb8f7f030603f47df93a911024d52442c1390986050c012801706fe19941bd857f1fd201bc036806b1c0e3fd47e98f9702a23dfc7cd86c51ea63ffc4428685059e197c2584f9b81a201ac0108509083a488499f4f5381a60344195831e9c0f04e42618025002e0dfc2bc866506f615fc7f480d501a603440358021094612a429d86610a121b14703831f065604cc0aa4e0781aa034429d84a30986050c012801706fe160c2db837b00d63d4c0a88e071eda4d4c0b784e51f353d4e036806b00c23f1c7c5888b1fd63ba60c782ab1dd1381e06a80d10a76128c2618143004a005c1bd80d300da01ac0a8934f05464d4c2728ec91c0e187c7a98f5902f23dba7a9c06b03664d5c7a981711f054d5e09f874925d64d5c2c88202a6af3e040bc8f66a6a7034401081671c294d3e0108023052d4d2606980d106560c82442c061055622147764fe981aa0344035869f0d4214ec3a0485590aa214a7dfc06d00d63f4c7df82151fd14d1e0ee93c8a68b4f54347534385564d2a9a0d33f1ea205c47b5533f82f205bc7aa488b80d6023c04a888b1eba10447f851afa6623fba166c013000a37f209cc6930272008400b84bd026104e625c8139059a009400b933f235e4cd299fd33f097a228209cc139097a4cfc16684b900de009400b88a1073e0e842e1837f23dd04e625c8139115b04a44bb4139a67e01ac0128017097a228c2e1837f027222b299fc021002e050c349813111794cd6037933526770e7c1d090eea66b01bc03593059ef20e6c7bb48bd80d622f209cc3691fd904de09c813726094cc61cf83a123dd15fe01280170afe0dfa996c5fd0d8946c696a92faa35f170c1bf4de5867637924b1c1dd12c5461e037806d00d63f348c3821b235d4626036806b1fa2462410d91b0a657413c14d5327a6420a0246cc06f00d63e447c28f991f12164410a88d8a64b048c46542cd80d60b340a18693113222f64588f7300d622d60a28f8a916305240a5908690cf219c10148a99f2a05147be48998042005c098481181aa030c2fb84808d2301ac7cb82ab1ffd0b3625c88b10d221a4c45e806d004a005c25e88a9116a2284451866f09f6150c408921d253a0be416688990b862254456837f03f20da48da48b1897a16f4458531f901a13fc2a1531981fa3c3297fc1490296423a45ec6931179267608f899c932f4b4c43148bd897222f2467c06f00d644f40a48fee917b12f4037806d00d6009400b80230b860dfc0f788bd23f646ec7f991f323420e7410b88c6917b005c01186750b8607bc2de86eb0cc601ac312928b0dc2128c29788bd061e4bfc46093111f6e08547ee48c180da01ac7e391ab0436460a45ec017004607bc34f8021052e19842a993191196233c46c88bd118212143398996a633008400b813100da4c649889123217a05244ce53198042005c098806b1f163dcc0a2899ca5ff4bfc44a53118432085c8c7530180260e4a97fc8d3035a2312979c06b25c344fc0a48ff2a5bb01bc0358fef04324762963c017004607ba94cc3cd01154a0e39287cf073e0e2c003807ca4df4b3c09f484d909a07fa936c65b0cbe0742931c1b303fd283650687e8a4af012c0798084974701445d15251a4ae0e5a8fbc453072d474e2d5920e9b1f1bb46c7518d88220d341f351798cfe1b8a8b5c0e526ed45a608881328fbb0f6c30587cd0fb9458603281910dad456e247835b0cc14266272923ea0d7063c0a0504b81e6021a824c0690b2202542ec81b7209207fc825876ea093412482cc22d0efe412e3ef860aa09309ec825860a88ef11dc2a84b41889e0d6c1f449f782ae0f3c27549d18f6e202c2ee48039016200a4e1ce0d249d26e63f58792934b047c0948a62933b04a4451499789f21a6c147815f2505250e30889218cf61b8248bc6850cc1221e2f7888692271bec9314911809a1c52486c369120f155c2b748f38d0a12ec44d48eb8c6218cc97948e98cfe0c3c970489b891a139c76c84b0910f0d9c2b744998c7612642ba44078f6e1f84203483f89e6144426c482b80ae02d21e8d1f71fee0e748ff424d9f8e46d41ce91b6844b46a48dc85d9237d049e49a808c823b13fc922408d905604744758907019a030404b80190052082c461812703f2251c41f85b7128607b40ed8fb720ba038488a809922c202748cf8947110e241c06680cb011a0aac8cc832303121b1c308915b2345049e4758097013646a483182412355047609384b5024e047441588ff11f6267c0518225044e27ca112c097013641aa093c11d07a226d411289d709f623fc093882b013a) (q (ReplayFast.packedGroup 6 0x60c0a489010afe0dfc85986c50ad600ec0d9821725f61c8439287650ec6078c0d78f7f847a0c9417b4f7590a61fcc25042b180de0aa487e8549056135ee0378711a14605c481342b18b160aa4035806f1ef201b48608d7b21ad0aa6154839d0b160e6415887310e2135ee10c88d28e230e741cf90f30e22351c85a471180da43141a2c21711a50ac61cc82a9073a0e7c0368061004a005c1589107218e424487a84b71dc224040a48409216e039c97d887f1b86440c01d81b30e4236341a090a702061c02158c06d0a3e152484790c521e6240485a8d8d214a039c97f810311764bea154c2a9096a04e2154c58b00d63dfc15884b713a622440a18d7b00da3dbc7b480d301a201841a28f7d0862060c0778ee91dda0aa47ba82a316023e021a2c14313d10ac6035806d1ede3da46bc8f730d2a0e6438885250a3e15142a4854b1efa060c0779335086215fc6c686c51ed60244081824b269a3dd41519348855316449bb9371072600441a28343269a0ac415487dd8d121e54428458b8a7a02243ee81390b161c440a1806b1efa27a60358f69030601b47b7806f1ef201843128f711f0203b421f85910f9e0e4c00680111e191f3e3e7937124ba4ddc00493a88b1f038c312858f1f01162e29e87dd00de01ac2c58d971fdd162e44c813901121f742c5806d00d605447f98fc71f6e18947fb859113d216dc9634f538aae17a42b8458b8fba162c3128d970faf01b40358fc71f163fdc7ee81b3030610fc2c8821501da220436445938fae216a2c5c06b01123fcc1cc8139064104160308c990dae1b2438092eb0b26162c082810703fa1e5409b88510d1222ca766c4e524411f763ee8f531b2f054444c49e99d9a27a240ad2b305411f7604481390fba01bc86b806d2182086440a48f9881a409a40ac8e30d1e216c406854309f6232a3eec08907320e7439890f300da431409c8901216a085c40a473181aa030c240862511f201b485f90f70b2210fc1f880d300461cc487883410fba176411d90ce8e6301b485f90d5043203a41f880d300461034812808f1f2e08d4867824127061cc415648f987e2102420b88f91f3240a4882808f087e365a7ccc095086e365e6cb8f9781a2008411e81671f2e407c0b8909a9f2f01840748219271e0a043c5872d055a3e4e0c1901491f301b403090bb2102430c80d80e9086e00dc47c823d0306134a47cc06d2192430c0698023046a42e412085d911f1365e0308d9721264374882902f01d208640a48183012a10dc7c1c0372679365e0358061087e3e4c6cb908d21b240a40a481830432023c01b8f829f27164421f80d300c2008c04a83410fba176411a9083203a432c01b80e1043205240c18f8380f64ebc8b54f5381120e6406a80d3018601bc036802308b6439c87190bd09020e741f890e10812189487290eb086e0d042c887dd0bb208ec8664ef18286130a766c68f263e216a764c06f073a00f48ec80e700f61c9c3c781ab0509381e8fd8dd9873a47ca480c025002e2402460d31111812056471881511952366711800d0725117e037806d25ba46da22dc021002e04ca044c3991fd204e4037806d00d6009401080170046117c044845b1dea3fbc8db913d23fa4cc4261837f028612a425185790b06060c330919d25f61c7c99788d9027d351e2c192c6923705e40b7905288b70e6409c832108b522163328ecc88b7116c44280890a83052c0a48ef088b722141d0808908b6117c1cc806f00da009400b854112360dfc6a3491b92360e84037806d1a8f4cd48a391c101fa04f492e87250992478248dcfe900de01b42c1891b224e430401c80fd027a4974392918700f5278e2848d8c9237160c2bc866500de0084011891b22a6446425484a3042e4bec330871f13c6450415c829693c701840c28881101d246e0c1806f12361c7c97d90b30992464a48dc061265e4ea4004880e91b30a8c14b488b8cd21b422a0c885074204e40a888b30d1e214c3f981190a8212844514885811201ac03790091116116c22f8885028605447bc806b00de3e440c19318911f05bc7d3488b80d601bc04a8091200e3e9c2728d8c910b04e4388c39909851a46388839286430544261408988be117422d839f110a1be431183990dda223c46c80890642222a044c4c500da01ac0308fd31f0e13947e7809506820f6404481830e7d0c8624684c500d60c842728d471f32278c7c9432181a60344037806b202612c42c886850d020c84348891a9a8f1314012801706fe16dc0c18d470b2206ac4b24d4780d6018480780950682490c1ec49e3868248343e583d891ef0bf495b488b87360e7c22d845d08be04e4035888a91b30e6422f845b073e0e6c44286b30d6a1adc3768623111e3fa409c80d501a201ac73782e511b23e3c47b8fa4935705bc7c148f7812206240d3930291b301b40358025002e0dfc2618ec90b6e160c0a1826911ee23647c38f9d1127024444948d980d623642c88f671f5e023c44948f793c626ac4f488f70d3213ec4dfc68f0bda351a447c0d501a201b40358061004a14ec7e98f97202636347d6809103121cfc9208831241a4032442c39b073e116c22e845f027201ac442888b9fda4014035839b073e3e3c1cc84c30286054499a818301fa4ea43a18be1111613140b78fa509ca4004446c34107b1222e0358f8f0306) (ReplayFast.packedGroup 6 0x1ca044c53f0111223e035806f01a200840b3888e93d3030c00b82570159238e04981b70e010aa6068802102cd04de00b802304ba07a2082c5ed248901ce082813711c601cc1cc86931b2e3bc44f4407381aa04dc061839911c612040828073055201bc036806b00c2005c1d98d951fde3f1c7c58fed087a064419d862507a23f742c883932482106c7ae8b51081a18a47f88f99209209647eb48e3820a01cc037806b11c63fbc7f6839b1fe5238e039810511c523e61cd8fd0919f3d8c1cd8f5e8e633f841cd8fe68837023c072873e826f04140358fe9020a01bc03581371b2e3de2183c54f0d8a106c7cd41378552143c03981050e620c1c09b47318042005c2a693eb119d117e0358f8f03f70e6c7ca4137855201cc082845f0e6207ec09b86c50a9e238e6cb88ce8a970e642a548cf80d64cd47be47318a1e01bc9ad445f80d6008400b93eb1af10c1e35986bf0c4e154209bc06b026e116c7b44137887a061c09b83070d861af435786c100d6018400b80230d26365c7a881e9011e038c489936905c60b6c92e8143054604fa183c0170046096c0f441378a1e1b0c35b8551087a061c0618017026e11d40574137826e01ac22d8f70826f01ac07681371b2e3dda09bc0d100d60184010833b08b6059c7b68f511ed606cc024808f060e04dc98141fb820a01b40358fc71b2e3dba082c06f00da04140fd91b71b2e43020fdc105055201bc39888e303f6061c7df854f0a9a04240378d971c16422c362845f05ee0cac86b88d921d9117e037908b0292382c073810901a6034448990d7043220ec9de82a3063243b20fdc8e3073207ec01e8105055201bc03080e7030e23e422f88cf0c4a01ec8ff8ec90e3e1104448880e91f3061c07380d50186120403780611b2e422c0a4862521fe435c220821900f61c7c7d1880f21f2023c47c48e383f60e84082806f23f6365c87d48d9855620ea3ebc68109611cc60fd83a1020a1f5c398806f0c4e43ea3ebc1fb074201cc03786271c0d1cc60a882a907321a4c31386bf0d66143c2a884c28e5f092405241fb80de01cc08291ef1b2e43ba082c105073a01cc0fd8149211107ee0828143113104161cf839d055210f4039806f00da01ac03081fb0322041470391b50c4a0f448eb859101d2086446c8fac820b0e64039839d073e04140a884b70e5d04161cc8073073a0e7c082873108ea2264879473191321cbe39890f28b1f14643ed874a83f744ec6cb9088820b0e7c1ce807305520e6406a80c300de041444c8151096e12047034105887a01b40309089217e06447cd90d5204a05240478fac80e70e64012801706f61f5c010801727d63dd4082806b00e611d47be40738fae1a4c15488e31eea04140fd8191087a01b42c7872f082e10448628e1300e51cbe03680612056406c80f8409205202540a48fac8b1f10f41f881fb032211d480341fb87e210f48478417202a061c842806b1ed2038401b806d2102018400b802304321cbc2698fd320fd04167ba82a911c610f43eb839906be01b42c786930e62423c8628e130322420c815841100e744041a090db012a086407480611f5a4ddc0a1807326e204141c9800f03f64d32841c39906be1cc41f89007a1b6038401b806d218a018400b802304321cbc26990b51fa708f42c181ec8b1f01ac21e8f7d1ed23f4c204841703223dec7a8806b00da3dbc030858e9fa7023c04a8f5108223dea7bac8e3073e0aa41f8843d1eea01ac7b4819101aa018407784650fca20247d1880f0a323dec04784c5231a3d427bac53f0551238e154806f11c63dd487d853f00de01ac7bc908b032210cc075806d21820e640308025002e401c7e9873f0fa6420c1be83f108c9420e2c190b3042e212a829c73f0fa61192803c4c500de01ac7bc908b032210cc0758061200e0a9a809c1b303f9401e061806f002e023c04a902721f210440574fd381aa01bc0478095204e463487c4f759b2e1f5a6bdc227242d238e3eb88e31b2e03440618021002e11d405781671af5238e1cc806f0fae0aa406a80c3090210246cb908b21f2064421c806f01aa030c2408d97082e409c349806b00de3de4047908b00da430403084c302863eb486b47d780de1f5c7df48cb8f3a0a823ebcfd30732232c03589010c4a1f5c7db48cba00e0e64012801706fe0d7c48090130b86230446588e311a61a3c27d8f74a02712dc44c50079fa60e64012801706f6105c1f882a900da018484390bd2042064401b80e1120242c410b872f21a53ffe7b990e3073e439a7e9c06b05520e6403680611fa610f47ff8ff3227e46ec0c8890123424bcc01d821701ce01ec38f932f027a00248d84fff9fa601ac1cf8fe988b63dca7e9c06f1f7f116c8714faf8cbe194c2584fad81d208644078f0d0e3e000c03d4fa78b22498a7cec1b70d9115de82785769f37030c00b80ae8e5f06cc124872e9f33030c00b80ac8e5f134c05283890e5e3e5e9db81fe9f03010426949a9842a1b224c6c06b0e6925ce9cc92968d2b009400b866506fd162ea0587228aff402c1fd8f628a9725cc4c6836713510d169cc88628553116c15442b190a64acc94b42a98b160aa403782b121f6152c037806b1ef24cd403690c1073224041a290b28a970aa4037806b1ef20ac487d80eb266a382c87e908b00da430434a858b0732009400b85450a96)))) (q (q (ReplayFast.packedGroup 6 0x10dc04a81431021095609b8399004a005c1bd813708220e6445d806d00d609540478f591eb624047ab82151101095609b84110732095445d814300e603f4447806b1b2e3d8c7ad843107a109562048f98826f22ec0a18073111e095436a81370e620e6406a80c3090210340358889087e05e43128f66911303540618481081a060c03581791eb603b498c487f8c92190c258473182861b542a4873100d6103443f843d02f23d9243fc06b10fe05e47ad487f81fa01ac0bc88f91ec91cc606a802507d10c1e2a68730826f223c45d82550daa050c03980fd00da01ac0308137060e10dc1a0887f1f963f847fc818301da4d0a43fc04701fa01b40358061030620447ef8fc51b960aac3a1934b0e02238c07181b31faa3d6c6f58fb4902303f41e8430780da01ac0308fcf1fca3fec0c180ed05564d2c21f8625201d04de44788bb04aa1b540a1807301fa01b40358061004604dc7e7900103060cec0238f1b0e02238c0d98fd91f7608cc12b825982f23d8209bc03f1112223c45d82550daa050c03980fd01a603440308341060e1adc35e86c30656204443f804706320a8c09b82590e860f5a12cc06d00d601843808259118206dc0da8fb0918301b40358fc303663eca12cc0d30046096411a487f886e03f40358fe107a3060c1e8481181a200840b3887e8a9707a42c24307911e00fc44488bb04aa1b540a1807307320354061806b060e152c2408811085214246c6933e8a9722242a6862900d61ae43328d9d0852152a183c43701fa01ac46088cf0a920c1c6d68d9111f306441e848cf87320354061806b0902060c46780ed1b22278a467c4371e1923061cc88cf00d615241838dad1b22360c0c888c0919f0354061806b090210643148d911b06060c460c0ed2605222606980d11426020a398c54f0d891b56048808f01a201ac01086d502ce3d5236ac091012a030c0358017055202bc2068fa884ab22ec447806b04aa02441548fab07363e9212ac731111e22ec460806b0306050c03980fd00c23c6c36a900304aa0cec02388e284ab01ac03090031fb60cec023870103663ef412a8ac88e63223c45d88c100d61cc40c1814300e603f403086d520060cec02388f911123c6c471870102f23f6c0d988cf13d23ef2444c06b0046024c4448fdb0df23d763c8833291f301ac19388f91ff93c6e3a193a88dab223c45d806b0e62050c03980fd00420e6c04486d5064e3fe40b78f4f1f491b5607681830da9381e10e877d24292d461518ee491f301ac010816f1e9e3eaa460c06d00d623e47e548bb9176223c1ce8073028623045a88e071ebe01cc154816f22e1381e5a8839d1e362d440738e0724ba1c940bc92fb1a8e416a78dc17920e1230645d888f073a01cc0a18399096e230478d80d501861204204818300da18947cd8f5d02f241827aec06d1ed23d727cdc43f086e47327b4c08f012a41a27aec0e7007201b40309377275e05e46a3807b0436415a78dc06d02f24192460c0d5018612040c180fd00da105c20691c30c4a025478d48bb911e0e7c1ce80730072050c03680e71182471445d807b1a8e4622460c0e7073e2d4446088bb25f6465a460c39d073e03f46a38f6923c921fe035933e87a303b478643518dda1b1201fc073023222f4460806b007e3fcc447843100e63e2c07e811902aa21fc0c180ef06a201ac7c5818300c24dda01fc8c1007e3d743a59241111e01ac7f6833b00da3f1c037862507a210fc8e34f5d80d623040398f951f1500fe039806b11823e2c07e888f1ebe3d7401f8f9b07e210247f883411f7e1d0c7d1818905523e827dfc06d00d63f1c069806100461cb44718fd7046a08f405280e51fb93e8e460806b00e63ddc7c54f9b87323e66012801706f5230646080e901c2223c1cf839d23ba475c7af906e9ed7009400b841d06f523060398f6b111e0e7403688c1236a13248eb48c180e600e47b5807b1a8e23027cac1831eef03f49d44f6b80e63dac0b782a922153dd60c893a89ed722ec0394f5f8186005c20b80ae96a303f47b440898a7a022245dc0fd1175223e5a8807301a201bc010816f111e059c8bf488f80420344039888f0742059c7af4f69917613227afc16f0296039c03780c300da018400b891b22ce443c8bd80af030610448be8095085e45cc778d2d509913b2617e92c09b2f05e40394b5181a201bc0108b51030606040b3910e93c7278c3144b51911e01cc1cc80d501a2030c03780211b2e12045a88ec91ebe3da477885092442246a7b4c06f02f2375a7afc0d501860e64240814b00de018420684191de238d479680950c4a3b6c79c843b1f593bc6037806b0e7218a2764c0d501860e64240806f00d61ce4039806d1d4a05e48338e13883218a25a8c88f00e601bc0368b511c2601bc764821902f241ca764c14b01ce00e406980d100de018403d871f0e4e4cbc3c78179207641cc1eb93e1050a0a8c46d907c9c2705e48334e0781fa04f25a8c0d501860e646cb8481111e01cc20b840d16a10c1e2a683069593005c5644d97911e01cc068806f0042365c0b3891a9b2f05bc06880c30042005c057850b082e10345a88d971b8648826cbc06f00d61ce472d830696a3030c00b80ad02de052c073803901a201bc03680610042096412d816722fa458c8b6917b22ce443c19e92fb01fa238c390488f911e) (q (ReplayFast.packedGroup 6 0x42a40b8902ea113110c227862aa10707747295081825225ca83fc79b0f3a1fe43538637093d3b0635387c90f3a1fe47604eab9d56127a83ec1291c993aee2f58eba9d873b0c2504e4d91d63932839c1291d1941c622e8400a0d30d4c22583e8a0cf17a43dc5065890a3fea830c1dd20b71a642ab85e920af49542b8485585122152825c6990aae17a44e850498c4a1b8281dc0c5207525c619386cf12e140f634f903ca087218c14e8289173529de0d581a514ed41067dd8688a07f0a1c7ea503d8cfa198281dd221019200bc418413585ea04d281cc833102e241a72cc6ed1cb1399e3758e66a06f00fc4c55035807e261a4abc03f12ad40ce01f8984a01f065418f500781ee021a061c02f018538b62f48e2ca00719c417f86d2a0031bc43704ffd8d0216d27fdc6990ab619ac3ee4ff98f422e9a7f4c69d24d13f9617e92a7250a2e9a7efc44f04de08ec01888309fb74a6c3694e4d8d12214c95987f31c993f6631f849c9fab21543474fd397161a3a7e7c7b90f4e214c93e8e729f8b456c4184fc3897a04ba7dfcec3093d3ef63c9829a9d77156c75d4fbb902a214a7aac4910cc13b06760863f1ea93ed62488ebc822f196c08b4fb38922045a7d8c51125813eae2f48c8e9d97198c76548b7824222da7d3c01f03dd3e8e37b85509f43190c3624f9b88d63e66227837c826b198c09a4f859c761e849e445e58ab6180c2f24f6b85fa31527b3c1c10b093d96069803285630ac490d4f63851204a49864f5f86ee079c2c24f5ba1be43ac36790e89eb34b6c3d54f578f4e49f494b4f5582520a72776c0651dd93aee34c8eba9e570bf44174f1b82520a82778c1a714813b860948ecd89423a7e96982a092ef00fc4bb4e95818e031411d802d02cd399e33a86e49cc304340994e5d9896180c6284e4b8d3217a47254e4d9d561272725c5571d75234609488d09bbb1a5c6e3c6692489365e2558f2a9b1b01746e34d8381d64a0a6a3c08f22d5311e0788284821703ac085454f8bd2153a1e2c09707891cbe020872e8837019c20d490d8bd224325dac4f31d3d2116077884496df03b49f0488f8392223a095c19702552b260cb8ecc94271be492349e985fe209a4ccc4f51d292106079884087af01941eb42ad81c20ab24c6c0910d420254730926b1cba024c72688711c96501473386550c9a2662081c6a102d600bc96f80d91062065404140d58046034c11d802101a24a54999806b0d9a181c081806f0e72009435080d510621cec21b898d0d3e062404180ed273a0c8a460c6f11181278e2f992fc92871bb44a1404b8096412a4d5c6eb25150b362c882cc935302440498e3a933316442da8944920349fc14e48f98d3a1eda471c1df04a1233e0df820a91830c3c8bc48bb83b617c47294895805a006c0f748918cfa311a447c2bb041d21360df820e8f8b00341c547778cbe0b2a3b6d2cf00f91d9607a80b287eb08fc1fa42cd859a213237ec45503321b7c29d46d98a5e39ba34ac0590265153e1b589988a9b13e452f445f825232da20fc36b06d22b5a1e2c06b01e62ed21d3c0f31bb90e1e2b3803284ab19a412a437d8df218aa195c5a323ed078e0e3877682571134272853a81ff00e4074807a8187007c09540b780ae02b2058d3710715022602883c5010901ce2f7856e80c316440ff403f816e00fc044888f00e60e64460839d073e0cac058806101860e1c03586cd0c51030e2848d8d070e105481c817122190186058839900c23dac20c845e80c30e641ce832b00d61b3431483f107320e74195814b01ce0e7c03586cd01aa0344036806108be44a420f84110d8a455489a8095086e0d04264871f0f8a203c1ec8185030e13148a191590db214ea058c3990296039c1cf803901aa030c0368025002e120422f912906fa15ac2c1911b042e06cc97d87210eca05e40f180b1207d02de044888f00e602dc1ce8894816f02244478073117604640368039073e02dc22f91291a8e446c10b92ff01ce4bec07f871e870f05e481f40ffa63a01b489481b303fe0e1c1549113012203fc37e40b7816e3d7c0368d470c4a0e9c2a68217043644822a6c14b01ce00e4036807b0e3e4c740bc90351f4e410a1d3c179206502de069806d224a052c3129133229e086426485910e3e4c749c19263225a1db488b403f811200fc447807307322244460839d016e0cac2a6854f00d61b345b7432b8d2a38c205bc39d0a92034c068806d119e02dc0a58185030e45348a2912b1a8e0cac18c9137223a0a8c10c83a6919f0e742a4806d00c2039c0a58179119e238c8a69125087a0aa4899910d0992024496a48e380da01847af8409206a410481e843d012a3bc481b48cf8186009400b80af1dc240e2460c089117701cc44ac06b055226aa448c089112201ac447845f112a351c7c24895811201ac4488073096e3e240368f87042a4c9444a48918732223c044845f00e60464069806d004a005c0118039073e44a497f80e706fe24042b5911b042e06cc97d87210eca078c11e9135047e08d4897445f88be0e741cf914a91130e6c80846d589ea121424d4255a57e1b42044c089133a01ca09bc1b31351022625b888f00e622ec09b82550daa10c40a180fd030603bc04488911e191cc6958868e8dab05e40a180fd00d61b547af8f61012a10dc1e88f5a8dab01ac7f3806b2016) (ReplayFast.packedGroup 6 0x42e296dc68525b54fee9d3862aa7f3089c7234fdb85fa3f6c9e4424f844e093a45ac51f1cdd22c645888b51ee54fde11393c7137326e42ef41618e6a058434653f585161bfa9f9c4b705c54fc634e869918bd4fbe1118ba69eab1a047aa50b98bea42e22e9d1d10ba6462a9f0c09d27c14fb635093ec8dff0bf4177458b8e6a020c2c586fea7db4ee448bc48d122d0b9617284eaa7d7152c1f453e9844e0bb2110c27904410586971816104821c8a9f3c0c701b6120431553e5832a48829f1c2271f09386e0168e1aa7c30d3401950b9803a00c485c4da78872369a9efc6f927b33d74130458ba5c6162a5a1cb4301054f561ac83e6a7474e8c75793d384e208329e6c2750c3d479e2288396856b19c415a51e598c20bec5fd4fe79fce47941ce91e6a72b42241f5538d95c62c3422e8aec8d071a0c9dc86609cbb4e3472e5311a72a3edc9889182a78f07649e453c598fe0bf461c53c395f61b5458353c1818e031418f53bf8d0a3d529ddcbf524894ee614993b881a301b406980d0a74f031c064861ea72b4e9c9ca53b9852a00ca9dac44709014ece139820c9f5b019c7d64e5d981a0c0c5d94c4d9cba31329d5cc5d0c06316a941c5eb25054e9e10d82151f8d4e963428491052a19829d1c68505954e761458fd4a7334f2461d53978d0a197c1634a3985f628e29cad1ab26223f729c9c297069d4e46600830317514e3617f82fd1741044608781110cc14e2e247835c9ff34f2417e8ff8a7130a2c1448b98a2bf457c953538783f249d29bfcb0d03f23582068c0d1063e0b1289ac49307d138360ef913487c3493c70683e124a5452e1b49112a28f15dc14d4f8fa2963e3c1cf9146a2d7077c8b5519fa316468c2ec919e8bbb155c2ee537d889e3c5a9bcc6970d3234e29b3c36b26cd4dd62928942a1b7077c86d536f8e661192967d2cf25511e1e3c38252a6db4db427a84f719e14db668e850119f54d9e1b48cb0a6cb0dac1b48ca88e3b143c38e53638ab6177a8cbc6f90665200e2ee880309b9459e34c84f7232d15968b38570870f15941c3536188e24d7e2fb842aa6bb17c42f48b88a6b303c423153578dda1b929aac6ed0dc54d4e3769178a07340e49924e07836e381a9a7c0f1271d1f7633687dca69317c42f48b64a5231bb49485343a5a6127a99fd2cf0f2523f647e881a9e2f027478b4aab83be2aaa99ac63110413f663d387970fea3f62999c5f71d954c962ab85dea193077486451138d32444a3c3c78710494c7e1b486d4a61b077c86352c98f6e155c964530383f2165a97ece2925f7200c2ee52f387a610025acc1d915bd2d5e5ab8b588a9f1a6492a854ea5db048c87652e98c02143c86652dd889a0faa96dc48f0cc14b561e7835f08414b3e94384daa58f048c976879ea57f143c2ee860121994ade34b86991ae54ac622683e8a55b048c3cf529b836a1c143bd821ca52b136c945c50f0dc94a0e24283d306ca117424d84010fc21fda940c50f128549fe93b8688a4c7498c2f985eb16c9498e67785ed16a548962429224a4b70074018837aa1af199486b51738d3245ca92cce490f3a0a6c31c8633248948b62429258a4331a6c34c8d1aa42319b43358bd0a4170a2433682b2a3ff09e419451ef9a86121469348a1807e22828e6c4fb09412fd6334866d0cd62fd20e8c56303a1471e17c86e4a3631a6c34c8d529c9321747245197a5524a1c91243518cca17d41a85193869a0fa28c6d29b05394626032935ca2ff45fc2f585ed16b545fe5c485f31a1d45ee0ec829aa2ef070c0f451738d2e1a6c6aa517183b242fa87ec69b21f92fc6335866d17e145b61a683eca19b1bac8664fcf9f9e18b431c88dca2d7437495351678c664caa8b1d20b24220e748084fbb9f761a3a8a9c1df03ba2a828a7d14f09ee13cc67f514f9a8613f467d45678d06159c330514d83be0774554514589fe13e46a142078cb61944103514388ba150a103c2070b692406144811f120205f28a0c4ff19293436334866b1a1944fe0ec8b08a26f18cc7ea5135a4b60a82899c50509fe33fa897c4ff0a0a33f2896c4ff0a0a34022a5c5f50a9544ae6908b5f11762bc2894c5eb0bd233aa7b3cf6704693e662fa83eb08863e62893c5f906f9449627c84ff1a294486958868a9e8717a47a18906a23b2dfc97490fea23717c43dc5119a2ee208a54bc1df03ba2a5a889d255120d3a060948e80a21f048c24e4f678ac63d9a886c79d243143d622190f48f83205c3e0510780ba0dfa882c66b248943fe301866f0da143f6242923c8fbb0a243ee50f78246393287ac47507d543be281907ca1db4bb42504aab83ba2aaa875c7990fda394a874c2890ce61e52872c4ff1a45437642992b3053618f491650db83ba2a7286cc11f14c1435e34292ac90ab215490d50d58d2e1a9a867c4750aa1433633a86e0a1930a24863d0c70f320a6a863c5570fda15c24e8c60113a1431622b90c38c0218aa860c1df217f0a2414d48cb91961a9a681c7b710162dfa5abc5e916ad152e018801f0a952dfe2ad86030bb92d665bf85f10bde2d625bfcb7f0be6340a5abc5ed0bd62d5a2a5c35b069a152a85cc5850b8a0dea85bc50309fe141467450b580aa02ba859c50519e142a62828ceea14f17a46e350a3891a3af2760c36b1d81426e2f585e91a09424e09488eb208142460e9829aa11f))) (q (ReplayFast.packedGroup 6 0x4a45354eafa7723aba508c11f02522842a3cc6ed28f1537634d869d1885536e79f90f2a203536c88083fb2055536e1ff83f3205128360758a0d289526c609489b085c3199417054d98b6a172aa68d4d11bad535e00f83969c2338446ef54d581261f3aa69d32f1eed53361a694cc9c2305e470854d182f2382aa67c05d070153361f492b107da03640b384e887b70cf41ed549380ae1994a4943db87e6512c2ec87e717c20f6aa65c05b0265524e1a6949280a7014c099544b87e6512aa64c1291405531e33182db1b2953163998462a9873c3421280110715287650e8a1e940b530c5024e91890a3a4426c4b9985fa0bfc5cc54c3834e06945674a05940a06ac4ff54c182a61c0aa5fc11302cd52f65eb8c3b05f63202568ca9715a152ee0a9808aa973014404341f186fe00c40f854b78a06141467651678bd6459a739c1291ce5520609494809323140c28284ff132223ec4d352fb823e3f3a49cc69b0d3a24e297cc28b258d425628484ea85cb0f4c2f592fb09b1033e35080cf0196027404c82e49bdb025c04d86b30d6e099a5fcc245048242ba4e4c30f1a9926866f6909482d310dc0b44955a6e250f248dcbf927911c4648d8710920725544e489a125f2240aa35d24128d552d69cf9424a967123427754b1806200bc14b54af8bf23b2aa56c6990bd614143dc50c98bd24322a55c4ff0a0630caa54c02f09263854a0584e6a94f13fc63b54a58d4a51eaa51c4f90a0630c22e6c69f0b9930f627c84ff1879528627f84f9190524962978924851b0a3408d829ca93f13fc3dc46458b56172a156c645055952760948a20a93717bc2b2515381d603a477141b9836606e414d513f85fa30d25cfc05d173e0dfa5bad153227e2dd231ec63d053552660bc8dd49ba305e46e85497825229a2117c22f28793afe2f88ebe89170cfc2458014a92b02a4134549388220e02a48c4171c1d523e2aa92ca9bc303ac6f051138bd2444aa46c5371b1d522e0948d26a91350645a35487825234ca96bc0f125ad200e2f583d309ee200aa42c28b044e0bcaa41c1dd22bd4c0e33993028f770a2433981f922f6165c3dd8792a42f4f2c90b54818a061e5a1acc35909c620c2421c60110853afe0ef85649d133afc744547f8cc216d438982710586082aa3ec15f105d02d602980b4a8f707742b253bfa77e00caa3cc67d0a721b9238dc3030cda508438d92a6a7ab12349ea542183f25082a3bc06300ca01a47c8545fa8b6086ca2f516b8cd217c48b55475861e02faa39c511111551c635f86c304c951be59a81dd152923f627a84850aae0dac03983d311f951b6181828f05d9367e23a8d9ea09b05e4826504782f205bc82342cd887e0b32a35c18501de1cfa99ac26f0475272e33981f913951b46288921d250e4cd436854698a061ee2828c16f02f2414284bd097203542860b890a0a12f05c484b504d82de4132a33c1dd03b22c8aa32c9df03be23faa2dc03b28b5518e10c876aa8c3073411a545fa64209faa2ec59f0cc1516e10d807a8c0f040c3035193806e01f2221c443232551660518a1aa8af0a3c177540b832e059a842d08528163dc2a2ac7a105dd4b5e96b8c46a72700c40179392a5b3024c11f92d8a8a7071c135820a8027003400986c8a8a3514464b81a7148d51460d581a514fd51260328067056d131e2fc84c6972f0adca248065172d513e283852109d1437613982108acb43743178564a1bb4374345544d8a063932993c0e9264e01faa25c42f08c507c602e81f0a8930acc15b818f275150662ab87ed101650642b8519785ea465aa23c05d27c151166b485ef1a1d4ff603193fca88716ac6c0544183223dda2c6c0f700d606642c6543f813609ac06e543d886e0d041c5543b83220502a1cc0f508861034057801f07cd42160a58149210950de18782dea86b17e4932528b85f24a2aa19c0e900fd50c615182dea85f13ec726542d85f65092430c43f03662182a15c129252d50a6144941ca84b0a2c1775421851e0aca9f8c1571059274e0d388b2939b123429784b092fb140c250493d8d3a0a2c3ca48d391a624f44e9803f0b9225f24e5c28f05f60aca49ec03f12fa17144e593f1139a19ac345885325664d1c49e5419a64a074c9e553f1807e16fc4be518783a608548c3534ba75e01f27cac1451f29369e2878da68bbb17a42ee53258bd24c921a8c69f06a1449628191249ebf17fc7af49078bd2241a1e2c19907891cbe072872e916b141c45a4f3b8d2e4fc218ec6a11e760c7493580829dd3019c77447cf80ca4d2a212c0650f9d108e21286bf084521862c8886100c137861d0803d00f91dae3b58725000b01ec00281fe9b0705246c1839f24ba04f400880031bc126b62a189ad25392fc65e99421096a2fdca12941917ba22dc9ba8bf09ccb1bbc73254198dde141ca0c542780b649cc096461d8cf6187437154258c4a21caa11c12910c5508625b8a26a83f0a2ca0ec11f11b939ae30b8e6a87c70f8c27345298a52363aa0dc31306220372a0cc5210aa1505e2888826a82b014438a5413812e027421454118132027427653bfa7724efaa07c65f1d5d43f627a90fca81b31ac3018c6c9ecb03347b2540b829605147c45409890a127a50ec2fd1439501e0cc831ea80b110c2405403841a0b12a00c615047547968f28ca4a7ff0fac04150b98ac6) (q (ReplayFast.packedGroup 6 0xcd689f9018837716ac80d4009a0264bc47a8800907320cd481580ef1b66409c0dd901b02fe036406284331b96050c7a380852032007c1cb85870eda52ea6e5d015066a40ac2198009073203bc6d990270376406ca85819520460aac6e585871db240a404a8eecaa17405c19a902b086603bc44952f180120e6419a902b01de36cc81381bb203603641d090251b02129c2c3902d202a53dca7c82031126408c0ca901680130cd481580090866404e8168db3076f129c8134009866a40ac077817f202600247a892f1204606540cc90151e1e40b41db93a90e961f4c42243b78eda0cd481580ef1b66409c0dd901b02fe03140a183b71e8e4064a5dc137203d4bc619a902b01de404c80a8dcb8376406c19a902b01de080a3b6c335205603bc0dd901b0122405c0ca90150406408a004c335205603bc0dd901b25e202440008009202e065480a902302921db46e552f1866a40ac07781bb2036019c0bf94f926ee4ebc03e80031e1a4052809c5871b66409c19a902b0376406c033817f01b2404c1cb8ed9069640a404a8f3f02b9404e6d983b5204d36ce6d990149dd30e6c5ed4db3866a40ac21880ef1b063d4406283cd2976408219ad01f01da36cc7a883cb018a0cd40a1808a866b36cc7a883cb0376406c19a902d29ee3ba40488009202e065480a90232a2e0aac8094335a02a065c80b8199204606ec80d82ab066a404e9789012a9ef10f4a859026a02706ec80d8db31ea21d3480c94f720253ba60dd901b00ce05fc9b4925d202a06ec80d95171e1e06547749022aa2f05fc9d44f75a98240826d9cdb32046065480a8f0f1eea544e92e813c9eeb36cc8118199205a53e480a81951e1e039c7ba9513204e542c80b80910376406c033817f26d1542e2208439205e542c81455139b66408c0ca901701220664816901529f206ec80d817f087a3eb480f4f7587320ef4812803d0eda3dd2a85c353065536ce80a94f90376406c6d993bd8432407a6d9c1bb203605fc9de80e9203d0b9e0e6823a838f03a4a2d41bb838e0314a918db3037640bc80a82e72a26409a173c0d705ce37962d5820c837706ec062801d038e4ac498d41c7a02a3d44a8b80e70292379481781bb037e071c80c901d007601ec38f8727265e1e3ca85951b2045542e0bf95249bcb3d440a495052a1600ec6f29018aa170524a8b950b01ce05fca8c807b001204eaa8cd4f900c6545c0bf80e7267936ce06b820b018a36caa8bd0152a32547c7a881492a2d546606280d704160074a8c8143263653e47a8551981ae08442d580d704221694a8c5525a75206547875519a04e035c105801d018a545c0439453203a024c0bf902f087e0e64a8c551faa3e03142d285ab205e409ca89952382864a62a89c2a32a265486076901eaa3f031406b820d1b6700746d9551d887e40ba0ddc0d70375546e1fa901eaa170a8ca29901d0126035c10581bf20320074108817f018a542c04382e70732409c21f9519a98603bc1e5902aaa173d44425843f2a15545e7a88de52a2b406410d901eaa2705fc21f84251dda024ca88c00d203a0e4c2c3922a9bcb3d4407380d7037e474c90790270b0e1694817843f1bca3c24812550fa8b64062a86d45301264072a85c5ab204d542600e820c84031894815413f840204fa933d02f086a03c42c3901500ca063c101901b04d6407490a87cd0c1e1b3ca804203831e0194155886726ee4d349db800f0405219e004800b10cd0fbe078827104da406c80e94e729d240649c1926707dd1b2604981b7026e1b2480c821904863d42a83d02f2a0b10fc2209503a04e5406253902c9533097c11f821b153153fe19386d703e60a8c1829015202e05243e780fb02cd53f611f8280a9f707240e58db71b6a28e2a7cc1492029236e11f88db28bd07d621981f483ff003c0ff54f7842a407a77bc3b90b563bdc1cb54f5830a203aa79c167202d4e160499376869f01b46db8db528b601ec80c8035037e00f4019834f2049255678a80ef00d210bc04a89551f264dda78ac39b204a01441cc8efba5621c52044c43100d203c40648455089e40b48148095030e4ddc9b8943d073640949588088907b407c10d80f124560a043c5c23f20390b9e17380c9077200c42d58396846710f4119902c81d703ac03f43ef847e0fba3bfd4e7203603c441e93710f9a10fc03483010b0e48ac907901d04e248548118391831e4052180c39f087e0e42141c5d901263bec11f877f270a1f7c3c58c991e2a0c0414154f1919e4062a77c15305b153b615e90209f3b024c7ce54eb9dca405aa74c215043240647a894e70e9a40aaa73c2cd1ea244fe89f9020a563054c81042cd81e208641cf82cc888710242214233886e10c4814902b013a16320d8c0670d924e3c0d881b7047a08cc80e525387e20fa23ecc43124a620f43ec93710fca0e349ac833907e24ac2929c0f10862183c3639253071a4dc43f484670a7a04aca7352538672494c27294e78302405aa72c21b2031538e2c8833b087e0e4aa6eceb3284944fe0a9870c875b0eb419547698dda037473587691b1d413634c94dc927f413449f4f6b9ed6326a62bd13f18f1301e5f78c9d05f6315a5d7d4e3175e0c0c60354e385fe0bf45cd4a398956129433044af895a12bc3894a29943a28e45234a1d943a28a28f2ce5d23c953860948c7ea9bf) (ReplayFast.packedGroup 6 0x407c0768013001253b40dd902105820aec80a834f1b9604ea0ddd023203a026480b82e9118506c67a7901682cb0d2c1d641638b5653ec10640619ea2058c030901e82c705940098029003200ac04e9029086e409c2d183b124a10186030800900da058c80d41659ea2407c030842d001203740b2901b0362408c1ca8f0f1c5e0a8c1938f5100c202f421680091b6e36d429d81bb0d0a123480b93db0e261d240f983050b650e5681183271ea201840a480b9119e40642d2945f0e8e1e2a0ddcdb71b6a06ea0d8cf5102ca06c480d41bb825640a421b90270b6212bc10641b180121b7c03094ed06450596030800902c720ec46c82a31602408a030c27304ea406c46c9022802700bc0d8902700c2405c009842d087a10dc816902909ca20c2009d01501f60084013800902ca40b40b18013205e06ec22a80dd072a40ac07b901f1ea205241e8439582c606ec0b2902d072a06c4813901501f6006c0c18d831e1a2e947a84013a03e06c48138449203616440b2902d02c60e5480a94e90306004a0b1c449203606c4813901502c654841ef902f0b22080c811826d203e4074a7483ef270640ac3b79241241a538c814923920490f7e224901b202a03ec13a826f204640740c782ab0d95058e224901b02ca40b40309017202a03ec2729029012a54841ef902f04ea408c0c7816287bf5484030901702ca40b42729029098a112480d81b1204e40542c8820307be408c2ec826d203911262248061202e04540898f148893112480f80ed202a09c4811818f04d64074049913e8893018480b8115005e006c0108027005a36dc6da820b041a167c34143958042009c00480df01de0374223902a84973b9471286f1124105960d8902701f64054125943b0e9649049a88165203606440329521269a4e14a88424b82ca406c15181b10a1e018480b8115005a1f5c107416582ca407a0ddc02d012616ca0b2d015032203ec00d80ed02ca3d44125902f03762e9478641bb805a06ea125c0ed202a06440d8902704671644a74801282cb03b480a81910362409c01682190026164481781650377024c99a901c82cb40540c880fb02923c32009ce2300260e4a030c061205e40540c480910362409c032901f01da08cc39f924102ca113c224902920560d042b3838a82cb407c07690150312024403282330e7e1f6c0b2901b03760aac81182a3072a01848178009160240b41919015031200bc363851d098a13547a34233a02a059480d81bb0556408c151901f072a018481781b1204e002421e8b01205906ee80f839502ca406c0d89027202a092c81181bb046620ec7a841bba03e03b40dd424b872a03b40b2901b202a092c0d89027202a00840138009085a10c406e902b01ee23647a8439581da01848178165203640540c481b1204e03ec01780db04ea09bc811901d05560ba43a7901303750186a9081b1204e10fc0b2901b0b2240540c4809100ca1b5c39f92eb2482407ca74806082cb54840ab8165072a00b47d981ba872b06c4813802d087e40bc139875104250596016816504e253b41054165aa42161c81185a502ca06c4813902f087e06ee80a8091031203ec9a641658362409c817843f202a0624048806501f600bc01682a3203e03b4105945319321cfc06d901d262e49041748165098a20c48148341072506c680a81830ed6406c80f80ed037611442c383951ea208647ce901d202a176c1559023054606c47cb8091064a53aa7cbc0ed03620a140058f970f191dae2d58450872b11441ca801b1df506ee3b581bb20451dae22885db202a0aac80d85b12a0d06ee0dd8f51085a008401380090ed6037413a95068ed703dc253902b086640b20ddd0150ed605240dd476b88a216ac9de901a837702e405e84510b0e405407d93a924ba1dac0dd5007a0463c4c80e4451805e11441da839688a3405407d801b019210b4228844b088a40b4814902b032202540778f0d02860ed404281491ea1176e80a80fb200e10b4228844b088a40b4814902b032202542ed500780360ed496c902b25e2401c7a852f1a03e00bc1da8491072e405407d84a7205a06440a0925d029203b42c390151b6e36d4a31901b0b5e16c4089902f202e110444952d9aa0203bc01783b5072e161c248901501f636dc6da819108664d340488867202e406c08985aea27f03ec016934d1f670a8c1074751852a3eca3a7c75103e61df43a793b7036e0aac27081fd04f20c12809c165086e13147a3c8312051018698080608b6708ec80e45af8b5e16cc3304f159b6a36dc340945c8acf0e7c78a8f50840f0a4c10385669e1f1b1c0c182a301be407c139814920420af4811832706121ed42d293af241e543a6e5c0fb02ce3c3a6d9d01b0b4a48aa3b6c43526ed146610c9432866b48fc262851883eb03bc03383cd1746409419a839b205a23240fa46dba03606cc81380610ede4bac920843f0b22019c1c9800d1eea40ac0778f930dad0d661cd9372866b407c2c38335227e406410a90212036054c0458715018e542219acf93066a161c4aa9029086203bc034806b1b6e36d46d9876d203a0d6481785912456406a1acc0c7089a4e9c1ac86db05cd36ce226809d086203bc034800901ba36cc80d8591205e30241379023203a0c9c96c4db3801250fc80e8093047e4d3a3b6c093047e4e3a212c4250715)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac812834b02c63b648fb8397205240bc06d85d925ae08c4306832505fa29c4811416383e63d4480f800720360864085902b275e03ac81280350756409a075c03d074203aa085cf93021640a404a8035204e1114044806f203e001c80d81f31ea20864076800903763e740b190068377407c003901b01da042c814809503e63d440318089006a409c10c85872476409401e830482c7022480f8007203607cc7a8821901da0e5442f410b806a409c0858587000e407c0b190230112406c07682032029058e01a9027088a0224037901f000e406c07680091e2640741d88ed90b0e1b2409dc4a7202a0644816410b87623b62044c035204e01bc0049505205e02248168433087240ac81483af1e0e185476c4089876e00d680a8183203e001c80d80ed006a40bc21f8232806b08041c2901f000e406c0f98f51043203b400482cd01120e7c218902f006a407404d826f01ba405408588810161042e0c7813b204500d6003901b03e63d4480f8219059a40bc1c28089006a408c0859015027709d40048189202e026415480dc8217001c80d8093086207cc7a8839f203e086407680b180c62caa01ac0072036024c21881f31ea20e7c80f821901da018c1c88b2a800f407c07681f31ea2018c003827304d609c4817901d2046024c085902b086a00d4813839f02c640640df877f0162161c307860b0d9e176481690291e121f641ac9024816307cc7a8901f01da001c135901d04e2408c085902b006a409c1cf8163203204ec4264035806a042c815800704d64074139902f01b6407c07681f31ea2510c2d590251db20b048144035800e09cc817901f021640ac135901d012609c481180cd01da07cc7a8839902c640640588399086a03b40f98f51040a06fc03681f31ea2004c01a803d006640941b881ee8163407c1da9027064e40940f98f51000e09cc8178399021640ac21a80630676405405881ba82170f1c08541638076086c03f87270f1e53f2085c00704d64074139902f203e36dc6da810b204e16ac6cd8ed906ae40a42ec8163109a4b6c447902082c740740f98f512032097c10d81628217042c141844320510a0e003826b203a09cc817810b087e09c4811901f01da07cc7a8806306020a0c80c432783e63d4410d9019060306fc784410b83e63d44812839d0216001c135901d203e0c044268a9920310c060f98f51000e09ac80e82710276408a102c39127f9042e0038273205e10fc135901d012609c4811901f01da07cc7a88587040a0c048148443204a00f419d839d021637f2180d02f203a024c0f98f510bb20d040858ae1073a4094784901904be058e11f8aa68217161c21f80ed03e63d44031821b20323c24812839d071a4dc41c89376800f01b480f80ed03e63d440318009000e40ac7839029012a058c813810b086e0d0410d90192042483c3d48587204640540c7869082c7001c815806d0012111406e802b0b560ec46cd410b800e40ac0368009021640b4223943f01ba4074312834e8217001c815901f0c4a40bc0c38341086e025407681f31ea2018c9bb9371072603b40f98f5100c6387c38f8587241e4064a7c945a800f407c0f98f51001236dc6da8163204e10c41dc85870b4a16a42cf902f0602001c10d901920421dfc3d488cf0c1e408c15d90150d9e19840c7902d021640a422684e31e2d001e07681f31ea20c9c01a8007007a00ec41a902520321f442c181bf0f1e38cc0f6430183e63d4438f930b06010ee60b19027203e07cc7a8920f203200ec10d83270e4e1e3c41e43ada0460e561559014869f40bc2ec88e0866b00f41d08a0c864f0e7c0754305a9f24cf2160c43b07420f6a117c22f00fd092e03780dd00560e5a0fac713041907ce0f9902f03ea409c1dc832b003e3bea0fac1f3205e407c7ba902b01de40540c1806508620f341258143282a1c34812901907360c149bb937105820c9c80d821503e90c1604988c9203a08546d9424ba02a3dd481580ef079a10c40c183050496530a182d0151eea40ac218818301de0f34006842504970e6c81292b1282907ce80f824b204e3dd48158305203653a40f9424b9eea40ac21a860101de40540c183b920420d3c80d833501260254048901d2052405c76c858710ce080c81184a70546092a19ad5011eea40ac0778435202a01940c1873f0fb640841dc853f20a60fc41ca833520510e567ba902b1e7e054ca0a434f9b6e36d42d58ef7111e53ec1ab92db041d0c169588304864f10c41cd893a860b0f344aa90290862022c5d187150582407c0649025003e4dc41cd87e924a64d620f9d02703e6406ca7386db203107ce1e681f30f1a4dc495882c18862022c5d18715018e409400e839b067608342c3838c83e7311c5b783252046408415e94ee8113409c80d81f32032022481782cd0db63d420f9c06901de10b4a73902f089e1154814902d012a0d042b381f28113113c8148455205a159c04a80ef085a02247a8803b030e4ff20f9c187260d06ee077827104d609cc811901d205e063c049876c8277407c111809329f23e4c07382a300da018c00980090276086c80c94ff037e10b40dd830500fa07cc812805d05810c16216806d002600d401e902505834f84a219029086e409a0ddc327037507ce1cc839d29ee540a0ddc01300121c7c3d9830529e504eea7c8f930546) (q (ReplayFast.packedGroup 6 0x17dc7cd458f8b1e3dda3bbc05925491b3e0ca8f128ca319443bb419383261b3c5d54921a35e47ea470c2710421236e0d381ab1485236627e836b1d110eae24287c921fa20141d584d8919f19cca1048c98b6e226a461c611118122fe2998d8e911f17e42b38268910f142c2e6488189f2057c96748698aaa4c0a433c6652659217e17d883d82de515a41ac5550bde495444347db82ae22d23ecc6f70a16433a3ebc0a907c11f4617a87cf8df20cba3d9c12912f907c602e81f08f530de41bf8057249d1e2e2b8904f0e7d1e1e28485fb07ca0dcc2144785811e018c0708f828eff156c30185968edf04a4640476d9b7e13aa3b5d33504bd1d3e04992aa8e97016c1bf4749a9620d5239fc28b053d0b2633c82d311820c3c2de82c9058a0a4c9d946db85920b2c13881f48daf448c0a48fc68d9709c410946c986062ce2348c1dd0c3518f6297850911e5118e21884628c371edc35387ed0f3a18f42b8460d90ea4acc3e188630bb705bc37f45b398fe12f451e4591a8f62ae22b3c1eb03de17e499c451d87860de228acea32849138e27e914289c310c46c144af8516451a250c5e9229511463328f5f27d91126a0d94791cd5110e2d290dc883f186c37043f98cd64e6a198c6f1066107ce22681f287bf059c0b5819709cd001e21d800687b70f6c1ef8ae887eb016c061837e87df027c12085d287bf488c1ed836515bd0f6e20f9222877304a408f8a64876f140c77043b1885614244188422875b252437243ab87e60fe4434439588723c9a0b4c09502d10e460db8c8909c10e363d386350add0dc62f785eb1ad50d663189244869f19f49aa433d8b6a180412a43279cba2fea182ccfb0be62dca102c1dd040a0a82180cfdd23ba0e848eb42cd805a006c0f642c1809e1c52155c7870ae10a0e0cc86dc846717dc37b9228846317a496442038d6a10aa0ddc20b040619ac69f86dd04162bf4105866b1a7e08cc11885e70cda082c5ec8203062e0c544de88d30376199c2f78cf50dda4a343b44233841619ac69f947b046316dc69e420b840606ec4394205a09e15ca0ddc1bb040719a43358d511aaa16dc3348d4b0cd22c1c2f4863303ba431a0ddc611037508062ff825f04d21b0c7ef842683ff10ac21381f3869a20c20f1c62d213906ee3358d3f0cd631046a682f91a3218cc31885030d1e214c3e187f305de05bc24e41b1876a16ac76c4189832e48820b1c08f04824e3a09dd3ed05b5042e2818129132e1282075c5fd0b0902f60e291708177089ca3640898a0613fc6934061828604bc4584035882245b2009c0ed26ed003e50e8a2905fe0c0c515400b809a3612004c0ef1af9001e19e8f1e8007000c80f81f31ea20864007901a8007002c0f9800701f2004c8148035204e40547a880092036000c38f932f263a11f476c858703fe04f2009d01503e610ec21c80128007002480d901503e63d440a4800701f2407c0058035204e037c03d80890006409491d85872a26518a004c061000e031ca78901503e63d440a4901f00c2001c06f80c70012516c393878f017640741fa88db204502ee393878f203e001c06f8281047a078a007d01f001607cc7a8800f29c9018600582a300c2406c80a81f31ea220ec80f4061854602f480a800701be07cc7a8800f2032407c0a4926f28b500d680a81f3086210fc21e902b002740bc030902c801f06fc00380c7041a474c2d2951d204d002e005800f2036004ca7681f31ea24af4a8a4013a02a07cc7a88149006a40540c490170016004c7a740358016003c80d8035202a001c06f81f31ea2018c99e800300761f3c80c82a302c500d600980910361003e80a81f31ea20524007800701be407c01a83250a2a003c00380df03e63d4403d8f93000202ea01ac00f0016405401a81830177407c80a81f31f5a3d4201ad015000e037c0f98f510126024405d901d202e2d44968400f83e64ef47a8400ba03e00d40f98f510016086c10c810b203206fc80d400b800e037c0f98f5100c64054811818f00164ddc9db935101d6406c155813b001e41aa075c03503e63d44075803b2032058e0df8007018e082a075d0152046063c0f98f5100c6001c06f800b060902260f98f51007a03aa005c0352046405400380c701260004005901d011240640e0810b01d61c7c98e813b119e406a09dc2ab03f9042e00380c703e63d4410c820b203503ae00380df03e63d44a7c807a811300d480a902303e63d4410d808920360aac45f4089aa1a00d681180350122405c009800902cd00d61519015031e001c06f81f31ea2018c9bb9351202a07cc7a8801300121e14a794007800e00d409d9026800f042c8158089006a409c037901f000e406c0f98f51043203b400481bb203a058c812803d074203ac9fe871f012a002c98e902903fa112c78983ac82c706ec80e809b021640ac0448035204e01bc80f81f31ea203b403180090696058c9bb80952052112c78980dd204609bc9338035204e0254814844b1b01058e0dd901d0136042c8158035204e01bc80f800902c608041cb8f1301ba408c13792668403407c003901b01da07cc7a88063011200d4813844b2052025410c938f047a036c0dd901d1b6e36d425284ab28c106ee085902b011200d4813901f000e406c0f98f51043203b40318009012606dc7ce921526ee161c3be87cd275e) (ReplayFast.packedGroup 6 0xad4012825d0a3e143c2469411206a11442af85af8b5e183443194e10f4704a40d58d268c1b313c2edc1ab181916be3c9921d0b5e06ac64f8ca121fe32922d7cd611ac643fc6b2425d8a3e2f5c1ad85af0f450096007848d0d861af40188025005e007c2b083df27c2097448b45af8a3e143c2d7855f1a1a1a24428921d11ee06ac68045af8a3e245c143868f0c1a214c0e992b30f861fcc2c2829d0bb60d7c3d98cf281a30ad428f85c309861b0c298800f01721a1424682f50d7a1abc06885af297e0a4c14a924904ba532c9f0805102a91e8e8778c228f0f43bc679425d8cba0ad428f800f09c61234361941105ea1af435786b70d8216140e9825d03ce4ee43c3860da07e2f5a2d7d0d70db50ad615a848d0d86003c75e8685076a23221add0ef18dd0ad61ad800f091a1b0c2738ebd056a06c416245ad8d1e214c95987c3053a0a6c38b85db03ba2c621d1d3d127e90d6e15a848d0d86139c0078e6f1d7a0d4c037815701721a14a0882f520d20d6c25e88f30b5a0a1c9dc94bf0156035c32983a304be17a40e9829b0f3a21743478d7318ba3cac65043a3801e12343618ebd09ce41a4037835328221a1415a835b11e616b49dc80ab050e05440a984b7097a02e417a8d5507460d7c02f81d305361e7442e85af035632748af8c9a8b5f1a3c6ad45ad8d7a1abc2d782ce87470bd4007848d0d8639bc1ad84bd096e12ec75e80b902ae35541c285ad0d1e214c42c885125661f0c3ea921d053a509422f8dfd05fa0e8c6db853f1ab916b60858d2c8b1f43bc579435b8d2638ba194cc571a5d0ad6007848d0d8639bc75e84e70d7a1abc0ca94bf076a211a157c76f254e538205cc685091a1b0c35e86b70a5e249436c86e51b3e0c5c273844f06b6059c75e802d1b2e16b42e28568801f0bd436186b7001e14bc6df86d8801f1a9417a800f055e02e417d82fd297a04a47268327097a12d4a2840b9847a0bd4271800f05160abc18d86c3098a1adc194853d116a370c28f84b5096e15440ab82dd025e5094666913923da437c3d594df0306163c0bc8b8b017241d495382b5081a2f1a194c2af05ea003c1948e330c1a2f3450f81a51a4e12f4530460d83560aba194c2af05ea1a941949451097a04a40d58e4d1ac90ca615782f5001e1b0c0d5860c856b1f0c3df87ab0f4649f485f82b524ea0a741948f77042a36ba306c28b0d4a1314512860d0a1e061c7378157285a1eac3d8927d0f4621f414e82b520060514220858e944b04a40d28e4d144a12f45f24a1f8ce20c0c36192c10d12143c4298e6f0f864fc2157c2f5001e1a9424686c3143e0abc83e8ba8943f3a9c17a8ee51766287c25a81a717593b9617a800f1dca3bdc25a8ca51cba3ba277bc6c31dca39bc0ab8ea705ea003c18d945105ea0c0c338882d0f6221f43698601025e0b646668ca31eb53b96753812f05ea003c18d851f05b251441818ccd21be328e0948a3c993b32742f48ca299273eac6494ea785ea003c14584bd1dca32945d994e11cba3ba42878ea69dd30bd4a708bb305161b0c73781571eb2515a772c2f5001e1b0c24682af1b0743bc5d442af8cda1a241a2885310a21dbc3e1921d060620b46c18826801f1a940078c0f171e30043388129055e12f47268c0c855f0a24515941d181a12d40d38c04801f1a9415786a5001e12f44f481291c9a2e660d58c4e909330ec8778c60801f04bc77088490636437ca28800f035a2e62157c31b096a12dc16e82af172a2e847708e4c855f04bc1448ee1210e437c15782ff11ba3182770c129023e28c24f4c1ab18651836147860d13d13a9e8c688269d4750ac61a4e63891a341c29789251cc6367a748c5af05953a267458871058938be17a82e29b7f19f437283ad832a0eb2666d0df028a44e25ebcc73035633fa46dc8db1926069453d44e3999a170c7178ccd0bd62f5c6df84e30d4a41f2271c5b705ea1b0c35b86c10d1e214c428885b25661f0c94f880d186e0fc424693c903a6138c2c2852f124a398e5a084e69b7f17ac69b85eb18ba38bc2f58dbf19c12f5e71783f1091a1b0c93994cd07bd138e43184e30bb62bec69a89cb023e2f5c53588f30a3e38ce0d58d288bb70a2c2ed44e39596318c63d8c81023e1c6c51e8ba911e6143c28f84e318ed38be2e28ccc9c474b4c14f4e1f876a12c26cfc48d0a5e1b6433e86e5207a0654a5f4ccd8bde333425b89a50d4a12d425985eb1b3e39346954d9f9a5a31546df8cd8999b17bc2f58ccd1b3d37f60948c78999b17bc17a84bd0972372c66681ab1891372e7788c8e999b06ac6908ccd1b7f0d940854db791ee301e8778d2e975f2ebc6034db59ab606ac64d4db3a1de33626cfcd691b0b43bc6954d8382ae3a9a6bed0690961355661a90ef18a9194e329864b0cb2197c17344ed8a6e3cba1efc3df09d93546089816a8eff19bc3bf4d3f83064f6a644c4f51d210f961f294a8849f17b41274c47886a4d625fdc5031cc5223621b888c975710c4774420b8a7a082a005c14f0015058698a8160974b17dc6cf4b5181c2464a595c5f9141911de2858476960319f4a464ae181ea524254cc5f927bd29c62fc826894cb17a4863454f8bde153a514c5032125234628188d0943b17b498648e38be2238a48bc6a1122d283617a826892fb17a481c495589ea4a0a4a4c4f5245911de37d84769277))) (q (ReplayFast.packedGroup 6 0x1fec0ce81a3250e1d6c3ce84df09b62fec39f843907fa3e02020c6c70d2e19a40bd8a3f113e28f451584f502be1214094849d1d1a1fc43fd921d250e1d6c3ce84df09b6489c5fd873f0a2e0ff402080e381c6134a0bdc11f06360d1435280b99c9a3002007c2f5001e0d2416e817b01720c6e18d844b0a0628f46008c7f023e1ef2225c6970f4e49f46ee844a8637320436c8a470a064bea0bdc4b702f50b760bd84b7116a055c17a80b905ba0c6c08f94df07463b8218dc2dd02f612dc17a80b9001e22d40ab81a51f9e140c53583a314610b761a486c302f612dc25988b50a3e0bd405c800f091a1b6416e86851d7a226c171831a880f047ca4b431b825e101ca5f80c5032a0b142d88f5b011622c4a4b42dd825e0c6c16e8e5d21be3334a4b43278d3a3cda0bdc17b0d0a1a04333834905ea003c2ed80b908a21a5c05c86c309fe4aa49cf860d10ae143c737815727760c9a306c697277639722edc17b0d0a0bd41a4800f01721a0422886972712176ca408c328bb705ec342938905ea0d2400780b90d02114434b948102f61a1417a8349001e02e434084511a4e348c5e6871b15e111462288c511a524e2434e948088a31b64228869d1091114627f93ba82f70d2417a80b9001e05ec36c80b90bb631442288d288bb7212434e8e81035632021d6c11f29bd05ee0bd83ad0d8612342ed84e88897112c60645db85ea003c1a4850f0d2e022430685db05fa215c31881ab20e6349a2edc69701121e9c93e844a875b0eb417a800f004a37721d6c6c3091a05ec274850f1d9252ac0078ddc82f7003c0ab83ad0a1e05ec2ed8ddd05ea13fc2818c77295623dc48f93f48f7f13fc2818d288bb70d2417a80b9109205ec17a80b9108e0bd405c800f0d3a0a2ca408e3282f70d2417a80b90942055c1a482f5001e18340bd8c9509fe0a2c2ed417b85fa1a5ca1287ab0f6249f4353817b10c5112ea708862875b055c1a482f50172003c1d684bb0896022436c86970bb60a2c3df8c388db3318469d84518d3a0ad2225c3ad09760bd40ab80b9001e26b4a2843ad875a123436184e709620d4c225806f02ae0bd4007889b0b3a1b6422889ad9bba52ac1d18024919313fc613445186920bd405c884905ea02e4007848d0d86504434e909d225a1144603947b09fe2c3a36cc2f50d7a1234357884f01720a1c0ab8349001e1b642ed84a08db30d2404445db8d2e4aa49cf87972902047c2d993f5187112866b281ab1949029607180a4880f1af43578e90875b055c17a8349001e02e479d83ad080e12846288c9717ce50b4942921a89433774a5583a3143e2eb2203cc4f056a349a1d6c0b909fe4aa43d3939f17161a3c193c3ad17420c9ca1243ad8bb620b4a168ca481731b0c35b852f0db219f405c434985ea1b0c35b8677096a0d2429786d901731b9405c83ac86930bd400784a111920d2417a89e918010d2646494ab06922ffc6078c050d2e101c2e48bfc869323241a4812929563f621a4c69706911176638836518cd101e1b2845d1d8605e420348c9897a0a2c34e94811192047c479ca3d03562982464c28b0f2e009427f87d5834a29823dfcee11fb114c601282fd2955128617a800f094114b632e86da894312d425e812f0d261b0c2e48677091a1af435785c30b7a14b444d88b10a1e14c42d79249079e1efc0128a41147628f42508a428f7f06ac53f8a79223a29ea2d7d4bf24f6059a271c28b03ba299215ac503025249a2012c503294d003e01285c9056a147c287800f0172138c17a85af17ae1efc87781ab18dd1efe6388c271d921e1a116c5cf045916be01284710b5e0ad4287800f01721adc36087bf0bd21f5486182548fab43bc69c47bf8b8a11c428786b70d82430c12a8c068b5f009415a851f0a1e003c05c82f50b7e16ba341c355109d16b669085e91a4904ee53185e914cd04e607284d2804b04ec01282b50a3e0bd409c84bd1b6a17a469b8ce118ba09761b4810a8273097401282b50a62147c287800f01721a1424684c30a5a04e417a812f0d860f9435294110d7a1abc36086930b7a22c436d94bf277202ac744825f00ba10ac22b86250b5a17a44d28a81150e180c84745ad94f62a2454793290cde26b2296c6c30d820cf692b94150e0610aa12ec13b004a0ad428f800f01721a14271848d05ea2f5c25e85bd025e0bd435e86af0d261b6c149825d011622c452d85e914b1097606393c1280504ee09d802504131a1c2e5413b804a1b0c15a850f001e02e434284e305ea1af435b82090276197412e92c105f2167c167425d993a301c2f485ad0516317a104c68706b608247648e630bd23442104cd550bd230aa09dc2b5094e14c4296850f001e1a1424686c328221adc360813b04aa0cf4300806d04124a3406e413b8d860f9417a8687056a147c2618531001e02e424694110d7a1abc068803f02761a0c74480ab04be0164027815482771b0c1f2800f0d7a245c15a84a70a6214b4246941105ea054c15d8ffd0c2a189409d80dd015603e2068d0ef197d009615a84a70d86147c287800f01721a1427186a5091a504417a86bd0d5e1b042e180d1004a09743df87d521ae157c15d8451067a40da3eac7d5108e095483e887d98f6180c63e4847a1de32023eac7d5035643bc69447d5a582095417e81ab18991efe36086bd0d860bd4271800f0172) (q (ReplayFast.packedGroup 6 0x1ac0aa88b11141116e03588bd08b6055245ec5c91142226644c88bc918b1bdc23d862a913f255c2df8965113e25b42e288c512c60fe41458926913f17244ab488d8cd619b4559488b84da194a43dd4010b9521b683f829d0c7218fc7df48578fde4c0a15bc86d056d212618b947888931124a0d834e908f241c410ced10bb91ff63fe89a0902705c40b780029013003c13048018bb2476a3fec17902de41123fdc23f20b91f560078268884b0c64800832283df013c0f78087018e483c0df9380801b530c00684248f9702448c4460f886a183a3dad245255218c494384db035606ea3d1d2db277d07be02781bf0b8a07ba249c6a10cc2125424980328f43063ca6a477b809e07ba39fc6952996161238dc41d1c1d1c1602a81ee8da311fc31545d58a0604a446545d1889e0fa22b9c55503ba15ca2e3d21b243e400a28bc503216513765fc8002861300e4073814b00f50abe83f829c845b22343e5943c816f109c05b8420835306a468285f3170106a62f885ef16b502e69ae8b810bda35a2052c1dd21d64d1a020c50f246d003e02080b9001e02940d4822d189e45146938d4302be1adc094942306121e4c5f29287273e1a14157445d8cde144494e40a5814a08b60d581a8814b003c020822d224a06a411e80a5097a069453640a5814a30cc6258129158211742e18c4888bb155410283690b92305a052c0a5097a1f52052c15f090a04a4a11819f0f261e6c943939f0eb21fe471484db27ea2fec24f843907f6010c052851b10121caa0d4c22d0172010400782f50d861b04a5081a9180a320c64a8c9102be31dc09484dd191e171ca118129090a1e4c3cd92870eb21fe47148bfb093e0f3c04f835f0852117226ec555159e077439f87990fda17242b9836918cd06a600782f5045a02e40d48c8b190e300c63a812909ba3214566855503ba1cfc3cc87ed0b9215cc1b48c6489bb06a400782f50172170c64541a985ea02e40d481a70b6506a617a800f017206a40a184bd0a2e30320d4c4870ff61e7409488630351121e094879e88b34b4c3cf444b8b86269208ac16b25be045401780d9072e12c20ffc6c30d8207fa1ebc7c30ffe0bbc31f88208747065c96f422d85ea02e42de822d181a003c645815f008232548a283d7194a0e8c17a8c0d0d3a391c3e492a9100a1b445da85d919410f5e17a80b90b7a08b4606800f1916057c145869d008245141d192a9273e220c17743a3994217a42db8c9a86134a5c3d0942c845b08b402080b9001e16f48a2868117321adc4318793250e4e7c157815f0356350a157d42527ea06ac17c8d651a8647bc94a422d808202e42de87a2823719f41a584ed072d02e605c811b268908a6397933726f502e6020811b0172003c61e8e4d186502e60d5800f008230f408d82f5017106a60d38a2a83430804315412589060e1475e411b85ea0e8c0948c7d0e360e8c020800f05ea52840948c7718ea049408d82af0352121c318844b17521a1435b823d0ffa057c08d812512b2256c145869d284a0bcc17c822910ae1c1426e877b0f6a2014919822d10f6222c0d083088353121c31882f502be25644ad828b18fa0f543fe82f304521c140d081a927090abe17a83a30252112c5d486850e36003c63a815f008231dc42394a105161a7435e86af0d6e17549d2884902d6227c4098853055e1b1c1eb87ab0f5e1ec440286a709be31f42e8881f0b6e20021ebc15f12b2256ca1282f910ae150c07781a102f20c243da93d726a24da41eb8459085e40c4637841122210abe34382f5055d227e3e187ff284a136c17c88578a1e14443728c808bab154c63e85d50abe20063358c7a8bab1a74918881f0f56200417985d509bd212607581d32739211e09482f5074631e442385e918f9211ea3d8aca874706ac38d8041001e0e8c094815f1a290e8e094871b001e0104892884705f20e8c145869d08961adc68a8bcd1a521a14372850f0d1e427442987c30ffe0bcc26e85d51a49211ea128fd30f5520f608f8a2c8e3704a438d444b8252112c38dc04105ea27a438d476f8ab64c0a38dc1291801112e0948041001e0bd43b786b718fa528434e866d248a1a2442987ff0f860a3c38d816f05f20c0ca5082f30baa112c63a867d0dca143c26e476f85f61c6e8ba87c310791bfe10c83da8db300bc00f8132822f197408b460d82be4cfc43145dba8562e3a2d8c68705b5010625b80408a2f16cc64594e103391456a0782710ca10d2606693b90691134e0948b9488a301742c1891c88973234640876f03390ff693994ca86931a149918eae8637038497242dd823e328a0d1c59d1b0105ee094819c808305ec02084b5001e06940d1840702523b841d1815f14bd068e0d18a690f7a28c20d1c5031c9a29cc51b879f0516057c3f8939f0dfd05ee02084b5001e1adc0bd8503025239340d1867d0a4a1b9417c81a514e628dc3cf815f0a29068e0d28a9082f705ec17c8d4d034a29aa0bdc1a514be29a45188a6b02be1494a1287ab24fa2e2c0bd8862833b265c3cf417ba572250c1dc4041896a003c17a80410d6e05ec8778c75147a3204600811f0cfa1494372828b02be218c17c945482f712d435b8c8b18fe101c6528c0d0f3e19f429286e502be1fc417c94b480830bd411e86970082322c63f8407181a25ac52284f502be12149568e8d0fe2) (ReplayFast.packedGroup 6 0xeae290944f226a13aa020c01500821424039c52f075501063768073002a0afc0208cb7194e17bc28287b7197614bc49289430c020b5411886bf0d86089ca444041802a140c2448db30a5e250c02044d9a0d213ba020c2bf07221e9c5c58041068a444c6704041a57232b40208cce8913005429085070757250c16a43918bde17a4657438b8bfe49921b6c52f11d101ce60c8073002a0db460885bd1836155434f85092666304c25a8c1709f60e2c2f8800f16590e2e15f87b70fda15c40ee8ab886db304c28085ef057e1a4455c41358bfe04d21b1c85302f74acca154073983e43bc60940418a020dac0cd862f0c624464039401580820054164817b196e2b645dc90c9197505ee1b18041002a0b240bd836c86c70d8c609417b82f62eec56d90c9198d0db6661845f03390d8e0208015057e306460a8ab90b7a121460d836305922e421b1c1dd0aaa0a248748fbc802b00546098cb705162b640ee8a651975005602082bf002a44941b1836d19862b6c0ee8dbd0bd2331a1b6c36d25f212f451d436d8356069425e8a4e86c7306455c81dd20b6307200ac0410cc600542fb850b0b9a0bdc3ec8359802e23ec23a85f70dda14ac31587d71cd50bae9a3904f1175082e27a84850246388c887404185d601046598c13196e32f45a3815f03be0a2c1fc882f110632e2020c2eb00820afc105912506b2330c6648b490be21e9c5c592b9198a1844460921b17750d66175817b1832307c59685f10b210bae00a8041002e24d4580844908f2449c30885ca808301046098c631966057c65984f9197a32dc15f8cbb0bd244143da9281197101060208db305d643bc66442eb89ea0ad42f4835885cb08ec99a826d0dc50ad615f82b484170054285847500820b9428182bf06b217a41758cc9041649121acd07d19c10bae24286ed02be04a43cf87f1250e136c287855085cb330c66c84f508be3932020d0ef183d0056175838b002a32bc6548c11194e32ac2ab85e900822edc169830f0fa20e445a2404189ea121402085bd1959010614585e90aae0afc1ac867306c618044d582f906d90056175838b008232cc6098cb7197613dc2ab83ab11d223042de850f0c0232e4172863100290eae56c90c917710d662ad835887170e2c6548c11194e32ac6578ad70bd213d415f87a724fa4d1a1c5c2eb008232cc65b8cbb18c60f4c27b84bd14960e2c29281ad19690e2e32090cc86b30a3c339881f1b2620cc95f404185d601041ac85b1198d0d661b585ef0a021c642a985bd19b9010666184850082250c287923719ad010666184850a02335466b855b06b20104866435987a617ac15f89d085d70bac1ac8ca686db155c15f881f0f560d8c2ec8ba686c70afc40f87951066206c9928f530446089c0e984c716890d6665484851956304415f85cb1286143c65785e91101005665d855707a625d44bc85ef0c0222842ee836306da20cc40b88191ca616542cb81b306b2122400a9241071610f40af880286b313dc15f87cb05c90bae1758cc319664d942809113198d0bae43082bf09ee22642f782eb197632f41e987c9100a227c65c89430a1e0d6426c42eb85d6250c28785ef11fa250c28784f7057e0eac9ba8cd085d71bb417546418c02412a175c48506d617bc27b82bf11460f4c2ab88fd120e2284287881b0fda180437092870fd6199c91285e305d61902451c2bf291e3372450c3d3108d227e15f9104913313dc43082bf196e33642428cd70bd60f4c8b392370a1e250c66a866b0ab6283c75d486198323054609836b0bde43f23e5c81f0a1e0a3c4748bb88e330dac1e988fd25d2211a2d8c36b0a02444a177c2f905dd154e15f948e8723077c094878a868b32f49b38cd88677148478142d58cfa226a15fc69d0d323072154c5f72495005e2d8801682630e748e2406f86762182036c62d0c6e1c6201fc1d310a9005e036903500de00fc0368017121603563369428802f01b4037803f028625dc49684c3002e35344c5866900d7048c1a24017807e005c17c830f131619a4960850f00d622dc4bd406f80da228425b806d11a601bc4bb40d3842a362a036c4b30976234c4e9806d00df13ec83e406d834e228a035c06f2145008685d8f71042e42ba00bc017274212ec01040238bd64912010c03f118e04c40ee897f0b6e008400b82d5206a00fc4638131113e01b403589810cd6035415c80232242086c10a8fc88047005c01f802101aa24b415c82d5206a231c44f8981257221643f7866b026207640a180d300d6008c17e898b0dda45e430090330476156c2cb82a9042a085c8ae8f9f07223e2206ac021007e227c03680d505f20b3c33f898b05fa24b206ac01700420b5481a803f118e227c4c092b910b21fbc42987c30cd604c40ee897f0cca050c06a806d00d6448413e821b230e08547c38fc903060afc2a98661090600fc496828b1ff626122a9c2a3007e154c2cb843f0f9650944964131802e008416a9035007e231c09885b712fe529482d8984826300fc81a89812572214c95988ad0541008601f81310042261c2d8c693002d116e2ff8268833717bc46c41318336005a010c5b1002f008409888a30976005a098c017026212ec4ce413188b6005c01084bb096622cca1788d28043050c44c4017917a046422d90350042005c4bb81311c9a13ec25b88d2917b)))) (q (q (ReplayFast.packedGroup 6 0x19b434588530f861a642f68d7b29563cda022c0d5008a0d0c336868b10a605ec00785f7035612dc336868b10a61f0c1b18c3284cf026c04b82668917012c7e3410181aa12dc0804363807e485a080c3430cda1a2c42992b3020250ac34c8f37035616b2080c101141d0d0e06a8343096e009434c866d0d12214c95989bf0ef90d0e06a84b7091619b42ed834314f21a2c428921d06c631d463b8a2128e50d0e33685b7116e42043368c7b15961a2c2ad8342916f18041a782f91ec619b463d8acb0d1607e445b88508bb7122c00780450a120d44336868b10a62144959921d14f22d1436989e50bb64e425a2d42b144129e653c8c96944332042db887c8917035425b80250d3219b4345924510a617a4959848a931f156c3019302808b035425b804490af17e4950434390ae2162022c66d168a1a6406a8143216e49142f5921b10a221643f78853256619b442a9297008a16dc8778289253e1a644c78ae519da288414681d50ab643a42cc8343172d2d163368699216e1f749224b3d8bd630a2521ce37253638b2520cb6922e22bea513cff11fee17647eb4a2199da07e457249ff809609a23eed0ef22511df6a158b3c891750ac63c42fb8d322d120ebcd4d1a710406336868b10a64acc94b8855008a214494f828928924b9c34c85e90aae38dc7a181d728d23cdc3b0828d09f2122a06ac10101aa289c0d28bb081ab040406a8a43141219b43448851253e214c9598a3505f6171a387cd2b15ee1c2e0ee90be8203040438590ef14411c2e0d28101023e4d145c745c78cda42fc890821524150406080870b0e1e1df4336868910b21fbc42992b3252e16dc3ee83b90ab64c0c2e3860111ae21cca6f47dda566235ca158a028efb19b4344885325660b7494b470f8d0e130a385c5c502011c2686e862a899b084486e8271069d132e10c9326867f17e4063865304c10406336868910a64acc08089a5252d0406080833e892f13fc84e41018cda1a24429881d1ea6241c97385e910a24a7c3e192b30d324914860821d02010cfe336868910a64acc40e8497067e3d4a24bc8d714810cfe0ee9297023e27fa10ec5e92436214434c866d0512125c9224101809238dc2ab86990cda0a2494b81d70fba512419f81010e161c243be870f09961334716942d04391ed629c87b4968b17b4a4f4a7794ee372a592c2d128e913b62768d96963317dc94643598a420d62368c6f70da1138607384e0961f065496f42a988ea0aa2276c67d09d90f9628483e495e7005466d452b8dde14aa573c6991ca92a66031933c82d301a40b4416381ca058a155c5f1055515be17a8a9884631a64118455981da53d2004c1870011153e34e8dbc8a0314042a7436186c215642b748db91b617a453b8ef1192501b684e806d24311e561b4836714ad125e2ab8f43092e1e5256dc4ff1a492b5e28184f917952b3e27c850519f114de44885370b2d2b360b7894895731acc35b82608b8f180c2e349a18a0a2682559c1291c025202548c4f919cd2a3e28190e4950f140c8544a818a0a2f0a53fc66d0cd62fa253dc1b70bb21d3a4b2c2f50bf225942634a7989fe41f46404a6ba08e425a530c69d0d322b1248fc503123d296e0cc84b0949f13fc2828bc0948f140c2828cf2947b140c27f8bcc9477141427f8ae6832711040c94a2b94562c8c2f48b24945717b42f88bea944b4d245b085ed1a55287e2818505177d25e62818978941f13fc2818d2093ef140c27f8af0855f0a24094836b055d27a6281812921d9274e2cb93cc93a303d413249ad81ea42d24d0c4f919ed11de6a6852508ee165a4cec50320e5265e2f693f8931725941304987851252024c2d22b04c104b6088812c930300cc2d892da862b0c5430c935292ff089ca4289f70bc125ee2fe891292f31414572496d92da49124bbccdd0bda2d324bac1990a7525b68868e4892d70b4418682c492cb42d4132496388f211ac06e452b8cfe0c5c29586e492b317ac1e98d0292af3b6475e492d8bde17a468449278a0e1b120f6c031003e07b248fc50519d5231e34e88c6923b4f1c57f490ba81e07d2447c2f5111d23ee18a80dc872323ec1c88cd691fb0984382826491f70e442f58caa91ef19a4279851124fd236617c8b428c1b13e4306475fa7923b743af48d38d2e1a646b548c78d32314a45ec30d01b922de94f920a87af0c0ca0b851102be0f5c43a44f589ea12149a1886291672064a0b48ada566508a451cc650356330244fc5e92831226611184c691071bec19b488184ca070c3824861839a08e240cc2f9232d205e14483f8900b0be4401c67d1c7d1fc611393248faf206c3f593248f9713fc60b47c98a5e0b523dac53701b91e8e1458a1c8eef1ddc1fb83f320ed1dde8f883ff20f115fe2bf83f307fe3d823b4d131222a086c7c5441f8cfa14dc20f45738dba172a224cb010891124e8278572802f005c2494719802e1e8a367c0170eed0d2600b83488ccf005c3674387802e0e1a224c0170891190600b94468c63005c3b445b1802e39ea2cbc0172835164600b8e6a8aa7005c9dc44fb802e3c4a24ac0171811037600b80dc8067005c01944898f721e9c429927d1ce501062f8804080e70dac524404183be175200ac015008219d4331869f00e61424246852f1cce250c2448d7d09dd01ce0398014891306540b384950b5d) (q (ReplayFast.packedGroup 6 0x78c343864f05c6008c007866514e2025c1d383b306b603ac4818a1e86b71a1429641e39106003c01186850bfa42e40f186ed05ca09820f1c4b7216e078c3278883096e42dc1ad90b913921a8c85b907d035634a46918ce91a4a256468a4a1f8cca03ac02b87189393003c2fe898500461a1453889c90cba0b3c3c882609393003c33280eb122e240e19f8e0e86b70d6c2f5907d18f9220e44185f50cca193c48187fd00db1a3c53c806c92070bdc49347fd8d4a1ff2441c883216e240a4c8c50d05ee0d42481d09d0d3a1a6438b8fce80db01b484e81292431220e85b87fda0fa498a0f1c1e3248a41f49bc47a58b8a130a37dc0db0f4914b632d86550a591b6e301855b1665193e2e28116877f496c53541178b6e1a1c01181170c9e130c85c86f90bea4e8c32e82950b0a1cfc05f8155061e0efc62b464f8d0e045c011858b85a2130a15dd0ef15b1045e2fa82bb0df616142b1811705ea4f6208bc66500460aec2c2865d0c9e195432d86db0b160aec011858505a204bc3fe864f022e4b7c29381148ffb162c15d80230df6272409785850ac2158c6288c0f0116017c019899111da3774481458b943e008a1fec2d111050aee2fa80231392303c7078b2b0af2008c4e485f5143e0ff493986fb18a20aec0b5893e8577008c4e485f50df631443328a1f22e63e641fe868506be0b44a0a858b177e0aec6a88b53148e2d54335868910a61fcc3fe4bbfa2e619842418b53148e2d54335868910a64acc3f993c309362da40ec939896ab0ee47268d348ffb1ff49e14b538cd24a9c42987f316a9287e34285070a3e226a198c30f0661008e2db8ca924222d4c50f8bbf17a61a640114b53808a2d4c85c856e96a716dc654921116a61414344885324c62e2c6534b5395ca32445a94ca99ec6287c83e4ca78f4e49c434c8c36949f1a2c42992b322e245ec52786392489328e0ec905e993b17f4134431ba4fa235a156c2ad0635325e3618268992b0a5c6264c93832e0372648c1d910a9249e37b892698af4feca5c4c5181664e9c62b4b55950e314493186d516aa17ac5b84c8fa4564c42646c6fb124d2c7655e86d5157d2ba62f785f116392a6e2f785f115352a8e55185f315d1232628288c8990f0be49a94c858ef21c0c2114c718a12319a47dc31711f526b64d6947098df29cc1e98a5c9613281c0d38b0898cf1a7c9484ae78c4a03e42c847d78fae3d4a0e7c227039e210c573419b957a2b040cd8aba98cb426ca2241cd8d3e0734172461d8de20c4430e4c638bf2031c136898b04ca10643154c5f89f2140c5774c578eca18aa628d2630be617b436a8cf8976b349c1b58cfe971f3f9c5da8b8e989b123481e4c3d8a0634da163c4ff16f502160f782c7010922a62828d0a868b2ff41a246cb9ed635b2139d2ff1151084e10986cb04e530be34e869918b930ae37690491f4509de13b92e30dc51b9e9f29221032e1b9a0cad2df032a065c3724c29950e19aca5b4a87a48a1a2453cca870a0629e44294c2789ba42b2163d3c1058d304e60780ac87d3140c1f44c118a0613e45ae4c0fa74e1b42604cce119620f4c6644073949601cc5284c059a6e34cc3018d3a97ff4eac6304aa19a6e2a8461c4b458cbe2d1224cc7b71d8648f43f6849897fb2ff45ff8d2c9807140c27c8d1c9677057c68e49e3985e028c59d48eda212278c4764bff86ca0da46824bfd86ce0da46784bf991fe089c4a844d9894e13625f4c1a7034a325253eca7d03562912493c6a1124d2f9e27c84ff19e9033e1f28509019e00ca2a6c5030a992f5e2fa8584900334841b28cfc8d030d9c1b48ce88b6b200411243878d020e1c2da4bcb83061b323fec7fd268128e62ce8a3897831c449a0839d177341448508002976f4cec879839d21f52ed61d0839f23c12ec69828f7c975b4404a6d90f0842b3db410a8f6e975300bc1bf4b9987d64b746c74b97a7621c1a535c5f50ac616123fec7fd042e29aa5bbcb971f8d07ee7c78b7703f63e425cbd1b7073e46ea444d00511124022205c40b2809289e8ce839f234118c618886309003200410c8a269003474440091de972b0a14990807a826304c45ca400581d209fc3c693af276e00125cacb951fa120864108f52972b3f2c1cd8fcc826304c41d0839f238104c609891c8972300e401b8002971f3f841cd8fe2835f039c0d74b7787420e748a84a918e7a1cdc1cd8738924324845488dd91fe52d1632e835c9667089c5734adb80f20f6a550c22716cd2a46998839b1fd90d6623a83591f4529e6a568a9087d313e468f43ab8a0a13e4612433b8a5619fc283852106761db422783e9075600bc0b345dd903a4b9c48392d50bb928861f28552939719fc9ab48b784362a6206ad3f502de218a022c045096e03523bec5c5009509ce13986e28bb713e45ec4045808a176c8778bcc8e1f43bc58f45db808a06ac6c145cd851641922e3c6992139127e2f485eb17850e360948b6486c7140c56d4343a8562bda0ebc68b10a62e2c40e838c82f7141c2e640458cda05ec3458851253e214c959804505120d0c1b1942b0b6e2bdc69885c7270e0be40eb43638cda1a2c42992b328561c3a1a1c17b008a19b43458853256650ac0d58d2482f701148778c7c820318ec24f4045868603540808045096e05ec336868b10a24a7c2db81ab16662ddc4e58aa082f7) (ReplayFast.packedGroup 6 0x4e9a5fcce4f17f526063328980856f0a240fc82b722e12f9e3f992b328d22236281888c978b17b49fb4bc38606233a4dcc5ed044e26e44314bbf84f213460ec824f09a24f1a5bfc5eb16fd03563ce87b101a92ede9e48c209763079c0f2803297531a5c1d68e008d931b245934b7d8cc2070c089864096ab396429792dc96a7337c672860319c12cfe2db85c51db11cce0348095086e4dda359c0ed0492069413f44638e66118a101c6b304052b465ba81ad152f2a5c56881d9167d2cd6a6b87149667069c5ba462380ba015c13446218c461882594cd4f17be07e45824b1989ee15ca249c493268d087623a86f70a1617dc10e862a958719945614b099436089c51b4319818e031418c4aeb81ee03cc21144638736118a56cc5f915b12ba600d8ba895cb140c5014ad98ef209a2566c0c718b12b0e2fd92289577238486e89aa90274d04409839f0e2127264e4919a956346dc21e91bc955f019c0db474f97f227ca0dbc1b70e9d204e4099055214928362fe922b041a031c4c548899112458a4bcc5fd03ce02ac506434992f20d24106488991120e7c1d09206955b40448e791eb107645622b1c5fd0ac607942c24aa78d42142409a49798d0a25e2552c963084d0d0e094834325121e7a36dc5ed0db52a8e02e803295370dcc1bb855294f304a46974a6383ba2c52530d39f0c02321c5d34a59825234da52bc4ff1619291e0948af8948704a45b3476d8a121db251dc0a901f10cc617a8330943f13fc2818b5e930f07744c349fb86d212624c3c1df154d242e33c866312160b1226ec00309ba0924865497f83be07744fd4979852a0b2a31bcbb717610fb68ad83ec8aeb17c40ef90568933126431a8637223215d24a4c15f183d1f762828be68e1f0f3c1af88468bbb0064015837f282515be06b80d90c3d14ce111897c87c714cc1f144978c9a3e8223bc0311f4d01ae0f5806a8687057c4a4411d823a011210ec6010bb904761a185e90d3211dc24b866d023a432410e8af0892f11dc1a185e90d3243bc24b8bcc89130bd42ff8471153511de3ee847706b20d0c24490c90ade2bec1a1821d091317a434c848928f62aba244c503091111de1a185e90d3211dc75f870f0cda0a2408e948116bd11de3ee808d12f22c0423b4979868615bc2f486991d7e2da44c38b2886871a3c42992b312fe1c2c1a148c7a1de2d922b7d2a710a6207450f8f5303a617a44bc82f50fba17fc9738859098e2cac51d889f044618047169127079e106495388530d2e231c17a86a10c5219241ef802d0add28ee17a85ff08ea2a6a50fc979254e214c3e192b312fe215438581d3098e088ca368ac492ff43bc5e9497992f24a9c42992b30d2e45ac4bf94690f7213fc5af497f8ad628aca15934892f31f744bc860112b125e63ee82550a1e1f624acc4750bee0df22edc4ff0bb524b627c84ff16d5247e566879e918f44943dc47dd8fba01b40e985650bd221545e248698c0221a23eec06d03a6526a2e3c85325661f0c06a406d80da008c48f87dd0b8e36123eec06d00461f72316c00f05ed075e1e78a4280db075c03690b712590cee34c85e9213901b631688c712b21a94523833b00d925660eb892d925a51ec7e7812915c924b62f4907d19dd231e0eb88c70d4a25e2463d2a710a61fcc9598ddd0bd233bc446c129054215b475541d78a0a17bca3d81d706d62af434e909c902f45cc84e462f8b0e172a316c06b0089075e0eb862f0c5a4b2a157c5050bde0aba257c367095d20066ee83ad1f9d1e5652c8a6306ca2942039c79500e51e1e0948fce86b3142c1ac46b58df22c62327c5ed12fd16be08185ae8ae71a644ac43278d6a427a0fbc67d200101ae0fb806b064e11ee1879196864f01ac0fb84c716561a1c01183270ae628ec327822308f61804308823114c222349178aea8ae701ac0fb84c70446193c0ee85730c0218443eb947b0bde24b440b8bc48ae715cc035464f8d0e01ac0fb8023064e15cc3088a7f0046231c89787dd248915ce595847b926a449c07a8448864f0c9c3088a1305be12fc2e54327926a17e489386d108da11ec2cb857283ef01ac01181f7064e1e1c4618b57143e28ec5308ebf220a2a92193c78703ee008c400864f14760c9a400c80128f50c9e75f8a95064e2a4a527c28905162ab2400c80126122ba20fbc06b00461e1c0fb88c3149e2c945844a4fa25e2d5c46392450d4e18cc335879d22f62df20fbc0230f0e44bc0fb864f15860c9c55841f7804644bc0fb866d17862c8ca338b9b0be6153a0fbc02316ae44bc9228a4f03ed1e1e035937500461a1c25985ca83ef1a7459a419b83ee4162035c06b03361e1c53c8a2fa1de2bea0cdc06b0046301a035c06b145e066c6ee947b1475066e517806b0bde4a9c42992b30cd2295c551942303352a8e0ee8a28945f01ac011912f1bba1f763ee8d8480d74a9c42992b3096e2a8c56c8669145e295c091806b2082077455d4a579846520c5724a2f945e508c52b4ad9954617bc4bcd47b12f23772551c4b70046247c4d287bd146643dc61a4a9ba24e180444f48f7a8e6431447b4a798bde51ea50fcb5728f527267db839d233920063858ae88d031a044004903934a077c508488384ea0c8a327ca9b154514b6a58915a86b7026404e84ea804716dc01141e38cd648d2075cc370bd6308a011c8832172))) (q (ReplayFast.packedGroup 6 0x448a0acc159236e10fc30080f71f8e03d48318037011e037c0b086d7153105861dd80f701ea418c06093110b0601740b0802f070e172c0bc90bd08f212f4a1341618e96056e0bc90bc82b346ac07b8fc701ea418c01b808f01be03240608e971d360ea41a59261094e12948de91230dae11040c38a9907a24c4407d81c31545051e7e391bb16ee0e846c091b48273060c89e41358f8222ea05dc24f1daa1e0a044c31501b900962789125216e1a8401280bb141e047404485f71d9604e44fb80250176283c08e8089147a1c2c3cc87ed117616f454740bb82b242dc278815b011252ac89286a1026a287c0a387bf004a28f41b180bb0f5649f48b889f682b7056427891250d421be444282f5143e52ac0a3815b0f7d056601285c3008a02220a3c147141e16dc27891250b8a1f220a3c025023a02242de8a8f0d4a52ac05289f6804b42dc8928159141e1a8427880252666051c044415986c605642db8a8e82b3449435090b709e20094999808906a21efc44286f90c0614c42e04147a94a27da012c139004a051c54789f704f207640ac8a0f0aaa22ec15588250f3a05820acc147151e05a4429815882d327dc01281d904f21a943c092b304a605860bc82a082b34ae40ac4025828e009417a94ab13ee0a2c50f8a8f22f61e643ce87ed10ba22ec95c8a0f02b3170c0444147828e009417a815911861efa0acd4ab143e056450785b90112056e8af81d913ed0566a55828b143e28741b141479efe04e60078a1e81c704a408f8a4a8107047c50140439f8246948d384e1223d00d60b08082800f1ab435083f10bfa08f40038871006a07942c18257266a374c21583cf24d61d343b3936b0e6e181c39a868d0e8a10fc0218181027100d60038103131a1abc32c86550c9a195c2fe86ab06ea0dcc4ff860704d221c4383806701361a841f880350152105c041873b0e7a1cd421780f121861d1419584950e721d041a08395031a490a003c6af08d21abc2fe8265000e1df45e540078bfa001c054823d01c6051c35086ad0b06108493583cf218605649b5877d0c0e1c8c2eb873d054a1d9c38382e90862381a0acc16d03de1d120a3c6ad0b06108431586a104ea4df2071d2ef0e9a020c30387230e6a1cec312818101da1d142dd85d908762abc38340078bfa1ab42c18103131a1a841f880d902fe038c0178b4310620664210874d0c4a1cdc39187350d9a1d0439d8745000e03b403293dd2485038e2fe86ad0b06504c0f286af0c9a195c11e8bb101c6051c210815906a6296c199414782fe035c32a865725de1d341ae80830e761c8c39a83851bca0664312822b01da0c740a38a7b0e0d05662c186ad0206263421083cf06a60564081898d0b064d6c06c80c50d421a7c4ba8dbb0ece1cdc2eb94770e7a10c4a358baa82b3031406b86ad0d3e0fc429e85511b76501c3b387350bae51dc548873d054a10c42ac890881c71abc2fe82648143038c6b080a10356327a071c0e305f2028464f8c5b05fa35346b840e39a66316ca118793273e50940ab815f116a353a051d3ff0d89028662d80a117e6028c6b883030ce21be40ac815b162a17f4332828f0d3a0bd411e80e31a9e1a8464688671ac234cc284942b1a1652043c985eb243a4a7c9cf88270da60acca3685130335038e0718d32814734cc0508bf302b2056c2fe866524ca0bd426b828f025250ac3cc87930f361f849cf875901c6353c0bd85091ac2342c05181570a5e35bc2e294b30bd6337c1e7836520e1038e0508bf302b2056ca15879b0eb21e4c9cf9287025217f433282f509ae0a3c11e89e702be121427a80a31c52136c0be81870872038a0adcd671ade298c2f48557290e1e2a0accb851ade17b434c81591ac20284a438bf309fe3d5a080c7f90201056625b81591a9e02845f98a8b023e235c3cd87f90f3e34ca0accb851ade316c11380a117e60a2445a8157096e0bcc545831b0f55028662d80a11a1605645c285f311521a740e28159170a316c1458ca882b305641688a1282b3316c14580a11152342c545811f10c61e4c3cd939f0eb2028c0ab815f1a9e22d40d38d6081470bbc05140a18f9e2c5436186c118b635bc4308b85044e17b4186832f046e13440ec93c7178a09ec7c287990f26155c2ae815702be05640ad84cf10164e7c6b38d4f04a217842e283e50c9e027c0508175079e479c21481691c2a0ddc8b490d08f9f316c6b78861170a0c341978b150df21f3c11381d9178a3e142ab815f1ace353c3508ac28f9f0c346b08cab0f9d2186186919689af13fc27c8d61191a353a197cd6f0c020cbc5c287d1224e11d46558d60865f316c2f68227065e076458a432f8a9e3e149e4817709ad0c36185830d061e08dc4f585f712c621841be8c5b1ade2e141138d7113d64e9c9e68495089e02dc19785090a16353c96f8d610a2245ba430c30d13d60c2c4b182f918b63bfc263912701ba074c24a844f105e0cbe0ab815f212a353a11bcc5b044608dc17c8ba70f5649f4a438862846f1a142fb86f910e208dc137837d08ea3584655832f272e1f4435786bd10c132ae16881a7151508de8cb8236814705f40519197170932a68bd8b1481c7010c07146ab8cca16143558660994f269408e8406990f170c00a4c599a3a33ec1b28cc8984f13d456344dd89ba309a62bd14d162207645c04c218b6e) (q (ReplayFast.packedGroup 6 0x8f40778af1051645ec3cc87ed0b7a170c8958d2281df349c75f8d210b6e348c335868b10a64acc9e38af080fb285c0ec8a0680b72aa458b8ac718ae4f8a029c12910d9011e85890d304363dca01bc407175a13745ad4011801e3272006c53703ed002e22a86df2799000600891bb01de00348dc80010872061c04a800b217a03cc98c9122802300040c3800d2372002c85e80f3002246d4023803707320f241d78fc7236e039c03e93af0e6500de00590bd01f600348dc80010872061c04a805322464974032936901ce122a008c00b217a2b8407d4001a37a129c01b80110002016c0838b76821b2dbc2ac8788800300448de8037094e002c85e8001049a05e4083c04b20c500068de8447006e15240008481001642f420b80fb82f2418a008d1bd094e46dc00691b90016004485e4037894e46dc00691b9001642f41cc8011a87a0434891400d806e004420691bb001a46f429f843301de0fc4083832c801b051c008840d237603ec8da839b086203bc079800d2245043692f8f94802300448dd80fb236a03cc1d38fc71bc2041c38f401181f646d400590bd01e6000400883af1db22e1c2db84b700e62692083c0fb236a4c2c9978bab236e129c8de8053801642f4079805281f703ec000805b021903ee208803780b6418a008c0371f8e016c0084037806e46dc00590bd00e203ec38f930b02f2418ca1c8ae109ca46d4126815881f7039c00590bd007201c4079830900fa09341a68d8d262100de00580372179016e005815a80a75104891403782de4592005c00b096e04ba008c3a720c5002e00584bb025d002e7e1805b236a03cc261814f1f8e448c073803d001601f4008871f265e34fc09e82a301f6041c74c811d0d2a32f48c1856d1339002e26191230306053c02d91b51d2e3a6c005824d23761114253862502c646f48df810f08823f1c073869500a605a48314011807a039c079800100fa1c7c390872926164cbc3e387d3027a00441b783f1006e46ec5c393b5236e05665588bda806f00dc42291bc80b7016ca65411182ea172a086ce0f20c5016e891810d22ca49cc574805b236e0444261814f1f8e13848dd841702b1044674b8e9b0cee15e4088405b80b63a5c74d887706960dec1f8816122ca532c016810f224605b42af8f5482db0d2c0798ed9072e479c4f791b901b610b48de826309aa1d0c5f083dd047608920b0c05b1cc1002e000839b074246dc0058fc6828b092415640f3828600040798fc72246051443590bc81e701c436b400180024594079815982e2418a000c001018a52fa0a3c4a7236d00360c1800c806f129c0bd91b6800300040b091b701e6418c0c6816d236a00dc8dd83ff2356051c0c291bf188e1f9c3968158830b01a401b91bb08620ffc0c291b3028e037c0cf86fd0a7a066c2304185811e051c01b91bb01be06140ae419f806e46ec1ff8147098a05c48b284e5045a46e20b6c18d01e6418c01b91bb00a20f0c0b691ab01e6418c01b91bb02c246dc218814701be067c8c194c50e5d067e0c680011d2e3a6c1e180510952128c330857d179106360b0818d236d066e3f49371175506367e3803702f646ea079c037237605848db80f31f8e05ee270912282eb160c9884161894e00060b0800082c70ed425584a50d05058601b91bb0a7e46f2004c1c12669000600091b7237a00dc8dd8433028e037c2338069006e46ec21981470fd21f949b887c50011000601b91bb237a10cc0b0906301e6058c7e380372376051c06f86d700c61fa43f293af0012000403e4163828e00dc8dd80df08cd058601b91bb237a10cc0a380df011e448c0328191101e0a9c3f284c508c20fc41fb923f2371051e0b08399006e46ec064816302ca168c25381471db2448c8de80f30eee3da403291ab20c60564004872a82c705841cc80c91d2e3a6c8df817b237a06348da8d810696068c2c38a390b4e12948918065032205d48d58065237a46fc06f80c5018e03040b1906300ae154c21280bf23661ba44b8819282c700dc8dd91bf237a0644032843501be032474b8e9b011e45840c987cd2366182c44591a9044a058c8d68b7d262105d601b91bb086a037c07991ab20c6023c6fc8174831b05ec8de8037237610d406f83a11f8e03cc8d5906307fe056429f936e82f7129c0b0c399006e46ec06f8b77236e03cc0348431073646ac83191b5011e05d43968161193105d6028815902db0fc41fb8ec5237105663978179230642f40a7870c806f00dc31291be806f03dc7e380f520c600dc06f815902f609340b686d700f905b60bd91b7087e05d48de80f71f8e018c07a9063011e037c38f816d101e06048b2417b82ea129c8de417581ea418c0ad818701ea418c04780f71f8e110406f91ab02b246d40318d47275e05d4126817b02d2030474b8e9b00b2448c25284ab07a2070c07d803306a646e46f3823d257505ee07b86d682eb3f1c36b8b5082db1c7c07b8fc700c603d4831808f01be05b40b0880e82db037c07b80f520c605648da816d0192030474b8e9b087e10ec8db91b906a6426423981791db2498485e84ad0b3a0444367416d8e4e1e3c390872d275e46ac7e380632622460c0bc872f049242f41fd817104fe46e48b2819f021a351c5648441237905a60478fc700c6203c3c4803723564c448c186b3153105660ac81618306) (ReplayFast.packedGroup 6 0x14c65084b7034a2a32029c5eb26da02842b98c5900a6347205ac0b70b8633c409485c3016e33c405a8cfa806b170c05b803519f633c409480b5833a30b201ac0c10b8600d469d83650b8634ec6ab812909ea318204dc0791ef500d601a85c30b6e028404d822301820e2404980b700d20e1401b80190bea14f4439867d0c4a30ac05a86c31316098406f85831112061c237851a816b170c01a80b710e60e1401b80e30a562a843a78ae7025202d4415863681c70e1425b8407025e0b7c7ff40c18b8617146648cbd0252067460f409b816e170c2db80a10b8a026c0608cc919c232f4604855b0bd6178c41987f5090d03062e180c11aa634dc25b92c5033a3172060c5c30b6e02842e280b70ab617ac07183d310e6316430085df10661fd406040e38bd6170c2db80a10ab600d405b936d006e178c41b87e301c60e6c1ce8403013e21cc580862507d615fa071c035016e170c9b68037080210141cf809f160212dc1f5812f02f503063d98d1c813735cc69d8d5719ca156c2f5836507a6178c41987f50da900d604d80c10b8a16dc76c8037016e17d433286f70c561b440c28d9b003e02bc01a8307001e4aea060c5c50b6e3b642e18037003202dc33286f70a7a18944f7813906561544255801f06ae123c35686c3096e198409681f303ee0c9c000822502de0304071416f9162045c0e2804506023d24151816f10760454885422591623fc47ee8f731f16025440841f785be0ae495140c1844a039c115822d03ee470c0a480c0845b421406091e284574524846814b018107de0c8814903ed08968f4900b239645540c1827303ef086444b8fac83e707cc6d180e3086647a480591cb240250c441d40e3a01a484c90491030742038a0f9c42f08722ab4a189204827316dc1a390b92765026e25b809a818337841d08d44813717142e18037016e026c34282df1fde44f40a4854d027247ec06093310b06509c01181f28183030452a41398b86026c34282df006e3fbc89e8149027200648fe85b7016e43d48fc91d9012a10e408b8fad00462134000409b8032171401b8739016e17d4332809b060e003c3b2812f0b6e07da04dc5c30b8a00642588faf016e199401b873907da1bdc097809b0046101c87c8f792116052408b409b8b8604bc2db85830136438c49080e2813717d439c8491025e123c33283ed05be0b8c474809b176231440fbc1150e2107ce20390e2838b293452983d3149105ee12c8f7a822f31bc54640c1a0fa292a059c365076d00de25b85c5016e17d437b92570b861c0c04587150582505448893950c56031c00e80230ed608d401b40298b062d145d84019803207dc05b92dd0a1e17d429280290b6e303c05980c1004607cc0e98e1b04aa160c2bd86250e7e12dc1d68003175a278c68692348183170c29280190b8a17d41d180b7005216dc0508c0f016607dc0db81f30c4a129c25b9299025e204a014c5250bea00a42db8c0e8053148c293800f016e17d433286f701ba262c0e2826f0a8e18aa00cc0b725ba17d433286f70032025c06085c5010e00a40078035044900a605b92dd0b8614942e2809b132600648b980290b6e07a401189eb13f2267c4f9817b12dd026e060809b12ca025c00c802903d2045c4e3899f13e6239465188fe844b151436241f38bea1bdc0f941f78dee18042fa81f38a9218aa0e2c00f014613ec4c540b78a1611d473280b683832f4457a917116c505866088c5f19222b5a05bc7d908ea142c2fa86650dee05842db81c1124e1b1424b86570caa196400386ab03e602da0e0c7d90b6e11d437b850b001e02dc2fa81c127f61134056801f02d220c20e0c6f708ea1f642fa816907c105860b08583055105860e0850b04b605820e0c50b0bea199437b86c5000e05820dbcc1f19c22d3c57181a38ab62f120cfc46d27d5066e4e0899b128e13dc2a741859b3648ec0c2418d9fae474410d918a830b0d5c2c2417b8c0619bc2f58b19255e0bf46224175a3be468c10d8ff682e3307ca3e8cc882db516452e41698a0e147c2a8416188ea17dc2c185b726be0154609415b95562c4c0ec8b8280bf53040a8805e80fb25fc03e415996ea06ac54b40b78bee4fec05b414f83a61f5a0a3c66512f504f618a884912c5041e18a86ed0bee051a07dc1f9000100fe07d803f1a4103ee57881dd18660a2c5328d24807f170c01f40f39fb63fe4795875f0c0618240c0827d036d03be0af882c807f00fc69380f3179a19b434588590fde00946948ddd1a4a03ec691898f15e100fe69380f3179a19b40778b5f020e179c09e8d210cca30cc01f885512e61a2c0e988530f86217c63b92650a1234540af88991c7500fe09e8d2101e62f34693803f004504f6693811d01e730cc0798c771a4a349c012813d1a5237747f285cf021d04f609e8d25134e041c2f385eb19d20c543768147a6a60c5c4b1862a820f349434c8d27004a49143358d230b6e041a09ec0f318ee349434c8d27004a18040878d29027a491433586111a4504f6145810f1a5219fc69280ef16be16b42f5866519d216dc3768d230cd63fec345848310a60734959800f2792074c234410f85fa1702083cd2128f62bc2079cc331a4e03bc5af847b1a5203cc95340fb8b6e16b2079c8530f864acc0778b5f05164f2443181d3098e088c17682f90fa20b4486c40ef9866))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc34f86650cbe0a1c32e82950b0a170c31281d30dc6249415c9395168a00a4367815511623f5401a411b8bea0c543768f670cfe158c17240f98dda16dc2e28b01072e00c400f85f5023615842c281e9001e1a7c4338849005e037c59f816724f2143206fc19b011216dc2fa8849062a2c0437685c512c6037c08d83971db200c400f85610846161405481e881bf170c0cd80890b6e03e405481b706ae037c0508af915522c5c563855b02f50d5e2e185c506ad06de424819b0b6e170c04480f9062a1bb42fa89630c56180405485c5009606dc06f8357964a130a06fc6650336022407c86ed014e1a7c31688850662104c06f8b450aa5037e18a819b0b6e1bb42fa884912c6022407c862b0cca170c3168331078619fc34f88850a1241342e28115082602a413b8025014e012c06f886500163ed475e8981090649b40e98357213a25dc1ee8a2919750f762f68ffb05162cb21abc2a3124222241718da7028607ec7768893012a0d5a1e1d20f14d64eca0dbc1b7014219fc37683c307ba2dec59c8253034e2dcc31e8a1a87bb0c544248963004a07640948ecd06be2484190863687872d9c61c81a31a6d0ec65828c2715f10a9e251903c81f3066c18a884912c60224580867f0d3e199415383770af22a6c9d289171f8a04cc91080f9054a054c49f41b7836e0282153c5f5062a19fc34f8665076210ac21186c322b6152c32982648337066c949809716021bb4153830f118218940ff8332854f4a4c33f82a7078625344d8934487874a4c1e18961035626f21e1c67f25260a9c2db83c312ba259c2e6892a878719fc94982a70b6e17d41e183c98356038a1e1c097078626bc466866b177e48d447881d30fa90f0e3768252854f170c37689c712a2094c4da419ba526171401283c30b8616dc153819b13ae271c4cf898912aa26d21e1c8ed001e24ba153c94d13e60a9c2a7419b804a24e401181d3248a19ac0cd43b78d4e1e5c3ce828b05422b1c0ec8b3887531a7c33293a50aa600cc0df8864872b37fc70186c4871306fc382438796ea069c03e437b86f20dfc02b845a86eb047ca4e40ad815a02bc007846886df16042fc81ea86c72254791435d82463a7a1abcfa923020e7c8be435390c6038a10ac5910c5500860108215043608648554145843605121a8c21b23390cc620e8c66865f030c1cb432d96460474593432b8b56213218ec28910de4a5a18dc5550ae90bce18b82a90b8628cc2e482f305a90226580884901110c5e51b90ef14610c36007850d10cd0c1e0129270826b04d48ff43018f220b3a179ca3106d2140c102c12902030774150820502021e6a16ac2d514a50bbe2a786a703a61ec49f7826085ab28b416a822b09c60aa216ac5c305a90b7e0ee82a885ab29548778a4a824317bc27e86908107048404142a995ca27f416a8a0b0d3a427415482df140d0bb62f8861a85ab172412782d514050ba60ef85f10a9d0b7e2f48a0885ab0aa450383692226282215dc69b0ba90aae1b289e88553170c50590ef14050a9e0e98022854b2e8c642425989ee0962147c50907c509fe98d869f274e16fc38a4085809e021213cc36d192909ce01d88b684b709d463141158746045212cc5eb25e5095e25284d8800b08640024253825212140af860d25165372127c22d096a08b456e84bd034e2802126c5c3045508de00c822a845b0aec57140078d52001a068c0d119c908ae60c822d045631a40d284bd14a108ae116822b27921e4c579824d049e2ef494f8236849f0b4c50981ea849b08b411593c90f264a7c12682d308be3f0c858424d845a2bcc5de823795be2f0c2de8cd4845708ac5798237177a0c0c0e98b2b098e2b7c025822328a62e9c98887ab05ae49f446b8a50846f074c1698adf0b7a07645a58b2b098e012c647422d95e6336422f87bc84572d645a542258c063f6a0fbd37f17c907ce2c1871b1655078e1608ad8838b0b4c198419f8bd64bda0c2ca271f6d05ee1138129284626e4530879282df1fc442193e881c7045c07185c9189d038e07185bf022d038e625866b022e05bc2e280e3189105be3458853256605b678d803e82d31a4c8734117822e04b6012907d007d045e62785c3022e313c347885302d204b46244169825200fa096c0e31029045e2de8c1718922b046258555007e0da4094820481d70d9c2f781dd0aee1c2a071c1dd1581030629089430a42141c25982d4816f286c0918b6680a707745054035951a05b408b8b0920d9006605b86650bea006449386f702d2370c007819e803302dc2db803500a60064567802303a603046ee915f20fa03aa00cc019006a014c05b8acf0046074c071804513960be483e8c3728fa346a071c0b7006a008c029801903a623a442a8bf0818341f469a81e3187502d63528c2881371e444c54053816e00d401181d3226e00d4344885325661a6405b802303a62a1c01bca29279203aa01ac0b5006a02dc2e1936d0b6e02842e2803715f22b8c5828b17096e0d94505812101c500de05a85c3006a16dc01b85c5016e014c7cc80c1025a347465e83d3096e29a4203812f013504b605a85c50b8616dc0508035016e03042f586030ab604b46648c0912924bf2096c5c50b8602d405b80c1096e0d942f585c326da101c43640e387a650247998b7e8183354c6708d3706ca04a427a8c5c80a7) (q (ReplayFast.packedGroup 6 0xfde047884a87df4f2460e43eda7aa3af21f4c0190b950f8e3ec8495054d08367b2820c861b07649f142838252116414f42018506250a0ffc1ff034e069464141ff947e06ac53640c78d262482027c6eb009e17e4375869f0cc6031c30c8215135609b40078e1304c9013e2fc896301ba28ec31580a9040207fc027856685670bc4159830d002a17246a98d49160a12cc8a2906087931fb48418b04861b17146438cc8839f17b414581ce85671a1c18683c907c616dc662866b07d208b495c8851253e11ec5dd828903f2206415943e9879216dc662866b0d0e2d24345822d10a6076495993c918290f8e18685c507930f241ee811d08f63afc4968a9f20c22dc21e4c01909660052186c3c9002a0f8c61f85bf188219ac18683a887c70a2c1ee90ef15de16fc0ee83f91a310f868778b5c87bb43bc68b43c98b8a006445143c383d601b21d8d0ef1a350ea6345885325664f241abd0ef18610c5e345885325664f2462194ad18490c360ee8abe84a343bc577417782ee0942178c30d05e2355a186d0ef1a3d0bc62e18d4b1a3e0bc41f48b070b92332c1b48101024612f453a42f19a3e04a41f48d57285e06ec7e7868b0d462f9c429424585e209141248eb885e339b41208e7085af174c1f78245231d05f60cd877a828f14242c44103835a00fa07cc44719250256222816280a7101c0488025151a1a6404a8a850bd21a9c3ce8053054102563d2809180322a140298019150a024452e8a8d0a0229a2048c317080e024450d8a690a062a342f68fe88123101c28580950122291417a85ff025e03e43508c8d028e040a07cc091148a0254539815f01f2051c4898103950a014c6f840f9820637ba04ac407062e2a3400c8a850aae17a40e9878a812711fc2fc80a91385024618b828b064a0b8c1928a6901f204bc5598019151a17a4542408f811e05f40488e371fa620ca048c09110a60b5a048c7c306ad023e047809113b600640d589ce81230c340be809110662e2c953868b13c219ac1ee409182fa0c3404a89450b6e278497a808f0122024c3e182f1128102560478095012617944f0801903562762186c30d02fa023c19280450747006406f430d85ae214c3e183a285af1a3c0be408f82fa023c1d882d707c60f0a16bc17d0792023c16b811d061a4a9c1d489f487930ec40be83c907c20f8e0be808f254e0ec416b89e10753230c1d443e183ba077c0be808f254e0b5c473847b11710ec604783b102f90f762db89448793047404783c3923219b4345817c876316dc1d4d2b912890e8e4d48940870716dc9fd408f90a61f0c4d487550122023c5fd893286af26a44a5430d9ea63b4471b42d782fa43bc4ad417d87060c340be82d706ae0ec401f4357875226ec4af81ad114d0b5e25e82d6861b0d5c18683a312a50c361d180c101c60b5c1d1817d125206b418643a38786024404783c901820e8c01f43c986ae024404783a3136d0f0e0d5817d0122023c4d487af0eb22fec4ad43a397f226a21c1c4b505ad0d5e0be809101260d5c4a5896905e21eac93e81ab139e00644ed934711bd0d5e1ab86970122023c4d48383128217a4468893287070d5c4d4817d125200641e4435785ae02540498356861b12f444e41c590160e0a0bec17d096a05f418689f11c6e071441c430d803227720bec095012205f418683a3138a26cc71488070eb6023c5fd41c58f6207121d1c4bd07460ea41d8c1a711490ea60948998874712f445389a3024624dc75989a8861b05f44ea89bb097a00fc4558123133105f60be82d7012a024c18689d901c6273c4d483578f5a202c2f285bd12890c3604a8093061a252c27f8e4b0b862502186c30d09fe390a186c5c30122023c1868aa713521ebc3ac8bfb14490c365ab869314250b5e4d98091011e2fec3a9939f038b26a44a7417d8122023c186817d129e26a43d7875917f626ca0bec17d038a0b5c1b6890485af05f425e808f012626a43d684cf11c6069c2e188ae838b069c25e889d13521eac93e9171112d05f627f8091011e0b5c0be81c50ead0b5e08f8129114a23bc16b8a12838b1fd493e9297053a18fc24e890f038a23ba186c091011e275418688f5038a2a9c48a89950a0a240425e88aa861b0c3404880931f0a038a186c1d911a90c2e18588bc860314241c542e5862617e431842a78bee4f3a0f4c88104c106de0078a7083374ce413440858d3e02141d9417b8d0a0c0209cc2930d0a003c17288fc82372b540d58b0c81f32fa453e40df8cfe03e44e680df006a066c044811b01ea04e431288c1132104e62c180108237037c376869f061a037c01a858300460d7c2fa86ed0d3e199431585c30af24e9409c811b164a2e8c1c7840700bd046e06f899080bf00841d8403581f2037c01a8b5502f64d4c0cd811b109215ec1d48055009e2b9a01ac3150b6e017c01a80f901be17d4376869f061e18b4442862b0016428c286417b8ac24e2a08dc0df01f2046c18786ed0cfe1a7c3168885139a143208dc67f0bea161432e83150b6e0b3c02fc20d241e29aa01ac0350c4a4d4a01ac0f90cfe212401a81671f6a27341d140358336037c07c811b0cfe00d418782cb0c4a170c02f82e302a21d4202fc19b011203d4376867f0b861b84171817b0af6017c2d8417b81f2066c06f811b006a19941534035811203d407b85f50dda) (ReplayFast.packedGroup 6 0x860108000800f006400b85c3000e00442c1857b03ca079c0e985c50b6e009c01483cf005602848998f3b00861e643ce880b0d4e019c04d805f1ac62dfc67f409b9a2617ac6b9405f81362dfc02f8c72813706ac650406798ba31845bf8c2c80874f2462e8c61185a2dfc2f581c480573b641e781d30cca1a3c42992b30ffe05b414d82a1279218fc14386330232232448b831707d620fc26f80c9176e055c85a82431781009e013802b01960334106831f00863f541438864808702844a889f913e6017c4b740298032005c2e180070022074c2e285b7047a010c143829500520e147ea80671a2633941558d3a80cf02840128f3b05361e643ce87ef0d4e05c40338b530c0630140598d0e80cf19bc2ca859b0ab6019c65080f318b9010e2db8007002207940078a0d002e17f443293c10135001e051801103a6010c003857b03ca079c332800f1faa0a1c4978718815b160c01a40a38b86004402180070b0615ec0f281e703a6006433280a3015a00d463040ad92a21b1c9d287191872033c14382831889028e2db85c30142010c00b80110b06074c9e487990f261fbc90e80a31942156c056866f0c0643fc49e80d18b2a143c09240ad803200d465240a38b8600440e985b70142010c2c180190356358c02f80351ac9017e33782248087170c00b80110b6e0064011c84d05b60004022802181a2046a008c1b70022028c01180ab17ae19742b180a90b6e17f400780ad130a05ea008c00f0032008c012841115c210742bc80a3012e2a6c1af80170b8a012c05485c30022001c2db85fd0cca22143108ab9044648ac43282f90df6199c3c88e8b0332360401684eb0e7e3af4241805f0042010c34788530fe6126c0b1c03f028f06ac23040439e760284250866f14b2180c2ad8f4b008621d414c876080bf051c523805e828f1a3c42987c30fe62e9c58e40a38046001c33280a3001e384a051c5c5009616dc2fe80a324562ae438440a38b86005c022801905b6028a008c6ed0046001c2e285fd0cca003c33e826700220cc40548bd70cb613b422f8e130429044629a89ca81bf1bb43154023828e008c2db8017003217f4332800f01be26140888bd70cb6195432e86c510ca143412d86fb201e501c0b183ed09dd05c657685eb162d0446011801901be003c0a385b70bfa29c45708110828f16dc0118ab9245642e40a38bd70cba05ea0a3c0230bfa1adc13490b91bda1aa4332857900ae383c19f87188227245c2864111a7f6383a011c5c3002e0b6c01140d1814207dc0fc81ab1765008e2fe80190b6e1714068802300960042068d22b0886084455c93e6804717142e185b701a2044401180190b86005c08d40d18b8a16dc2b1820f0b86005c16d801100960064011800103ee4c440d58ad481474c4408d4017803217f4332893505ea1be4089814701a205c400b830b0a1a028a00bc5fd04760df400b8c2082e317f411d837d022605c477f80a91fbe2cac2c1842282e3051c49a80d10616465a068c5fd04760df430081470b8a005c2e181130df20bd400c86650192114c180800712f21b1404381f30ac64cd426381d30b161f4449082f902e21704068430193164cd4057c01d015e066a11dc5c505ea00642fe83010ac60efc5668383019208ec4c543bf8602158c37c82f50bfa19940038e131eba09921c1c5c505ea00642fe8481232e095e07a9312828f465c12b826d261e051c89383010ac6095c00c85c505ea17f43328b2b0b0a19547098acd04750c062c18ae1165509e60258b2a84df09bc844861e84af005c17a85fd098e099412b90b52586465a12bc5fd0cca0bd413280071c260df40a3c0170b6e15bc44191968227171437c85fd0cca0bd435086c5028e005c089896508de0e0a089c6f90bfa199417a86a10d8a465c12d8147077d005e37c8473100611cc3328301126a0c442e2867d077e131c0f381e50af6005c13c89cd0226095a239c93508920064332943505ea17f42868eff0152066c3c8919688df26b426343bf8f224c3c1df446d8df20bd42fe8665098e01b459580070d8a107420c8563266a0df2233c91b043d0bb60ef82ec88c32b2c2308c790b86119c0228c7e88cf119c2348acb08c2037c63c446788da31fc640846703a6457c600446788d200fc640846f0a2231d4287846d18fe119c239804518f21a1401185c50a12226a239c467190231f42368c7f0d2e11a40128c7b2572419c429446f88da31fc640846710fa0952236cacb0b8631e4230c1dd08da11a423085b288db1a3c42992b327923002234cacb003231e40ee84b518fe1a3c429881d003231e47a98c7c88cf16dc63c8c010b7a31fc347885325664f240ee8aca809f2c04331800f18e2013a230c1a7007d117e29c84b088b72a540858a9c8177358c5bd80bb01c5116634f9176888b0c4430c8890810b19640428e76821b043463f8445035600fa222cc39003234b43d18d36821b08f469b85ed18722a8408687ab0f5a49f44058445061e2f548b88af8888b224436e860126c60282086c28b0de24fa4a4282f910062cea047c08f021910ce0478b9c84e7023c1394193811e064a216c08f0ab1004e04780128163023c058442b811e2a6209bc08f026d0f4604783d0884b023c7d64413811e3bb2201c08f1e190576047815c8803023c38043ff811e4da21fcc08f101d))) (q (ReplayFast.packedGroup 6 0x3ddc704413f846e05ec11682091c823b9c3328663027e08642e58eb10b5621fa09fc14903063b9c3128f4d01d20104331816d1e4a00f41ce842b03a23cd421d83251e823b640d885871d622cdc09f416d8cca0de420484171e8205b46f14237878e08220e8c0e9172905ee104822d1e0238ac0c886251e0a11040bd80631d9e03a41fc871f07fe497435d86bd0d621ae40e38f77084a39d41ca81d1000108b66d6820908ae1994331887f070a0ebc020822d08ea0de46ce83450d1e164c1d2422d875e35fc33184c31b2a050c0c880651b2205446bc8f7726a218946d8822b8882004a112d3710c5e0e4a058c2190161084674e82191da5083e78c8f21073e3672106cee31b220cd476f42098d621ae431586650c86198c3248e1f10fe168c2e541fda2a603c46c841af830e06ba0f3c129179d06e642a81fd0d1e4ad40dc40d383ce034c6c382191cd1034e10d80d283cf364473882171d2506fe33286bd0d7206fc0f34205848a37346e0823f1b9107de33184c30a9221fa0f9c1f31dd501be6ce8da11b0e01bc6c541f39dae3b6c738806f1d25038607480e11b9907960f28d9d0092361a0f3c8fd03d5017602e86650d7a1ae40f584771bee0e0420b819a83cb00f401d8e7c83a30164170414b828619940a581491bd20d8c70e417b82f638aa0e2d1e5023a2eba0c0c217000105ee0a48d9482e3315c6f8416d88761e12079c6650cc6172a020c041096a05b2020c1710082079416a404181e601046628cb90246067460d404182da170c079804102e2333c0d58c6a808308ac0b685bd049e05b407982bf199e32e40208121169a2a9c65640f3830205b412681d101e605b40bd82f90d261f420bdc0f302f607440e2824f03ba0afc2b586910722079c43a816d154e331c37a8f4b08ba18041538cd083cf4acc1f7418182da170c0f3822a81e70714337817b01e605b412785c3045607748308c6d1fb63072079c16d0b8608ac12781c503a208f42c386030c1250344c18c1d03ba19bc249875f1e5603cc7fc827d0302119c0d29385007a4d2a0e2c16d049a071467181e782f60afc2f487b70fda420c12741d1849e05b42e1816d02f60afc11581eb03ba0c6c5a38fc30d2642c409181d083cb12f40b641d1897a0b520e2cc8702d905ee352816d0b8608ac0bd824f21060774412879d05421f2c260883c82f705b42e1822b0516093c352908303ba4caa0b8c5bd02db05b40b8817b046e0afc3478853038a1ee20bdc16d02f600640b8c02502da05c415f868f10a61ee40e885ed21de2d1a0e8d0ef197505c60b88011045505c60b682bf0d1e214c5c581710f4e07162f48be7197505c60b8816c82f708ac0b8d4a5045905b60b6801919a613fc0b88b4f049e076460f854f0bda33820b8c01102db338411585e9197a0ad460f401582da15ac0b88015004a0da40858205158905c625d80930b92358c0d3805282db00fc0b68093097a34da0b6c1a714cd058e0ee8ac4811b0e8c0464161807e508c0714093812600a40b18093004a41f2092cea309a50466351925881971a7431c86990e2e0a7205ac0252139024e04980b388ea142c732409380da074c06080930ee602ca049c06d03a6024c00c8b5724b102ce9e483aa812700a400c80930c5a215a049c5f9011a0c5433e85290a56030406e86d10126184434788530182413405a87b9006f01b40e9868f10a64acc01b408d80520112033c5550ab635a202fc5d305ae1fec83740298052005c033402980ce0e8c059867d011a00a4019cb010c4a00aa014c0670b8a019c059808d005219f43328b0100be1bc434f80331c3200ac0658333050e1b7c0928bd703a60a247dd828b09a5032e014867d00ce1994580805f016600cc2118e19011a1bc434f85b7089200ac05383330dbe032c344885325660464092909117ad0496332865b0ac2213c25841198cca197c32e845917ad00ce03380b3011a00a433e8b0102c2413437882770bf61a7c1af837306ee16dc384802b019615e42c186010d12214c42c92b30fe61fbc01982870232033c84e40338cca19840e88491006504668bd88c707c21b5458f876f0381033e22d85ed0f662bda066c44f00bd032e87792108167019c00c8029209a1f743fe909c815b03f41e840a3a4ee1a3a033c0ad00521b1c033839905661a6c051868f08f6214c95980cb09e61ee48778a24814702cc051811d14fe04743438ca70d12214c959904281972dd40b640b38976019a056c4b300cd028e2df80668137441c1bd40678412019c04d86dd024e184430e867b00da01ac98782f50bf2449c4e882e48137019c10481270c2219ec378841f0055019e461820880bf1a7c296883080571bc437186b50b2d00a6297802b00be23a408e80290182009403681d310aa2fac5e7849f0f0d017e378850907160d6c3248643051e13a437285971d2a3bfa015c02900560f0a021ca2b1ec62892015c9430a1219f424684b1076a226a014c0290cca1bc41b684bb124a200c1898035005614243e4855f1b3d00d633e9279139a52fc2768c4c805719f4332869f0a5a1742014c0c10d0e130c297848d0cfa387a013d0bf27922e4a011c2fd001e0bba010c1910805004600380170022160c00c8021006a0112010c0070032005c2db85c3002202b442682db0041001e2e18017002216dc00c80070045) (q (ReplayFast.packedGroup 6 0x1ec069801322a6055c1cc80030a1e1994331807f0e3e4c7402b81b900b5039e03d80d300260e647478e69007608fc99340ad8d7619943248063912a0f7c910403d80c6004c010807b0b7e000c051800b032e055c1cc803d015a454c07380f31d4a3a847568e9d1d5210c41f9815d031e3882079c07b00260e6433286430c96198c10c84cb0a3208f4393878f050a0c9402d82cf0089039e00980210b7e000c051800b07323b8c76d8ed71da63b7c21883f302ba063c71340ad8c4a028a01ec039007a3adc70440a380261ac435c809f878e18aa047c6650cc6071203dc013078e008400983990006143c33286bd0d621ae431585bf068e18049d987092456098400e803100ae361c7438e7f1f1a39b473a806308620af470e8e79031e4e140ae937107e20e045d58e7c80af19943318c570126015a02ec2db1ddd015e12a815a80ab004c1cc80551dae132c7504055a2a6004c1cc820d09963aa4a258eac8027004c6ca80130006198c0108da1008201546ce839b1b5215246bf86251b6210fc6c884c3028605440568d7880ab004c6bf80f30cca0de400980211b42015c02a8b9f1aea0fc40348d910006143c33286bd0cc61ae46c3826901a61cbc62b872b012616940ad8db1258210fc21640578b0e19941bc8d910d621ae420b8057292618ac6d4837f1b4a16940fe842f08ee362c6c38183026d0156332837907e2004c5cf8d751b2208a46c34021894e000a009c003094e0104001850f0cca198c009802107420e745fe8f310a92009405186808043010433283790006198c1078ed71e32152431284c31e52050c21f8e3107a23bcc07e81511c11004e02080030d76199433186b907e21774009802107420e747988edb0a9218942618f391c6a015473f821b0452375c2068f2d08760fda02ac39d1db60e84798814308f2000c332805d0432015444a8ea501f21a541c48bc080bb0e7476d80e9007a199403d87270f1e362414040559db6086402a8ea48043010433286b90d7617740018663041e3b5c78c854908f203a431284c31e52050c21f8e311126395c07c80210436086473e8ea100ab09ac0df40219c6200841fb8e7c80433b5c312814301d2000c0108dd500aa35dc11e82811cc21e3470493af01fd00861f886bb0cca1ac435c809f055a10a411e812b09ca0b34373401387e2000c332866300263b6c0108549082e130c6eb814300ba0ab411e824903e239fa02ecedb0436017473f40219db6199435c86bb0d62198c3158f310042130c0a18e35011e109c7968057085e0dfc01881bd1d4a060c212408f8cca023a010c66500423cb4047c34d29261d2ca684021800614f479886b91db603a43328ae907e2018c28783cf085e49343d487e90fce1f9419c935117c210b41ec8f0b098a066491094cb1cb638d42a082628027199435c86bb0bba0104358839f002611d415380210f523cf4018843701ce3a1c04781491c79039e3328476811f3b8c8a980630006086c0e3808f0e4e3c443c7849504ea53f451d82351d8d0086332834d29261d2c70840138cca01041cf83f10cc6130c0a180131dc638f40108f3d069a524c8838ddf028a3a1a010c041073e3b8c35886b90c56050c3328ae9079e10dc07985a500423ab40bf84248043000c22a86bb0c9218441ef853a802711e400186630cca1ae435d85dd0c8e190c3128013069e1ed413894d88027189420b80e10812000c22386630986050c3328ae9002614ec0c4817f00420d0421b86650cc6089439940219e8a38e472f843f1125004e204866515d21aec32483de800708dc332801302f61924321866304120de423a84b10696441c20b923b10ee007435e809b064208e4102822d1722130c0a180e107e204fc0c3802100f60ab438f8db929a6000a010c5ab01a5004e104817b046e04fc116801300420104332866308ea2ff40c9862501ce2b6c020839d02da38d2073c62500820e74332866308ea2ff40c9818701ce11fc0a4816d1e7207dc220815104e6382c73f8179216a375a0b6c66502da110421c8f4503621bfc75a416d830e039c29e816c8327061c073853d00c6198c3128eeb1c4e11040a483ff0ec606bc1f487310b0e064a010c237008208b4104817b027e004c33286430cc6192425884c30286054407381d117fa2b345c380f500da18941158eeb1c4e37ec22080fd004108ae33291d307b608646fa81791b8907460bd82370cc6130c0a881430c92190c258822d041204fc073818703a237a46fd86251c2e11041398413084a37c4151832b1be9074609f8187046e198c2618143045a082403181d106121c7c9d7932f1eee389c312822b1c89074611b86490c86198c258822d0cca074471382190b9616ac71041d1846e198c26181430c92190c258822d0d761ae407e8f9526a205e40e88dcd085208640d88dc483a308b4073813f041210340e88edf087200820e8c13f030e08b4073823700c61994331821903a2191406941d18cca37ac1c48e8f1d5210e49c240138cca198c76b801308ea130c0a181511c6238247ca925d0e4a05e40e384c91baa39f41c48ea08027190c3318649002612c42618b8702a203d4a4c8e088027004c0e8843920d23c720e8ce31029214f40c38ed701d205b6031866307f21d740d7832527e5004e0c38ed700c63c6421e801326a238c40fb814902a2) (ReplayFast.packedGroup 6 0xc014811d180e17fc17a90ef179e017402b801280bb4a9c428921d1165015e35085091d09013608e8029009a2fbc144866d14f22372026c00305ea047401e85ff191a004c02692a70562214c95987c301de0492026c00305ea00f42ff8c8d0026142c489811d1736057c303915f03a609e201ec11d0052234c03681d310aa2fac540849f12d900ee4908040802700f400c804d002601746a44013807a004c026803b09822c1202ac5bf008100ee02a81dd0076004c026803d097e300c68e89fb008100ee026805500ae00ea02ec4c10027004c026803d096a024202dc36900810136049804d0d1e0bc42e3835680af006401e401380aa004c02b81a51915015e01e853d0376024c1788697254e507c429805717ce30c202bc03d21de006468b4055896a00f600981ff097a004c01e8c8b009b004c8778460807b06ac6a1868f009a00f4178404d811a1a3c4298d411a7a17a418380e2807b171c071403b807a3522009c05500ae004c01d868f009a2dac42992b315fa4f1c0714057809a004c01d802905e2006402b868f10a64acc8b5891d187d015e5b68b3129062a7a026c013007600a417886690752074c236804d03ba094202ac53d002600ec0148055004a205a02ac6a5002600ec01482f10d2e0ec485385ed009a005c1f0404d80260f7401d4013897a04bc00982d30cf2170c2e485bd00820454026811f00a23dcc03c8aff15de097455f4051809624fa026ca6f05e6097452f403ba362311401d8d491a3a0a2ca40803d8bd2354a01dc017007602845b98013188a00f46a483a300320bc48a286db1aa500f601d80a116e617c40ef93c907921e6201dcb73188a00ec00c8d490be2077c9e487990f26133c9cf8d53044e52140bb854e807731148a285b705d23522009c013007600f45ef8d4918063474144805116e6013402082b30d2e0abc5f38cfb105211c42df9127160a21a40504051825217c40ef829f0f3a013486a82b2809b0da44f4403d802604741ee4013802600f401d8019228a005c5b98bdf1a3a013417885c50ce201040948bdf05122c1494b89e903b21e643cd8be30fde1fe42db849d01422ca431d821f073a1662026cd1d0252005c5b989c70cfa16dc6a980a1188a156c580802b0c0226e201ec03b0032451400b8b7317be0c148d880bd1609004e01482f10cd21a5c00b8019007a215495383e103b2004c429403d8bb62c840828bdc807712d425e85c9008200f45ec803f051227a41b4803a807b069c2e4804114be288c14489e906d2170c537403b8b8634f201cd12704fe1cd2010c1db0441004e54f8b0300320bec57e400b86e2341c7a98d1080130a8c02240038006002407b83cb0006022c0258087009a054c35c86bd0d761ac46e883948013002435886b90c55002600580030012054c01080090006199435e86630d720b0492b8269080e004c0b840218012000c005815300061aec35c82c1067a01b2009c003029a04ba004c00900170f34001400980121aec33286b90082189477e800b1dea05942d18ef31db2129c2108f010a7e1a02005cefd0082002c1cd8ef28017000c35d86650d7201441bc837f069a012c21340098c4a1aec35880091dea129c2a8400980060f340208ecf1dfa03c429e86bb0cca1ae4034843107363bcc28e805106fe0fc47d1834d08ca109c3f283c5085a3bba001c0130d621ae404f80030012004c2df800a8013002403d864b0cc60084432805c80430024769807b1d3a3664074821100260e643328325050a1e349d785191b56020401c8e7902860d8c70240098d7a1ac4199803d000614bc1a786250076004c004807b00420e64325866310ca531c16d91531dfa3b3c72880011dea3be4217818b016100f6321807b0c960b3c35e86b10666023a01dc3cf00061ac435c862b08aa180403d86650d7a198c049883108ee3f7c069826116222c5c62b8820801300ec001800909ca50e4004800309ca065c04c80130d621ae4259812b2076085201dc0030012139422680130d76199435e86b9007609a40cd8477112a0f9c32093608077000c00484e5079e004c1cc850f0cc612cc25d812b0d8e024c159803b16ce02dc644403b802612cc00483cf0006143c272839902561b1c15986630976024c029810d02463222004c05b0076004c037807b0012034c0f2839922a601fc39487d300aa1ac435c862b0c0208f403d80d30026000c28784bb0552015c0a5403b802601bc00481e500f6034c02d8021073211c4312803b0eca08f499381f2807701ec069802100260e64070803b045e3b6c73f80631bad0026009803d078e1ac435c80090c5501be1e08012807701ec069801307323b7c7418ddb0076018e124932680b700f403d8223002616fc00186bb0cca1ac435c805b06be0ef4315860108aa0a44049806301a611dc6f58427299d018e3328663162e25f4588405b8026198c010807b0b7e36941cc80030d761ae46ce805b01a601bc6d884550c4a0a442108da901260fcc576405b802600846d08d910cca37ac0f58d75047a03946f983fb08c60f1c6d4403d8006065c35d86650c92028c300803d00c6000c28786bd0d72361c1308056807b00f402d83bb0025016e35e80030d72028c30081970a1e02b4130805b00ae39c202dc003032e03cc02d80e681e700e401d8eb71be1016e35e86b904c2)))) (q (q (ReplayFast.packedGroup 6 0x69c6b14039800e3174003804317ee00dc01c8ca10de216dc0508d3714b219cc58b819d03f2004c402831c80870e8c01bc007006e001c037853d002900e600381ab006f358c0038c5d000e030400986ef025634da017c007074602e2014c04b02f9002614b8042800f001c0148008801700b400d802f0691001e00380090d1e214c959800b004a035401c93c703b2046400b868f10a6009401b40398012001c00b868f10a64acc00580250126231c34c8037051616dca11868f10a2487442c87ef16d22d8c334855b21fe180c0688ffa806f00e43dc40078126002401b80d5000e1a3c42992b300724f1c42992b3284611842e38b68807343bc59785ed186d00de049868f10a600dc79d87b8806f0094005c0190013024c06a800921de032c69792a70196214c959810516c1002604980090196301a004c0370196002c25980088017003c01b804507fa12cc2fc80b701aa078c005806d098e2cac048847510e202ac5cb8038808b17e401b80b7254e214c959804500fe032c8778c3480ff01b423a86f7021e508c23440458966002e0e986f701261a1c23b800b0122172c15386010c2623642e0400ba54e214c40e80cb1342002c92c4037825a024c01b804505ea1be42fc92a710a2487447b80130d42015c284806d232e0bd437c92c304b64c3c4b24037806e024c08980130d4217e40078685091a0384136809e806f024c08980130d42123427f8ddd006e0f9406b807f10ca072c079856881af17e4350800f10ae12343428293052a048c0b380d7013e23f2091cddd001e1a84953885b101a00dc28491571442015c28786230156150c22b820282273ec408982f90196465c194400b8196002c8af8b3d18a5044647d811101b9044e95388530ffe1fcc48f40d58196163c091812522be074c08992a710ba214c87780d508c22bdc17d846d153904960498a2e824743bc55e411382261a3c42992b300320582089c0cb0b1d00a62e280288217143402b40cb82161a3c429812303a64acc065949b0225048e065806c82274f2461140cb827e032c347885325ce049435281230aca2074483835f026e010448681e106c24acc11e802512620a34089413f81961a3c42981250246207409b8041121a529409f86a10126009407c84610b8e2bea092c33b019704fc28486a10d1e214c959885d0246024c0658be71a7230dc06a812508c104fe3478853256605249e481dd0fe604dc0208013263e024c57d868f10a60524959814b2792077482690a7027d052e3478853256605249e481dd18bd052634788530fe604dc0208013263e41340498c37187617a4a518dc6828b17fc13486b7034104fe5f38af6826f12ec3478853026e0874959813e826f1a3c42992b310b2048c09b8489027f4b1440a886302c504de0498025100215ac46d410fa186043a091cebf0ad61a3c42992b3024651bca1190da82471a3c42992b3279220540948b2e823b139c009411383ae2e92085c68f10a61fcc959888d0a061e1a082d3c7186903962db867d0dda0e8c35089cd124a034c2e291f680df34b409485030226039425b806e81cb039408e805281cb048c25d804101ca31541458105193635b434b86a11a5a52040858bfd0a1202e4092c2f50249048e6ad8c5501ca35b400983431a59041662a80e502460c940828d6c81cb04dc02980e5034a326a09bc4b701ca36d2095c67d04a503966b48c5501ca004c27c89df08920a2c0af812b0a4a265c5c082f5015a17e4696850d0506074ca4a412b85160394009869911d2250c72c8bed01420be4339855b284a1eac40f84851a5903964ef8449018a2c0433e869f091a14bc1b68943013249e407291ac82470c943658c55064a048ca6e8157116a36d2092c5f70df2015a091c1291a5901be542811f0bce34b409186a10a0e315443187930f364e7c3ac88b5034a055c64d8e3b17f601bc1238b8082472a140098c5525f234b208ec1a71ab50456a6e886302ae1e4c38e84e882273fa462a41058026326c17e815f1a5a03fe09494dc81f317fc285806e81ef2fdc62e83031ae503ce2cf85a9008503c60f5812f01df06144818ffe8107020ca6440e98d7e325a066c36704b1000e00180cc81cf000c0894035800600d2072c0030a590256001809481c3000c0f440d380061d22067c0030c4102f600181f4816f000c49340b580060732058c00318cd02b600194348147000c443409f80060b9a04cc0030b5d02460018232811f000c709408d8006081a043c00328fd0206001939280ff000c48b407b800640f2037c003122501ae001871280d3000c1aa4063800618a202ec0030385015e00186c48087000c330403d803a007c2b4402980520064008803d0abe024c3478025025a43bc021937915ee26fc54e404d8a12004a01ec0290b6e00a400880190bea01342c281d301262fd434488532566015c09690bf007a2ad202bc09317ea1a240968043a1de010a026c02900320d7c096801101263cec5fa868910a61fcc00c8025213a033c02181292399010e42992b30382010c5e982fb163d010e42c87ef10a64acc04981f914820ac48b8877f071900f617d8a9280530474004c0290012015a014c05d007a01340218029023a234c336868910a64acc821812514f2279430089590169017608e8057979e079ca26404d80d600f601e804d025a) (q (ReplayFast.packedGroup 6 0x16f40bb806f03d6068449280370026058496e85571ea6206c41188250fd61f8c3ce802706ce0f4c0cf80cd232a1014120819d01d60cb202ac04b0b7a0012025c0450dda18442db804b0bf216f402a862b128600a42df93b501ea01bc01b905b03a606da02ac02902b5012e014804b004a16f40b6806f20b600da025c5bf00aa16f40f581a1231e18448d1806f008a1b744a1858700521b1c02b80710096417402c91a1006e10d40ce860f1ea61f7c4128775043e106c0c1911480b32b342c640578b7a0684022817703d61b744a18611008201bc33d869f00ae4c442cf85ab0946021a02ac1eb0b7a0b6c36e81a1057a0b8c0a985bd054616fc022805480af01fc257809080ab01041bc817d222e46448c2883b1f71011602285f70dba080430880290dda18ac23584790b7a16dc27d806f00721a642f4855700aa099401281a120ad01562fb86ed0c2216dc100862b0b7e1b0c02a85dd12c501562fb86ed0c2216f4100862b08d61b7423c84fb007216dc03780450b7e0c4418a82db00aa090c02f825f00da138c06540558bee1bb430885bd062a1b7418882db04e20804315846b08f213ec2db8045001e07ac02f931100d901162fb86dd04021844376869f012e16dc2de806f1082041c315896308321034031831104e209b416d80390b6a293c50e800f00d900a605984b5003201bc01480450292077c25a80c1029a00e42f482bb0025011606084b506b200a40098d4d05f203440af80ff029900a625a80c1002600e41e984b50072006403784b310e600a43008820805300e40e980410ad6030443980130c0200a4059817d1142077c0a44029808221cc30080390ad617e400780a302fa4f2c4be40178ad61a6c01287a725961fd41b4803f00de4c7c0a3400d89c60452002c6f9126a001400680f9232e4c5405483e2801b465c00b800d06f2062c2fc82f500821be4014862b04ea01540629247008a131c13285cb074e225430885a30d2a0c8c31b82d102e1011637c85f90c56180400b804500dd015637c85f9005218ac3008017001a062c03782f513160116111897d007100a600282f50bf211fc4c580af0f2100160068029002e01bc17a86f90bf200140c583790e6e015c28680450c5618042e585a1091a00e429980e0808b001400686f905ea17e400b83790052062c39b80570a1a189449291970c4a003400b85cb000a1be417a85f906f200a40c5873700ae1434022898b276a2e1c2058055011a1e4202ace252965011617a85f904ad0016002800d05ea005c37c85f9013600c400f88fd111e2b8443d862a800b00340148041002e01bc002836900a6009400b806f20c200e2014c2f5002e17e40148278800b003402281430082005c03782f5126a1be419285f9047a1cdc02b85090026015420c80a90c56112430085cb0b0e18542d185a50c26037401c8b8f026225ac4238005066603b49d681fb07aa224c7d240559656005c447805905ea17e437c873700ae14241998b0f17710116261800d8072005c03782f50df217e400684710c5618040228eff00aa5252022c01700de1be400685f90b7e0284238862b091221e43fb8799008a036430b893b08aa465c17c876d00261f6425d817106a61e7c22e80d6808b1be42fc800d08e218ac2df893513a6465a006c045224e11f406a89350019035617a85f9008a449c23e898b044623140ad85bf002e01bc11880a10c0605fc2718118808b16fc17a86f90bf2465c9238045286e4e9c18040458df2491c17a801700de18042fc889f0f320b440229423285602e202ac223029d011600b806f00a6077402288250f3a4f240554045802e01bc02981dd1ea600e6022813f007206ac095403981aa00e402a8045027e0bf40d88013026e1f6c07f41b9803201ba0d8c0d5026e00e402a8045027e0bf40af80fe800f001ca45406f800e01ba033c00700cd02ee00380ba821b001c08641af800e291a08dc007023506a600383b6834b001c36440a1800e02820d0c00718ad0676003938c8337001c52b4199800e290a0cbc00718c9064e0038bb4831f001c163418b800e0d120c4c007185d061e0039140830b001c601417f800e2ffa0bec00717f905ee003851682ef001c0d44171800e101a0b6c00728c9059e00393c482cb001c95b4163800e45fa0b0c007229d0576003914482b7001c8994157800e248a0a8c007181905360038cf08297001c5e34149800e2d6a09fc007194104de0038d36825b001c5fb412b800e358a092c0071765048e0038b0c8233001c58d4115800e2392089c00716cd043e0038b7a820b001c5c640f7800e2f92079c0071949035e0038d3a81ab001c62e40d1800e30b2065c007167102e60038ba08157001c61c409f800e2542049c007164d02460038ac680ff001c576406d800e2aa202ac0071ae5014e0038af8808b001c0228c5d00a6004c52c815f10325372029c007187a34dc350804505ea00e495b86f9002e17e403780570a12343c6328ec0808b001c62e8b89008602e403781df27921e643f68d37187a1264729836900aa0282021c007008645fc69b8c5d051600e495b9480808700640038a5918ba00e46b98d6300862fdc07b867107ae004c24685090229010e0038d3714b2358c01c8c3d008631746b982d1068623ac009848d0a12045417c80be8087001c02980070032) (ReplayFast.packedGroup 6 0x180c2c3801321fe3d2c28781a512ae047202cc06700b2032a033c063003201640898343021d018e001810500b317b401c405785da01ba02ac12901ad00b609480aa803b0074016813280a700547f4401b80361e52028c4b7096a05c2027c01511950116009811c80830e6c0204043873a010201ec39f008100de1d08040806b01d4020403380ee0102017c079008100ae262816a8027123400940298c9a0212013c065086500860978ba8803715ac03940178022065a00ac015004a06e401c801703b6006c2818112803705ec0c280250bfe003c05b4017802e05ec0c280250aae140c055801b02ce05cc417401b81561a841928959003618045e2401b822603e42304017804a0614060850301ad00562818052801b008488d8770801312f438140038006009c1d1801700120b242e5400980121a7c00a80cf001a0bda00ac3a30052005401480270cfe00341d180170dda002446082f70162010400d802b097a29da015c029001a0e8c460802502b2416a00dc0a1007201bc0c4815b0065005e00683a3004e00a437685c9014200e403781a1002e45e4460905b05f2063c0c381350335005e00680090d3e033c17b85c9001a0e8c03781a1004e02840178e53104a1e74592801a801300341d184f1002e172401c800900dd006e0b882a0802f00ac013867f109200341d1801716020e5c247809924f21a7c03481ed062a092c6c08029094e272c15c82c30a1a2bac36c801a802f00ac02083a3004e00d4009803d0086005c36f85cb062a009c34f86931215005e006867f0dda09dc1d180270052230400b84bd0d2607ac152803700c201f48cf4017918200341d180270052005a021c03500521432019c835006500f6015803500260104014850d11d200341d18027005200f400bc0a100de019c0178016807b1bb433f86e10c4a00341d184bd054a1a4c078402b804e3b6401580358a5e428a015c0271db2027458083a30cfe2e64418813d081e007c02085cb097a1c54063400d801a000a00dd31102aa0184154400d8022009c014803d0d3200d4050806f0bd200ac006815b0086523c0c9836b0242014a006c01100de003428483150bf204f400d80df018a02a4300935f0e1e2a92015c011008a00a401a806f007a057482d81d3009e18940a280a90055013e0228011006a009c2e585f908e2037a022c0290bf21bb434f800f0215010e06880a500fd00d62e480110bf200a4376869f001e2124a5788570272013c28680e7124a2d0401a403d802200a400ac015007235640d384bd150500de01b8d2b18a64be45414037806e261c01e82a9161606b4569403d808600f460581ad146900f614593c90f321fb401e8b65258e286201ec8bb007a2a22021c0e31abe0bac5bc4037804a00dc0ee804501c600fc145804304162852022c5e90d3600f46de82f2807b06b4230835d255900de15480370516010c9638a9c806f038c0d68ab68067052402180d08057003c42b8088803719fc45f83150221003604f8039001a01ba004c1a120b5000e00180370cea009c376869f0b922c04019801b0012128c3708e59063200f402085c30d26189494c802b124100f601b867500061bb4019869f004e1724580801b0012128c370848f0082170c00782d903c6189404d89208037034c1cb4009806e19d42e186ed0d3e00242fc800f016a0382004c0370cea000c019803d0dda009c02b85c90082170c014869f0d2601144908715003a006c004404583d61c0c98889c915a20aa201ec0370b9219d42e180270d3e0204574837f003a0a5c01e807a806712f401b4009807a0022015c1eb00820fd45d180ee80072c0401b8675024e014401986930b9217dc02284450b861a7c0158003017e0c9c1898597154a1084053808106fd014602286ed006e19d40ca805500b21a4c25e812f00a1016601b85c300aa0de40138abb008a00a428680ad03d61a4c98883db097a04bc04190e0808b00dc2e480370cea009c376804480af1a7c0358212808b1a7c4928045139901562e48036808b034c8fb404383be4f243cc879310164e7c145816e806f009c376803721ba23846e74037806e004401380a1006e001416d800100de010c022404b8bd200e2021c1f90172138c09640378072009c050855b00521bb4012867d006e02440e7806c806f19f401380a10dda00dc065809303f219cc0cc8043238e0c72021c1130cfa094c2978012806f009c050855b006e17dc021815701722efc0d181250c024004015844706f9010e01380a10dda19cc8b887990f261fbc94f928f05f24b349814037804e0284376803700fe03440a5804b01f60b6c002814922e21e643c987ed253e22ec467806f05f2010c33e92cd0345012e01384cc806f00dc00885c5008200a4013805706ca012c01280a10072156c02a812301ee045c9c4810f017619cc97687bb061a09ec15b86051125015601b80110b8a015c020803912aa01540094057821a044a02ac0e5006d012e01b80110b8a0104014803900aa0764087804b0225015601b85c5008200e4014812300a6012e4aa80e5002500de037803703420774022c0050052046a01bc06f0bde009c05090eb00de01143858036808b01bc2f78027014215542b887ed0052048c04884fd11f100de9e480b8804f00a4376861112861b7402285b700960c3c2df804100aa))) (q (ReplayFast.packedGroup 5 0x17dc8ce821700fa00fc0004011802e004c253800513da0cbc1cb913b23ea438419c8477032203f48cd81d5004d002602a86250c4e00ac0098033005e042403880110012008e003804b004607ac02e800f00a223f2004c033005e01c400382a302ea1da4004843f0825004600386250056005c00982a3094e3b646cd8031018611dc028804702ea4c443b4818d27a603f400887a1088210ec9014055802e013a028c007009621c4165888b0589001600380db00aa0012011c0070a2a483c32840078056005c009802d003a013c001800707720dd402b81f900020164470884d0021001e027802500a2008c0034059a4ae1d1c0f7805f04be284202bc3ad06ea0bfc029400986a24762003c009000d00a6004802880ab002437d400592160012029c00905b901460048a76809f0024502404da95e0012025c67900090116379800480871a4c002403f801e261200cc0050b92001425e8005096a0014004812f21ce0064479803f008647ca01fc0050b86002400c82a9173e29dc0ee91a080334b8400284b902861de483d891102f2439a00ac00f03c500260028693000a005425a803f034e00142e48019002e04bc00482a8803300142e18017002a047c041800300a20094010801902761a42015c5c30009005600285c9005604a400a404380b6112a00ac005002e04bc004c015001205a200ac005002e04bc01680391ee6380c33b8037002a43842528d8108a2036c85880bd030100e6a0a870301161c5487090e70192007c020839721c500b62de80048047016c080401d896a001200cc005097a2692004c0050dea170c2de8a13004600240f58337017e1abc015931127a6072400e8061012a055403e8018805700142e18a1303d612d425e812f01060e1c858400980120012011c0050b860de420a840915d2532c570893f281600ac0224019a33a466c0218fb6802f12f400240159ee600f487140138b920012008cfeb2332086c8ea400788c2040c47940058026000c003800502ca005401280110351004e00381af000a066400a81d900250056001800700a2006400281a102ca00440274013804a00442a7802c800f001c00180f30d2e118400880150d4e1e74a118150800f004c0d580068027005c0098019034201bc00a81290006004446586970c6a38340824007802a00440038fe901c5005e00981ab007e000c089801501ae1a5c00c8056802706ac00181650bf20054008801300a6008c02a40138006059400a8011005a038c3d3801924fa01bc15081dd012100460088163002e0046008804b00dd004600885c500c6016402680390bda044c06588ad10ea004c2db80a08027) (q (ReplayFast.packedGroup 3 0x74c1b7802900450036005802b0012005c009800d001e01f47db919d23361c0c0208018801f00ac00b8013001e078c1d98fed0076013400d808f01d10036005802b0012004c008800d1fda00ec7db83db0c4e4c4491588091665003600b8013002a005c0098911007200ac0048025002e008402789a5142200340294011801601140048017002617dc008870324ae244415287d50c5600e4137805f142100462fb802b00260ecc01d8fb71666003c04787d48017001c0058009002e0e3c00b8ba31ee600ac0098b9f1f6e018416f89a48013005c00980710212015401780350012006401e80370056004401d8379173e) (ReplayFast.packedGroup 2 0x86000c00e802d0012005c009802b00160034253800f00220004064800501160eca000c00705460cbc1cb801f06721c547f68f8b1fea3dcc0248065032203f40a08743080206cc0da800124563f5a008c00700523edc0028b34801f001c0e98477005200141cb400d800e00ac00b8013001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41013 : (runProg 6 (evenMask 217) (s41013,get4 s41013 0) p41013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h23 h26 h28 h30 h64 h75 h78 h84 h88 h90 h93 h106 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s41013 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z6857,(R u1 Z4 1)⟩,⟨(R Z942 u23 23),(R Z4756 u84 84),(R Z7754 u28 28),(R Z942 u23 23)⟩,⟨Z1945,(R (R Z5511 u93 93) u106 106),Z1945,Z1945⟩,⟨Z2825,(R Z6131 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z166,(R Z3903 u84 84),(R Z7040 u75 75),Z166⟩,⟨(R (R Z1205 u23 23) u56 56),Z4889,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨Z2078,(R Z5616 u106 106),Z2078,Z2078⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6376,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4250,Z7158,(R u1 Z396 1)⟩,⟨Z1563,(R Z5167 u84 84),Z1563,Z1563⟩,⟨(R u62 Z2365 62),Z5737,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3319,(R Z6558 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4494,Z7383,(R u16 (R u7 Z707 7) 16)⟩,⟨(R Z1763 u106 106),Z5301,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u116 Z2599 116),(R Z5964 u75 75),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3528,Z6747,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3780,(R Z6891 u28 28),(R u65 Z25 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4803 u106 106),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1971,(R Z5531 u93 93),Z1971,Z1971⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z6182 u75 75),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u14 Z264 14),Z4002,Z7060,(R u14 Z264 14)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5066 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2162 u44 44) u58 58),(R Z5648 u117 117),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6418,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4356 u117 117),(R (R Z7216 u75 75) u88 88),(R u14 Z453 14)⟩,⟨Z1604,Z5214,Z1604,Z1604⟩,⟨Z2430,(R Z5768 u106 106),Z2430,Z2430⟩,⟨Z3352,Z6610,Z3352,Z3352⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),Z4552,(R Z7526 u28 28),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1831,(R Z5429 u93 93),Z1831,Z1831⟩,⟨(R u116 Z2644 116),Z6002,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3574,(R Z6769 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R Z6914 u75 75),(R u1 Z41 1)⟩,⟨Z1079,Z4832,Z1079,Z1079⟩,⟨(R u7 Z1997 7),(R Z5561 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6222 u75 75),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4134 u84 84) u93 93),Z7100,(R u71 Z318 71)⟩,⟨Z1376,(R (R Z5108 u84 84) u93 93),Z1376,Z1376⟩,⟨(R u108 Z2287 108),Z5680,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u126 Z3208 126),Z6464,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4399 u93 93),(R Z7258 u75 75),(R Z519 u43 43)⟩,⟨(R u1 Z1672 1),(R Z5243 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u16 Z2469 16),(R Z5819 u117 117),(R u16 Z2469 16),(R u16 Z2469 16)⟩,⟨Z3422,Z6662,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),Z4632,Z7605,(R u65 Z843 65)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5457,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2700 116),Z6046,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3616,Z6805,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3868,(R Z6960 u88 88),Z88⟩,⟨(R Z1124 u88 88),(R Z4861 u106 106),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2052,(R Z5586 u93 93),Z2052,Z2052⟩,⟨(R u121 Z2964 121),Z6272,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4176 u84 84) u117 117),(R Z7129 u28 28),(R u7 Z335 7)⟩,⟨(R Z1445 u84 84),(R (R Z5134 u84 84) u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2321,(R Z5703 u117 117),Z2321,Z2321⟩,⟨Z3258,(R Z6512 u88 88),Z3258,Z3258⟩⟩,⟨⟨Z615,Z4440,(R Z7310 u28 28),Z615⟩,⟨Z1715,(R Z5271 u106 106),Z1715,Z1715⟩,⟨(R u121 Z2541 121),Z5845,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3471,Z6725,Z3471,Z3471⟩⟩,⟨⟨(R u26 Z884 26),Z4691,(R Z7705 u88 88),(R u26 Z884 26)⟩,⟨Z1898,Z5487,Z1898,Z1898⟩,⟨Z2743,Z6084,Z2743,Z2743⟩,⟨Z3675,(R Z6831 u88 88),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,Z6866,(R u1 Z12 1)⟩,⟨Z961,(R (R Z4764 u84 84) u117 117),Z7805,Z961⟩,⟨Z1951,(R Z5516 u93 93),Z1951,Z1951⟩,⟨Z2842,Z6138,Z2842,Z2842⟩⟩,⟨⟨(R Z191 u84 84),Z3923,(R Z7045 u75 75),(R Z191 u84 84)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z4894 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u57 Z2102 57),(R Z5628 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6384,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),Z4319,(R Z7174 u75 75),(R u1 Z404 1)⟩,⟨(R Z1578 u23 23),(R Z5172 u84 84),(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u126 Z2382 126),(R Z5743 u117 117),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3323,Z6572,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z716 7),Z4508,Z7496,(R u7 Z716 7)⟩,⟨Z1771,(R Z5308 u117 117),Z1771,Z1771⟩,⟨Z2626,Z5976,Z2626,Z2626⟩,⟨Z3545,(R (R Z6753 u75 75) u88 88),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,Z6895,(R u65 Z29 65)⟩,⟨Z1041,Z4812,Z1041,Z1041⟩,⟨Z1975,(R Z5536 u93 93),Z1975,Z1975⟩,⟨(R u120 (R u116 Z2921 116) 120),(R (R Z6192 u75 75) u88 88),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨Z289,Z4022,Z7067,Z289⟩,⟨Z1355,(R Z5071 u84 84),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5655,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u126 Z3195 126),Z6426,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4371 u93 93),(R Z7222 u75 75),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5221,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2435,(R Z5773 u106 106),Z2435,Z2435⟩,⟨Z3359,Z6626,Z3359,Z3359⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R Z4566 u106 106),(R Z7568 u28 28),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1845,(R Z5433 u106 106),Z1845,Z1845⟩,⟨(R u116 Z2648 116),Z6010,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3591,Z6773,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3835,Z6920,(R u1 Z45 1)⟩,⟨Z1088,Z4838,Z1088,Z1088⟩,⟨(R u71 Z2013 71),(R Z5566 u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),Z6240,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4143 u84 84),Z7106,(R u71 Z322 71)⟩,⟨(R Z1390 u75 75),(R (R Z5114 u84 84) u93 93),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2299,Z5685,Z2299,Z2299⟩,⟨Z3228,Z6476,Z3228,Z3228⟩⟩,⟨⟨(R u16 Z551 16),(R (R Z4406 u93 93) u117 117),(R Z7266 u75 75),(R u16 Z551 16)⟩,⟨(R u1 Z1678 1),Z5250,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u108 Z2485 108),Z5826,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3428,Z6680,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z851 65),Z4648,Z7613,(R u65 Z851 65)⟩,⟨(R u108 Z1862 108),Z5463,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6054,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3642,Z6809,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,Z6965,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u88 88),(R Z4866 u106 106),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2056 u56 56),Z5592,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3019 57),Z6350,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4196,(R Z7134 u28 28),(R u7 Z340 7)⟩,⟨Z1461,(R Z5142 u84 84),Z1461,Z1461⟩,⟨Z2344,(R Z5710 u106 106),Z2344,Z2344⟩,⟨Z3263,(R Z6524 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z4455 u117 117),(R Z7332 u88 88),(R (R Z649 u78 78) u93 93)⟩,⟨Z1726,(R Z5276 u106 106),Z1726,Z1726⟩,⟨(R Z2556 u117 117),(R Z5858 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3501,(R Z6731 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4702,(R Z7718 u88 88),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z5494,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2777 62),(R Z6102 u75 75),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3691,(R Z6836 u88 88),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,Z6875,(R u1 Z16 1)⟩,⟨(R Z968 u84 84),(R Z4774 u106 106),Z7824,(R Z968 u84 84)⟩,⟨Z1957,(R Z5521 u93 93),Z1957,Z1957⟩,⟨(R u120 Z2856 120),Z6150,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3947,(R Z7050 u75 75),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1254 57),Z4903,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5633,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6404,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4332 u106 106),(R Z7182 u75 75),(R u65 Z422 65)⟩,⟨Z1588,(R Z5181 u84 84),Z1588,Z1588⟩,⟨Z2404,(R Z5749 u117 117),Z2404,Z2404⟩,⟨Z3328,Z6582,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z723 7),(R Z4516 u106 106),(R Z7514 u88 88),(R u7 Z723 7)⟩,⟨(R Z1790 u43 43),(R Z5419 u93 93),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2632,(R Z5986 u88 88),Z2632,Z2632⟩,⟨Z3551,(R Z6757 u75 75),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R Z6901 u75 75),(R u65 Z33 65)⟩,⟨(R Z1049 u23 23),(R (R Z4816 u93 93) u106 106),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u7 Z1984 7),(R (R Z5543 u93 93) u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),(R Z6202 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z296,Z4030,(R Z7085 u28 28),Z296⟩,⟨Z1361,(R Z5096 u84 84),Z1361,Z1361⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5661,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 Z3200 126),Z6438,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4381 u93 93) u106 106),(R (R (R Z7238 u28 28) u75 75) u88 88),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1655 u80 80),(R Z5227 u93 93),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2440 107),(R (R Z5779 u106 106) u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3378,Z6634,Z3378,Z3378⟩⟩,⟨⟨Z811,(R (R Z4576 u106 106) u117 117),(R Z7583 u88 88),Z811⟩,⟨(R u116 Z1850 116),(R Z5439 u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2658,Z6026,Z2658,Z2658⟩,⟨Z3596,Z6793,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,Z6924,(R u65 Z65 65)⟩,⟨(R Z1101 u30 30),Z4843,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2021 71),(R Z5571 u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),(R Z6254 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4160 u84 84),Z7111,(R u71 Z327 71)⟩,⟨Z1426,(R Z5121 u84 84),Z1426,Z1426⟩,⟨Z2306,(R Z5689 u117 117),Z2306,Z2306⟩,⟨(R Z3232 u64 64),(R (R Z6496 u28 28) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4416 u93 93),(R Z7273 u75 75),(R u108 Z588 108)⟩,⟨(R u65 Z1695 65),Z5257,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2504 u80 80),Z5831,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3447,Z6713,Z3447,Z3447⟩⟩,⟨⟨Z859,(R Z4660 u117 117),(R (R Z7633 u28 28) u88 88),Z859⟩,⟨Z1876,(R Z5468 u106 106),Z1876,Z1876⟩,⟨Z2725,(R Z6062 u28 28),Z2725,Z2725⟩,⟨Z3649,Z6813,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z3880,(R Z6984 u88 88),Z141⟩,⟨(R u71 Z1172 71),(R Z4879 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2068 120),Z5601,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3031 57),(R Z6358 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4216 u106 106),Z7146,(R u7 Z344 7)⟩,⟨(R Z1471 u30 30),(R (R Z5150 u84 84) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2348,(R Z5715 u106 106),Z2348,Z2348⟩,⟨(R u126 Z3294 126),(R Z6536 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),Z4467,(R Z7345 u88 88),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1741,(R Z5288 u117 117),Z1741,Z1741⟩,⟨(R (R Z2582 u52 52) u58 58),Z5868,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3509,(R Z6737 u88 88),Z3509,Z3509⟩⟩,⟨⟨(R Z915 u90 90),(R Z4715 u117 117),(R Z7742 u28 28),(R Z915 u90 90)⟩,⟨Z1924,(R Z5499 u117 117),Z1924,Z1924⟩,⟨(R u62 Z2790 62),Z6114,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3707,(R Z6842 u28 28),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,Z6887,(R u65 Z20 65)⟩,⟨Z976,(R Z4780 u117 117),Z976,Z976⟩,⟨Z1965,(R Z5526 u93 93),Z1965,Z1965⟩,⟨(R u120 Z2860 120),Z6168,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3990,Z7056,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u26 Z1296 26),(R Z5061 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2145,(R Z5639 u117 117),Z2145,Z2145⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6411 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z440,Z4347,(R Z7208 u75 75),Z440⟩,⟨(R Z1600 u93 93),(R (R Z5189 u84 84) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2423 u43 43),(R Z5763 u106 106),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3337,Z6602,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z751 71),Z4530,(R Z7522 u28 28),(R u71 Z751 71)⟩,⟨Z1818,(R Z5424 u93 93),Z1818,Z1818⟩,⟨(R Z2637 u52 52),Z5994,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3568,(R Z6763 u75 75),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3809,(R Z6909 u75 75),(R u1 Z37 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4825 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R (R Z5549 u93 93) u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2944 57),(R Z6210 u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4123 u84 84),Z7095,(R u7 Z306 7)⟩,⟨Z1368,(R (R Z5103 u84 84) u93 93),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5667 u106 106),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3204 126),(R Z6450 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z499,(R Z4392 u93 93),(R (R Z7248 u28 28) u75 75),Z499⟩,⟨Z1659,(R Z5233 u93 93),Z1659,Z1659⟩,⟨(R u107 Z2446 107),(R (R Z5785 u106 106) u117 117),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3385,Z6650,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z825 1),(R Z4588 u106 106),(R Z7591 u28 28),(R u1 Z825 1)⟩,⟨(R u116 Z1854 116),(R Z5444 u106 106),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2694 116),(R Z6034 u75 75),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3611,Z6798,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,Z6947,(R u65 Z69 65)⟩,⟨Z1110,Z4853,Z1110,Z1110⟩,⟨Z2032,(R (R Z5577 u93 93) u117 117),Z2032,Z2032⟩,⟨(R u121 Z2960 121),Z6264,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4170 u84 84),(R Z7122 u88 88),(R u71 Z331 71)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5128 u84 84) u106 106),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2316,Z5696,Z2316,Z2316⟩,⟨Z3247,(R Z6504 u88 88),Z3247,Z3247⟩⟩,⟨⟨(R u14 Z602 14),(R Z4429 u106 106),(R Z7284 u75 75),(R u14 Z602 14)⟩,⟨(R u65 Z1703 65),(R Z5264 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2515 57),(R Z5839 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3456,Z6718,Z3456,Z3456⟩⟩,⟨⟨(R u26 Z875 26),Z4671,(R (R Z7690 u28 28) u88 88),(R u26 Z875 26)⟩,⟨Z1893,Z5481,Z1893,Z1893⟩,⟨Z2735,Z6076,Z2735,Z2735⟩,⟨Z3661,Z6823,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z161,Z3884,(R Z6995 u28 28),Z161⟩,⟨Z1193,Z4884,Z1193,Z1193⟩,⟨(R u120 Z2072 120),(R Z5611 u106 106),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3048 121),Z6366,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u88 88),(R Z4238 u117 117),Z7152,(R (R Z386 u80 80) u88 88)⟩,⟨Z1553,(R (R Z5155 u84 84) u106 106),Z1553,Z1553⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z5728 u117 117),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6546 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z4475 u106 106),(R Z7357 u28 28),(R u16 (R u14 Z663 14) 16)⟩,⟨(R Z1759 u106 106),(R Z5294 u117 117),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u116 Z2589 116),Z5958,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3519,Z6741,Z3519,Z3519⟩⟩,⟨⟨Z926,Z4732,(R Z7748 u28 28),Z926⟩,⟨Z1930,(R Z5505 u117 117),Z1930,Z1930⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6124,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3713,Z6848,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z6858,(R u1 Z5 1)⟩,⟨(R Z943 u23 23),(R (R Z4758 u84 84) u106 106),(R Z7756 u28 28),(R Z943 u23 23)⟩,⟨Z1948,(R Z5513 u93 93),Z1948,Z1948⟩,⟨Z2836,(R Z6132 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R Z188 u84 84),Z3914,(R Z7041 u75 75),(R Z188 u84 84)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z4890 u117 117),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨Z2083,Z5625,Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z6378,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4252,Z7160,(R u1 Z398 1)⟩,⟨Z1566,(R (R Z5168 u84 84) u117 117),Z1566,Z1566⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z5739 u117 117),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3320,(R Z6560 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z4497 u117 117),(R Z7491 u28 28),(R u16 (R u7 Z710 7) 16)⟩,⟨(R Z1764 u106 106),Z5302,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u116 Z2602 116),Z5966,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3530,(R Z6748 u75 75),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3782,Z6892,(R u65 Z26 65)⟩,⟨Z1023,Z4805,Z1023,Z1023⟩,⟨Z1972,(R (R Z5532 u93 93) u106 106),Z1972,Z1972⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6184 u75 75),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4010 u106 106),Z7061,(R u14 Z267 14)⟩,⟨Z1341,(R Z5067 u84 84),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z5649 u117 117),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u62 Z3181 62),Z6420,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u26 Z456 26),Z4364,(R (R Z7217 u28 28) u75 75),(R u26 Z456 26)⟩,⟨(R Z1605 u93 93),Z5216,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2432 107),(R Z5769 u106 106),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3353,Z6612,Z3353,Z3353⟩⟩,⟨⟨(R u16 (R u14 Z769 14) 16),(R Z4559 u106 106),(R Z7530 u28 28),(R u16 (R u14 Z769 14) 16)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5430 u93 93),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2645 116),Z6004,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3575,Z6770,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R Z6916 u75 75),(R u1 Z42 1)⟩,⟨Z1080,(R Z4834 u117 117),Z1080,Z1080⟩,⟨(R u71 Z2007 71),(R (R Z5562 u93 93) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2949 121),(R Z6224 u75 75),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4136 u84 84) u93 93),Z7101,(R u71 Z319 71)⟩,⟨Z1378,(R (R Z5109 u84 84) u93 93),Z1378,Z1378⟩,⟨(R u108 (R Z2294 u106 106) 108),Z5681,(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨(R u126 Z3209 126),Z6468,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z546,(R Z4400 u93 93),(R Z7260 u75 75),Z546⟩,⟨(R u1 Z1674 1),Z5246,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2475 u44 44) u64 64),Z5821,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3424,Z6664,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z4636 u117 117),Z7606,(R u65 Z845 65)⟩,⟨(R u108 Z1859 108),Z5458,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6048,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3619,Z6806,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R Z6961 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1125 u88 88),(R Z4862 u106 106),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2053 u56 56),(R Z5588 u106 106),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6276,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4182 u84 84),(R Z7130 u28 28),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5136 u84 84),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2332,(R Z5704 u117 117),Z2332,Z2332⟩,⟨Z3259,(R Z6514 u88 88),Z3259,Z3259⟩⟩,⟨⟨Z618,Z4446,Z7313,Z618⟩,⟨Z1718,(R Z5272 u106 106),Z1718,Z1718⟩,⟨(R u121 Z2542 121),(R Z5848 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3472,Z6726,Z3472,Z3472⟩⟩,⟨⟨Z887,(R Z4694 u117 117),(R Z7706 u88 88),Z887⟩,⟨Z1899,(R Z5490 u117 117),Z1899,Z1899⟩,⟨Z2744,Z6090,Z2744,Z2744⟩,⟨Z3677,(R Z6832 u88 88),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,Z6869,(R u1 Z13 1)⟩,⟨(R Z964 u84 84),(R Z4766 u84 84),Z7809,(R Z964 u84 84)⟩,⟨Z1952,(R (R Z5517 u93 93) u117 117),Z1952,Z1952⟩,⟨(R (R Z2848 u23 23) u56 56),Z6142,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩⟩,⟨⟨(R Z192 u84 84),Z3931,(R Z7046 u75 75),(R Z192 u84 84)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z4896,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2105 u43 43),Z5630,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6392,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),Z4322,(R (R Z7178 u28 28) u75 75),(R u1 Z405 1)⟩,⟨Z1584,(R (R Z5174 u84 84) u117 117),Z1584,Z1584⟩,⟨(R u126 Z2388 126),Z5745,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3325,Z6574,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z719 7),Z4510,(R Z7502 u28 28),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),(R Z5309 u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2629,Z5978,Z2629,Z2629⟩,⟨Z3546,(R (R Z6754 u28 28) u75 75),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,Z6896,(R u65 Z30 65)⟩,⟨(R Z1044 u23 23),(R Z4813 u93 93),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1976,(R (R Z5538 u93 93) u117 117),Z1976,Z1976⟩,⟨(R u120 (R Z2928 u88 88) 120),(R (R Z6194 u28 28) u75 75),(R u120 (R Z2928 u88 88) 120),(R u120 (R Z2928 u88 88) 120)⟩⟩,⟨⟨Z292,Z4023,Z7082,Z292⟩,⟨Z1358,(R Z5072 u84 84),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5657,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R u126 Z3197 126),Z6428,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4372 u93 93),(R Z7224 u75 75),(R (R Z487 u78 78) u90 90)⟩,⟨Z1633,(R Z5222 u93 93),Z1633,Z1633⟩,⟨Z2437,(R (R Z5775 u106 106) u117 117),Z2437,Z2437⟩,⟨Z3372,Z6628,Z3372,Z3372⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R Z4570 u106 106),(R (R Z7578 u28 28) u88 88),(R u16 (R u14 Z774 14) 16)⟩,⟨(R u108 Z1846 108),Z5435,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2649 116),Z6012,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3593,Z6774,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R Z6921 u88 88),(R u65 Z62 65)⟩,⟨Z1089,(R Z4839 u106 106),Z1089,Z1089⟩,⟨(R u71 Z2016 71),(R Z5567 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),Z6244,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4150 u84 84) u106 106),(R Z7107 u88 88),(R u71 Z324 71)⟩,⟨(R Z1391 u75 75),(R (R Z5117 u84 84) u106 106),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2300,Z5686,Z2300,Z2300⟩,⟨Z3229,Z6484,Z3229,Z3229⟩⟩,⟨⟨(R u16 Z557 16),(R (R Z4407 u93 93) u117 117),(R Z7267 u75 75),(R u16 Z557 16)⟩,⟨(R u65 Z1689 65),Z5252,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2486 108),Z5827,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3430,Z6688,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z853 65),Z4650,Z7618,(R u65 Z853 65)⟩,⟨(R u116 Z1863 116),(R Z5465 u106 106),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6056,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3644,Z6810,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R Z6972 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1167 71),(R Z4867 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2059 120),Z5593,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3020 57),Z6352,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4200 u93 93),(R Z7136 u28 28),(R u7 Z341 7)⟩,⟨Z1464,(R (R Z5144 u84 84) u117 117),Z1464,Z1464⟩,⟨Z2345,(R Z5711 u106 106),Z2345,Z2345⟩,⟨(R u126 Z3291 126),(R Z6530 u88 88),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4461,(R Z7333 u28 28),(R (R Z650 u78 78) u93 93)⟩,⟨Z1729,Z5285,Z1729,Z1729⟩,⟨Z2560,(R Z5859 u117 117),Z2560,Z2560⟩,⟨Z3503,Z6732,Z3503,Z3503⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4704,(R Z7724 u88 88),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),(R Z5495 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2780 62),(R Z6104 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3696,(R Z6839 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,Z6882,(R u1 Z17 1)⟩,⟨Z969,Z4776,Z7834,Z969⟩,⟨Z1959,(R (R Z5522 u93 93) u106 106),Z1959,Z1959⟩,⟨(R u120 Z2857 120),Z6151,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3955,(R Z7052 u75 75),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5058 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),(R Z5634 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6406 u88 88),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4340,(R Z7183 u75 75),(R u65 Z430 65)⟩,⟨Z1589,(R Z5182 u84 84),Z1589,Z1589⟩,⟨Z2409,Z5752,Z2409,Z2409⟩,⟨Z3331,Z6584,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z725 7),Z4524,(R Z7515 u88 88),(R u7 Z725 7)⟩,⟨(R Z1791 u43 43),(R Z5420 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2633,(R Z5988 u88 88),Z2633,Z2633⟩,⟨Z3563,(R Z6758 u75 75),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R Z6903 u75 75),(R u65 Z34 65)⟩,⟨(R Z1070 u93 93),(R Z4820 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1986 7),(R (R Z5544 u93 93) u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),(R Z6204 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z297 u78 78),Z4042,Z7088,(R Z297 u78 78)⟩,⟨(R Z1363 u28 28),(R Z5097 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z5664 u106 106),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3201 126),Z6440,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4383 u93 93) u106 106),(R (R Z7240 u75 75) u88 88),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5228 u93 93),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2441,(R Z5781 u106 106),Z2441,Z2441⟩,⟨Z3380,Z6636,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z814 1),(R Z4583 u106 106),(R Z7588 u28 28),(R u1 Z814 1)⟩,⟨Z1851,Z5441,Z1851,Z1851⟩,⟨Z2659,Z6028,Z2659,Z2659⟩,⟨Z3606,Z6794,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z6925,(R u65 Z66 65)⟩,⟨(R Z1102 u30 30),(R Z4845 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),(R (R Z5573 u93 93) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z6256 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4162 u84 84),(R (R Z7118 u28 28) u88 88),(R u71 Z328 71)⟩,⟨Z1427,(R (R Z5123 u84 84) u117 117),Z1427,Z1427⟩,⟨Z2308,Z5691,Z2308,Z2308⟩,⟨(R Z3233 u64 64),(R Z6498 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4419 u93 93),(R Z7275 u75 75),(R u108 Z592 108)⟩,⟨(R u65 Z1698 65),(R Z5258 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,(R Z5833 u117 117),Z2507,Z2507⟩,⟨Z3451,(R Z6714 u75 75),Z3451,Z3451⟩⟩,⟨⟨Z864,Z4666,(R Z7646 u28 28),Z864⟩,⟨Z1879,(R (R Z5469 u106 106) u117 117),Z1879,Z1879⟩,⟨Z2726,Z6068,Z2726,Z2726⟩,⟨Z3651,Z6815,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z156,Z3881,(R Z6985 u88 88),Z156⟩,⟨(R u71 Z1174 71),Z4881,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z5606,Z2069,Z2069⟩,⟨(R u57 Z3033 57),(R Z6360 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4224,Z7147,(R u71 Z361 71)⟩,⟨(R Z1472 u30 30),(R (R Z5151 u84 84) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2351 62),(R Z5716 u106 106),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6538 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),Z4470,(R Z7346 u88 88),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1744,Z5290,Z1744,Z1744⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z5871 u117 117),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3512,(R Z6738 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z4716 u117 117),(R Z7743 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨Z1925,Z5501,Z1925,Z1925⟩,⟨(R u62 Z2792 62),Z6116,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3708,(R Z6843 u28 28),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3775,Z6888,(R u65 Z21 65)⟩,⟨Z982,Z4782,Z982,Z982⟩,⟨Z1966,(R Z5527 u93 93),Z1966,Z1966⟩,⟨Z2868,(R Z6172 u75 75),Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3992,(R Z7057 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5062 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2157 u44 44) u58 58),Z5641,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6412 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4350,(R Z7210 u75 75),(R u26 (R u14 Z446 14) 26)⟩,⟨(R Z1601 u93 93),(R Z5192 u84 84),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2426 u43 43),(R (R Z5764 u106 106) u117 117),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3339,Z6604,Z3339,Z3339⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4536,(R Z7523 u28 28),(R (R Z754 u75 75) u80 80)⟩,⟨Z1819,(R Z5425 u93 93),Z1819,Z1819⟩,⟨(R Z2638 u52 52),Z5996,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3569,Z6765,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,(R Z6910 u75 75),(R u1 Z38 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4826,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R (R Z5550 u93 93) u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),(R Z6212 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4124 u84 84),(R Z7096 u88 88),(R u7 Z308 7)⟩,⟨Z1369,(R (R Z5104 u84 84) u93 93),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2277 107) 108),(R (R Z5668 u106 106) u117 117),(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3205 126),(R Z6452 u88 88),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z514,(R Z4393 u93 93),(R (R Z7249 u28 28) u75 75),Z514⟩,⟨(R u1 Z1663 1),(R Z5234 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2451,(R Z5788 u106 106),Z2451,Z2451⟩,⟨Z3386,Z6652,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z828 1),Z4623,(R Z7592 u28 28),(R u1 Z828 1)⟩,⟨(R u108 Z1855 108),Z5446,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u116 Z2695 116),(R Z6036 u75 75),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3613,Z6800,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R Z6948 u88 88),(R u65 Z70 65)⟩,⟨Z1119,(R Z4855 u117 117),Z1119,Z1119⟩,⟨Z2035,(R Z5579 u93 93),Z2035,Z2035⟩,⟨(R u121 Z2961 121),Z6266,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4171 u84 84),(R Z7123 u88 88),(R u71 Z332 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5130 u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2318,Z5697,Z2318,Z2318⟩,⟨Z3254,(R Z6506 u88 88),Z3254,Z3254⟩⟩,⟨⟨(R u14 Z605 14),(R Z4431 u106 106),Z7307,(R u14 Z605 14)⟩,⟨(R u65 Z1704 65),Z5266,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z5841,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3458,(R Z6720 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z877,(R Z4679 u117 117),(R (R Z7691 u28 28) u88 88),Z877⟩,⟨Z1894,Z5483,Z1894,Z1894⟩,⟨Z2738,Z6078,Z2738,Z2738⟩,⟨Z3663,Z6824,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z162,Z3885,(R Z6996 u28 28),Z162⟩,⟨Z1194,(R Z4885 u117 117),Z1194,Z1194⟩,⟨(R u120 Z2073 120),(R Z5612 u106 106),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3055 121),Z6368,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z387,(R Z4240 u117 117),Z7153,Z387⟩,⟨Z1554,(R (R Z5156 u84 84) u106 106),Z1554,Z1554⟩,⟨(R u62 Z2360 62),Z5730,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3306 126),(R Z6548 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),Z4482,Z7370,(R u16 (R u14 Z665 14) 16)⟩,⟨(R Z1760 u106 106),Z5296,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u116 Z2590 116),Z5959,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3521,Z6742,Z3521,Z3521⟩⟩,⟨⟨Z932,(R Z4751 u84 84),(R Z7749 u28 28),Z932⟩,⟨Z1931,Z5508,Z1931,Z1931⟩,⟨(R u126 Z2815 126),(R Z6126 u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3715,Z6850,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z6860,(R u1 Z6 1)⟩,⟨Z956,(R Z4761 u84 84),(R Z7760 u28 28),Z956⟩,⟨Z1949,(R Z5514 u93 93),Z1949,Z1949⟩,⟨Z2837,Z6134,Z2837,Z2837⟩⟩,⟨⟨Z189,Z3915,(R (R Z7042 u75 75) u88 88),Z189⟩,⟨(R (R Z1207 u23 23) u56 56),Z4892,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R u57 Z2089 57),Z5626,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6380,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4315 u93 93),Z7162,(R u1 Z401 1)⟩,⟨(R Z1574 u23 23),(R Z5170 u84 84),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5741,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3321,(R Z6566 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z4498 u117 117),Z7493,(R u16 (R u7 Z713 7) 16)⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨Z2611,Z5968,Z2611,Z2611⟩,⟨Z3531,(R Z6750 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,Z6893,(R u65 Z27 65)⟩,⟨Z1028,Z4806,Z1028,Z1028⟩,⟨Z1973,(R Z5534 u93 93),Z1973,Z1973⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6188 u75 75),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z270,(R Z4011 u106 106),Z7063,Z270⟩,⟨Z1352,(R Z5068 u84 84),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5652,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u62 Z3191 62),Z6422,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4369 u93 93),(R Z7219 u75 75),(R u26 (R u14 Z457 14) 26)⟩,⟨Z1606,(R Z5218 u117 117),Z1606,Z1606⟩,⟨(R u107 Z2433 107),(R (R Z5770 u106 106) u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3355,Z6618,Z3355,Z3355⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R Z4560 u106 106),Z7551,(R u16 (R u14 Z770 14) 16)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5431,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2646 116),Z6006,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3579,Z6771,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,Z6918,(R u1 Z43 1)⟩,⟨Z1082,Z4836,Z1082,Z1082⟩,⟨(R u71 Z2010 71),(R Z5564 u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2950 121),(R Z6230 u75 75),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4138 u84 84),Z7102,(R u71 Z320 71)⟩,⟨(R Z1388 u75 75),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2295,Z5682,Z2295,Z2295⟩,⟨(R u126 Z3210 126),Z6472,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u16 Z547 16),(R Z4403 u93 93),(R Z7262 u75 75),(R u16 Z547 16)⟩,⟨(R u1 Z1675 1),Z5247,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u108 Z2481 108),Z5822,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3425,Z6670,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z847 65),Z4643,Z7607,(R u65 Z847 65)⟩,⟨(R u116 Z1860 116),(R Z5460 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6050,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3620,(R Z6807 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,Z6963,(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1126 u88 88),(R Z4863 u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2054 u56 56),Z5590,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6284,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4184 u84 84),(R Z7131 u28 28),(R u7 Z337 7)⟩,⟨Z1458,(R (R Z5138 u84 84) u106 106),Z1458,Z1458⟩,⟨Z2336,Z5707,Z2336,Z2336⟩,⟨Z3260,(R Z6516 u88 88),Z3260,Z3260⟩⟩,⟨⟨Z625,Z4450,(R Z7322 u28 28),Z625⟩,⟨Z1723,(R (R Z5273 u106 106) u117 117),Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z5852,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3489,Z6728,Z3489,Z3489⟩⟩,⟨⟨Z897,(R Z4696 u117 117),(R Z7707 u88 88),Z897⟩,⟨Z1902,Z5492,Z1902,Z1902⟩,⟨Z2745,Z6092,Z2745,Z2745⟩,⟨Z3689,(R Z6833 u88 88),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,Z6871,(R u1 Z14 1)⟩,⟨(R Z966 u84 84),(R Z4767 u84 84),Z7818,(R Z966 u84 84)⟩,⟨Z1954,(R Z5519 u93 93),Z1954,Z1954⟩,⟨(R (R Z2849 u23 23) u56 56),Z6144,(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩⟩,⟨⟨Z194,(R Z3935 u106 106),(R Z7047 u75 75),Z194⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z4899 u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5631,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6400,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4328,(R Z7180 u75 75),(R u65 Z418 65)⟩,⟨Z1585,(R Z5176 u84 84),Z1585,Z1585⟩,⟨(R (R Z2396 u78 78) u106 106),Z5746,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3326,Z6576,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z720 7),(R Z4514 u106 106),Z7504,(R u7 Z720 7)⟩,⟨Z1788,Z5312,Z1788,Z1788⟩,⟨Z2630,Z5980,Z2630,Z2630⟩,⟨Z3547,(R Z6755 u75 75),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z6898,(R u65 Z31 65)⟩,⟨(R Z1046 u23 23),(R Z4814 u93 93),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1977,(R Z5540 u93 93),Z1977,Z1977⟩,⟨(R u57 Z2938 57),(R (R Z6196 u28 28) u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z294 u78 78),Z4026,Z7083,(R Z294 u78 78)⟩,⟨Z1359,(R (R Z5088 u84 84) u93 93),Z1359,Z1359⟩,⟨(R u107 Z2226 107),Z5658,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3198 126),Z6430,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4374 u93 93),(R Z7230 u75 75),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5223 u93 93),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u107 Z2438 107),(R Z5777 u106 106),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3373,Z6630,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z777 16),(R Z4571 u106 106),(R Z7580 u88 88),(R u16 Z777 16)⟩,⟨(R u116 Z1847 116),Z5436,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2651,Z6018,Z2651,Z2651⟩,⟨Z3594,Z6776,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3839,(R Z6922 u28 28),(R u65 Z63 65)⟩,⟨Z1095,Z4841,Z1095,Z1095⟩,⟨(R u71 Z2018 71),(R (R Z5568 u93 93) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2954 121),Z6248,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4152 u84 84) u106 106),(R Z7108 u28 28),(R u71 Z325 71)⟩,⟨(R Z1392 u75 75),(R Z5119 u84 84),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2302,Z5687,Z2302,Z2302⟩,⟨Z3230,Z6492,Z3230,Z3230⟩⟩,⟨⟨Z586,(R (R Z4408 u93 93) u117 117),(R Z7269 u75 75),Z586⟩,⟨(R u65 Z1692 65),Z5253,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2491 108),(R Z5828 u117 117),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3443,Z6706,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z854 65),Z4654,Z7622,(R u65 Z854 65)⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5466 u106 106),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z2722,(R Z6058 u88 88),Z2722,Z2722⟩,⟨Z3645,Z6811,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,Z6976,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z4876,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 Z2064 120),(R Z5594 u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3022 57),Z6354,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4212,Z7138,(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1469 u30 30),(R Z5146 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2346,(R Z5712 u106 106),Z2346,Z2346⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6532 u88 88),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4462,Z7336,(R Z651 u93 93)⟩,⟨Z1731,Z5286,Z1731,Z1731⟩,⟨Z2579,Z5862,Z2579,Z2579⟩,⟨Z3505,Z6734,Z3505,Z3505⟩⟩,⟨⟨(R Z913 u84 84),Z4707,(R Z7738 u28 28),(R Z913 u84 84)⟩,⟨(R Z1922 u117 117),Z5497,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2781 62),Z6106,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3703,(R Z6840 u28 28),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z6884 u75 75),(R u1 Z18 1)⟩,⟨Z971,Z4777,Z971,Z971⟩,⟨Z1961,(R Z5524 u93 93),Z1961,Z1961⟩,⟨(R u120 Z2858 120),Z6152,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3978 u84 84),Z7054,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5059 u84 84) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z5636,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3124,(R Z6408 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z431 65),Z4343,(R (R Z7205 u28 28) u75 75),(R u65 Z431 65)⟩,⟨Z1597,(R Z5185 u84 84),Z1597,Z1597⟩,⟨Z2415,(R Z5761 u106 106),Z2415,Z2415⟩,⟨Z3333,Z6592,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),Z4527,(R Z7516 u88 88),(R u71 Z745 71)⟩,⟨(R u107 Z1799 107),(R (R Z5421 u93 93) u106 106),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2634 u52 52),(R Z5990 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3564,(R Z6759 u75 75),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R Z6904 u75 75),Z35⟩,⟨(R Z1072 u117 117),(R (R Z4822 u93 93) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1987 7),(R (R Z5545 u93 93) u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),(R Z6206 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z298 u78 78),Z4046,Z7090,(R Z298 u78 78)⟩,⟨(R Z1364 u28 28),(R (R Z5098 u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z5665 u106 106),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3202 126),Z6446,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4384 u93 93) u106 106),(R (R Z7243 u75 75) u88 88),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5229 u93 93),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2443,(R Z5782 u106 106),Z2443,Z2443⟩,⟨Z3382,Z6642,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z817 1),(R Z4584 u106 106),(R Z7589 u28 28),(R u1 Z817 1)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5442,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2665,Z6030,Z2665,Z2665⟩,⟨Z3609,(R Z6795 u88 88),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,Z6927,(R u65 Z67 65)⟩,⟨Z1107,Z4847,Z1107,Z1107⟩,⟨(R u71 Z2023 71),(R Z5575 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),Z6260,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4163 u84 84),(R Z7120 u88 88),(R u71 Z329 71)⟩,⟨Z1430,(R Z5125 u84 84),Z1430,Z1430⟩,⟨Z2310,Z5693,Z2310,Z2310⟩,⟨(R Z3234 u64 64),(R Z6500 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z4420 u93 93),(R Z7278 u75 75),(R (R Z593 u75 75) u80 80)⟩,⟨(R u65 Z1700 65),Z5260,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z5834 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3452,Z6715,Z3452,Z3452⟩⟩,⟨⟨(R u26 Z866 26),Z4667,(R (R Z7688 u28 28) u88 88),(R u26 Z866 26)⟩,⟨Z1885,(R Z5471 u106 106),Z1885,Z1885⟩,⟨Z2729,Z6070,Z2729,Z2729⟩,⟨Z3656,(R Z6818 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z157,Z3882,(R Z6992 u28 28),Z157⟩,⟨(R u71 Z1175 71),Z4882,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2070 120),(R Z5609 u106 106),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3045 121),(R Z6362 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4227,Z7149,(R u71 Z364 71)⟩,⟨(R u126 Z1541 126),(R (R Z5152 u84 84) u106 106),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2354 62),Z5725,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3303 126),(R Z6542 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4473 u106 106),(R Z7354 u28 28),(R u14 Z657 14)⟩,⟨Z1750,Z5292,Z1750,Z1750⟩,⟨(R Z2585 u58 58),Z5954,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3515,Z6739,Z3515,Z3515⟩⟩,⟨⟨Z917,(R Z4719 u117 117),(R Z7745 u28 28),Z917⟩,⟨Z1926,Z5502,Z1926,Z1926⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6118,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3710,(R Z6845 u28 28),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3776,Z6889,(R u65 Z22 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4799 u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1968,(R (R Z5528 u93 93) u117 117),Z1968,Z1968⟩,⟨Z2869,(R Z6178 u75 75),Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3995 u93 93),(R Z7058 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5063 u84 84) u106 106),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2159 u44 44) u58 58),Z5642,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6414,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4354 u117 117),(R Z7212 u75 75),(R u14 Z447 14)⟩,⟨(R Z1602 u93 93),Z5211,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2427 u43 43),(R Z5766 u106 106),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3341,Z6606,Z3341,Z3341⟩⟩,⟨⟨(R u16 (R u14 Z759 14) 16),(R Z4540 u117 117),(R Z7524 u28 28),(R u16 (R u14 Z759 14) 16)⟩,⟨Z1822,(R Z5426 u93 93),Z1822,Z1822⟩,⟨(R u116 Z2642 116),Z5998,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3570,Z6766,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3821,(R Z6911 u75 75),(R u1 Z39 1)⟩,⟨Z1076,(R Z4828 u106 106),Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5559 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z6214 u75 75),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4130 u84 84),(R Z7097 u28 28),(R u7 Z315 7)⟩,⟨Z1372,(R (R (R Z5105 u84 84) u93 93) u106 106),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z5670 u106 106),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 Z3206 126),(R Z6456 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4394 u93 93),(R (R Z7250 u28 28) u75 75),(R Z515 u43 43)⟩,⟨(R u1 Z1666 1),(R Z5237 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2454,Z5817,Z2454,Z2454⟩,⟨Z3388,Z6654,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z830 1),Z4624,(R Z7594 u28 28),(R u1 Z830 1)⟩,⟨(R u116 Z1856 116),Z5448,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6038,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3614,Z6801,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R Z6949 u28 28),(R u65 Z71 65)⟩,⟨Z1121,Z4857,Z1121,Z1121⟩,⟨Z2041,(R (R Z5582 u93 93) u117 117),Z2041,Z2041⟩,⟨(R u121 Z2962 121),Z6268,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4173 u84 84) u117 117),(R Z7127 u88 88),(R u71 Z333 71)⟩,⟨(R Z1443 u90 90),(R Z5131 u84 84),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2319,(R Z5698 u117 117),Z2319,Z2319⟩,⟨Z3256,(R Z6508 u88 88),Z3256,Z3256⟩⟩,⟨⟨(R u14 Z606 14),(R Z4432 u106 106),Z7308,(R u14 Z606 14)⟩,⟨Z1706,(R Z5269 u106 106),Z1706,Z1706⟩,⟨(R u57 Z2525 57),Z5842,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3469,(R Z6721 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u26 Z879 26),Z4687,(R (R Z7692 u28 28) u88 88),(R u26 Z879 26)⟩,⟨Z1895,(R Z5484 u117 117),Z1895,Z1895⟩,⟨Z2740,Z6080,Z2740,Z2740⟩,⟨Z3668,(R (R Z6829 u28 28) u88 88),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z163,Z3886,Z7002,Z163⟩,⟨Z1199,Z4887,Z1199,Z1199⟩,⟨(R u120 Z2075 120),(R (R Z5613 u106 106) u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6370,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4246,Z7155,(R u1 Z389 1)⟩,⟨Z1557,(R Z5165 u84 84),Z1557,Z1557⟩,⟨(R u62 Z2362 62),Z5732,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3317,(R Z6550 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4486,Z7377,(R (R u14 Z677 14) u30 30)⟩,⟨Z1761,Z5298,Z1761,Z1761⟩,⟨Z2596,Z5960,Z2596,Z2596⟩,⟨Z3524,Z6743,Z3524,Z3524⟩⟩,⟨⟨(R Z938 u23 23),(R (R Z4754 u84 84) u93 93),(R Z7751 u28 28),(R Z938 u23 23)⟩,⟨Z1934,(R Z5509 u93 93),Z1934,Z1934⟩,⟨(R u126 Z2816 126),(R Z6128 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3733,Z6851,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,Z6863,(R u1 Z7 1)⟩,⟨Z958,(R Z4762 u84 84),Z7800,Z958⟩,⟨Z1950,(R Z5515 u93 93),Z1950,Z1950⟩,⟨Z2839,Z6136,Z2839,Z2839⟩⟩,⟨⟨(R Z190 u84 84),(R Z3918 u93 93),(R (R Z7043 u28 28) u75 75),(R Z190 u84 84)⟩,⟨Z1235,Z4893,Z1235,Z1235⟩,⟨(R u57 Z2100 57),Z5627,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z6382,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z402 1),(R Z4316 u93 93),Z7164,(R u1 Z402 1)⟩,⟨(R Z1577 u23 23),(R Z5171 u84 84),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨(R u126 Z2377 126),Z5742,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3322,(R Z6568 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4506,Z7494,(R u16 (R u7 Z714 7) 16)⟩,⟨Z1768,Z5306,Z1768,Z1768⟩,⟨Z2613,Z5974,Z2613,Z2613⟩,⟨Z3534,(R Z6751 u75 75),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,Z6894,(R u65 Z28 65)⟩,⟨Z1032,(R Z4809 u117 117),Z1032,Z1032⟩,⟨Z1974,(R Z5535 u93 93),Z1974,Z1974⟩,⟨(R u120 (R u116 Z2916 116) 120),(R (R Z6190 u75 75) u88 88),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩⟩,⟨⟨Z286,Z4019,Z7065,Z286⟩,⟨Z1353,(R (R Z5069 u84 84) u117 117),Z1353,Z1353⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5653 u106 106),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6424,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u14 Z458 14),(R Z4370 u93 93),(R Z7220 u75 75),(R u14 Z458 14)⟩,⟨(R u16 Z1614 16),Z5220,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2434 107),(R Z5772 u106 106),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3357,Z6620,Z3357,Z3357⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R Z4564 u106 106),Z7560,(R u16 (R u14 Z771 14) 16)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5432,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2647 116),Z6008,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3589,Z6772,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,Z6919,(R u1 Z44 1)⟩,⟨Z1086,Z4837,Z1086,Z1086⟩,⟨(R u71 Z2012 71),(R Z5565 u93 93),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),(R Z6232 u75 75),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4142 u84 84),Z7104,(R u71 Z321 71)⟩,⟨Z1389,(R (R Z5113 u84 84) u93 93),Z1389,Z1389⟩,⟨Z2297,(R Z5683 u117 117),Z2297,Z2297⟩,⟨Z3211,Z6474,Z3211,Z3211⟩⟩,⟨⟨Z548,(R Z4404 u93 93),(R Z7265 u75 75),Z548⟩,⟨(R u1 Z1677 1),(R Z5248 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2482,(R Z5824 u117 117),Z2482,Z2482⟩,⟨Z3427,Z6672,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),Z4644,Z7611,(R u65 Z849 65)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5462,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u116 Z2706 116),Z6052,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3633,(R Z6808 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,Z6964,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R Z4864 u106 106) u117 117),Z1127,Z1127⟩,⟨(R Z2055 u56 56),Z5591,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3018,Z6292,Z3018,Z3018⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4187 u84 84),(R Z7132 u28 28),(R u16 (R u7 Z339 7) 16)⟩,⟨Z1459,(R Z5141 u84 84),Z1459,Z1459⟩,⟨Z2342,(R Z5709 u106 106),Z2342,Z2342⟩,⟨Z3261,(R Z6522 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4452,Z7325,(R (R Z646 u78 78) u93 93)⟩,⟨Z1724,(R Z5275 u106 106),Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z5855,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3498,Z6730,Z3498,Z3498⟩⟩,⟨⟨Z909,Z4701,(R Z7713 u88 88),Z909⟩,⟨Z1919,Z5493,Z1919,Z1919⟩,⟨Z2772,Z6100,Z2772,Z2772⟩,⟨Z3690,(R Z6834 u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,Z6873,(R u1 Z15 1)⟩,⟨(R Z967 u84 84),(R Z4770 u93 93),Z7820,(R Z967 u84 84)⟩,⟨Z1955,(R Z5520 u93 93),Z1955,Z1955⟩,⟨(R (R Z2850 u23 23) u56 56),Z6148,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3943,(R Z7048 u75 75),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R Z4900 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5632,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6402,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4331 u106 106),(R Z7181 u75 75),(R u65 Z421 65)⟩,⟨Z1586,(R Z5177 u84 84),Z1586,Z1586⟩,⟨Z2401,(R Z5748 u117 117),Z2401,Z2401⟩,⟨Z3327,Z6580,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z722 7),(R Z4515 u106 106),(R (R Z7512 u28 28) u88 88),(R u7 Z722 7)⟩,⟨(R Z1789 u43 43),(R Z5418 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2631,Z5984,Z2631,Z2631⟩,⟨Z3550,(R Z6756 u75 75),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z6900,(R u65 Z32 65)⟩,⟨(R Z1047 u23 23),(R Z4815 u93 93),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u7 Z1981 7),(R Z5541 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),(R Z6200 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4027,(R Z7084 u88 88),(R Z295 u78 78)⟩,⟨Z1360,(R (R Z5092 u84 84) u106 106),Z1360,Z1360⟩,⟨(R u107 Z2232 107),(R Z5659 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3199 126),Z6432,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),(R Z4380 u93 93),(R Z7233 u75 75),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,⟨(R Z1654 u88 88),(R (R Z5225 u93 93) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u107 Z2439 107),(R Z5778 u106 106),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3375,Z6632,Z3375,Z3375⟩⟩,⟨⟨(R u16 Z783 16),(R Z4572 u106 106),(R Z7581 u88 88),(R u16 Z783 16)⟩,⟨(R u108 Z1849 108),Z5437,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2655,Z6020,Z2655,Z2655⟩,⟨Z3595,Z6778,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,Z6923,(R u65 Z64 65)⟩,⟨(R Z1098 u30 30),Z4842,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2019 71),(R Z5570 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z6252 u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4158 u84 84),Z7110,(R u71 Z326 71)⟩,⟨(R Z1393 u75 75),(R Z5120 u84 84),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2304,Z5688,Z2304,Z2304⟩,⟨Z3231,(R (R Z6494 u28 28) u88 88),Z3231,Z3231⟩⟩,⟨⟨(R u108 Z587 108),(R Z4415 u93 93),(R Z7271 u75 75),(R u108 Z587 108)⟩,⟨(R u65 Z1694 65),Z5256,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2497 108),Z5830,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3445,Z6708,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z856 65),(R Z4659 u117 117),Z7624,(R u65 Z856 65)⟩,⟨Z1871,(R Z5467 u106 106),Z1871,Z1871⟩,⟨Z2723,(R Z6060 u88 88),Z2723,Z2723⟩,⟨Z3647,Z6812,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R (R Z6982 u28 28) u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z4877,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,(R Z5598 u106 106),Z2067,Z2067⟩,⟨(R u57 Z3029 57),Z6356,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4215 u106 106),Z7145,(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1470 u30 30),(R (R Z5149 u84 84) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2347,(R (R Z5713 u106 106) u117 117),Z2347,Z2347⟩,⟨(R u126 Z3293 126),(R Z6534 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),Z4464,Z7340,(R u16 (R u14 Z653 14) 16)⟩,⟨Z1735,Z5287,Z1735,Z1735⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z5864 u117 117),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3506,Z6735,Z3506,Z3506⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z4714 u117 117),(R Z7741 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z5498,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2789 62),Z6108,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3706,(R Z6841 u28 28),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,Z6885,(R u65 Z19 65)⟩,⟨Z973,Z4778,Z973,Z973⟩,⟨Z1963,(R Z5525 u93 93),Z1963,Z1963⟩,⟨(R u120 Z2859 120),Z6166,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3979 u84 84),Z7055,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5060 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2141,Z5637,Z2141,Z2141⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6410 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z436 u75 75),Z4344,(R Z7207 u75 75),(R Z436 u75 75)⟩,⟨Z1598,(R (R Z5188 u84 84) u117 117),Z1598,Z1598⟩,⟨Z2417,(R Z5762 u106 106),Z2417,Z2417⟩,⟨Z3335,Z6600,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z746 71),Z4528,(R Z7517 u88 88),(R u71 Z746 71)⟩,⟨Z1814,(R Z5423 u93 93),Z1814,Z1814⟩,⟨(R Z2635 u52 52),(R Z5992 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3566,(R Z6761 u75 75),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3808,(R (R Z6906 u75 75) u88 88),(R u1 Z36 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4824 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R (R (R Z5547 u93 93) u106 106) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2943 57),(R Z6208 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4121 u84 84),Z7092,(R u7 Z304 7)⟩,⟨(R Z1365 u28 28),(R (R Z5102 u84 84) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z5666 u106 106),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3203 126),Z6448,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z496,(R Z4391 u93 93),(R (R Z7245 u75 75) u88 88),Z496⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5231 u93 93) u117 117),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u107 Z2444 107),(R (R Z5784 u106 106) u117 117),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3384,Z6644,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z823 1),(R Z4587 u106 106),(R Z7590 u28 28),(R u1 Z823 1)⟩,⟨(R u108 Z1853 108),Z5443,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6032,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3610,(R Z6796 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,Z6946,(R u65 Z68 65)⟩,⟨Z1108,(R Z4849 u106 106),Z1108,Z1108⟩,⟨Z2030,(R Z5576 u93 93),Z2030,Z2030⟩,⟨(R u121 Z2959 121),Z6262,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4168 u84 84),(R Z7121 u88 88),(R u71 Z330 71)⟩,⟨Z1439,(R Z5127 u84 84),Z1439,Z1439⟩,⟨Z2313,(R Z5694 u117 117),Z2313,Z2313⟩,⟨(R Z3235 u64 64),(R Z6502 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z599,Z4422,(R Z7280 u75 75),Z599⟩,⟨(R u65 Z1701 65),Z5262,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z5837,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3454,Z6717,Z3454,Z3454⟩⟩,⟨⟨(R u26 Z873 26),Z4668,(R (R Z7689 u28 28) u88 88),(R u26 Z873 26)⟩,⟨Z1888,(R Z5472 u106 106),Z1888,Z1888⟩,⟨Z2731,Z6074,Z2731,Z2731⟩,⟨Z3658,(R Z6819 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z160,Z3883,(R Z6993 u28 28),Z160⟩,⟨(R Z1177 u88 88),Z4883,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2071,(R Z5610 u106 106),Z2071,Z2071⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6364 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4234,Z7151,(R u71 Z367 71)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z5153 u84 84) u106 106) u117 117),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u62 Z2356 62),Z5726,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6544 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4474 u106 106),(R Z7356 u28 28),(R u14 Z661 14)⟩,⟨Z1757,Z5293,Z1757,Z1757⟩,⟨(R (R Z2586 u52 52) u58 58),Z5956,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3517,Z6740,Z3517,Z3517⟩⟩,⟨⟨Z919,(R Z4720 u117 117),(R Z7747 u28 28),Z919⟩,⟨Z1928,(R Z5504 u117 117),Z1928,Z1928⟩,⟨(R u126 (R u120 Z2812 120) 126),Z6120,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3712,(R Z6847 u28 28),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3778,(R Z6890 u88 88),(R u65 Z23 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4800,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1969,(R Z5530 u93 93),Z1969,Z1969⟩,⟨(R Z2877 u117 117),(R Z6180 u75 75),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z247,Z3997,Z7059,Z247⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5065 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2161 u58 58),Z5645,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6416,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R Z4355 u117 117),(R Z7214 u75 75),(R u26 (R u14 Z452 14) 26)⟩,⟨(R Z1603 u93 93),(R Z5212 u106 106),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2428 107),(R Z5767 u106 106),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3351,Z6608,Z3351,Z3351⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),Z4548,(R Z7525 u28 28),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1825,(R (R Z5427 u93 93) u117 117),Z1825,Z1825⟩,⟨(R u116 Z2643 116),Z6000,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3572,(R Z6768 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R Z6912 u75 75),(R u1 Z40 1)⟩,⟨Z1077,Z4830,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5560 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z6216 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z4131 u84 84),Z7099,(R (R u7 Z317 7) u23 23)⟩,⟨Z1374,(R (R Z5107 u84 84) u93 93),Z1374,Z1374⟩,⟨(R u108 Z2286 108),(R Z5671 u106 106),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 Z3207 126),Z6460,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4396 u93 93),(R (R Z7252 u28 28) u75 75),(R Z518 u43 43)⟩,⟨(R u1 Z1668 1),Z5241,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u16 Z2463 16),Z5818,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3390,Z6656,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z840 65),Z4630,(R Z7596 u28 28),(R u65 Z840 65)⟩,⟨Z1857,(R Z5454 u106 106),Z1857,Z1857⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6040,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3615,Z6803,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z87,Z3866,Z6953,Z87⟩,⟨(R Z1123 u88 88),(R Z4860 u106 106),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2048,(R (R Z5583 u93 93) u117 117),Z2048,Z2048⟩,⟨(R u121 Z2963 121),Z6270,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R (R Z4175 u84 84) u117 117),(R Z7128 u28 28),Z334⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5132 u84 84),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2320,Z5700,Z2320,Z2320⟩,⟨Z3257,(R Z6510 u88 88),Z3257,Z3257⟩⟩,⟨⟨(R u14 Z609 14),Z4439,(R Z7309 u88 88),(R u14 Z609 14)⟩,⟨Z1712,(R Z5270 u106 106),Z1712,Z1712⟩,⟨(R u121 Z2535 121),(R Z5843 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3470,Z6723,Z3470,Z3470⟩⟩,⟨⟨(R u26 Z882 26),Z4688,(R (R Z7696 u28 28) u88 88),(R u26 Z882 26)⟩,⟨Z1897,Z5486,Z1897,Z1897⟩,⟨Z2741,Z6082,Z2741,Z2741⟩,⟨Z3670,(R Z6830 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z164,Z3895,(R Z7039 u75 75),Z164⟩,⟨(R Z1203 u23 23),Z4888,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u120 Z2076 120),(R Z5615 u106 106),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3057 121),Z6374,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4248,Z7157,(R u1 Z392 1)⟩,⟨Z1560,(R Z5166 u84 84),Z1560,Z1560⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5736,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3318,(R Z6552 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z705,Z4490,Z7378,Z705⟩,⟨(R Z1762 u106 106),(R Z5299 u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u116 Z2598 116),(R Z5962 u75 75),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3525,Z6745,Z3525,Z3525⟩⟩,⟨⟨(R Z940 u23 23),(R Z4755 u84 84),(R Z7753 u28 28),(R Z940 u23 23)⟩,⟨Z1937,(R Z5510 u93 93),Z1937,Z1937⟩,⟨(R u126 Z2818 126),(R Z6130 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3735,Z6853,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41013 ok41013)
