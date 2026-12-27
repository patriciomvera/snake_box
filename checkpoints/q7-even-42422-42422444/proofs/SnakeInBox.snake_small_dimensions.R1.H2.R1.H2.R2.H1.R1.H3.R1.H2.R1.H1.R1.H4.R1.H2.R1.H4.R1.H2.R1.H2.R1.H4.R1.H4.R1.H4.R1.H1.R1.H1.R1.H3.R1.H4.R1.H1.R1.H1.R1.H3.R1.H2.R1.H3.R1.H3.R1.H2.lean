import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s16934 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1026940575230492744) (lf 155653) (lf 155653)) (node (lf 3959857203) (lf 111061009776666) (lf 3959857203) (lf 3959857203)) (lf 1076488969238724782) (lf 126458468032614)) (node (node (lf 11610988677) (lf 126458870612070) (lf 11610988677) (lf 11610988677)) (lf 114362699776136) (lf 3252619) (lf 1035937875927810120)) (node (node (lf 1777825) (lf 1103496268921569316) (lf 1777825) (lf 1777825)) (lf 52232775720983) (lf 3522871) (lf 1035922480751755308)) (node (node (lf 11879637129) (lf 7231799291609604079624) (lf 11879637129) (lf 11879637129)) (lf 1876069) (lf 10470088824) (lf 1026930672914726970))) (node (node (node (lf 1597579) (lf 8855473093253559795784) (lf 1597579) (lf 1597579)) (node (lf 12684984476) (lf 7969786166841337839658) (lf 12684984476) (lf 12684984476)) (lf 811059) (lf 1080989262411497483)) (node (node (lf 1695879) (lf 8855491124144743727206) (lf 1695879) (lf 1695879)) (lf 14027366541) (lf 3162383) (lf 15033663608)) (node (node (lf 720662262378037388) (lf 16845766704) (lf 720662262378037388) (lf 720662262378037388)) (lf 15101272279) (lf 3162443) (lf 8456241204)) (node (node (lf 1053937981860438154) (lf 93467615510536) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 130857387704486) (lf 128651921014836) (lf 1035953265466703930))) (node (node (node (lf 13221798021) (lf 8634103164865969160278) (lf 13221798021) (lf 13221798021)) (lf 13490495621) (lf 2007269) (lf 131950724448368)) (node (node (lf 14026940557) (lf 137997836664840) (lf 14026940557) (lf 14026940557)) (lf 16040730831) (lf 3211553) (lf 1035922479140732972)) (node (node (lf 123705863938193) (lf 1103500669115629636) (lf 123705863938193) (lf 123705863938193)) (lf 122610245099727) (lf 3539307) (lf 14630715444)) (node (node (lf 846773498580123788) (lf 1071931485487415304) (lf 846773498580123788) (lf 846773498580123788)) (lf 1925227) (lf 109960223064128) (lf 1080973869248479296))) (node (node (node (lf 1646729) (lf 1080990369036763238) (lf 1646729) (lf 1646729)) (lf 4899528773) (lf 2105595) (lf 14631010362)) (node (node (lf 10537312403) (lf 16442884116) (lf 10537312403) (lf 10537312403)) (lf 123709085524113) (lf 3375405) (lf 963864886311043116)) (node (node (lf 11611185315) (lf 76974940848136) (lf 11611185315) (lf 11611185315)) (lf 1859683) (lf 3219847) (lf 126452293746740)) (node (node (lf 1071953480082866342) (lf 675621312663830548) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 69826572574823) (lf 1080973869248479239) (lf 1080989262411497536)))) (node (node (node (node (lf 548899) (lf 1026943873765376072) (lf 548899) (lf 548899)) (node (lf 169328347856916) (lf 936836688792567840) (lf 169328347856916) (lf 169328347856916)) (lf 62129856716849) (lf 14630715403)) (node (node (lf 385041) (lf 131956428750960) (lf 385041) (lf 385041)) (lf 1663051) (lf 3449251) (lf 123159664885846)) (node (node (lf 1270031589404983306) (lf 1103489671985922086) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 1108007568621101266) (lf 3473723) (lf 94566456688684)) (node (node (lf 1351817) (lf 7969669054559328321544) (lf 1351817) (lf 1351817)) (lf 125909316706469) (lf 1035922479140667403) (lf 109959619084346))) (node (node (node (lf 7158066364012550996100) (lf 1053952272021405768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1597507) (lf 111062486171696) (lf 1597507) (lf 1597507)) (lf 2056437) (lf 125352782102539)) (node (node (lf 1140957193) (lf 126452293894246) (lf 1140957193) (lf 1140957193)) (lf 13960249484) (lf 3293455) (lf 125354795532388)) (node (node (lf 846764701413179532) (lf 1103500667773452336) (lf 846764701413179532) (lf 846764701413179532)) (lf 122610245001371) (lf 3391829) (lf 1026930672914726964)) (node (node (lf 26941055131685) (lf 7969786148149640167432) (lf 26941055131685) (lf 26941055131685)) (lf 7584145509) (lf 8456142859) (lf 125352782102586))) (node (node (node (lf 319495) (lf 1035945570093285462) (lf 319495) (lf 319495)) (lf 47833655337027) (lf 991351) (lf 1035922482765021228)) (node (node (lf 1204243) (lf 1103500665089097736) (lf 1204243) (lf 1204243)) (lf 1712209) (lf 3227941) (lf 1053936877918699564)) (node (node (lf 2617548835) (lf 134704670638150) (lf 2617548835) (lf 2617548835)) (lf 123710025179345) (lf 3482023) (lf 128657893703732)) (node (node (lf 3288719403) (lf 666609715362562060) (lf 3288719403) (lf 3288719403)) (lf 1630363545429098538) (lf 131950455947328) (lf 1026938369496236096))) (node (node (node (lf 352267) (lf 128657491165290) (lf 352267) (lf 352267)) (lf 44535120453641) (lf 2007229) (lf 131951865233466)) (node (node (lf 5838659603) (lf 1103478675795738646) (lf 5838659603) (lf 5838659603)) (lf 680003) (lf 3211569) (lf 1035947772606201900)) (node (node (lf 15369347237) (lf 8781280757807751200776) (lf 15369347237) (lf 15369347237)) (lf 7181492323) (lf 3408255) (lf 131949449314356)) (node (node (lf 35737416605713) (lf 792714902975676436) (lf 35737416605713) (lf 35737416605713)) (lf 110620845065368920025317422) (lf 109960491892808) (lf 1080990361923141696)))) (node (node (node (node (lf 1204357) (lf 123158725066824) (lf 1204357) (lf 1204357)) (node (lf 170432221560854) (lf 7969759141945038684196) (lf 170432221560854) (lf 170432221560854)) (lf 141303419117745) (lf 125359358771211)) (node (node (lf 81605370723245044590002182) (lf 1035953266674679908) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 14698537163) (lf 3211529) (lf 15034171548)) (node (node (lf 981870491076804746) (lf 1103512761730449446) (lf 981870491076804746) (lf 981870491076804746)) (lf 1108007568621101206) (lf 3408193) (lf 126450682773556)) (node (node (lf 32438747504683) (lf 720650711867850760) (lf 32438747504683) (lf 32438747504683)) (lf 1892455) (lf 94566053412875) (lf 126458467762234))) (node (node (node (lf 1409392645) (lf 109959619477576) (lf 1409392645) (lf 1409392645)) (node (lf 14161633475) (lf 14496235590) (lf 14161633475) (lf 14161633475)) (lf 2023651) (lf 1080990361923141643)) (node (node (lf 2214731785) (lf 1103458883646619656) (lf 2214731785) (lf 2214731785)) (lf 7449747535) (lf 3227927) (lf 126454307209318)) (node (node (lf 2080595991) (lf 16845979722) (lf 2080595991) (lf 2080595991)) (lf 1126020317460381850) (lf 3391845) (lf 109959216431156)) (node (node (lf 1351106279510458404) (lf 114358336749576) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 7584145481) (lf 126450682773515) (lf 1080992560946430010))) (node (node (node (lf 1368199) (lf 131956429504624) (lf 1368199) (lf 1368199)) (lf 56630151012419) (lf 7986798679) (lf 15033663540)) (node (node (lf 10403094675) (lf 1103478675124649996) (lf 10403094675) (lf 10403094675)) (lf 16174948559) (lf 3260711) (lf 94566053576748)) (node (node (lf 12013838499) (lf 1130534361910591562) (lf 12013838499) (lf 12013838499)) (lf 141302345441489) (lf 3539315) (lf 1035953265466703924)) (node (node (lf 7449468971) (lf 7969732107153134878732) (lf 7449468971) (lf 7449468971)) (lf 129207851638955) (lf 9060728896) (lf 14630715456))) (node (node (node (lf 1400971) (lf 1035953273654001764) (lf 1400971) (lf 1400971)) (lf 5973286981) (lf 210015244697694) (lf 15033663552)) (node (node (lf 117657878806662) (lf 1103478676466827296) (lf 117657878806662) (lf 117657878806662)) (lf 14698569923) (lf 3375413) (lf 123156846018604)) (node (node (lf 3154436131) (lf 7231790284410349322248) (lf 3154436131) (lf 3154436131)) (lf 15504023779) (lf 109961632899144) (lf 15032909882)) (node (node (lf 11879702701) (lf 936830091722801172) (lf 11879702701) (lf 11879702701)) (lf 132507192058063) (lf 123159664746582) (lf 128650914381888)))) (node (node (node (node (lf 1335431) (lf 8855464086054305038408) (lf 1335431) (lf 1335431)) (node (lf 172627285393434) (lf 972867685371658276) (lf 172627285393434) (lf 172627285393434)) (lf 1153054011731607728) (lf 15033491576)) (node (node (lf 1695889) (lf 1053967665586847844) (lf 1695889) (lf 1695889)) (lf 8634058124478159274122) (lf 3326217) (lf 14631010424)) (node (node (lf 86322065875085) (lf 134701583482922) (lf 86322065875085) (lf 86322065875085)) (lf 8120901719) (lf 3162439) (lf 125351036977204)) (node (node (lf 90068884532267569981440010) (lf 90169080578056) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6912794663) (lf 109960223064116) (lf 126458870415418))) (node (node (node (lf 13221568645) (lf 1053965472469172310) (lf 13221568645) (lf 13221568645)) (node (lf 13490495683) (lf 972885277557702724) (lf 13490495683) (lf 13490495683)) (lf 2056403) (lf 126453166358630)) (node (node (lf 5436088337) (lf 16442785800) (lf 5436088337) (lf 5436088337)) (lf 6375989319) (lf 3195163) (lf 10470015096)) (node (node (lf 1297071879269629968) (lf 16443621486) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 1576312102153994270) (lf 3309929) (lf 15034171444)) (node (node (lf 97318390243469) (lf 7969876220142187741192) (lf 97318390243469) (lf 97318390243469)) (lf 8121000009) (lf 8053538823) (lf 963880277192015936))) (node (node (node (lf 9740205138888510980100) (lf 1080989269525135460) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 98531217821735768226848774) (lf 8121147481) (lf 131951865233460)) (node (node (lf 7748434236364146507923) (lf 1103496267310956556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 14027399313) (lf 3195179) (lf 8855337969871575646252)) (node (node (lf 1351717) (lf 5903588682303826657288) (lf 1351717) (lf 1351717)) (lf 1013431976446263456) (lf 3424633) (lf 125352782102580)) (node (node (lf 16040468655) (lf 96766418878476) (lf 16040468655) (lf 16040468655)) (lf 1126029114627145898) (lf 1026930675263766600) (lf 15033368640))) (node (node (node (lf 1206973497100812292) (lf 125359358984292) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 5436416009) (lf 3162371) (lf 963880281889751112)) (node (node (lf 1220745) (lf 1103478676735262756) (lf 1220745) (lf 1220745)) (lf 729109) (lf 3522869) (lf 1026915281094344748)) (node (node (lf 1035923583015338118) (lf 7969660047360073564168) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 15772475619) (lf 125354795688036) (lf 8053588026)) (node (node (lf 16174686381) (lf 111060741341206) (lf 16174686381) (lf 16174686381)) (lf 1080995317913796814) (lf 117656804851798) (lf 8412679177889687191624))))) (node (node (node (node (node (lf 548869) (lf 1080983770759037000) (lf 548869) (lf 548869)) (node (lf 483379) (lf 7453250305681208459296) (lf 483379) (lf 483379)) (lf 1974385) (lf 126458467762187)) (node (node (lf 11611119757) (lf 1080992568462671978) (lf 11611119757) (lf 11611119757)) (lf 118760746287240) (lf 3260675) (lf 1080973872201597000)) (node (node (lf 1777801) (lf 1103512761596231716) (lf 1777801) (lf 1777801)) (lf 48934106488855) (lf 3359035) (lf 1053936878858616876)) (node (node (lf 1368201) (lf 675614715594063880) (lf 1368201) (lf 1368201)) (lf 6778806309) (lf 10469965835) (lf 1035937872303685690))) (node (node (node (lf 1335443) (lf 1035937873511891016) (lf 1335443) (lf 1335443)) (node (lf 21475369008) (lf 111062083518506) (lf 21475369008) (lf 21475369008)) (lf 679987) (lf 125352379449351)) (node (node (lf 1695919) (lf 1053968764695822438) (lf 1695919) (lf 1695919)) (lf 13960298692) (lf 3211535) (lf 15033663614)) (node (node (lf 846764701413228692) (lf 134701986136112) (lf 846764701413228692) (lf 846764701413228692)) (lf 14564384969) (lf 3195211) (lf 963880277192015924)) (node (node (lf 1053936882281627786) (lf 765686708141637640) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 135255434215590) (lf 128652189450292) (lf 1053967664244621370))) (node (node (node (lf 1105927) (lf 8855464093750886432854) (lf 1105927) (lf 1105927)) (lf 125907571875973) (lf 2023543) (lf 9329164408)) (node (node (lf 11879587985) (lf 1103492968507588616) (lf 11879587985) (lf 11879587985)) (lf 14966972619) (lf 3244321) (lf 94566053478444)) (node (node (lf 15100813457) (lf 1130522266879852612) (lf 15100813457) (lf 15100813457)) (lf 123160269373646) (lf 3285391) (lf 14630764596)) (node (node (lf 846771849111306380) (lf 7969903241739952013320) (lf 846771849111306380) (lf 846771849111306380)) (lf 61030076604459) (lf 125351036977163) (lf 109959216431168))) (node (node (node (lf 1138699) (lf 126458467909734) (lf 1138699) (lf 1138699)) (lf 40136939708425) (lf 2056381) (lf 15033663546)) (node (node (lf 10537312389) (lf 16845537300) (lf 10537312389) (lf 10537312389)) (lf 8855446076609906933904) (lf 3391789) (lf 963864886713696300)) (node (node (lf 15369281699) (lf 7453115184498247565320) (lf 15369281699) (lf 15369281699)) (lf 6913040483) (lf 3416479) (lf 1080992560946430004)) (node (node (lf 1450033) (lf 720657308937617428) (lf 1450033) (lf 1450033)) (lf 69826572574767) (lf 1080973869248479243) (lf 125352379449408)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035951073020133448) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 169328347742228) (lf 972865486348402720) (lf 169328347742228) (lf 169328347742228)) (lf 7583965233) (lf 14630871160)) (node (node (lf 385035) (lf 15033417848) (lf 385035) (lf 385035)) (lf 58829174300739) (lf 3547567) (lf 1026938373254447190)) (node (node (lf 120407060603027) (lf 134701315047462) (lf 120407060603027) (lf 120407060603027)) (lf 999917878962176150) (lf 3522875) (lf 109955995090996)) (node (node (lf 1450121) (lf 84671522357256) (lf 1450121) (lf 1450121)) (lf 134155788370116) (lf 1053936880133685292) (lf 123159664312378))) (node (node (node (lf 872488965) (lf 1053952272424058952) (lf 872488965) (lf 872488965)) (node (lf 4765294659) (lf 972874282441424944) (lf 4765294659) (lf 4765294659)) (lf 2007267) (lf 1053968763756265483)) (node (node (lf 2214731789) (lf 1080992561483350122) (lf 2214731789) (lf 2214731789)) (lf 1695823) (lf 3195157) (lf 125354795581540)) (node (node (lf 2214846491) (lf 1103512762401538096) (lf 2214846491) (lf 2214846491)) (lf 1126021967331868874) (lf 3424599) (lf 1035937872303685684)) (node (node (lf 26941055131661) (lf 107761266884616) (lf 26941055131661) (lf 26941055131661)) (lf 8121016421) (lf 4295442443) (lf 1053968763756265530))) (node (node (node (lf 581639) (lf 117656200872022) (lf 581639) (lf 581639)) (lf 47834058006599) (lf 8523800679) (lf 94568469954604)) (node (node (lf 1543675923) (lf 1130522262853320712) (lf 1543675923) (lf 1543675923)) (lf 12396716465226540187664) (lf 3162407) (lf 94566053527596)) (node (node (lf 2885984291) (lf 134706147213382) (lf 2885984291) (lf 2885984291)) (lf 123710025179297) (lf 3359091) (lf 131956428636212)) (node (node (lf 3288719399) (lf 675616914617319436) (lf 3288719399) (lf 3288719399)) (lf 1630363545428901930) (lf 9060679744) (lf 15034171456))) (node (node (node (lf 614411) (lf 131956026048624) (lf 614411) (lf 614411)) (lf 5973286983) (lf 140754267570364) (lf 10469965882)) (node (node (lf 5838725143) (lf 16845553686) (lf 5838725143) (lf 5838725143)) (lf 14698602707) (lf 3244337) (lf 1080983768879988780)) (node (node (lf 15369281669) (lf 5534689829625983565832) (lf 15369281669) (lf 15369281669)) (lf 6913024067) (lf 3441023) (lf 131949851967540)) (node (node (lf 62126769446957) (lf 111060607123476) (lf 62126769446957) (lf 62126769446957)) (lf 132507192090855) (lf 109960223506504) (lf 126451891093568)))) (node (node (node (node (lf 1335429) (lf 123158725115976) (lf 1335429) (lf 1335429)) (node (lf 1396180759026647062) (lf 96768029491236) (lf 1396180759026647062) (lf 1396180759026647062)) (lf 140753663541456) (lf 126458870685798)) (node (node (lf 1187979) (lf 1035953267077333092) (lf 1187979) (lf 1187979)) (lf 15772278987) (lf 3227913) (lf 125358956576868)) (node (node (lf 119857170497674) (lf 1103478677137915946) (lf 119857170497674) (lf 119857170497674)) (lf 1108007568553951382) (lf 3440961) (lf 8053538868)) (node (node (lf 58827831877675) (lf 7453205256490795139080) (lf 58827831877675) (lf 58827831877675)) (lf 6913024039) (lf 94567329103916) (lf 131956025983034))) (node (node (node (lf 2483134469) (lf 123159933796438) (lf 2483134469) (lf 2483134469)) (node (lf 15235375299) (lf 14898937926) (lf 15235375299) (lf 15235375299)) (lf 2023635) (lf 1080990363735162982)) (node (node (lf 3288473609) (lf 1103472077786349576) (lf 3288473609) (lf 3288473609)) (lf 5302214727) (lf 3277079) (lf 128653330415722)) (node (node (lf 6375596059) (lf 16846028880) (lf 6375596059) (lf 6375596059)) (lf 1826911) (lf 3457381) (lf 109959619084340)) (node (node (lf 1351106279510458380) (lf 118756383326216) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 8121016393) (lf 128649974464519) (lf 128650914381882))) (node (node (node (lf 1122313) (lf 15034171512) (lf 1122313) (lf 1122313)) (lf 56630687948871) (lf 974951) (lf 125354795368500)) (node (node (lf 10403111059) (lf 1130500272888872972) (lf 10403111059) (lf 10403111059)) (lf 123709085573321) (lf 3309863) (lf 1008916279237083180)) (node (node (lf 15235063971) (lf 1103500669920936016) (lf 15235063971) (lf 15235063971)) (lf 123709622460577) (lf 3252619) (lf 1053967664244621364)) (node (node (lf 7449468967) (lf 93467883945996) (lf 7449468967) (lf 7449468967)) (lf 1126030764498763978) (lf 963880280480464968) (lf 125359358771264))) (node (node (node (lf 1663115) (lf 1053967672163516516) (lf 1663115) (lf 1663115)) (lf 48933166948361) (lf 210015244632158) (lf 125354795368512)) (node (node (lf 1237141) (lf 1130500274231050272) (lf 1237141) (lf 1237141)) (lf 14698569875) (lf 3391797) (lf 123156846067756)) (node (node (lf 10847144907794593103878) (lf 666607516339306504) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15772459235) (lf 14631010443) (lf 125351036977210)) (node (node (lf 132503030849709) (lf 972858889278636052) (lf 132503030849709) (lf 132503030849709)) (lf 132507192058031) (lf 1035945571099918422) (lf 131949449314368)))) (node (node (node (node (lf 1597575) (lf 1026930674257133640) (lf 1597575) (lf 1597575)) (node (lf 172627285327898) (lf 111061815083046) (lf 172627285327898) (lf 172627285327898)) (lf 140753663295664) (lf 15033491582)) (node (node (lf 1433739) (lf 1080989262948466788) (lf 1433739) (lf 1433739)) (lf 14027415749) (lf 3178765) (lf 125359359230052)) (node (node (lf 103914386186381) (lf 1103492970789290026) (lf 103914386186381) (lf 103914386186381)) (lf 66526426882121) (lf 3211591) (lf 126450682822708)) (node (node (lf 129204227498147) (lf 91268592222216) (lf 129204227498147) (lf 129204227498147)) (lf 61029808136231) (lf 15033491508) (lf 128657893703738))) (node (node (node (lf 10000375941) (lf 1080987070233444438) (lf 10000375941) (lf 10000375941)) (node (lf 125907571876035) (lf 972888576092618822) (lf 125907571876035) (lf 125907571876035)) (lf 1859795) (lf 128650914381835)) (node (node (lf 9731940489) (lf 16845438984) (lf 9731940489) (lf 9731940489)) (lf 7449862223) (lf 3244315) (lf 900814488306352172)) (node (node (lf 158331889238032) (lf 16846274670) (lf 158331889238032) (lf 158331889238032)) (lf 123710025195735) (lf 3342697) (lf 125358956118068)) (node (node (lf 103915728511117) (lf 909801896486158344) (lf 103915728511117) (lf 103915728511117)) (lf 8121098313) (lf 8053538827) (lf 119860189790272))) (node (node (node (lf 1188989884648439812) (lf 125358956281956) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 98531217821735768159698950) (lf 206716307161176) (lf 10469965876)) (node (node (lf 1220629) (lf 1103500665357533196) (lf 1220629) (lf 1220629)) (lf 16175079633) (lf 3244331) (lf 900814491527741484)) (node (node (lf 29140078338083) (lf 6124949611188743929864) (lf 29140078338083) (lf 29140078338083)) (lf 1153045214564909216) (lf 3449251) (lf 1053968763756265524)) (node (node (lf 11745452199) (lf 7969786150348663422988) (lf 11745452199) (lf 11745452199)) (lf 1957999) (lf 1035937874518523976) (lf 15033417792))) (node (node (node (lf 9887652990688889487364) (lf 1053968771675144294) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 5973286921) (lf 3187075) (lf 119860190478408)) (node (node (lf 14563844233) (lf 16845668388) (lf 14563844233) (lf 14563844233)) (lf 565269) (lf 3359031) (lf 1026915281496997932)) (node (node (lf 11879637157) (lf 8191020976244990836744) (lf 11879637157) (lf 11879637157)) (lf 15504007331) (lf 126454307315814) (lf 963880277192015930)) (node (node (lf 16174686353) (lf 882787995034877974) (lf 16174686353) (lf 16174686353)) (lf 1080995317913796782) (lf 15034171531) (lf 8855401035659521736776))))) (node (node (node (node (node (lf 286731) (lf 119860190183496) (lf 286731) (lf 286731)) (node (lf 29140480991253) (lf 111061412429856) (lf 29140480991253) (lf 29140480991253)) (lf 7584211025) (lf 126458468065382)) (node (node (lf 6346382602072256233604) (lf 128657893818474) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 118761216090248) (lf 3293443) (lf 109961632743496)) (node (node (lf 972865490509791368) (lf 16443031590) (lf 972865490509791368) (lf 972865490509791368)) (lf 52232641372183) (lf 3391803) (lf 1080958476622889004)) (node (node (lf 1450149) (lf 7453160220494521352200) (lf 1450149) (lf 1450149)) (lf 6778560549) (lf 10470121592) (lf 1080973869248479290))) (node (node (node (lf 1597587) (lf 1035937873914544200) (lf 1597587) (lf 1597587)) (node (lf 21475368992) (lf 909820588183830570) (lf 21475368992) (lf 21475368992)) (lf 1666396739890462770) (lf 125352379449355)) (node (node (lf 927837190414745734) (lf 1080990362460094566) (lf 927837190414745734) (lf 927837190414745734)) (lf 13960298636) (lf 3244303) (lf 1035953269090599012)) (node (node (lf 846764701413228684) (lf 1103492971191943216) (lf 846764701413228684) (lf 846764701413228684)) (lf 15101272265) (lf 3293515) (lf 119860189790260)) (node (node (lf 1053937981793255562) (lf 7453250292487068925960) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 135255904018598) (lf 8053489675) (lf 1080989262411497530))) (node (node (node (lf 73735) (lf 1026938370838528086) (lf 73735) (lf 73735)) (lf 15369543813) (lf 8523817079) (lf 119858311430188)) (node (node (lf 14027202705) (lf 1130514566271811592) (lf 14027202705) (lf 14027202705)) (lf 16040714443) (lf 3277089) (lf 123156845510700)) (node (node (lf 123156108116112) (lf 138002265882694) (lf 123156108116112) (lf 123156108116112)) (lf 123160269340878) (lf 3309935) (lf 125359358771252)) (node (node (lf 846773498580074636) (lf 7969930263337716285448) (lf 846773498580074636) (lf 846773498580074636)) (lf 58830516477995) (lf 126452897726528) (lf 109959619084352))) (node (node (node (lf 106507) (lf 126458467958886) (lf 106507) (lf 106507)) (lf 48933703852103) (lf 2105589) (lf 125354795368506)) (node (node (lf 85771907383428) (lf 1103496267847827476) (lf 85771907383428) (lf 85771907383428)) (lf 1728595) (lf 3522861) (lf 123159933452332)) (node (node (lf 125905692565667) (lf 7674476113383164837896) (lf 125905692565667) (lf 125905692565667)) (lf 7181475939) (lf 3359103) (lf 128650914381876)) (node (node (lf 35737416622125) (lf 747678906701889556) (lf 35737416622125) (lf 35737416622125)) (lf 69826438324327) (lf 1080973871060746312) (lf 125352782102592)))) (node (node (node (node (lf 1106053) (lf 1053965471529648200) (lf 1106053) (lf 1106053)) (node (lf 3422871575) (lf 93469494558756) (lf 3422871575) (lf 3422871575)) (lf 141303419363537) (lf 125359358771207)) (node (node (lf 647179) (lf 8634112179761805312100) (lf 647179) (lf 647179)) (lf 1486230763019452426) (lf 3383707) (lf 1035945572509204566)) (node (node (lf 85772310036618) (lf 1130514568285077542) (lf 85772310036618) (lf 85772310036618)) (lf 9076798002144061571222) (lf 3350935) (lf 15032860724)) (node (node (lf 96768164659336) (lf 6125039683181291503624) (lf 96768164659336) (lf 96768164659336)) (lf 134155788370084) (lf 1080958477897957420) (lf 15034171450))) (node (node (node (lf 1409359877) (lf 1080973869785677896) (lf 1409359877) (lf 1409359877)) (node (lf 5033746499) (lf 111063828348996) (lf 5033746499) (lf 5033746499)) (lf 2007251) (lf 1053968765970890854)) (node (node (lf 3288473613) (lf 128651317149802) (lf 3288473613) (lf 3288473613)) (lf 5436465227) (lf 3162391) (lf 1080990364876013670)) (node (node (lf 2214846487) (lf 2056262) (lf 2214846487) (lf 2214846487)) (lf 1126021967331868826) (lf 3277151) (lf 1053952271081603124)) (node (node (lf 24741897609229) (lf 9127378952) (lf 24741897609229) (lf 24741897609229)) (lf 6913040457) (lf 109955995090955) (lf 1080990361923141690))) (node (node (node (lf 1122439) (lf 125359359737956) (lf 1122439) (lf 1122439)) (lf 56630687899719) (lf 8523800663) (lf 109961632350260)) (node (node (lf 1812111379) (lf 1103472078054785036) (lf 1812111379) (lf 1812111379)) (lf 12396716465226540187664) (lf 3211559) (lf 123156845559852)) (node (node (lf 2886000675) (lf 138004682096710) (lf 2886000675) (lf 2886000675)) (lf 141302345490641) (lf 3391859) (lf 15033368628)) (node (node (lf 7449485359) (lf 720652910891106316) (lf 7449485359) (lf 7449485359)) (lf 1630361895557480490) (lf 8053587979) (lf 125358956118080))) (node (node (node (lf 1155211) (lf 131956026097776) (lf 1155211) (lf 1155211)) (lf 48933166964745) (lf 1720444884563640414) (lf 109961632350272)) (node (node (lf 10256777031044682629126) (lf 1130517865746268182) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 14430134467) (lf 3260721) (lf 119858311135276)) (node (node (lf 1026915284114751620) (lf 5903624711100845686792) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7181459523) (lf 3473791) (lf 8456699956)) (node (node (lf 62126769446929) (lf 882786895523250196) (lf 62126769446929) (lf 62126769446929)) (lf 132507192090831) (lf 123159664713814) (lf 126452293746752)))) (node (node (node (node (lf 1597573) (lf 8486529204579442917448) (lf 1597573) (lf 1597573)) (node (lf 32439015923739) (lf 7969786163542802956324) (lf 32439015923739) (lf 32439015923739)) (lf 140753663541424) (lf 126458870415371)) (node (node (lf 1187975) (lf 8855491123045232099428) (lf 1187975) (lf 1187975)) (lf 15772246211) (lf 3260681) (lf 126458468204646)) (node (node (lf 88521223397517) (lf 16845717546) (lf 88521223397517) (lf 88521223397517)) (lf 1777753) (lf 3522881) (lf 8456192052)) (node (node (lf 58827831894059) (lf 7674566185375712411656) (lf 58827831894059) (lf 58827831894059)) (lf 7449927751) (lf 3892740107) (lf 14630715450))) (node (node (node (lf 2483200005) (lf 1026940576170016854) (lf 2483200005) (lf 2483200005)) (node (lf 1613893) (lf 114362765934666) (lf 1613893) (lf 1613893)) (lf 2023603) (lf 126451891093515)) (node (node (lf 5435957257) (lf 1103475376321282056) (lf 5435957257) (lf 5435957257)) (lf 6375989323) (lf 3293463) (lf 131951865299056)) (node (node (lf 6375596055) (lf 16443441240) (lf 6375596055) (lf 6375596055)) (lf 69825364418639) (lf 3539301) (lf 123159664312372)) (node (node (lf 1351104630041640972) (lf 130851011411976) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 8121098341) (lf 128649974464523) (lf 131949449314362))) (node (node (node (lf 1188959098322862084) (lf 15034171518) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 98530627489893313900199942) (lf 974935) (lf 126454307012660)) (node (node (lf 12013756563) (lf 16845471756) (lf 12013756563) (lf 12013756563)) (lf 15101206729) (lf 3326247) (lf 8486403088396713525292)) (node (node (lf 11476983971) (lf 1130525566220091472) (lf 11476983971) (lf 11476983971)) (lf 141302345375905) (lf 3375481) (lf 1080989262411497524)) (node (node (lf 11879702699) (lf 7453250294686092181516) (lf 11879702699) (lf 11879702699)) (lf 1126030764498763946) (lf 119860190339144) (lf 126458870415424))) (node (node (node (lf 1155085) (lf 1080989269927788644) (lf 1155085) (lf 1155085)) (lf 4899512329) (lf 17248952545) (lf 126454307012672)) (node (node (lf 1319063) (lf 16845635616) (lf 1319063) (lf 1319063)) (lf 679957) (lf 3424565) (lf 8486529189186280128556)) (node (node (lf 15503515811) (lf 7453151213295266594824) (lf 15503515811) (lf 15503515811)) (lf 15369789635) (lf 15033663627) (lf 126450682822714)) (node (node (lf 16174686383) (lf 999880487445512212) (lf 16174686383) (lf 16174686383)) (lf 131407411994831) (lf 1035945568885194763) (lf 8456699968)))) (node (node (node (node (lf 1204363) (lf 1026930674659786824) (lf 1204363) (lf 1204363)) (node (lf 1414162721943142426) (lf 972868784883286054) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 974947) (lf 1035953265466703883)) (node (node (lf 1695883) (lf 1080989263351119972) (lf 1695883) (lf 1695883)) (lf 14027415693) (lf 3195149) (lf 126458870857830)) (node (node (lf 88521223348365) (lf 1130514568553513002) (lf 88521223348365) (lf 88521223348365)) (lf 8120901705) (lf 3227975) (lf 128649974513716)) (node (node (lf 783720904639398026) (lf 7674593206973476683784) (lf 783720904639398026) (lf 783720904639398026)) (lf 135255904018658) (lf 125351036878855) (lf 15033368634))) (node (node (node (lf 11074117765) (lf 123159664590934) (lf 11074117765) (lf 11074117765)) (node (lf 15369543875) (lf 972891874627551302) (lf 15369543875) (lf 15369543875)) (lf 1859763) (lf 128652189565034)) (node (node (lf 10805715085) (lf 1103489669972656136) (lf 10805715085) (lf 10805715085)) (lf 14027448523) (lf 3277083) (lf 119858310578220)) (node (node (lf 10805813393) (lf 134703328313412) (lf 10805813393) (lf 10805813393)) (lf 123710025195727) (lf 3391851) (lf 126458467762228)) (node (node (lf 846773498580123812) (lf 936823494653034504) (lf 846773498580123812) (lf 846773498580123812)) (lf 1621357445350457416) (lf 9329115194) (lf 123158724673600))) (node (node (node (lf 1188989885118226438) (lf 125358956331108) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 1646665) (lf 2056427) (lf 10470015028)) (node (node (lf 3556941843) (lf 1103473178103300116) (lf 3556941843) (lf 3556941843)) (lf 16174948497) (lf 3260715) (lf 900814491930394668)) (node (node (lf 55528894341157) (lf 6272523563778688778248) (lf 55528894341157) (lf 55528894341157)) (lf 1153045214564843680) (lf 3539321) (lf 1080990361923141684)) (node (node (lf 16040452267) (lf 111060070252556) (lf 16040452267) (lf 16040452267)) (lf 62129856929895) (lf 1035937872303685643) (lf 1035953265466703936))) (node (node (node (lf 10537279629) (lf 1080990369439416422) (lf 10537279629) (lf 10537279629)) (lf 119311039013061) (lf 3195139) (lf 123158725361736)) (node (node (lf 1777813) (lf 1103489671851704356) (lf 1777813) (lf 1777813)) (lf 1531272257321074708) (lf 3408183) (lf 8855473077860397006892)) (node (node (lf 1368229) (lf 5903633718300100444168) (lf 1368229) (lf 1368229)) (lf 15772442819) (lf 131951865421936) (lf 119860189790266)) (node (node (lf 1080961229026328720) (lf 936831191234428950) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1080995317913600174) (lf 125358956118023) (lf 963880279473832008))))) (node (node (node (node (node (lf 548883) (lf 119860190232648) (lf 548883) (lf 548883)) (node (lf 169328347856932) (lf 882793492593016864) (lf 169328347856932) (lf 169328347856932)) (lf 7584210993) (lf 131956026204272)) (node (node (lf 139275) (lf 128657893867626) (lf 139275) (lf 139275)) (lf 972891882211803272) (lf 3318163) (lf 109961632792648)) (node (node (lf 1269787) (lf 16845684774) (lf 1269787) (lf 1269787)) (lf 103367511432038939215151174) (lf 3440955) (lf 1080958477025542188)) (node (node (lf 11879620745) (lf 7674521149379438624776) (lf 11879620745) (lf 11879620745)) (lf 1603336999258325028) (lf 1026915282369413164) (lf 109959216431162))) (node (node (node (lf 1597603) (lf 8855491107652069310536) (lf 1597603) (lf 1597603)) (node (lf 175926222913568) (lf 7674755355251759988778) (lf 175926222913568) (lf 175926222913568)) (lf 2023669) (lf 125353654681700)) (node (node (lf 1187857) (lf 1080990362862747750) (lf 1187857) (lf 1187857)) (lf 13557596300) (lf 3260687) (lf 1080989265364385892)) (node (node (lf 846763051944411276) (lf 1103496269726875696) (lf 846763051944411276) (lf 846763051944411276)) (lf 123159866687688) (lf 3178833) (lf 123158724673588)) (node (node (lf 1417261) (lf 96766150443016) (lf 1417261) (lf 1417261)) (lf 1108016365720846502) (lf 9329115188) (lf 125352379449402))) (node (node (node (lf 188423) (lf 1026938371241181270) (lf 188423) (lf 188423)) (lf 1026930679425286276) (lf 8121147479) (lf 1026915283510263852)) (node (node (lf 7674638256168252833928) (lf 1103496267042521096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040845519) (lf 3178789) (lf 1026915279751823404)) (node (node (lf 1335331) (lf 134704133701702) (lf 1335331) (lf 1335331)) (lf 122610177982670) (lf 3342703) (lf 126458870415412)) (node (node (lf 1433647) (lf 8781623031379431981064) (lf 1433647) (lf 1433647)) (lf 1630363545429098570) (lf 126453166161984) (lf 123159664312384))) (node (node (node (lf 221195) (lf 1080992568060018794) (lf 221195) (lf 221195)) (lf 5436416071) (lf 2105533) (lf 126454307012666)) (node (node (lf 1237015) (lf 1130494776001740822) (lf 1237015) (lf 1237015)) (lf 712787) (lf 3178801) (lf 1026940573351444524)) (node (node (lf 11611185285) (lf 7969624018563054534664) (lf 11611185285) (lf 11611185285)) (lf 6778806307) (lf 3383707) (lf 128651317035060)) (node (node (lf 62126769446959) (lf 7453250299084138692628) (lf 62126769446959) (lf 62126769446959)) (lf 69826438324271) (lf 109960223457352) (lf 1053968763756265536)))) (node (node (node (node (lf 1138821) (lf 1080987069293920328) (lf 1138821) (lf 1138821)) (node (lf 170432221560870) (lf 7453250307880231714852) (lf 170432221560870) (lf 170432221560870)) (lf 132507191877809) (lf 125359359058020)) (node (node (lf 647215) (lf 8855473108646722584676) (lf 647215) (lf 647215)) (lf 12175328513094792527882) (lf 3178761) (lf 117658214137942)) (node (node (lf 119857237680266) (lf 1103500667102363686) (lf 119857237680266) (lf 119857237680266)) (lf 1108004270019068054) (lf 3375425) (lf 125351036928052)) (node (node (lf 1400875) (lf 6493974564656153624584) (lf 1400875) (lf 1400875)) (lf 134155788124324) (lf 94566053412871) (lf 125358956118074))) (node (node (node (lf 2483101701) (lf 1080973870188331080) (lf 2483101701) (lf 2483101701)) (node (lf 13624713411) (lf 13556596806) (lf 13624713411) (lf 13624713411)) (lf 2056439) (lf 1080990361923141639)) (node (node (lf 5435957261) (lf 131949852033136) (lf 5435957261) (lf 5435957261)) (lf 5436465223) (lf 3211543) (lf 126454307160166)) (node (node (lf 6375612447) (lf 16443326538) (lf 6375612447) (lf 6375612447)) (lf 1126021967331803290) (lf 3318163) (lf 1080973869248479284)) (node (node (lf 26941055082509) (lf 111059801817096) (lf 26941055082509) (lf 26941055082509)) (lf 8121098343) (lf 125351036928011) (lf 126451891093562))) (node (node (node (lf 1237127) (lf 128657894621290) (lf 1237127) (lf 1237127)) (lf 47834057990211) (lf 1040503) (lf 14631010356)) (node (node (lf 1812127763) (lf 1103475376589717516) (lf 1812127763) (lf 1812127763)) (lf 14027448521) (lf 3227943) (lf 1053936877918748716)) (node (node (lf 11476967587) (lf 1103496271471706186) (lf 11476967587) (lf 11476967587)) (lf 123710025113761) (lf 3424627) (lf 15033417780)) (node (node (lf 3154468903) (lf 90169349013516) (lf 3154468903) (lf 3154468903)) (lf 131407411765419) (lf 9329115200) (lf 131956025983040))) (node (node (node (lf 1269899) (lf 14630764664) (lf 1269899) (lf 1269899)) (lf 4899528713) (lf 210015244697710) (lf 14631010368)) (node (node (lf 14429642899) (lf 16845586458) (lf 14429642899) (lf 14429642899)) (lf 14430134419) (lf 3309873) (lf 119858311184428)) (node (node (lf 1368103) (lf 6124985639985762959368) (lf 1368103) (lf 1368103)) (lf 7181459491) (lf 3539327) (lf 109955995140154)) (node (node (lf 11216124826914795126800) (lf 909808493555925012) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 132507192090799) (lf 123159664312331) (lf 1080992560946430016)))) (node (node (node (node (lf 1204359) (lf 8634103157169387765832) (lf 1204359) (lf 1204359)) (node (lf 172627285393450) (lf 111061680865316) (lf 172627285393450) (lf 172627285393450)) (lf 132507124760752) (lf 131956428824688)) (node (node (lf 1433745) (lf 1053967665184194660) (lf 1433745) (lf 1433745)) (lf 15772377291) (lf 3293449) (lf 131956026343536)) (node (node (lf 103914654638235) (lf 1103489672254357546) (lf 103914654638235) (lf 103914654638235)) (lf 5973401673) (lf 3547567) (lf 109955995140148)) (node (node (lf 90068884478223274941366282) (lf 8191075019440519381000) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 7449927719) (lf 4295393291) (lf 125359358771258))) (node (node (node (lf 9463472261) (lf 1026943874704900182) (lf 9463472261) (lf 9463472261)) (node (lf 6778593349) (lf 130855440597066) (lf 6778593349) (lf 6778593349)) (lf 2056419) (lf 126452293746699)) (node (node (lf 3288604689) (lf 1103478674856214536) (lf 3288604689) (lf 3288604689)) (lf 7449731147) (lf 3162395) (lf 131951865348208)) (node (node (lf 1318945) (lf 16846143582) (lf 1318945) (lf 1318945)) (lf 69825364418591) (lf 3178857) (lf 1026938369496236084)) (node (node (lf 97318390292621) (lf 882780298453483528) (lf 97318390292621) (lf 97318390292621)) (lf 7584129097) (lf 131948912001035) (lf 8456699962))) (node (node (node (lf 9740205138888510980100) (lf 1035953273251348580) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 98531217785703672605851654) (lf 16577781975) (lf 128653330300980)) (node (node (lf 14161240211) (lf 134699570216972) (lf 14161240211) (lf 14161240211)) (lf 16174948553) (lf 3162411) (lf 8633977040986658373676)) (node (node (lf 15235113123) (lf 5534653800828964536328) (lf 15235113123) (lf 15235113123)) (lf 1153045214564909264) (lf 3408249) (lf 125352379449396)) (node (node (lf 11879702695) (lf 7969759128750899150860) (lf 11879702695) (lf 11879702695)) (lf 1126030764498567338) (lf 123158725189704) (lf 128657893703744))) (node (node (node (lf 9887652990688889487364) (lf 125359358935140) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 5973352521) (lf 17248944352) (lf 10469965888)) (node (node (lf 1319061) (lf 1103475378200330276) (lf 1319061) (lf 1319061)) (lf 729157) (lf 3473717) (lf 8855464070661142249516)) (node (node (lf 15503581351) (lf 7674512142180183867400) (lf 15503581351) (lf 15503581351)) (lf 15369789603) (lf 125354795368459) (lf 128649974513722)) (node (node (lf 11879686289) (lf 1071938082557181972) (lf 11879686289) (lf 11879686289)) (lf 131407411994799) (lf 1080981567373705302) (lf 1008923977697640520)))) (node (node (node (node (lf 1335435) (lf 8634112164368642523208) (lf 1335435) (lf 1335435)) (node (lf 12684992669) (lf 96768432144426) (lf 12684992669) (lf 12684992669)) (lf 974899) (lf 1080989262411497479)) (node (node (lf 1433735) (lf 125352782266468) (lf 1433735) (lf 1433735)) (lf 13624713357) (lf 3244301) (lf 131956428996720)) (node (node (lf 103914654638221) (lf 1103512761998884906) (lf 103914654638221) (lf 103914654638221)) (lf 123709622509769) (lf 3293511) (lf 8053588020)) (node (node (lf 8633859947400709554314) (lf 7969741112153366380552) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1108016365720846502) (lf 125351036878859) (lf 15033417786))) (node (node (node (lf 13221601413) (lf 123159664640086) (lf 13221601413) (lf 13221601413)) (node (lf 15369576645) (lf 1071975465952673862) (lf 15369576645) (lf 15369576645)) (lf 9224480056518695862450) (lf 131949449314315)) (node (node (lf 11879456909) (lf 134699301781512) (lf 11879456909) (lf 11879456909)) (lf 14966989007) (lf 3178785) (lf 1026915279751774252)) (node (node (lf 15100813469) (lf 1103496271069052996) (lf 15100813469) (lf 15100813469)) (lf 123710025162959) (lf 3457387) (lf 131956025983028)) (node (node (lf 792728653582860428) (lf 972852292208869384) (lf 792728653582860428) (lf 792728653582860428)) (lf 1621361844068073544) (lf 8456192011) (lf 1035937872303685696))) (node (node (node (lf 1187977) (lf 1053968771272491110) (lf 1187977) (lf 1187977)) (lf 48933166964805) (lf 2056411) (lf 109961632350266)) (node (node (lf 1243022085866012676) (lf 1103478675661520916) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 132506252353737) (lf 3326251) (lf 1008923975818592300)) (node (node (lf 10773348923200854310916) (lf 6493884492663606050824) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1153045214162190496) (lf 3187075) (lf 126451891093556)) (node (node (lf 16040452263) (lf 972854491232124940) (lf 16040452263) (lf 16040452263)) (lf 69826572574827) (lf 1035937874786959432) (lf 1053967664244621376))) (node (node (node (lf 10537246853) (lf 126458870562918) (lf 10537246853) (lf 10537246853)) (lf 118761216090308) (lf 3227907) (lf 1026930676673052744)) (node (node (lf 1319049) (lf 134701180829732) (lf 1319049) (lf 1319049)) (lf 1761367) (lf 3424567) (lf 1035922480349102124)) (node (node (lf 1450151) (lf 82472499068936) (lf 1450151) (lf 1450151)) (lf 15772442787) (lf 131951865454704) (lf 123158724673594)) (node (node (lf 434227) (lf 972859988790263830) (lf 434227) (lf 434227)) (lf 1080995317645164718) (lf 125358956437604) (lf 963880279876485192))))))
set_option maxRecDepth 524288 in
private def p16934 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9b60ef8ad684c709b4131894295e30b6c20d4aef88120b2a576c39915752bae0ee8944817710dc217845d03b202ea0dbc1d5036d01ee0d5802b00f52b9e56884da855b0ab4022822d15cd2ba60228ae784d2095a469c0b30152234a572c45d00e2069400c846308ba01c40d081a5014a053c06081c495c701c422e81dd034a009c22f82c5053113661608437085e117403884d903ba02ea254c091005e12a2570c91503a224ea56fc55f0a4e0b2a02cc26f008a016256dc4a101212b4e3f7891495872a3448a81a911f52ace49d81d3120d2a661cd8aba95272a4c0b94a8b8ac615342124a79808a29e253fc04500b929e60178054928b0e4420048eb808a2a623f7c1c912411f9e13782568fbf2ac425d47b183b210020dbc06d08ba06dc0d047ab894602423d1c1d908251dde03884d8844f139c113413995a604e2367c437085e0e8a364c045015201dc02b85b595a2127a26cc45d09b1162e09a8a85043215662b485298ac61412281cab1098513762a184dc89d301b405f81b91585139e214851289b305540ed81a4890b14bc24244d7812212a654580568873103c1fe44298ab6156215bc4a9012108364778a8f11d504462b18528821f080410440df81be08344778a8f11d6135c47a812d008e2484214846308be1174089810f002e009406881290222245426c84391276139c15582b7053224c2273c1c900d2251221cc8eb085e118422e843909ce0b04163893706ba24b418983051071139e230845d014a0ff4060841a89b3248448a81c900d202dc214845f08ba028c14c893109ce077c4838ac1029a0e440cb83f909b2100c55944e7924224540e48069016e24ec15b84e68223020c08844d788522a3c47580471242117c22e8113154e008c01280d111aa238c03280ad006201dc24e849b0ac2157c25184e909ae140c0d280a3038e077414c81ef127624c420482b7126602445298135126d140e46a8065124224540e48197029a052c483817d11f510a6231845d00e201b40e0858a841b037c214820d03c6080c25582188853117421b8429030a0e340bf842f0d9e1f7c0fc87ef07520e8c3f344ab844629e4281420d88ba1b240fc845d0f6210a421b842f02fe06141c687a307520e8c3d540df89562b6c47781e308ba05fc3bb81a702222a3c11188eb122a241c28881cf041a13cc06f44ab95b623bc490845d09561dda2d9ca7f040d12ae0f481e5034e044422e85b50b66245425581a9120e23ec0a68189033222ec26d81190aa6124c02a4add8402081a56dcad90a06159c27881a7040623bc08889150322037c48384ab82fa05fc47d81a91241037e0d38111122a01a406f81a9035a248446a818b117602fc54788eb00de117c22e8113154e005c01288f5025a2aa415580a50532076449882b712750446037845d15b5037e03781a708ba23ec1038189030a22ec49080df11aa06ac48a814f0345037e0598119151e23ac08888e301962b1c25580de95b7068c0118a8881bf044406f88e2822301bc22f8110823301bc22f802b005a2354471811181a204640884ad98406086201dc0bd007512ae255856109212b5e20d83fc81770e8c2004037817600da567c201159d2b562af84d695a7130c568c55309252b1e0248ac6959f081c5378218959b159c2814acb845e0aa2564c4d915672acc0f74ac7805a01524a2c0b709cd2436486839b12892b162b0849c951b2a340f74ac3807a0212560c0690092053455d8197099a158426c4aaf80922aea01bc06d006e0212240c6490caa0574352447b894a024202cc0910942129423d8481091e14745578058957f154c28e4abd890e07ba55dc14d02e52ae6116830504b52ade01181a491e72a9c4794a8f80de2a3a55ac3c3045a0a3a273c091094211ec273840703dd2ace2b084e89563154c25844ef8962154c2524487890e13ba557c00304ad00ee036811d00752ab62af84ac9557011c54d4aa9808e00bc0588a9980aa0244545ca8b091d132e54c84ca954f045454f4aa58abe132a551c56109712a862af8518953f117c54ec06f021d2a6e04884a108f612fc09d44b38966150c2684a998abe123a52fc07314bd2a5e24384d2952b15a429ec5630a792a4e2698091090e12a2547c45f151d2a460378a8f81a6044a546c09109ce2a2e2af84a0807700ec0424a8988be2a1e03781128a030b54209448b89161402537ca6f0a05159653b848d891a1592542c44508e129a6534850295070804540c45b041229fe2ab84f38ac613ca244c559091229f62898222891b12342aa845a94f7111422d4a79891a143a53bc44f08e129d6112821114e7143c27dc56709f513d627a82250912144a538c56514df159c2784a6d83fe0822535c0610509153e2a7842494d3159c2aa4a67891213fc1084a658ab613d20cfc1db033d271614b82a2937b113c107427784ee271413389be84ef09dc13589bc94c707bc265855f09cd29862a184b282a70274050802882a305440a9843e94bf0b0c14c4a5d8826106c0ec82c70149296e218843b0619296606181fc94af14642af852686230c44219830a94ab0d54235434d869a11aa529c34f057e0d0a528c21f08d5293e0aa819c8a63158c2984a4d85a60b840524a4b88de1554524c5670ac9291e18c883a948b112422d4a438406085a520c15503b605e20d8c1eb0361) (q (ReplayFast.packedGroup 6 0x19c22e8a9315d6044a12ac1dd0801044e48a80b70256072c02480670122044c05b81cb0092005c12c88ba822712942a984cf058e095203dc8f50256019c49b82b502260b0403d801711760b0449080b70092072c04884a50aa6133c48a825504b3062456142558396012422e840307f20e4455d411391ea04ac0338921016e01240e58937056a024425385430a5a0f6c230845f06ba044c3c688550672113423785690ac614142a68a43078a0854173842483e722741d588a6836f01240b94147894e024208cc32506bd044e22f846108ba0d7442740bb83ea029202cc017031622ea00bc059008a117c22e801711de2484106806f151e044c05d8023004a032408c8931053224b405182ab058a0af41618147034a2b8449d893700d204d40db80908233016410688ef08be005c05d811901be01ac0f989070eee245456983c3127608a44758135025a24dc47a82c714a609b2114c2b3125907ce0358059041a23bc22f806f0226034447180170176046456384910ac212740f9812d11ea2a9c03c88d483e7005c4908059041a23bc22f806f0226034447180bb158e123c2af84ad0942072c03580c9008a024407682ab056a0bfc1a38936836f011425084a50abe154c29384b1036e23b412a8954836f09a457740bb816202cc47988d2802f016406f804508be117400b88ef041a24ec0378113023200940db806903a20f0c4988299125a0aac15e82c3017624cc49b8269026a135a0dbc14703aa245200bc05908c6117c0ec81b7017623bc499806f153e044c00b80d10452016410688ef0232011415582c5058e24c449b892d045a07ca114c2290149095618280ec845302fc061812883e709a4182805704aa071e550848e836f0b0412c414780b2117c22e88ef122a01bc55b811280b30164059892102fe06dc02c80a9016a051c49988d512760a7449883c3120e24ec22f8437085e11741d3892d0736217a0dbc0590166248402c80a9036d051e0a382c104b201640598920828f016405dc0b51265016649681f300b20aac083846308be0acc15c893712620d0c529829d05360d2416a812504c619ea03dc1dd15c9016649682b100b2071c1148067008a10e405d81470eee2b4c04884a30ac2148c250855f093624cc49d8ab512620a7403d88d4856314740a34059838e08a403380bb028e1ddc569845d03be24cc1608401072201644964147925a071c1148067008a0ac45598091094a154c2678147120e2a6449d4147885e0ac421b83a71566071c114843900ce011422f845d120e245449d80710736217c5498865028e0f7c0d181a715190ac60e38229056224b2114c12b059a08a2158c2b101761fbc03380450122241c2528553099e011457642b183e6136448a41f39266071e05d84610592071c15582af1286106c15782b1129a117415586cf07f1071e49682c9017611840e38419059609a4022845f12421464114893b068e10240f982ff14ad14660e385190eee2b8405d86011241146616480bb08c2071c20c8437085e14620f9c4090951071e05d82c9059609b422f81f304520d1c17f81c684db118422e826c83e709a405d8067008a07cc3f780910942157c247805c83e710e40f981cb120d07ce1658067008a1174048891515c607744a281f2887302ec49042cb859202ec22f846108ba10e43bb82cb083224843c8822912762454161840912620f0c4334791817610e43bb82cb12422b84300c26900ce011404884a10abe149c577893a85970b1c11482c5014609a405d8067008a117416584390a3b1ddc48a4439859202ec21b842f08c210e420c8519874e24ec2548409124112a622f845d10da219c1f2886088730b1c11480a3013a09a405d8067008a117421c8915034a053c483892111f6072c2544439858a028c13480bb00ce011422e82cb8fde024425081f30abe0e4429383fb08060b2a156c09115ee128a114c133126d02ee0bf80ba83e712942a9851d055a24c205dc0bb1266031411482ab03e508a605d8933018a08a449b82bf03e508a605d8933018a04cc11481f384b224b449d890708be10dc217845d07360e9c300860510be1e4443280a507be0754430891503e6064c374425988ba076421c4229817624cc4838067008a0af41608931125a2acc49d822d0736024425285530a3a1f9a05dc951120e096422f8af9068e02ec17f893b125a117c21b842f08ba09a4114839b074e14644328adf10bd2be603382c7058624b449d8931073608b457c82ac95fb146c57dc5610a45254615582af056202ec4a64229808a09a4114425984b224b2486c0c301490966033804508be10dc217845d055e09a457d80bb15660e9c49b8907127604cc57e422984aa0964114822d15e624344a84afb84d20abc033804508be10dc217845d126e241c0998afb12762acc1d38afd87360244432885f09422b7e1ef8ade95f70abc03382c5126208b457c839905592be628d8af78ac2148c14641b791aa06dc48a44ef812213bc0764af580da0a92166c45f1266294c47a41c784d20abc0228af5038e077448a8907029a0b3412a8229045a2bcc49842cd88ba146428f855f0a5e149c26982cd02e6100c1c883f895eb0abc22e83fd0802100c52bc39114ad2bce22f845d15af01cc14c4a5784b2295c16641d780a2075c052494388c2117416482b1129a) (ReplayFast.packedGroup 6 0xafc5224425884a137a2a3c5b500ed13be02384ee8a8b020c094454385d60cb22a0c3df08dd06ce0d9863489b7020c0e2442188420e1a13fc479040d06ce0d9862b0c2a180c13f8461063217d2230c297017909fe31b84db0aae29ea0d9c27f0c3a0ed431883b90bba08542a0846100ca01a430a847509ba078c0fc81b284ff09fc2ab84db8a52136a29cc44506e60a5c1658539053109fe13f86148187030c52e83568a7f11d4235453b88ea0b7c1af453987b60ccc236441183fe084213fc41104fe0c742ee427f88220c5416a823f04fd136e26d85b08a5f0a5c166452b86662a1228fc13f06b11466199832c87970f7c1e544e786e60a6226dc06715b1135e14b82ca89970ddc01444c988ce104a23dc061050d104653d8636879b155c22d436b888211aa1a0c37706ea00a20d9c1b30b110ba6127835c857f139c112424f82820292115c1eb036508a61b9837c843b080410e421580d601a40e3c365079906ee024851f157e2a5c23d8005036d06e65658ad6833308b41378257038e015a0a2c379053104e61a0811d85d60b2a086c0d30219035e1928358817b0bac19d82ca814f043454e80d7059502460d4814b09b5022615f834480bb020c092405b805e015a01dc37f0451005e02e8a1b0122029c04480171236247428c89a5016202d40548a03144e275401d805b030a283a02dc9e7005a0524512826f0732016c26581b6802f005c500403b807604740dd8144802f024429780a913ba005c048852f016203dc5024017812214bc0588a05012214bc50d805d016a28d44f580cd005a135c0a680870092005c01f8a2d04ea016c247838b045628ba00bc92f002e022405380bd0272047c2358411010607f209cc089014e02140d382a109260e1451640bd925e005c05181d903e207d451b8085072e047c55780bd152e097424b805a8123288c500852f1436017412780e7012204e429581cf029a01a402481b9007627ac066802d008a123c5528ad507162abc0cc836b08a6085417483c509160842048c52f012204e626489dc8123017450d852f049e073c0dc8091140a039c0f1813909ae073c0a68a79091e2a9456a8aaf0332114c10a82110a5b29cc1114139827206140178a168123073c0a68069009200ec4f580cd005a01142478aa5090a0e2c0488aae849f27e429680cf049e135e0c28a16849f073c0a68069009200bc53c848f155a12141c580ed049e28ba0dcc1a70372135c50b453386e60b22297c519135d14b609889f88a5704ac50244c980561322293c41108d50d8e1b183868927052c0cb849302bd148e1ff83fd0a430de4197451d87da029228cc18b00b9145e21284d4898304ec03c8ac5098114560e58397080e0fa2286c373065d132626480448a17080410b4505840e140e27984b98a22088a005c0ed14c2002a05ec0bd09710946128804489ff0c0409d850301d913e653181b689cb03b43ef810889c70cbc1b9837f02d9051652a8144841b0b5410644dd85ae106a26dc1c91592065a26ccad10089135e0a5802f032e2b9c02244d388fe0892267c4fb09e1124e24984da89931244262cac500f112f624f807889732954171413382662aaa25bc049152512c6098858a895b04b455444a9856a2ae2253c0650d910abe1578ae880ab073c5604045808a015202dc04500b5015e0228056832f01a40cb410980ce042212bc04b04ad01de0328076851f01ac147425b8096096a076c04701d90a36035828c80f3019403c419980d20662252c55b0a9d128e2ad852a8943156c27f449d8ac6138a1c7c553071d124e2a984c8890b157c56d438b8abe0e2a241c55f0a4111fe28b851488fb145c28544798a2e13e2230c51709c910e62a4853e885f152429943a78ace0e9a212c50d0a8d1026286853a87b314bc2a243d78a5e14e21eac5430a590f4e2a184c4871b15841c643c58aa210921d3c54b0849002e241800a871f11fc005438d88fa002a1c5c479001504e605880450271067e038819e86fb11041c6434788ba0f520bcc05102f1069603881a4833b01c40ce41a180e20682198c071149d068e03881a2865b117c196432f88ba0f62195c45f065d0b3622f83308597117c19540f1809e03c2042c06d01090b26220838a856311041c742ab88ba0f5a14cc45d07a50436037810c85170a2402c426d80a22902131c0171195096600b88c482e7005c460405d80ba286c51480f5140a28040b989af04b203cc4f54259816e04ac56382518926154c261813a827304e402a422986fa00a2106c4750835060e16a828480bb017450d81739452288c0e58189142e06a45608399145d017650d8a29140226bc02e89f881230944517405d8166072c067813100ce012408484bb0972154c2b084930962128c02e80ed0122092c517411386860d14175833081bf137425e407b8abe12da02cc05900f6037c49840ff80ca02b40d7803300ed037e1148183031203fc5478113020e083448388f5124223ec09680b7151205240e5806b020e037c06480d111c600d41318a9302e60a2c12c4263873224b212cc00b090a134a114c0171175044e023804911cd01ee03d8017030622ea03dc8ef00f6005c07f88ba80f70164498807b1276248421b842f08c210541cf8407095101ee49088f5120e01ec11480171176062447d8149058e02dc09581cb0092))) (q (q (ReplayFast.packedGroup 6 0x6944ae41738732096a0b8c04d136102be1288263053602c40808001019600b4028804d00860a7c1a882fd015e26744ca812d015605cc047c49f158a2ac412580ed011e09240b840af800200c40588251020202bc475812d09810bf6058802d009a0bf21a8c04d00ca0bf6133896484c700b4058804d04c226aa12cc12d016e13ba125c4af0f56092c076409584ba028404a82e306a2096404f809508d607f410f8581077615f2128c0b1124105c60188065019604b403c80ab093e126c1c78171090902c6137802d805a23d4080827b146100b647a80010162094401689cd015212f44e680a905f9094613c827514120a8450340b186aa098c47a8001009e27f409680b1005a09421aac27911e9098e131812d11ea000402780b1005a09d44fd8045054212444e58ac500f10bf601684d8857309d449e426391ea0004058802d04c61364261426391ea02c409d40b9817204ea12fc069029a0e320b9c03100f302ac03c400184c605cc026800101fa25ca000c00104c6013412f826112e10ad6028826588ae0e8a131c275000209bc0b980fd13d900060b980fd0001044608882fc8003098c132800104de013415c8051009e010c4bb896b12de0a6c4ba822d073223cc254427395f60a32131c26700030134000825f13e209e44b9425f81fa05ca0ddc1931485006e027843b08620c4a006c3e10ab500060b98265000203f41a989e3009a25cc02789e1016204d415089c900561302000c25d02e60994027829b01fa27844f78135056a03f415089c900360034123804d12e6019402789e100a22794050809505c6010c19382ff119600044f4840f13ee0e5c3094173925a05cc132825f0375000605981cb090a13bc2478001008906ee137827b00a2013c0218a2b13fe287413980b3026a072c14d82a11476277c2b0802b093601e20b9c25f04ca0ccc2a58173037609ac027804d073506ee028804f009a010c4d489bf1312267c15c813504c20e644dc829b0542270c4b384a9015a06ea0b9c265009a05cc4df804f13120c14028899f1192098c1998355095a152c1cc85f3074211ac206893682e709941998355095a152c135825d12620a2c027804d02e6260c235830108ea17da256c46712650d5602684ac84bf013412f8355095b25cc135897886ab097c137827b13e5097e132825f125a0d54233833304ba028404a818501ee0d6c171840f04de01440278273053609ec50c8a0b13fe287451f8a3b0576074c256435588ce0ccc2a5825d01420254027804d01ee0d6c171840f06aa26fc1cdc983060217b21aac05107420ccc2a5804f009a09ac4c4899f07360c142f9425f925a099412f846504b20974050809f012a149c171818503fa0d540d385f904de24de13283330a96013c026826b13120c142fb45f98666152c027804d126e26fc4c183010bef17dc1dd85f8926f09cc150827b1432282c4ef80b1005e151c53c427384ea09ec51c425f84ba24dc145825f04de2524139893c926f0964235492d925a0d2e137834a925b013413b4265925a09bc13244b7829a12da132c265126e28c249dc1cf155d24de13d892c926703dc1ad4931809a09ac13889b684bf013446488bf04be22f2497c8c904d622fa496c2651243013447a826b136523d602689ac8517006c0068441048d0966050804d00362bcc145825884cb03f413248ef8aae13cc536434b84f209ec51e426584ca01344b9834b04f227c21a5c265009a25cc4fa80a104f627cc1a4861907660ee4309860f11960d12132c26f11de0134028896f12f6099430c83990772184c465860e84cb013c026826506420412132c34b069e25e4132897691df01344bd804f12d623bc4b6810112f209941818977069e17b2477c04d12f6013c09b810511ea0d244778976923b0dc41be491b887610c418744ad80d612b21d2c4f304150e861d284310741232e22b88ca922b0a5c14c490781060aa247dc149118923d612e832691e72bf414645638262158a477c04d04ce25ca476c04f009a099c4c148eb809a099c4c848e78732184a282c1ff0a090e6e02689c7073626fa471ca7711ab088c469c47f0add151610f8544919701441b883a287a30f3c1e8839c8377072c0dd48c5839612da460c13114e922ee0a481d3036d149604c809708010a3e14783e907b21492433c233087d04e6148813890c304c4272c0cf09c9217e18f83570a9629323f7c21f024a04a40688a868fcf11d43efc2db06bd1e4614b82a68eef0dc41644243843e020c0e0423b8476090c014452180e601c4290427f84fe14d231bc07300de0caa010c07300e214340368021001e18da2bcc3b50af11b3e1ed846e8d930fac20a4637854e0a9416a82468c6b10bc27b45dd813a01cc03785dd068a0caa318c1ad03522762315c55709e62b7230ec9cf0356284a2b9c07300da0b6c1524567887214220ccc2b3033103c600e80f10bba159c2b946038892180a30aca670ad5122e24582108c070844300c45b0917122c2ae45f585c60a922eec07300de16d617582cc8b6311241018209099e08422c5c06d00de04fc09245898892080c53a456780da01bc07a80f30241158e06784ee8ac301ac15a84848abf02b405b89588ab7112c2374553829e06722a8c4750829153e1dc83b5104115361d783b3075620622a5c04f062115261b2838689bf) (ReplayFast.packedGroup 6 0x105a4dfc1930a150e364c1863c81631114058431191de0e32063c7f712e60b644c2833301ce0c4202fc05f018d0dde26c874282cb0ddc0b2837c8a4b0fac1f981a48833149420c446d88da2b724dcc33b136e045c1ad47b986320c743dc49b78676150a4d9c33308e126c60d4822293570c8419d835a93530fac1a349a58352142a4cfc3db066611ca4cec2490741265e3ce874d130622124cac46702511b3653d855d08fe089436649938a4a105a12dc25b143e274c0d78a0c931301cc4c443cb887610c41bb831301e20f2a119c23315ae203e168880e9323264451089db035a28524c8c991035206bc4eb499193a206ac50840898b6a02241954969821625a20eac1d503b20d1a4c7c1d50339263602082c8931308bc0144987863a1dfa4bdc0cb01d92126579805889eb13d410340b1816221223bac77507661dba477c97b0e11158e2278410860b0c142b14311862a0c4418b43cb886210ec1e588ee92f30dcc273832f029e25e2477c15311de00a24c2c561099e1042245c445091629ea4c1c19312d51df653d87270c561df24c0c4d90e6525f608a810492f722b40c987b692f30cbc1f7819c8e3b1c74163810b068524ce22289328e3b0b1c089408f888a023a28dc51b0e3925ce4b9888a871b1edc1c6876c92ef020c152427384e6086a4bac7d9063a1ef24b9c31d10251dee18e877a92e3085c2ac847292df12842b5496d827a02924b5c49b15b90a361b9828c92d30bcc19641b983720a924b3c457073d25961d583b50eb92126225884892c71bfc0ae875e92bf1da41db873092bb0eb4452495b864a14ea4acc70502ba1da24abc2d512ab0184192828692a307ac47341b9858606e24a6c8d308dd134e26984a8925b0b5408c472187721c5a1eac29f024d0dee1bd892c84170574105427f84fe152217dc06105050bde224872084170bec17b82f904150ce61ef85f6828f051c1ea833891ab07ac46a494582ba1cd24a1c07f02510e1e11a838685b329dc538856081eb03cc07a812284630b141188ad6859f0b3c16c49378836061c14049339496116a498c3df095124b60ba83a2924305ac15848f5847e0b22479c16f107b07fc224820e8fef1d3418e8726849b20444458885107a21fc12683e5147d17d60368073012602742fa4317862e0c6418e87f6862f204418b883c82ef0e8c1ce817707f923be1a1801a8e570eec39548ed8ec60eec39642bd857a0a9a475c1eb0445239e46a846e878f0f7c1e3841d08dd225621d839e806f00dc1404817912a0ed41dd8816912b22541dc8826919707ac3d8487183020e82433c1ff1501058e1bb816306f9082e1058548901f0b1420b480d816e23ea2a3c3e50a8e2a542ad47b182ba14123d5c4170742060414247a38082091a390c1ff15160f3238dc315050918d6213842b073913fe2fc84fe874f0b9c1d3461d830a106a265c2b106fa0914265420b8c6a082a2fcc7a3083517de46a84a88be71ec420d45c182ba136626c8a4485f7116c2ab853109e6152417d820a8b670b6c1ae435785b60d5a2ccc2db0825160618e8a44817707ec05d451b8a361c822bec2d7082515b60f184168acb05742b0c1ff040d08c611888668abf056448e454f863220da2a3c36907ca0f1a293c1f90379146e1f2871a89ff0b1420044d389a615ba277c0010bad13660ff85b2874b0e9422d44c5876a0ee439742bd95ae0af415444c3876a0edc41444c18002179a25ec0010b810876083821c85b30b640524227844e116a257c47506ad12b60fc81c48953113c23744a781b6041c093449f88ae0c2224dca6f0a1508ce119822f0591123e0ab814f06f912361778028890b0c744064483863a203a236ca7108dd0fee11f877687f30f7c1f28820874b0e942ab43cb81de0c4a1cdc47506b90e3610e8a6f15b90d564778a4486a30f2c1ef84390ada11ba1a5c2d7047e0a021a4c3b310e10cc62948a4285fb00042cc428f8d0a0ed4341428d82d20df2145c061020909de56c82738ab211ba131c44f0ac9097e09784fe84b718c430e42518092097a125c3ab0a9d00ae01584a68493076c19841b582e616ba0cfc18b082d05ce0338069043905c616381dd014900960ae81b480230044012824682ab0ed41d7888c81631144223844d115102be1db83b107762242054c34b04ed027e1d483b7076a208a04ac81b0a9a2052022c02b008901e60aa819e808b02a42a38044807f087c29f403187f2028c1fd402d807e021200cc3190bd900060168019000209bc027804d04d62622000c02d04c20404027804d003200b4000826f12fa260404a898705420a6c4ab898500620acc11680790936120c1464095803223b2047c48d08d9010e26681b6803300b400082510162098c0578267020201440268043003202544ce808f1329025600c825d05160404028809f012a103c16d83a111ce0144018804d02e1027e0188051009a027c0b8c98d025a02ac260409f806201d412e804d0086023c4c789930abe072c159822d013e04d44cb8349064e0bfc262851b02e5027e021803100ca032c262824a811f00c403280cb025a02ac0478078803304040658051009a010c0b882a112c625644ad806b056608b4096801912be02dc0e582730495006611682b304ba013402882a112b60a2c04f8019012a100c207839912d2074c14783c10786)) (q (ReplayFast.packedGroup 6 0x18c402240638b9e169c04d809300da01c40f181fd0a0a087c0ac81c28087173c02185bd03f2164c0f1860b00e601c403782cd08760cbc31e804b83260d2a021c0430b7a012c10f85848097169c039800f00e2164c031815909c60e32021c5a7001e007c02185930b7a018c0ac816d0ac2118c278863d159a26fa021c06d00e20702019c5f5047e022200bc0170066010c0c2891c8087005c019818b08c6027404d8401008612b2019c01708c601cc036807100de00cc31e80f10b7a26b44c589a112c226bc4d3897f032a02b40254043802e118c021862d073208b2031c06d00e2096a00bc017031600ce0368071031206fc12d8592802f00cc4d6822d0732005c03180430c59018e03980710555005e31c844f0136007c0bc809d00e601b4031807100de0f6c20083c1002e0acc2e3844712c2262c4d0812b0156073c25b422d8136007c0bc899a829b01cc038832e8087026c04e80710782100402189a1078626d2021c073135d00ce3218391135a113c039806d00c601c403785cf12c226bc4c589a10566169c0ff803302b213d428282d9130a02ac0e48304806701c44d0806d13320d0c0df80f102fe01cc036806f12c226bc4c5897f1336266411680cf039e05340198042895b118c03889a300e626ec4e083c30c79118e03880730a19111e4a68224844f089c112443788ca106a21ac9650ea20ebc3aa442d816a02cc49341d783ae0e7a1f9c1f902b2136a0a0c3f302820cfe232833f014903fe07f88d8881b04fc3ef43098a522b62170c4650612109c21682e0867f0cfc42f43f386121194526835e8613109c216804f061d030e23280c2818f031c20940c385be0834061853a85c32974184414388ca0b840a1835e87ab0de41a340c7858e031a1e6c06103190f2e16382c3028908be1da86a480b32124117805887370de44d4438987d605121bbc1dd03490d2e2558a428687189c2c9815d0b4d0c4e2f285df075e17a2188c3d309d9095e551810884a3033c0764213845a0acc12b4049872e22ec26a84090779011e02380490425010e1288042860f0b9c17b838309b10c0e030811285df0c9428f40418082262216ec44f13090ab6227861514ed012e11682b3009601ac09882ac83430334095810882af06840ce815705310b461b98346844f089c288424d888e2a0a0f0c3db03c108c60ac818c844f14a40cfc201043102861738306803714a410b40198c3200641138612803300642f68619009e0ad400d891b06660c540cf401980a208c430983a107b6006417f86190142186c1a2893306020c0c519423386e623d2118c619044f00042eb804d07560ebc307834b0c2d006630c82ff0032166c0ff86030c3107d6101820e83c301441d0419f80a20e841ed808f0c35054e09588c08267019c099411386460a1207ac2c902c608ea069c4470799031e0ec890c815317cc209405f80be087c04181690959017e02f847505b6106c20981e307b602a425e84c1000217ac22288e68153017c16d857308ea106c0fd813f14ba0e6a044c06d00e60a9a02fc4ef138e058c02f82c9087610dc21e83750112031c014815300de01cc08986368113017c164837502c625e44e382bd00da01f401480a910aa0b241ba82bd00da0ac40b181a310a6112453d85551492022415182d1014a07d4367817d03c102264e482b080bf271c0b1823d00be10ec21e8089018e2624014806f0599031e07089690216036416680ef05220d12044c5fb00be0e2411e84cb011202a6218843b062a0c5c077830e8113017c1c4823d099603840b189790346271c04482a105a20b74052834303ea0f2c19389910dde0bbc37886cd07b604dc4ca84148113017c1c4823d0996038421e843b0112036407a80c70991022602f8389047a132c1b88431087a10dc21d8979020e034c04482a5022a03840548327020a067c063c3db05de2152054c0a903c6105c38e8312815302a43ec86f1018e088a054c44908b6155c2ae852908fe088c3ba408981a6038411e897908820a7c1198a5f081a08c40f1831302520c9c09b8089044e0932044c3270f7a062c054405f80be01bc0368073054a02242fd411b83ea0fcc20b40c78a2214a43ca821b0326221202fc9c702c608f4014837d12f211041ea8467018e0bcc08582cd053e0a6c14885f900bd031e23380c7062e05640c2841507b6046c177c93310a5046e18b83771115031e206846702b2031c08d82a10c39046e07080ef086a0bbc0908101061d031e177846308ce041c08d80d5054a10fc16882dd088602940fa80c7082a0c441ed8933132e1bc2206c29b15ae0b1426443d5938e058c11e802901c21034179810b07aa0b32206c9c702c608f4014837d12f2068c22089cb064e0c5c4e480e100b211ac2068127054205640c480a90efa2604445477d8efa214a21ac433086a0362206c0e101a606140be818912fa10324e5c9c702c608f41be89790882272c01481a313991dd656c8774844f112411349cd80b211ac0708159030a05f40c4840d0542105c1ed89cd01de0bbc07081150202036421a830e939b03bc0708123020a041c18a831112661e74567874c881b0a9409482d1081a07844b649cb92f227260c2823286230ddc18849c7848a24824bcc37305920df44bc829f05360a4c4e184ef00bf01cc052896d03f6017a4e1c1f507de) (ReplayFast.packedGroup 6 0x240c681590ac213642788315149213ec2f58a7701d20ccc2a585d2809f11d4578400983c2078c0c284b9003200241be836103fe11242798a8b05ea29b2004c0010bb2014402783ab0bb60e842f583db12660c5400484bc89db078c26dc21f09b5060e07e854480330064192804d030512f618e83190ba507860f085d087fb245421d84d683c300641fe84ed0b96111422d855514920ebc2e281e108dd0ff618a84bd009a0b541fe44ed8b92006425e82df09da0c9425e44ed809a0ff2272c20109e62b74545815906c20df226ac3190dbd130e43981930f2d1236232841285e3205c44b84c311550bb617982f0818b0314176848c85e30bc401440b9825a02e2262c37309831094189437f86fe066c1a344b784da0d1a25ac2f301b105c652d896680e301c40b844b3863a1b4a258c2eb061912b645488af0752227a235c6ff0e0a0ea437c4343868a0d0a151c47505b6106c15280bf005b0a9401682a2888f0a5c0a2430986120892221c3eb0af906fe0b481f9056210540b2822908360a840df40ed8892080c2d8820909e213cc27d8acd0a2220f456c82250446072c0a980cf016e03b412884b5075e2af2218c46708350f560c783d4884b0fdc0a243fd850a12f20b3c16102ce00a21f9c2f9021d0fbe262895e857f0afc53d42ad84060ab453b410d86760432185c33b06ad04361758543021a0c2a15ac159159d094656c821704a212cc49d40c588ae0ad2059c0b314fd024e13c8092813f031404f4143864a050a1eec46713710946098825086530ca452f43cb85aa08fc151435788ea0d5a1e4c4a1041d03c63a480f10ec90f0e226822311a611c21b3c2d5054503c61b3876311da03c41da83fb0ea50e5609f835c86cf1d941b3872d0cae017c1dc875286cf0c9416f8367095d0e360fa805514850dde23a85b286cf0b6c23a84130eca0ccc1ed8367062a023c3b3436788ea16842d180c706bd0d161a288a507ca22aa1a2c3df07c2228a1a1c8a9115e0f7445640a7814e0caa0dfc377037d0d061b988f500bd0c4e197829903ba0ffa063c0c708350c3e0b789bc861329cc107430584062a2a180c0e5087614ba156c2ad0ad214a41804227820e089a180c86104310bee3158a7a85c70edc1da8830848f08fc15840238046009c2658246858b0f242b38216857b0b24299837505790ad6191830e815f0cbc14f81c2812b025405782b507720ecc44742b5815e226c1c080af12b90ace19182fa8477117423540f581ea058c1a0823b1241097e2b08a710951096e1f7851c8497087c09141d183f22bc20dbc2d5055103c63ad83af0ec501ce0e7807281bf041c16682890a8d034e06d85b08193034c064831914f615545248a770666037c219832d020e034c064831914f6155427d893307b603c41d0816f107a1c32078c31914f60c242ab40df81be213422b80f107f60c5a078c0d314f6110c05686e50f1a155452485570a5211bc52183db031e064c168884e8193115c3e380df106e032441c80ad0dbe1e2c0c9834b03d60fec02f883a8193037c22b88370452056406987c70be2006422184310e6a07fc4c282d909ea141426c80b7062e097c06480f481bf034c22b84430722037c27e85110aae15a407885ef0e6a07fc3c58211041e11bc53b84b103a60aec3e38223044a02dc47d807312d5065e05b8a8c81e3110c18c845a81d308441808a7681bf034c2218529036e03c410181d106320b9c53d848b12662a2c2aa80eb01d20d941b384fb041e074c5218ad9032e037c08441d181a603c410184570a5210cc4198ad9020e0cb40e883330559074625884e481e31e3422b878b06320b9c078879b06ca0bdc38641b789e6159429484570e6a0c6439c80d308661c3456c81070a32098a0c4ca7b0aba24cc23f83db0ada088a0bcc0e10a8903c622b843302f2135a069c74f08ae07fc221883f0632034c22d855709e6157c10340d388ae20fc18c80d308ae20fc43c874f10aa0c642e086f301e206220bcc3cb068903c610f853d10f205e41f980f083130ed4444417990f208d411b881305ae27141518907110e0a2437981c703261e7a078c5310a92221c14b838881cb0a5c19740ad82d2247204fc1d9081e07f204ac0950496027c41640ab80620ffc162832e8013246c15a4007800e002407684b3036d024e01780b500ad02260e88197084a0fa2039c069096d01be0d4805480db145c0db406385d6135a021c043072e0e644a5404392220e54485403384ce09e445f401d827e256a00bc15d1305003e00b809d0136024c039806d003a003c038801f00de03c403180e5015a04942da82cd08ce087c21d832f008607f41528089031205e401982e302da02ac13e8990831301bc03982cd087610cc00b809d013624b41fe839d06260ecc1dd863281e303c4031c063015905e618c85f0815b02b42b985fa815b005c056860707760ebc2ea83fb0c0903c6036806f02420624036806f0242005c0bc857901e105e6036806f024215fc00b83af077601b4037812102f108b60f5834a81e301b403780f0832b29145348a42831315cc2ba41798ae20fec2bd40f1824215fa056c0170bfe0ed430340ab802e16341da858680c701cc03686370bba0d3c15240438ae6177200bc0170b9e010c32085a700e2161403180ab03d6090c2c940ab80da01c450f850513b2)))) (q (q (ReplayFast.packedGroup 6 0x150436e417b86e2003c3dc87bb047a0cec0bd404b890a25d436981eb0096146205ec319062a0dc422084830ff6200c22b82c9048a117c12882eb017a247407781510a8d05c602c816b04161aec38b872f03d61224522410d82e20c5433e867b021a159a0b8c0730c9905ae147805100b20eec0b88371001e16042aa8a490e7e08f448e816b12d20ccc53b876a851f0c74105c07300a105ee48e896902d505c632c831d00e7157c26c405980a202b4028805f00b211d4039831d0cf901ce028805908ea017c48e815909b2194202cc05100be088448e877700e60fc402c4073882a05ec1d0405980b20daa028c05101a60bc41dc83bb063a2274310861f00e6069c3f08111926605c4131407380a2034c1dc831d09a101460888051062a01c418b405180e6082c028835a841701cc28081a7080611240fc845b0aaa2924105893314ee0f6c20a847510e6184430681708417013c3e9407380e609320cbc93302b70f6c1ee40c983fe1a2c32385770ce6056c49984df14ee088c4de82bb016e0cdc46240738a0213fc0cb844908b6155427d85570a521404039893305ce0f6c1d2883d05ee05bc1b0839f07ba03220cbc665051e19ca0b8c3e7148a157423f89330576137c111812f032d044610582ff06b605c4028c111103a0eec44e81f900a21aaa088c3b910560d94224811107ab0bd417b42ff82e2082c0d382ff0a0229ec2ab85550aba13cc52484fb08fe0f5406983bb09d61f821eac501041629ec2ae847f0aaa13ec524855709e6069c17f840307aa13ae53b89330576137c111812f016e07340f784eb1562140c2cf859d1519140e536897b0ac50f5610581f90a020f54339805180a2136227fc6fb113212f43d444d1849a0eec17886f70f4a12f65228a690375082e268835b097a116418e881d1056082c36e44bd86b612f440e83bb113a13fc43c44bd877212f2280c3b901a50e9607886bf03760e92268c4d102e30c7406940e783fe05742b2825f05b20b7427883db0666039c27d830f02e1134606982ff00e70ee41c88a7b0aae155427984fb1266098c26880730749134626c883d03fe29b445d860309a204d4530897a80e701cc38c44ff864201c2276c7ad07661e121bac3750479132e1d983af0db108f611e82c8896b24cc3b544b189620ebc39544b18e5e0ecc3ae448b847e255a186c0e1061905ae0b1816b0051108e18c878b0e6a260c41c4413810a13a44c942b1856208f426541d188ea074217dca7b0aba11fc2ab852905f62694111440d864a29aa1fbc31500e10a8e23a83dd05b613fc151434987720d220abc15705550fbe1f5841280e3003c23a807087bb11d42cc43d58e421c621d2c70b07721c3a1cac1f90419093e127853a86b71ccc1dc87588223116c1d28a810aae0e14211811086b3140c56e430d821612d215fc40704450ab60ac84ec81a70934408824d0d0a0934418881b01a60b6c3988475027e0e543f3833301fa0b642a2856c84a30cec258424d849a034c156867d0cbe0c5433f866d0632094409b87e684a3080c22482250b120c2428883ab0a520942156c24d0d0e197c147866c849b034c126830d055a20243de828f062a0c5c39383590ad214ac15f435989e614a42b28add14861b4c0ac818f043e149a15fc203089213f42b481f504220eac237816f01ce0fdc40542ad861a034c156824c851f080c522826312660afc30185570aba0aec294847f1486086411181c9051d0c162798564855b04fc23a8305062a0c641ad833305590c161828262861b034c126877f0ede11d4186831508190c3626f8263026e0c12126c789103a204c23a8733027e201c12689ab0ffd093618c824d0b82036c2a286dc860b0ccc1bb42e387aa142a147c0b70265034e069882d0f0e20c4227881b060a2012069c28f0a020b8c069830d07de15341da8359062a0c64241813f0ff60f744db833b017a041c28f8acf0f820a74094815d01b603b21acc203088a116c24585570aaa14a427d830704a220f2186c51701a7140417188190e520ebc40a88010af20c5418c88090ff204fc17583dd067602f422b8359061a0a7407380d3025115e640c893307b60f7c22382f0860b15e423e83048af315bc237800d0a820f6c411844710510c162278ad91486041c0c78811136e0c043fe882905ce15041b283050ad10a3e147867e8aeb0de40724073840611144998a4509be155c2aa855d04c604bc29484fb08fe0aec521820f044602dc03941239522048a1fbc3db02e10b8e40e82e3105d0fd61fa83f70149071e0c981c68ae307c40fb80a48adb15b439844ef843e13ba280c5010f0d15b60ae86da8acf1a1418c867880e30b6c1ab80c706bd0006000807085db000417640c5800203120b3c00102cd031e00080c68177000405d40238002008a174c00105d1096e000825a80830004020433f80020cfa0a0c0010281030e00080c281eb000407a454b800225b22a3c00113110b3e00082ce89970004265424f8002093a052c001014914c60008a4c80530004014451d8446063c0f182428a33261c3c34517876a200a280c781076a1e12277c083038512f62e086dc8973075405f81fc85fb0a5c053403b800200ea0f0c4750a0101460ac84da809b0564114401987b624ca004c9b11485000600080190bce006417e8019000207fc2248051009a) (q (ReplayFast.packedGroup 6 0x2142178c47714a1060e08081828057232401588da81c7038c4a140af82c202ba16fc1e3009d0b1e22187ec80470b7c1dc8381049a0ed400c802302221adc33483790d2e062614582c71229008e1d582d700461a541f5839b082e063c0f1866f06961982011c2d707560a5c1c486b10cea062401183150d1a0c2c34e42df876a0ee41d5838105be0932163c47d07b60b1a16fc0190cb219540e1865084ab12a412a8a76859f292427d80e8858f15bc25442bd87560ed421a85c10df905ae192816a8147028c26242b38a52142a0e7c3190ef5066e0e78492815f066c05742a98a620d7a151c533003108461088896852b08a400c428f858e0c4a145cad91486063c08383008507025c04c815684ab0ccc1ed83fc8473020c11c81b684a305f41d0424f91aa12a2122c1d503f908f62a382a4845f0de42128553065d08463d381930df1082e11c829506cd026604b809907fd07ce0ec81fc83bb113c23783c90ad5070e1f581e082f70cbc0bd8298837f06fc25641c187360fac4ce41bf83e60ebc1da889283670b3c14241a5832619aa0cec33b06b9065e2a3832e815702ac1a3417b83ba06720b8c0190d6505ae16f847a82370c8408d415f86321b8a0aac319108d050618e83190e45046e09f87e681d703ac108411588ea06fa00fc9070a8e25da009c01f0025044e16d82a881d31134074402386320c1a009c013004503d618f814081bb12cc37840d988662252062c1c5038607c40d240bd863a0c643ff40598dca213c0c9878c809725bc2a0401981ba036422480c5076a012c18c801900c2016442087370f9202f442340dd81b203141da811308921d14306861110e613641aa845b006a0bd406e855705ee14a41b7836d0716131c0af87970986142a00cc04b01b2112406283af076a006421a815500c21f7405e889281df0c7c0b540d980960fec0258061018a0ebc06c80ef047e0c5414140ef848e056426c874681b3122c025403d807a016408d40c58096006408980c50236036402c803c81b3012c00c8113018a046c224845b0aaa016444188750e9620ec1b281ff074d031602580c5022600640078171062a291c11f82c901ea10ec21e80e101de0a2c18680d9022a0af20b8c04b02260064123815909b21d2a089c04b064a0b54535411182260ebc11740c5818a0444206804a817b07fc1ef80bd0952097c0f1856b02b20634250830e82d70bac19d849e823721d41d5887c82271ab41d586a68223012c16a80c58032012c088869f07f60312088c69f075e1a7202cc45700b103161da869a80b3003c159837b0472090401480ef018900f652383b50a9d006600c804b00b200f416b897703f2090c20b880f04a900f6025805900320b5c041821f03f200f420b40598032012c030839503f20b5c20b83db050a0c5449986a2807b07e40e281c102c2149200cc01900960b5c11f80610501006601e80190096044400e8058822300f4025801d00c20b5c38d8019089229ec499855d07b611fc20b81e30446146c06483970fa900f600c82a3007900de01b82a880b3046c440403d8096006401e8059062a044c08840598032012c02c803d0d62046e1d5887882270eac34e405980960b5c02c403d85ae091c11f803d055101660c48670807b00f4209401980960fec02c804b001e006418a811305be046a089c04b00320b5c18184d50632153c4a284228033012c00c8475001e0f7408984dc8033012c224845b0aae15542ae84f309f611fc00c87db0446078c0b5816f079a05642b0874e8033006402580590892116c2ae847f05ae105c0f1826304460ccc0b886e50e7217043e94171801e25a41d0887102ea0a0411c82410051046e08d824f07e21eaa0b5c1f5107a1c52089c3f10175016602583fb00960b5c08980590cba065c32840598096016426c411385ae05aa02cc1ff08920e44433845b05ea155c2aa855d151601840898a4909f611fc1c1805882d70c0c18a831900e21a22088c0710d35012e025816b022205c40698169051e136c0f1817b075e209c3e0882f07f217da0bdc04b0892208440f87bf017a20920b8c11102f605ac0e8867d022305ac0d3804b07760ecc0d98171114218bc18e87e90222229a0b8c16b03a205c402f804b069105c602583b30d3905ae025817102d6082c18a823d00e212c211ec04b07ee094412283af099608f44134245903e08f436a420b82d6082c07886bb097a1c2a105c16b048a012c224820b10ce0bd41d782f706d2209a122c24502d605ea147c681075e1a0a128c4ed075e1e0a122c16b0892093432f886708b6155c17a84e48417207c36a84bd0f0505ae18e816b0766012c07886c1097a1c420b5c3b30776012c0b5820b09da1bf425e88a08417017c1d983b900961bd444684bd0f4105c60b8820b0da61fdc28c8485047b064c521850714ca0fca105c1710e4e05c4126835509b205641be836107a905ee02f824c82e30c74025817106920ecc1dd804b00be21f20b8c3b300961d1c0b5c04b0766112426c845b0aae157432486670cea14a423f8008821b0ecc1dc86a48193180441e401b803615a202cc0c90d550146222846e80970144056805902d605c422c804b01e21aec38b872f03d61ccc05ec22311a61502025c17108b2014402c816b021a0be405e804b03fe082427884f3149214440bd88eb0dae) (ReplayFast.packedGroup 6 0x26c1bb833305b605ec23a80c70372067402781e300320352063c2db08ea13a420d409b88ea031c1a9841b030a026a063c47506ae0d3c2b980c6813b112c473409b81360b6c08084ae81370b6c48e817b08ea0f74063809b013a10020bdc44108ea08ec02781f90682088205fc0bf083105b616d802882c311d401440a188a2094c05040a78e7e006414b816d02c2029c1ed84b482db058418e874b079604120b0c02b0ea9049e2308028804f087c041812709dd0056013801502d9026621a809882a30f6c4734133899e2b7208ec36907ca064c10182c480bb025c0ec81d680b302ec027404d85aa00a6026802900321d32026c0290032221402680590052006402e81bb0a0e29942b28876809b0164026802900ba047442888891106260c06f8159123a21f208ec16100ba00a402c8019110a06ec2838a6515ba0564123805e80b300a400c879c809b0134386805d009a1dc40f581ff00b204741038159123a1e64105879e823b00a4026879b09e22924498879e80b30174026877111961e5a026c05d034e00a402681eb0696064c02c811d110d0136101805d00521f6c0db87d6805301740d38133009a0a5c014817910f20dcc286848f02f500a602685dd02c2042c09980290f2d013609988550f1a213439c844f0f960174026818f05a20f6c12f81a911cd0136026896a826701740d38381043a1f2c42a878d0406089c5218ad903221ce40a8815d09ea07a416c82dd04be0aec099422780ba141c53285650e71087602e821d02f20a2c2838a650aca1d3a0bcc29702f20f6c1fe82ab0666063c53b85591485087602e879f04aa15a4182870c841f07ac255828a823b01740f582230a22143c29e8a49001a047410780f10326150420f8188823b1e6c1ef83c70a8211cc144844d066604743c5420f84461444294805d06b2142c0ac815d032621cc48e887a839f073c114420b88a60f8447341cf852e028a0dbc19303130f7c10b82c508fa10742b7854082eb0f0400c4127824e063c10e405d831205d43ec8161043e1d3402e879c82eb05840ba80c5005621320bac01902c20314015887904aa05d43cb41898de21b9436286f3036e0ccc00c84d7087606220dbc6f1088a1b9436284710ad214a4145801881bf080422583e506d2156c2b485291516067c17280de8307113422286e08217042c179852e82c3058434d80230d4105e6227846f02eb15a4294828a82cf15840b2c1590529058635186910d4200641b981890cc5055e0f5850482a31b9442687cb0f621ce20a7c169056103161468083043e05a40b280c4827b04f43d741418282036c08784f109e62b34288851d0a150506041821f0a8a049c09b8226827b1d7c3f5813d03c605044b5818f10fe1abc12186ff03d6013c4524141827a078c3f5887f0d5e050437f896303d62244452820d00bd0506156813d8fd6088c1ac85110a52142c0cf8107031e056435784ef0dfe064c451830110c50176041805d0a2213cc294810f094e067a02ec225044604dc0f1805d09b6041c15a41318a420fd2055c03103be09b4055409981321d5a091c2030e1d044e00c8342820b20b41268019045205642f185e10f8220bc0b4872f0db207fc12f82d90a0a13d415d81cd025e07a454d40fd8936043a076c44f041e25bc53b404b889e012c10740d58d1e1ae41e18676808310fc0a880d50081039e11f805e81471434051855281cb05741b140e382ba080413f40cf899a04c4067825681c30b041ff40dd82260252068c13f02f102be16083128037006c237403785aa08fc01b402982c6271c1ba8028814f0dcc48a409f867a0a44053407f848201fc3c840998ed20ea43af408f813207ca040c081048206da03ec16100822bd40b34071827e0462015c02b070201c416b850080e301c40158023003207e41218977079e105a038c02b00e20b5c0c1407180560064011807d08ea15cc1d5807107ba270c1f7831507b60fb41748333011e1c042e0876080fb01f418a83b90756027c06e83170fee25cc073880a813f018438d807d80560064011807d027a003c4e1854b0526027a03ec3810a0229ac01580190892116c2ae847f00fa119c264843107b6078c1d5893304460b1a03ec02b0032270c011806101fa04a403e800f05020a7c04fc25b02ad00ae01580190042008c04f8083043e069c0688381027e038c2a280db01c200ec05782d5049a0c6c07284610fdd03963dc814101da073a04fc381005608bc1c085010046006401580d1062a04fc1af84670b16147c071809f070201840728105029e255414f8122820b034418a802b0032008c09f835f08ce038c105858b0a3e027c03080e5005200ec4aa810502472a1c092410589720a7c0c681750079039607081230209034601580190042008c0728083043e00ac00c8381027e038c2a2812501a200ec057822f85aa1402057c21f120e02bc00f414f82da053c271418387021402072c3810a0200ac011813f00320b5449682ef08ce0084071809f076a112422d855709e61bac2b2873e813f0a5c19e82a500fa0294260843b0076042c297403d851e0a62015c381077209341da803d0702008c00c845d07720934030809f0106069c0c1802b05e1027e1c083b9049a0ed401e838100320ee412682bd06f20bdc14b891501ca08bc12483cd0972027c15242f7876a))) (q (q (ReplayFast.packedGroup 6 0x5f4480404d801601161378279128d00ce00988c70066002c01cc267117d00ce00988c7081605ec1c8816f006600e422480c88073097400988c7081600442208469077e226c29b8aa102fa22cc0308959038a22fc14f8213118500ce009871a806310ac00c80ab096d00561d48190802700540198031002600e400781b2802710ac21381df073a004a019c039002a002c029804d054200cc022892e80a709c413a88c8809b22f413d8940807301340058039002a013400582a1006622e4022c01104de011449181af11fd01360078015002211a4018804d0582077c02980650389018645983851179014e018804d00a6077c160827d084e018403c83d1054e003c032c0c101490186018804d03be0b041ed8315002a148c030829d00b90186220806112661bec1da870680c305bc38486c303fe077202ec01100ca234446681a9119d014e0ef80e0809b00c400a80110856109c234839d009a09b40de404d802a00c4213842b073a12dc0088441003201e423580438686010a009c441002210ac23481db037a0d1c00c846b0026010e49589030352247a018c0150022063200ac42b084e005414d817d0746013409e804305820c4c0be842708560e8c026813d0062010a026c01502fa109c21583a30536006421580af0531005602680390015004e215826d068e0d0a008c17f002610ac21383a30022062c45f4011802201742208095081e004c00582670316231a008c17f0c6a004402e800b0882025402181f9027a0ee437a401380ba002c009805d0022002c13c826f128e0a8402288d68027014c01c401180ba002c22081a7002200540c387a3007100460088013031601740058033054200e601c82b9117d00e6130826f117900ce46b826f1161004e0c5801300ba002c463826f128d004e02e800b031600ca008c06100ea069c008805d0016023c220842b084e030c49e827504e222fc4a48181064e0e8c06e401180ba002c137807500ba002c220826104ce034c49f88c70022004c01c823c81a70174005826b04c201d404784410856109c23480c3117a23f44a08181064e03ec1a983a3121204a41cc848081870174009898e80c301d402e800b088210ac21380610022030c137801301a6060401c83a302ca151c04a8019054a04f4207804281a722d40d688b280c30174005806104c2030e47f81ad1231018647e81ad122d0176007806100ba00a4169832505090176215802902860c94061805d0ae2091400c405d80520c9406181430ae210ac21381fd03e6091402e83431271023e047842b084e05fc1d1408f80520354069800f088202540df831f01ea023c07540f583ee07c419f40eb8882025421580eb03aa0d1449c40eb88ca296415440d5801e006421581d501a6110404a802901ea0442069c0d3081e0f7401440d383c607ec00780d3027a114c24683db01aa03ac19182e081d70eb400540d588821f8c473889e81a712342158019029a096a05ec4fd0a2215a44de80eb044629dc25481d3016e0cd40a34085926225bc2b1400b80160064069809b010a041405e81eb00160a540ac80d50ade141439982550e49035623f88ea817b002c0428105052a05640b486bb0dba097c2038504810b02142ab855509e6292408287170ac2056448e87bf001a1f12042c37300160214224845b02c600a438b81670ad61eec231846105da14e405e400b8e621e1c418868503361f0c082814101aa088c1ac850f02b22924069800d0015066e04d80d2832f013c01441738d8e1e940f5877280130654004819b03e9002e48e813c800b00140054147800a2a6a046c0051019022e0028146810f001412c4073800a0ada036c005071d01ae0028a8c80d314b441e406790de019c403806910ba08fc15140698052019c4038019076a0eac43681c310c9019e437874300ce0ecc1dc886500e62172033c31d10dd019603281ad035e244a032c8f7035623e2013c44f04ed009606d8026800b019c2df85a900d20194521850714ca00941a5806b089213f40fa8087000a022c03683ab076a159427c406d80d20094521850702ce18a2033c17300ce01a40328025088a09cc03584fd032e0f04002808d011607d4036834a82e700a4035856914ee0ccc25483db004a06740b985af076a0ee42db81e10b5905ce0cb802509ce05cc151419d80d6009403285690952144401185af00be088c20385b682e701ac2ab8025053616042d682ef005101ae0b9815900d505ce29484f300ce0672035c17300d5067656c85610b2901ae2948025005601aa0cbc019004905ce14a802480d706d42cf40658b2e009403585c302ce141c032406b80560092032c59702e616aa012c583004a1384566806700d2086c2dd402580d6164401485cd00ca01a4115863f00be189401285a480d701ac03285bb032e142421c86090106031431282150c760a5c4ee406d8a2a0e5c036419782e616920c9c44f08aa212a0c8c3b50279059e5328166830b1124208417b814e1da20b2c011032d03ae22a80ea822b1274168818f0361039e0b2850481ab1f0c0f586da818f14a417140bf875e0ecc08240a982b20574123885a8137017c0144085931a0df202fc2db08ea021402f80e7126e091a042c0c7123a0b6c0bd8475013602fc08a89c70109026e063809b08ea0b6c1bb817b123a0a9416180a8818f) (ReplayFast.packedGroup 6 0x243f2831d04c624cc19983db07fa00ba004c0090b3a1d6418e858109be098c499855d025e0aec23f8223006702dc0e6814680130c7400c83c1148a155c2aa855d09e614a427d847f0ac229b401a8205044a088c05b8449030a20f4023812d039600243d4893304c60aec0a3403187be03c2017c067006200e4003801900a60d043e6803310ae0ecc005873b005e21340f1820c806700e400c8033034e0704018403380a600cc3c7805b008500ce021805300a200cc02d873a80a3014c00380c50f99010e0298039003200c400383410dcd00ce019805100720ecc005820100a600640188403051a17f4021405180a6001c37480c510ad00ce1008039003200c41c8839b031e085c4b5847d0a5215bc2888a8500a2088c11282bb025e0234019405b818a001a012c52909e62b7408781590049015e0ba80f0806300e40188018808b0aec04540318062011442c8053805600e2018c039008a0ed41d787cd0e76019c42b844903fe0de401886e703d623ac03488e70a26143c0b783db08521284524896708b603a441a4031807201141da873b00ce07fc0d380310f1d011601c80450f9e01361dd80498466002a022c0670072011439f81670a0e15ac25483db05a2063c5218792808b00e42248007018a0ebc02280e70d7a1cf447588e7123a14441ed81590229011601c8007018a07ac35e81670ad6101c2544039807221ac022809b10b501163ca80070fa2011437681410e810116033803910d61d040ae825f02b6214a01cc067000e00e442d80c5008a21a437687950e8208040db40458072216c114803910b6001c06286ed0f2a0564022874080730edc005874100721bb40548795008b1f440f5835880731e543a0800702821f42003c0070d31008e11b800a800f19bc014800700be193c34b80e703d60ebc32280ad0d29001e0118692800b008c339800500461aaa002c023009200641e08005000e078c0268053007205bc02b83db07d6097c0ac8045079a002a02bc161082900e60ff81e3080611240ee830907b602dc20a803908ea1832029c01900460124002800703c61d440b086c8809b07340e581dd03fe048a003c44911ce088c1ed8513085201342c0800a800b008c024844900a6238c47382230a22144c28784f308521284522800707c6194c0c28135089207fc2828a6d107a061402382cf029200d40658004800f008c0094005800e0012029c02300a6015c0f5864680af008c35340538046004c00c81a7004601241e08449080e01442b4856b0a5212841c68664809b143c524802303c20954426404980520e44224804911ce088c1ed851309420ecc1cb800b107a078404c404980920ecc005404983c60ebc011820d0d4d011614a810c80630ebc22283c100621f741bc803302de0154132850b0f92141c23e8429094215bc074845a806720f40ee84fd07b6031a018c3af0062015441e81dd0942101c53e40318a160d2c23e84070ade0142009c17b0f4a07fc018817b0fc2111401988e7002601a2019c7e102f61e940ff80330c3e111400c83c103ca07a401c801300a211b42b481a90565004e0b780190fc205ec3d28033111e0de417d83db12ce004c42184f1063601242b0403983ba0c2407682bb07d204bc1ec80728067111400c83c1017e00bc0f181e9006600e40488133107900c630f87e1003200c405f8043808600be04e8223072e00ba021c44503c600cc0e4803903ba0c2407682bb016e04bc035403982de0e5c1e6815908d900ce285896b0a0e056425088f3079900c622283c1111e0de401880330a1603f40ca850708fa14a4250856f0a2220f40c2846f150a03a411281cb01960aec04340338782063c1a383db08da01bc0ee4031888a239c1ac834b11c60aec0a58088805f144c250883c802705ec42181ff059d00461d883bb0279000e00180f911c2000c08182f91269000e001816d0006004421b4003805e000c009803101ee040420588e505f2254a018c0130062002c01484650231000e0178013000600c445c8033120a072c0bd8011085a002c2208a7f092e121c0f781a700720ccc06b8028807300e444d895905b222ba01cc011002622e401780030062002c118817b08820b6444e83ab00c100ce0088003031a00cc00180f70202237417c890e80671104009802f0062002c45c81370066226c0bd81590ac2018427b8101072610bc1c38286806711040308065072e1f84269889c806300c40098039118d00c60098044805f004c0088927116e09e40098011124e22dc216802f092a0f4c018801101e603dc47480b911e100c600888df0016004401482f9064a24a2017ca7f002209a44914003800605f40198031005d00ce001826d02fa00440018469037a1104018846a805f09b4008842b01560d1c021400382fa00bc0088003116e004c493827900160e4447c8093092e0f5c038402f8022000c45b8013124e09e400580b5072211a4202892b12460a040be88f9012600bc2488199158a249414f88d1038a00cc02e807680670f3c03c4003872200cc001840b0026251c137800b050200442168053005e016c0cc8491129e2b1414f80fe800700cc1c88013009a09740be8071002210b41c8853708122a8424c805700b6000c02982af11fd018612e806100e30efc1de806588ca008c038802880c3102424c80b280a7)) (q (ReplayFast.packedGroup 6 0x54141800f020e0004567807f0065003e00a801d003210ec01e400d80160024002802103fe008c0068063045a232c0c7807d00660054286400d889e006c00781eb03ce07b41128079001a020c008801f002602140c4804b0072009a006c44f001a0f842b4856b004e13cc25084a302a629b42b1814705f20144430402380ea0184033844f036e007c008801501060f841d480270066041c1b9803d003900860058005001207fc010807500c2113c0128569001a15040418011003d0086002814100110016004800b00a601dc02681ff00b6001402a801b03c6079c0f684db02b2081c27a82d905ba097c279812d017a011200dc339041617dc00f808307b600b2002c8cb02ae07ac019815904160012008c01506f2051419783db031e006a007c44f0a22143c2948a4915b229dc2a08107066600ba004c00b02f601c40048049001e093c010400b805200dc008807b0012008403780030062008c005805880470b6c02f803306ee04dc08f8117044a0a9400e85110512007c29e81c68023017c0198475006e008c01584f709e213cc2178a490a220044001803505b601540ae80e50a9200ea008c003002200fc0208225044604dc0f18377133e1542020c05f006611d403182db01c6039401dc01f07de020a015c05f006600ec0208add0056057401a8062808300dc01d800300be00cc1008403021e2b740ae8043002200fc2b7813f008210744d983768087080423f847d044a088c0cf8217016e04ac0e481ef062204ea020c2f50236060c1e2403b806e017c0198023000600d402a815d0076081c29a8420807711fc16f8222806f01c403b8201004600a402f84750066000c008803f05b6019c0ae8add04fe13dc00f842f07de03940414035802200fa011c029046a017c0b58022806300a40088046805f007400f400186e6041c00a832f09ce063c1ed8001026209cc02080b08047008c019400f809205ec1ed800f07c2020c016c0150289007600a832b005d0066166802e802b0a5c017400b867a00ba004c00902f6002c008c45f005d002e01d8002801300a4001801100160204004401180220edc0194011818a000a003c03302b2001648e8082800700140398003006600540038011003e00ac018801d0402111c2ba83db031e25c419982fc8023000c00c8030800700140398003015a004200cc029000e007401580df010600cc1b28201000a01cc1db800b01de0064173844d094a15ac2a0400580520744001c02b000e000c00f81790061000e0018033010e007400b8030800700a4003805f00e6004448e8371006a0b240018089005600b4144801f000a0d42016c0070052017c039801102c60dc448e8035013e05dc21981a308be0b2c01b8097005a088402140378a46094201ac05f039d000e19d8002802300a4008824702d200da008c0110015000e22f82eb0a86115c00182ca803f05c4036803500ca015c014801f03c607ac027806a803f007c227806d005e088c47388e30a22144c1ed83330a52128456c81f5020e05bc196813f06ee0364089403581e201b40a08056800b001401a4033800a00ca044c0050325021e002864a8107001409e407f800a256203ec00511dd01ee00285a680f300142c74077800a1de203ac0050fe501ce00286b480e3001438f406f800a1c4a036c0050fe101ae00288aa80d300143824067800a1b42032c0050e05018e002870880c300143fa405d800a22ba02dc0050f6d015e00287b280ab00143654053800a1ed2026c0050b710126002876c80630014335402b800a1ae2010c0050d85007e00288ac803b001432d4019800a1a3a009c0050e0a1c0c1ef8708801f00143b6803102f50026068801e800b0064002829502b200842b084790aba16040244005800a00a4004801d009a00ac00c8005002600bc00781790ee501360158009005200143f2801d113a003c017402180ae014c053804d00560082029c02b0052017c010c75900421c3a028c33501410106031802e803f0b5411c801f00fa241a00fc13f09de020c10f812505aa035c11c82a5003e0ca41e7837e807700fc0144039819e24ea010c02f02f20062007c019078200841d7800f0072041c0208a8506660cb421d83c100760f6c028818f068d0146203834a808311242b4856b0ade14a4250847f11d60e3201dc203075e1124237895103ba15a402a8330801f00640148021080611241da800f0776002c085829700fe0b541e5803b12ee05cc0a889148073009c56c85290a220afa010c02b0032100c01c80290892042c010828b08c2083c283842908b6057c0a78154807300ac14b87a9018a08cc0518038806b192c0d286b28067216c35487570fc6227c3d381410df200cc09c87570c4e080401a8897036e226c05d8196806b049c019c89f108a1e9c22687e30eae080401984710ad215bc294847f0432089409b804080671d5c100844d0c460ccc19b803309e614a41048207042e086406680350296041c084832d065612ec172806d15160db414b889680670cdc19a87e3089a188c2888569044a088c019846e80831e9c279810f0342036c083824b00f612fc09080750256010444d8029136e227c09d8845016e0ddc19983c280831be424e822b031e0c0410840038006010201fc003007d011e001853e8087000c1a64039852a0026015800b0032) (ReplayFast.packedGroup 1 0x1800b000a00240ff8021001a0174034844f0002007c4c1811d002e001a000c05d0022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16934 : (runProg 6 (evenMask 217) (s16934,get4 s16934 0) p16934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h31 h42 h46 h52 h64 h76 h79 h84 h92 h93 h99 h102 h106 h116 h118 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u91 := (R u27 Z1341 27)
  have u90 := (R u92 (R u84 (R u76 Z1434 76) 84) 92)
  have u96 := (R u92 (R u84 (R u76 Z1437 76) 84) 92)
  have u124 := (R u92 (R u84 (R u76 Z1440 76) 84) 92)
  have u95 := (R (R (R (R (R Z1602 u79 79) u91 91) u93 93) u96 96) u127 127)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s16934 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5681 u45 45),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1242 57),(R (R Z7364 u31 31) u95 95),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2877 u127 127),(R Z4630 u45 45)⟩,⟨⟨(R u102 Z292 102),(R (R Z5846 u48 48) u127 127),(R u102 Z292 102),(R u102 Z292 102)⟩,(R (R Z1867 u99 99) u116 116),Z3322,(R Z4997 u14 14)⟩,⟨⟨(R u92 (R u76 Z591 76) 92),Z6382,(R u92 (R u76 Z591 76) 92),(R u92 (R u76 Z591 76) 92)⟩,Z2196,Z3579,(R Z5306 u127 127)⟩,⟨⟨(R u84 Z1002 84),Z6756,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2560,(R (R Z4114 u14 14) u124 124),(R Z5526 u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5699,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1547 u90 90) u93 93) u96 96),Z7639,(R (R (R Z1547 u90 90) u93 93) u96 96),(R (R (R Z1547 u90 90) u93 93) u96 96)⟩,(R u57 Z2946 57),Z4683⟩,⟨⟨(R u71 Z329 71),Z5863,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u102 Z1963 102),Z3382,(R (R (R Z5040 u14 14) u48 48) u124 124)⟩,⟨⟨(R Z700 u110 110),(R (R Z6500 u31 31) u95 95),(R Z700 u110 110),(R Z700 u110 110)⟩,(R u76 Z2275 76),Z3661,(R (R (R Z5351 u90 90) u96 96) u127 127)⟩,⟨⟨(R Z1073 u93 93),(R (R Z6820 u31 31) u95 95),(R Z1073 u93 93),(R Z1073 u93 93)⟩,(R (R Z2662 u99 99) u116 116),(R Z4298 u90 90),(R Z5572 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5803,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u102 Z1751 102),(R u126 (R u121 Z2996 121) 126),(R Z4724 u124 124)⟩,⟨⟨(R u71 Z364 71),(R Z6004 u99 99),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z2013 71),Z3470,(R Z5203 u90 90)⟩,⟨⟨Z799,Z6614,Z799,Z799⟩,Z2438,Z3809,(R (R (R Z5395 u45 45) u90 90) u124 124)⟩,⟨⟨(R Z1126 u118 118),(R Z6868 u99 99),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2719,(R Z4422 u96 96),(R Z5595 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R Z5829 u45 45),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,(R u52 Z1821 52),(R u126 Z3195 126),(R (R (R Z4971 u14 14) u45 45) u93 93)⟩,⟨⟨(R u76 Z467 76),(R (R Z6134 u31 31) u95 95),(R u76 Z467 76),(R u76 Z467 76)⟩,Z2074,Z3527,(R Z5283 u124 124)⟩,⟨⟨(R u84 Z891 84),(R (R Z6722 u31 31) u95 95),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2507,Z3868,(R (R Z5411 u90 90) u127 127)⟩,⟨⟨(R Z1177 u95 95),(R Z7046 u99 99),(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2830,Z4501,(R Z5640 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5687 u48 48),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7469 u99 99),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2888,(R (R Z4643 u45 45) u124 124)⟩,⟨⟨(R u7 Z305 7),(R (R Z5851 u48 48) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1871,Z3333,(R (R Z5022 u14 14) u48 48)⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z6418,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,(R Z2236 u99 99),Z3594,(R (R Z5312 u124 124) u127 127)⟩,⟨⟨(R u92 (R u84 Z1010 84) 92),Z6760,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,Z2596,Z4235,(R (R Z5531 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5703 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1659,(R (R Z7699 u31 31) u95 95),Z1659,Z1659⟩,(R u121 Z2950 121),(R Z4691 u127 127)⟩,⟨⟨(R u7 Z335 7),(R (R Z5868 u124 124) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R u102 Z1976 102) u110 110) u118 118),Z3388,(R (R Z5045 u14 14) u124 124)⟩,⟨⟨(R Z704 u110 110),Z6518,(R Z704 u110 110),(R Z704 u110 110)⟩,Z2336,Z3708,(R Z5357 u90 90)⟩,⟨⟨Z1077,Z6835,Z1077,Z1077⟩,(R u52 Z2667 52),(R (R Z4311 u90 90) u127 127),(R (R Z5576 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5809 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1767,(R u57 (R u27 Z3022 27) 57),(R Z4932 u14 14)⟩,⟨⟨Z387,Z6014,Z387,Z387⟩,Z2030,Z3491,(R Z5231 u93 93)⟩,⟨⟨(R u1 Z814 1),(R Z6638 u99 99),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2485,Z3830,(R (R Z5399 u48 48) u90 90)⟩,⟨⟨(R u7 Z1132 7),(R Z6894 u99 99),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2741 u54 54) u61 61),(R Z4458 u96 96),(R Z5619 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5833 u45 45) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1825,(R u126 Z3206 126),(R (R Z4976 u14 14) u93 93)⟩,⟨⟨(R u27 Z509 27),Z6190,(R u27 Z509 27),(R u27 Z509 27)⟩,(R u57 (R u42 Z2091 42) 57),Z3546,(R Z5287 u45 45)⟩,⟨⟨(R u84 Z903 84),Z6730,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u57 Z2518 57),Z3882,(R (R Z5415 u90 90) u124 124)⟩,⟨⟨Z1196,(R Z7121 u99 99),Z1196,Z1196⟩,Z2848,(R Z4508 u124 124),(R Z5644 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5691 u48 48) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u31 31),Z7508,(R (R (R u27 Z1364 27) u28 28) u31 31),(R (R (R u27 Z1364 27) u28 28) u31 31)⟩,Z2924,(R Z4651 u48 48)⟩,⟨⟨(R u7 Z317 7),(R Z5855 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u102 Z1899 102),Z3352,(R (R (R Z5029 u14 14) u45 45) u48 48)⟩,⟨⟨(R Z650 u93 93),Z6446,(R Z650 u93 93),(R Z650 u93 93)⟩,(R Z2240 u99 99),Z3615,(R (R Z5335 u90 90) u93 93)⟩,⟨⟨Z1025,(R Z6786 u99 99),Z1025,Z1025⟩,Z2613,(R Z4247 u124 124),(R (R Z5561 u45 45) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5707 u124 124) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z1703 65),(R (R (R Z7778 u31 31) u95 95) u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2955 121),Z4699⟩,⟨⟨(R u7 Z339 7),Z5954,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1987 7),Z3425,(R (R Z5050 u14 14) u127 127)⟩,⟨⟨(R u7 Z716 7),(R (R Z6580 u31 31) u95 95),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2346 u110 110),Z3776,(R (R Z5361 u90 90) u124 124)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R (R Z6851 u31 31) u95 95),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u52 Z2672 52),(R Z4403 u93 93),(R Z5581 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5820 u45 45) u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1777,(R u57 Z3032 57),(R (R (R Z4945 u14 14) u48 48) u90 90)⟩,⟨⟨(R u65 Z418 65),Z6058,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u102 Z2059 102),Z3503,(R (R Z5245 u96 96) u124 124)⟩,⟨⟨(R u65 Z845 65),Z6672,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2497,Z3841,(R Z5403 u90 90)⟩,⟨⟨(R u7 Z1145 7),Z6955,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2764,(R (R Z4466 u96 96) u127 127),(R (R (R Z5630 u45 45) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5838 u48 48),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u52 Z1832 52),(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z4984 u14 14) u48 48) u96 96)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z6306,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,(R u121 Z2126 121),Z3563,(R (R Z5296 u48 48) u124 124)⟩,⟨⟨(R u27 Z928 27),Z6740,(R u27 Z928 27),(R u27 Z928 27)⟩,(R u121 Z2535 121),(R Z4076 u14 14),(R (R (R Z5514 u48 48) u93 93) u96 96)⟩,⟨⟨(R u84 Z1209 84),(R Z7153 u99 99),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2857,(R Z4596 u48 48),(R (R Z5648 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5695,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z7548 u99 99),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,(R Z2928 u118 118),(R (R Z4666 u48 48) u124 124)⟩,⟨⟨(R u71 Z322 71),(R Z5859 u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1923,Z3359,(R (R (R Z5034 u14 14) u45 45) u124 124)⟩,⟨⟨Z683,(R Z6466 u99 99),Z683,Z683⟩,(R u42 Z2245 42),Z3642,(R (R Z5346 u90 90) u96 96)⟩,⟨⟨Z1049,(R (R Z6797 u31 31) u95 95),Z1049,Z1049⟩,(R u52 Z2623 52),(R Z4266 u90 90),(R (R Z5567 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5798 u48 48),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u102 Z1739 102),(R Z7799 u99 99),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u121 Z2959 121),(R Z4708 u127 127)⟩,⟨⟨(R u7 Z343 7),(R (R Z5994 u31 31) u95 95),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1995 7),Z3443,(R (R (R Z5056 u14 14) u124 124) u127 127)⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R Z6598 u31 31) u95 95),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,(R (R Z2423 u45 45) u48 48),Z3799,(R (R (R Z5390 u45 45) u48 48) u90 90)⟩,⟨⟨Z1114,Z6859,Z1114,Z1114⟩,(R u52 Z2680 52),(R (R Z4413 u93 93) u124 124),(R Z5589 u96 96)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5825 u45 45),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1790,(R u52 Z3079 52),(R (R Z4949 u14 14) u90 90)⟩,⟨⟨Z436,Z6082,Z436,Z436⟩,(R u102 Z2069 102),Z3519,Z5255⟩,⟨⟨Z864,Z6716,Z864,Z864⟩,(R Z2502 u110 110),Z3860,(R (R Z5407 u90 90) u127 127)⟩,⟨⟨(R u71 Z1165 71),(R (R Z6983 u31 31) u95 95),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R Z2770 u118 118),Z4490,(R (R (R Z5636 u48 48) u96 96) u124 124)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z5842 u48 48) u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,(R u52 Z1837 52),Z3317,(R Z4993 u14 14)⟩,⟨⟨(R u92 (R u76 Z586 76) 92),Z6358,(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,(R u46 (R u42 Z2149 42) 46),Z3570,(R Z5301 u124 124)⟩,⟨⟨(R Z969 u91 91),Z6744,(R Z969 u91 91),(R Z969 u91 91)⟩,(R u121 Z2544 121),(R Z4100 u14 14),(R (R (R Z5519 u93 93) u96 96) u124 124)⟩,⟨⟨(R u84 Z1221 84),(R (R Z7259 u31 31) u95 95),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2872 u127 127),(R Z4614 u124 124),Z5674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5684 u45 45),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z7428,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,Z2878,(R Z4631 u45 45)⟩,⟨⟨(R u102 Z293 102),(R Z5847 u48 48),(R u102 Z293 102),(R u102 Z293 102)⟩,(R (R Z1868 u99 99) u116 116),Z3323,(R Z4999 u14 14)⟩,⟨⟨(R u92 (R u76 Z592 76) 92),Z6398,(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,Z2198,Z3589,(R Z5308 u124 124)⟩,⟨⟨(R u92 (R u84 Z1004 84) 92),(R Z6757 u99 99),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,(R u52 Z2564 52),(R (R Z4115 u14 14) u124 124),(R Z5527 u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5700 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z7654 u31 31) u95 95),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,(R u57 Z2947 57),(R Z4685 u124 124)⟩,⟨⟨(R u71 Z332 71),(R Z5864 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R u102 Z1971 102) u110 110) u118 118),Z3384,(R (R (R Z5041 u14 14) u48 48) u127 127)⟩,⟨⟨(R Z701 u110 110),(R Z6506 u99 99),(R Z701 u110 110),(R Z701 u110 110)⟩,(R u76 Z2277 76),Z3663,(R Z5354 u90 90)⟩,⟨⟨(R Z1074 u93 93),(R Z6822 u99 99),(R Z1074 u93 93),(R Z1074 u93 93)⟩,(R (R Z2663 u99 99) u116 116),(R Z4300 u90 90),(R Z5573 u93 93)⟩⟩,⟨⟨⟨Z88,Z5804,Z88,Z88⟩,Z1754,Z3018,(R (R Z4732 u124 124) u127 127)⟩,⟨⟨(R u71 Z368 71),Z6006,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z2018 71),Z3471,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨(R u76 Z802 76),Z6616,(R u76 Z802 76),(R u76 Z802 76)⟩,(R (R Z2451 u79 79) u127 127),Z3823,(R (R (R Z5396 u45 45) u90 90) u127 127)⟩,⟨⟨(R Z1127 u118 118),Z6870,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2735,(R Z4447 u96 96),(R (R Z5596 u96 96) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5830 u45 45) u124 124),Z194,Z194⟩,Z1822,(R u126 Z3199 126),(R (R (R Z4972 u14 14) u48 48) u93 93)⟩,⟨⟨(R u76 Z477 76),(R (R Z6136 u31 31) u95 95),(R u76 Z477 76),(R u76 Z477 76)⟩,Z2081,Z3528,(R Z5284 u127 127)⟩,⟨⟨(R u84 Z894 84),Z6725,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u57 Z2509 57),Z3875,(R Z5412 u90 90)⟩,⟨⟨Z1182,(R Z7075 u99 99),Z1182,Z1182⟩,Z2834,Z4503,(R (R Z5641 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5688 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7470 u99 99),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u52 Z2897 52),(R (R Z4644 u45 45) u124 124)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5852 u48 48) u124 124) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1883,Z3339,(R Z5023 u14 14)⟩,⟨⟨Z632,(R Z6422 u99 99),Z632,Z632⟩,(R Z2237 u99 99),Z3596,(R (R Z5328 u90 90) u93 93)⟩,⟨⟨(R u92 (R u84 Z1013 84) 92),(R (R Z6770 u31 31) u95 95),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,(R (R Z2607 u116 116) u118 118),Z4240,(R (R Z5552 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5704 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z1663 1),(R Z7714 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2951 121),Z4695⟩,⟨⟨(R u7 Z336 7),(R Z5869 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1977,Z3413,(R (R Z5046 u14 14) u127 127)⟩,⟨⟨(R u7 Z707 7),Z6530,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z2342 u110 110),Z3719,(R Z5358 u90 90)⟩,⟨⟨Z1079,(R (R Z6848 u31 31) u95 95),Z1079,Z1079⟩,(R u52 Z2668 52),(R (R Z4371 u93 93) u96 96),(R Z5577 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5816 u124 124) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1770,(R u57 Z3029 57),(R (R Z4935 u14 14) u124 124)⟩,⟨⟨(R u1 Z389 1),Z6016,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z2053 u38 38),Z3498,(R (R Z5233 u93 93) u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z6650 u99 99),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2487,Z3833,(R (R Z5400 u48 48) u90 90)⟩,⟨⟨(R u7 Z1135 7),(R Z6910 u99 99),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4462 u96 96) u124 124),(R (R (R Z5625 u45 45) u48 48) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5835 u45 45) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u52 Z1826 52),(R u126 (R (R Z3210 u110 110) u118 118) 126),(R (R (R Z4977 u14 14) u93 93) u124 124)⟩,⟨⟨(R u27 Z512 27),(R (R Z6200 u31 31) u95 95),(R u27 Z512 27),(R u27 Z512 27)⟩,(R u121 Z2121 121),Z3547,(R Z5289 u45 45)⟩,⟨⟨(R u84 Z906 84),Z6731,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u57 Z2521 57),Z3883,(R (R Z5416 u90 90) u127 127)⟩,⟨⟨Z1197,(R (R Z7139 u31 31) u95 95),Z1197,Z1197⟩,Z2852,(R Z4510 u127 127),(R (R Z5645 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5692 u48 48) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u27 Z1365 27) u28 28),(R (R Z7513 u31 31) u95 95),(R (R u27 Z1365 27) u28 28),(R (R u27 Z1365 27) u28 28)⟩,(R (R Z2925 u116 116) u118 118),(R Z4654 u48 48)⟩,⟨⟨(R u71 Z318 71),(R Z5856 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u102 Z1900 102),Z3353,(R (R Z5030 u14 14) u45 45)⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z6450,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,(R Z2241 u99 99),Z3616,(R (R (R Z5338 u90 90) u93 93) u124 124)⟩,⟨⟨Z1032,Z6787,Z1032,Z1032⟩,(R u52 Z2617 52),(R Z4248 u124 124),(R (R Z5563 u45 45) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5789 u45 45) u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z1704 65),(R (R (R Z7779 u31 31) u95 95) u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2956 121),Z4700⟩,⟨⟨(R u7 Z340 7),Z5974,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1990 7),Z3427,(R (R Z5052 u14 14) u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z6584 u31 31) u95 95),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2401,Z3780,(R (R Z5362 u90 90) u127 127)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z6852 u31 31) u95 95),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u52 Z2674 52),(R Z4405 u93 93),(R (R Z5582 u93 93) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5821 u45 45) u48 48) u124 124),Z141,Z141⟩,Z1782,(R u57 (R u27 Z3033 27) 57),(R (R Z4946 u14 14) u90 90)⟩,⟨⟨(R u65 Z424 65),Z6060,(R u65 Z424 65),(R u65 Z424 65)⟩,Z2061,Z3505,(R Z5251 u48 48)⟩,⟨⟨(R u65 Z847 65),Z6674,(R u65 Z847 65),(R u65 Z847 65)⟩,Z2498,Z3854,(R Z5404 u90 90)⟩,⟨⟨(R u7 Z1148 7),(R (R Z6973 u31 31) u95 95),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2766 u118 118),Z4478,(R (R Z5632 u48 48) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5839 u48 48),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1833,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z4985 u14 14) u96 96)⟩,⟨⟨(R u92 (R u76 Z575 76) 92),Z6308,(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,(R u121 Z2128 121),Z3564,(R (R Z5297 u48 48) u127 127)⟩,⟨⟨(R Z940 u20 20),(R Z6741 u99 99),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u121 Z2538 121),(R (R Z4092 u14 14) u45 45),(R (R Z5515 u93 93) u96 96)⟩,⟨⟨Z1212,(R Z7154 u99 99),Z1212,Z1212⟩,Z2858,Z4602,(R (R Z5650 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5696 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z7599 u31 31) u95 95),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,(R (R Z2930 u116 116) u118 118),(R (R Z4670 u48 48) u127 127)⟩,⟨⟨(R u71 Z325 71),(R Z5860 u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,(R u102 Z1951 102),Z3372,(R (R Z5036 u14 14) u48 48)⟩,⟨⟨Z686,Z6470,Z686,Z686⟩,Z2250,Z3644,(R (R Z5347 u90 90) u96 96)⟩,⟨⟨Z1056,(R (R Z6809 u31 31) u95 95),Z1056,Z1056⟩,Z2632,(R (R Z4286 u48 48) u90 90),(R (R Z5568 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5799 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1741,(R Z7819 u99 99),Z1741,Z1741⟩,(R u121 Z2961 121),(R Z4715 u124 124)⟩,⟨⟨(R u71 Z361 71),(R (R Z5996 u31 31) u95 95),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1997 7),Z3445,(R Z5196 u90 90)⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R Z6600 u31 31) u95 95),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,Z2428,Z3800,(R (R Z5391 u45 45) u90 90)⟩,⟨⟨Z1116,(R Z6863 u99 99),Z1116,Z1116⟩,(R u52 Z2683 52),(R (R Z4415 u93 93) u124 124),(R (R Z5590 u45 45) u96 96)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5826 u45 45) u124 124),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,Z1791,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z4950 u14 14) u90 90) u124 124)⟩,⟨⟨Z440,Z6086,Z440,Z440⟩,(R u102 Z2070 102),Z3521,(R Z5256 u124 124)⟩,⟨⟨Z869,Z6718,Z869,Z869⟩,(R Z2503 u110 110),Z3861,(R Z5408 u90 90)⟩,⟨⟨(R u71 Z1167 71),Z6988,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2825,Z4494,(R (R (R Z5637 u48 48) u96 96) u127 127)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5843 u48 48),(R Z270 u38 38),(R Z270 u38 38)⟩,(R u52 Z1838 52),Z3318,(R (R Z4994 u14 14) u45 45)⟩,⟨⟨(R u76 Z587 76),(R (R Z6368 u31 31) u95 95),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u46 (R u42 Z2154 42) 46),Z3572,(R Z5302 u127 127)⟩,⟨⟨(R u84 Z997 84),Z6745,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2548 121),(R Z4104 u14 14),(R Z5523 u93 93)⟩,⟨⟨(R u84 Z1227 84),(R Z7265 u99 99),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R Z2873 u127 127),(R (R Z4624 u45 45) u48 48),Z5677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5685 u45 45) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1296,(R (R Z7455 u31 31) u95 95),Z1296,Z1296⟩,(R u52 Z2884 52),(R Z4632 u45 45)⟩,⟨⟨Z294,(R (R Z5848 u48 48) u124 124),Z294,Z294⟩,(R (R Z1869 u99 99) u116 116),Z3325,(R (R Z5000 u14 14) u124 124)⟩,⟨⟨(R u76 Z594 76),(R (R Z6414 u31 31) u95 95),(R u76 Z594 76),(R u76 Z594 76)⟩,Z2207,Z3591,(R Z5310 u124 124)⟩,⟨⟨(R u92 (R u84 Z1007 84) 92),Z6758,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,(R u52 Z2576 52),(R (R Z4116 u14 14) u124 124),(R Z5529 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5701 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z7667 u99 99),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4687 u124 124)⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5866 u124 124),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,(R (R (R u102 Z1974 102) u110 110) u118 118),Z3385,(R Z5042 u14 14)⟩,⟨⟨(R Z702 u110 110),Z6510,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u76 Z2286 76),Z3668,(R (R Z5355 u45 45) u90 90)⟩,⟨⟨(R Z1075 u93 93),Z6823,(R Z1075 u93 93),(R Z1075 u93 93)⟩,(R (R Z2664 u99 99) u116 116),(R (R Z4307 u90 90) u124 124),(R Z5574 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5805 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u102 Z1757 102),(R u57 Z3019 57),(R (R Z4929 u14 14) u45 45)⟩,⟨⟨(R u71 Z370 71),Z6008,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z2019 71),Z3472,(R (R Z5228 u48 48) u93 93)⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R Z6632 u99 99),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,(R (R Z2452 u79 79) u127 127),Z3824,(R (R Z5397 u48 48) u90 90)⟩,⟨⟨(R Z1128 u118 118),Z6874,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2738,(R Z4450 u96 96),(R (R Z5597 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5831 u45 45) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1823,(R u126 Z3200 126),(R (R Z4973 u14 14) u93 93)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6150,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,Z2083,Z3534,(R (R Z5285 u45 45) u48 48)⟩,⟨⟨Z897,Z6726,Z897,Z897⟩,(R u57 Z2512 57),Z3880,(R (R Z5413 u90 90) u124 124)⟩,⟨⟨Z1184,(R Z7100 u99 99),Z1184,Z1184⟩,Z2836,Z4504,(R (R Z5642 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5689 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z1355 27),(R (R Z7503 u31 31) u95 95),(R u27 Z1355 27),(R u27 Z1355 27)⟩,Z2912,(R Z4649 u48 48)⟩,⟨⟨(R u7 Z310 7),Z5853,(R u7 Z310 7),(R u7 Z310 7)⟩,(R (R Z1893 u38 38) u45 45),Z3341,(R Z5024 u14 14)⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z6428,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,Z2238,Z3613,(R (R (R Z5333 u48 48) u90 90) u93 93)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6780,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R Z2608 u116 116) u118 118),Z4244,(R (R (R Z5559 u45 45) u48 48) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5705 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z1672 1),(R (R Z7770 u31 31) u95 95),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2952 121),Z4696⟩,⟨⟨(R u7 Z337 7),(R (R Z5871 u124 124) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1981 7),Z3422,(R Z5048 u14 14)⟩,⟨⟨(R u7 Z710 7),(R (R (R Z6576 u31 31) u95 95) u99 99),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z2344 u110 110),Z3754,(R Z5359 u90 90)⟩,⟨⟨Z1082,(R (R (R Z6849 u31 31) u95 95) u99 99),Z1082,Z1082⟩,(R u52 Z2669 52),(R Z4375 u93 93),(R Z5578 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5817 u45 45) u48 48),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1773,(R u57 Z3030 57),(R (R Z4940 u14 14) u90 90)⟩,⟨⟨(R u1 Z392 1),Z6046,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z2055 u48 48),Z3500,(R (R Z5240 u48 48) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z6652 u99 99),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2488,Z3835,(R (R (R Z5401 u48 48) u90 90) u124 124)⟩,⟨⟨(R u7 Z1139 7),(R Z6939 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4463 u96 96) u124 124),(R (R Z5626 u45 45) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5836 u45 45) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1827,(R (R Z3232 u61 61) u64 64),(R (R Z4979 u14 14) u96 96)⟩,⟨⟨(R Z515 u12 12),Z6216,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u121 Z2123 121),Z3548,(R (R Z5290 u45 45) u124 124)⟩,⟨⟨(R Z915 u90 90),Z6733,(R Z915 u90 90),(R Z915 u90 90)⟩,(R u57 Z2524 57),Z3884,(R (R (R Z5417 u90 90) u124 124) u127 127)⟩,⟨⟨Z1202,(R Z7145 u99 99),Z1202,Z1202⟩,Z2854,(R Z4594 u48 48),(R (R Z5646 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5693,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1464,Z7518,Z1464,Z1464⟩,(R (R Z2926 u116 116) u118 118),(R Z4655 u48 48)⟩,⟨⟨(R u71 Z319 71),Z5857,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u102 Z1903 102),Z3355,(R (R Z5031 u14 14) u45 45)⟩,⟨⟨Z680,(R (R Z6460 u31 31) u95 95),Z680,Z680⟩,Z2242,Z3619,(R (R (R Z5339 u90 90) u93 93) u127 127)⟩,⟨⟨Z1038,Z6788,Z1038,Z1038⟩,(R u52 Z2619 52),(R (R Z4259 u90 90) u93 93),(R (R (R Z5564 u45 45) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5790 u45 45),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1712,(R (R Z7782 u31 31) u95 95),Z1712,Z1712⟩,(R u121 Z2957 121),(R Z4703 u124 124)⟩,⟨⟨(R u7 Z341 7),Z5982,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1992 7),Z3428,(R (R Z5054 u14 14) u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R Z6586 u31 31) u95 95),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2418,Z3783,(R (R Z5383 u48 48) u90 90)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R Z6855 u31 31) u95 95),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u52 Z2677 52),(R Z4407 u93 93),(R (R Z5584 u93 93) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R Z5822 u45 45) u48 48) u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,Z1787,(R u57 (R u27 Z3034 27) 57),(R (R Z4947 u14 14) u90 90)⟩,⟨⟨(R u65 Z430 65),(R (R Z6068 u31 31) u95 95),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u102 Z2067 102),Z3506,Z5253⟩,⟨⟨(R u65 Z849 65),Z6680,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2500,Z3858,(R Z5405 u90 90)⟩,⟨⟨(R u71 Z1158 71),Z6976,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2767 u118 118),(R Z4484 u45 45),(R (R Z5633 u48 48) u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5840 u48 48),Z247,Z247⟩,(R u52 Z1834 52),(R u126 Z3304 126),(R (R Z4986 u14 14) u96 96)⟩,⟨⟨(R u92 (R u76 Z578 76) 92),(R (R Z6316 u31 31) u95 95),(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,(R u46 (R u42 Z2143 42) 46),Z3566,Z5298⟩,⟨⟨(R u84 Z947 84),Z6742,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 Z2541 121),(R (R Z4096 u14 14) u48 48),(R (R Z5516 u93 93) u96 96)⟩,⟨⟨(R u84 Z1215 84),(R Z7155 u99 99),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2863,Z4603,(R (R (R Z5652 u96 96) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5697 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7614 u99 99),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u57 Z2939 57),Z4675⟩,⟨⟨(R u71 Z326 71),(R Z5861 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u102 Z1954 102),Z3373,(R (R Z5037 u14 14) u48 48)⟩,⟨⟨Z689,Z6472,Z689,Z689⟩,(R u42 Z2256 42),Z3645,(R (R Z5348 u90 90) u96 96)⟩,⟨⟨(R Z1070 u93 93),Z6813,(R Z1070 u93 93),(R Z1070 u93 93)⟩,(R (R Z2660 u99 99) u116 116),(R Z4289 u90 90),(R (R (R Z5570 u48 48) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5800 u48 48) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u102 Z1744 102),(R Z7823 u99 99),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u121 Z2962 121),(R Z4716 u124 124)⟩,⟨⟨(R u71 Z362 71),Z5998,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z2007 71),Z3446,(R (R Z5200 u45 45) u90 90)⟩,⟨⟨(R u76 Z795 76),(R Z6602 u99 99),(R u76 Z795 76),(R u76 Z795 76)⟩,Z2429,Z3803,(R (R Z5392 u45 45) u90 90)⟩,⟨⟨(R Z1124 u118 118),(R Z6864 u99 99),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u52 (R Z2689 u20 20) 52),(R (R Z4416 u93 93) u124 124),(R (R Z5591 u48 48) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5827 u45 45) u127 127),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,Z1818,(R u126 (R u121 Z3155 121) 126),(R (R (R Z4951 u14 14) u90 90) u127 127)⟩,⟨⟨(R u42 Z450 42),Z6118,(R u42 Z450 42),(R u42 Z450 42)⟩,(R u102 Z2072 102),Z3522,(R Z5257 u127 127)⟩,⟨⟨Z882,Z6719,Z882,Z882⟩,(R Z2504 u110 110),Z3864,(R Z5409 u90 90)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7003 u31 31) u95 95),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2826,Z4495,(R Z5638 u96 96)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z5844 u48 48),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1855,Z3319,(R (R Z4995 u14 14) u48 48)⟩,⟨⟨(R u92 (R u76 Z588 76) 92),Z6370,(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,(R (R u42 Z2160 42) u58 58),Z3574,Z5304⟩,⟨⟨(R u92 (R u84 Z998 84) 92),Z6749,(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,(R u121 Z2550 121),(R Z4110 u14 14),(R (R Z5524 u45 45) u93 93)⟩,⟨⟨(R Z1232 u96 96),(R Z7273 u99 99),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R Z2875 u127 127),(R Z4625 u45 45),(R Z5678 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5686 u45 45) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z7461 u99 99),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u52 Z2885 52),(R Z4640 u45 45)⟩,⟨⟨(R u7 Z302 7),(R (R Z5849 u48 48) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,(R Z1870 u116 116),Z3326,(R (R Z5001 u14 14) u127 127)⟩,⟨⟨Z599,(R (R Z6416 u31 31) u95 95),Z599,Z599⟩,Z2210,Z3593,(R Z5311 u127 127)⟩,⟨⟨(R u84 Z1008 84),Z6759,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R Z2585 u54 54) u58 58),Z4232,(R (R Z5530 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5702,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7673,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2949 121),(R Z4688 u124 124)⟩,⟨⟨Z334,(R Z5867 u127 127),Z334,Z334⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3386,(R Z5044 u14 14)⟩,⟨⟨(R Z703 u110 110),Z6514,(R Z703 u110 110),(R Z703 u110 110)⟩,(R (R Z2289 u106 106) u124 124),Z3689,(R (R Z5356 u48 48) u90 90)⟩,⟨⟨Z1076,(R (R Z6830 u31 31) u95 95),Z1076,Z1076⟩,(R Z2665 u99 99),(R (R Z4308 u90 90) u124 124),(R (R Z5575 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5806 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1762 u106 106),(R u57 Z3021 57),(R Z4931 u14 14)⟩,⟨⟨Z386,Z6010,Z386,Z386⟩,(R u71 Z2023 71),Z3488,(R Z5229 u93 93)⟩,⟨⟨Z811,(R Z6634 u99 99),Z811,Z811⟩,(R (R Z2453 u79 79) u127 127),Z3825,(R (R Z5398 u48 48) u90 90)⟩,⟨⟨Z1129,Z6880,Z1129,Z1129⟩,(R (R Z2740 u54 54) u61 61),(R Z4452 u96 96),(R (R Z5618 u48 48) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5832 u45 45),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u52 Z1824 52),(R u126 Z3203 126),(R (R Z4974 u14 14) u93 93)⟩,⟨⟨Z493,Z6184,Z493,Z493⟩,(R u57 (R u42 Z2086 42) 57),Z3545,(R Z5286 u45 45)⟩,⟨⟨(R u84 Z902 84),Z6727,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u57 Z2516 57),Z3881,(R (R Z5414 u90 90) u127 127)⟩,⟨⟨Z1191,Z7112,Z1191,Z1191⟩,Z2840,(R Z4506 u124 124),(R Z5643 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5690 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u31 31),Z7506,(R (R (R u27 Z1363 27) u28 28) u31 31),(R (R (R u27 Z1363 27) u28 28) u31 31)⟩,Z2914,(R Z4650 u48 48)⟩,⟨⟨(R u7 Z316 7),Z5854,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1894 u38 38),Z3351,(R (R Z5027 u14 14) u124 124)⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z6434,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,(R Z2239 u99 99),Z3614,(R (R Z5334 u90 90) u93 93)⟩,⟨⟨Z1023,Z6782,Z1023,Z1023⟩,(R (R Z2612 u116 116) u118 118),(R Z4245 u124 124),(R (R Z5560 u45 45) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5706 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z1692 65),(R (R (R Z7776 u31 31) u95 95) u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2954 121),Z4697⟩,⟨⟨(R u7 Z338 7),(R (R Z5872 u124 124) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1984 7),Z3424,(R (R Z5049 u14 14) u124 124)⟩,⟨⟨(R u7 Z714 7),(R (R Z6578 u31 31) u95 95),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2345 u110 110),Z3756,(R Z5360 u90 90)⟩,⟨⟨Z1088,(R (R Z6850 u31 31) u95 95),Z1088,Z1088⟩,(R u52 Z2671 52),(R Z4399 u93 93),(R (R Z5579 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5819 u45 45) u48 48),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1776,(R u57 (R u27 Z3031 27) 57),(R (R (R Z4944 u14 14) u45 45) u90 90)⟩,⟨⟨(R u1 Z398 1),Z6054,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u102 Z2057 102),Z3501,(R Z5243 u96 96)⟩,⟨⟨(R u65 Z843 65),Z6654,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2489,Z3837,(R (R (R Z5402 u48 48) u90 90) u127 127)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6950 u31 31) u95 95),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2761,(R (R Z4464 u96 96) u124 124),(R (R Z5629 u45 45) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5837 u45 45) u124 124) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u52 Z1828 52),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z4983 u14 14) u45 45) u96 96)⟩,⟨⟨(R u76 Z523 76),(R (R Z6260 u31 31) u95 95),(R u76 Z523 76),(R u76 Z523 76)⟩,(R u121 Z2125 121),Z3550,(R (R Z5291 u45 45) u127 127)⟩,⟨⟨Z917,Z6735,Z917,Z917⟩,(R u57 Z2525 57),Z3886,(R (R Z5509 u93 93) u96 96)⟩,⟨⟨(R Z1205 u20 20),(R Z7152 u99 99),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2855,(R Z4595 u48 48),(R Z5647 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5694,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R Z7533 u31 31) u95 95),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,(R (R Z2927 u116 116) u118 118),(R Z4662 u48 48)⟩,⟨⟨(R u71 Z321 71),(R Z5858 u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u102 Z1905 102),Z3357,(R (R Z5033 u14 14) u45 45)⟩,⟨⟨Z681,Z6462,Z681,Z681⟩,(R u42 Z2244 42),Z3620,(R (R Z5340 u90 90) u96 96)⟩,⟨⟨Z1046,Z6790,Z1046,Z1046⟩,(R u52 Z2620 52),(R (R Z4263 u90 90) u96 96),(R (R Z5566 u48 48) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5796 u48 48),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u42 Z1726 42),(R (R Z7786 u31 31) u95 95),(R u42 Z1726 42),(R u42 Z1726 42)⟩,(R u121 Z2958 121),(R Z4707 u127 127)⟩,⟨⟨(R u7 Z342 7),Z5986,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1993 7),Z3441,(R (R Z5055 u14 14) u127 127)⟩,⟨⟨Z758,(R (R Z6592 u31 31) u95 95),Z758,Z758⟩,Z2420,Z3793,(R Z5384 u90 90)⟩,⟨⟨Z1105,(R Z6856 u99 99),Z1105,Z1105⟩,(R u52 Z2678 52),(R Z4411 u93 93),(R (R (R Z5586 u93 93) u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5823 u45 45),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1788,(R u121 Z3058 121),(R (R Z4948 u14 14) u90 90)⟩,⟨⟨(R u65 Z431 65),(R Z6074 u99 99),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u102 Z2068 102),Z3517,Z5254⟩,⟨⟨(R u65 Z856 65),Z6714,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2501 u110 110),Z3859,(R (R Z5406 u90 90) u124 124)⟩,⟨⟨(R u71 Z1161 71),Z6978,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2769 u118 118),(R Z4486 u48 48),(R (R Z5634 u48 48) u96 96)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5841 u48 48) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,(R u52 Z1835 52),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z4989 u14 14) u96 96) u124 124)⟩,⟨⟨(R u92 (R u76 Z584 76) 92),Z6354,(R u92 (R u76 Z584 76) 92),(R u92 (R u76 Z584 76) 92)⟩,(R u46 (R u42 Z2147 42) 46),Z3568,Z5300⟩,⟨⟨(R u84 Z950 84),Z6743,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u121 Z2542 121),(R Z4099 u14 14),(R (R Z5517 u93 93) u96 96)⟩,⟨⟨(R u84 Z1220 84),(R Z7157 u99 99),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2864,Z4610,(R Z5673 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5698,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u126 Z1546 126),(R (R Z7634 u31 31) u95 95),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u57 Z2941 57),Z4681⟩,⟨⟨(R u71 Z328 71),(R (R Z5862 u124 124) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u102 Z1957 102),Z3375,(R (R Z5039 u14 14) u48 48)⟩,⟨⟨Z692,Z6490,Z692,Z692⟩,Z2273,Z3649,(R (R (R Z5350 u90 90) u96 96) u124 124)⟩,⟨⟨Z1072,Z6814,Z1072,Z1072⟩,(R Z2661 u116 116),(R Z4291 u90 90),(R (R (R Z5571 u48 48) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5801 u48 48) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u102 Z1750 102),(R Z7829 u99 99),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u121 Z2964 121),(R Z4723 u124 124)⟩,⟨⟨(R u71 Z363 71),(R Z6002 u99 99),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z2012 71),Z3469,(R Z5202 u90 90)⟩,⟨⟨(R u76 Z797 76),Z6610,(R u76 Z797 76),(R u76 Z797 76)⟩,Z2432,Z3806,(R (R Z5394 u45 45) u90 90)⟩,⟨⟨(R Z1125 u118 118),(R Z6865 u99 99),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u52 (R Z2691 u20 20) 52),(R (R Z4419 u93 93) u127 127),(R Z5593 u96 96)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5828 u45 45),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,Z1820,(R u126 (R u121 Z3156 121) 126),(R (R Z4967 u14 14) u93 93)⟩,⟨⟨(R (R Z461 u12 12) u14 14),Z6126,(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,Z2073,Z3525,(R Z5278 u48 48)⟩,⟨⟨(R Z887 u20 20),Z6720,(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z2506 u110 110),Z3866,(R (R Z5410 u90 90) u124 124)⟩,⟨⟨(R u71 Z1174 71),(R Z7018 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2827,Z4496,(R Z5639 u96 96)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5845 u48 48) u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,(R (R Z1865 u99 99) u116 116),Z3321,(R Z4996 u14 14)⟩,⟨⟨(R u92 (R u76 Z589 76) 92),(R Z6374 u99 99),(R u92 (R u76 Z589 76) 92),(R u92 (R u76 Z589 76) 92)⟩,Z2189,Z3575,(R Z5305 u124 124)⟩,⟨⟨(R u92 (R u84 Z1001 84) 92),(R (R Z6755 u31 31) u95 95),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,(R u121 Z2551 121),(R Z4112 u14 14),(R (R Z5525 u48 48) u93 93)⟩,⟨⟨(R u57 (R u27 Z1239 27) 57),(R Z7274 u99 99),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,(R Z2876 u127 127),(R Z4628 u45 45),(R Z5679 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16934 ok16934)
