import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s33900 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244369) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 981886979388424216) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035269) (lf 1117019159478976598) (lf 128107132035269) (lf 128107132035269)) (node (lf 136355080093896) (lf 7010456384819777716246) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 112710479126669) (lf 3441021) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226795) (lf 864776895999770652) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 1103478676735262756) (lf 13893198023) (lf 13893198023)) (node (lf 13651140118577370775602) (lf 8191264180520473935898) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 46731190542357) (lf 9060515884) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911276715) (lf 139646433132588) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610245001371) (lf 7305577262904345001996) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358887647) (lf 828759099599880230) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 121506840682645) (lf 123151745466379) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 1116998268758032448) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 7453178241490100633620) (lf 6913024035) (lf 6913024035)) (node (lf 3244321) (lf 118761215950928) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335431) (lf 3490139) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 109957874253848) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 1144040757645852772) (lf 14698520779) (lf 14698520779)) (node (lf 129757540335786) (lf 6494001593950499291158) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1433745) (lf 9060057112) (lf 1433745) (lf 1433745)) (node (lf 12886352046) (lf 85768618541084) (lf 12886352046) (lf 12886352046)) (node (lf 123709085556937) (lf 909820591472197674) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147479) (lf 828755800662294560) (lf 8121147479) (lf 8121147479))) (node (node (lf 1252047977422446610) (lf 1116994971229945914) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 69823350956079) (lf 8486367067296275890234) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701911) (lf 972862191302819852) (lf 69825498701911) (lf 69825498701911)) (node (lf 17248821441) (lf 972886382303821862) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112411) (lf 123152013983755) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 109957874368584) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 7674584206371291693076) (lf 1892455) (lf 1892455)) (node (lf 3506477) (lf 8560199085085080240196) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4630618117) (lf 3457381) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 139646433132568) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 1103478675661520916) (lf 121509793849541) (lf 121509793849541)) (node (lf 17114718439) (lf 7305793441184017317910) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 9060515864) (lf 5435957261) (lf 5435957261)) (node (lf 12819308723) (lf 864793387331960876) (lf 12819308723) (lf 12819308723)) (node (lf 14698569875) (lf 134705745166440) (lf 14698569875) (lf 14698569875)) (node (lf 136905775325369) (lf 828753601907441700) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120407194837147) (lf 1116998269764829248) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 1116994970223034426) (lf 17114325179) (lf 17114325179)) (node (lf 1008928926708908190) (lf 828755799320117260) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195149) (lf 909828291610361904) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 1117019160754192486) (lf 35736342732825) (lf 35736342732825)) (node (lf 56630687948871) (lf 1144026463994544204) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 8560081965106489327636) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244351) (lf 1071975472529522768) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 1144040757645852696) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 1103472078725873686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7047094321) (lf 7453232287984164061210) (lf 7047094321) (lf 7047094321))) (node (node (lf 1812111379) (lf 1035913683047514123) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974287270054) (lf 109956934729772) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 136354476007624) (lf 134705745428584) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105581) (lf 891813892295540772) (lf 2105581) (lf 2105581))) (node (node (lf 18143888187405) (lf 5772050443) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 9371864829330008408128) (lf 106115691323553) (lf 106115691323553)) (node (lf 141302345490649) (lf 8781541968785162420236) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277079) (lf 8560289146082511536176) (lf 3277079) (lf 3277079))) (node (node (lf 1008894837821505680) (lf 102258474057752) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 4899528773) (lf 1144034160575987796) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755045) (lf 8560172037099036901396) (lf 66527500755045) (lf 66527500755045)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3391829) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 1116994970222805016) (lf 1351717) (lf 1351717)) (node (lf 1044949476249747652) (lf 1035947767908565082) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16644907208) (lf 828750302432985110) (lf 16644907208) (lf 16644907208))) (node (node (lf 918813498284261508) (lf 3359103) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583343) (lf 7527172387765978988572) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 882795695173042212) (lf 16040714439) (lf 16040714439)) (node (lf 2007219) (lf 6125057710773940551712) (lf 2007219) (lf 2007219))) (node (node (lf 83418980732527781374738436) (lf 136347495268363) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 855787295844221098) (lf 119853479051308) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253801626) (lf 8191020978444014092300) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140204310257855) (lf 855785095410728998) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6936696433977169445004) (lf 136348502523990) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13356277955) (lf 8043699260418551283784) (lf 13356277955) (lf 13356277955)) (node (lf 1859779) (lf 6493974571253223391252) (lf 1859779) (lf 1859779)) (node (lf 3227943) (lf 122060287705182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 112155823800344) (lf 15503515811) (lf 15503515811)) (node (lf 1679437) (lf 134701986570288) (lf 1679437) (lf 1679437)) (node (lf 893005) (lf 8191102048734865047574) (lf 893005) (lf 893005))) (node (node (lf 1695883) (lf 105562176487448) (lf 1695883) (lf 1695883)) (node (lf 12886352016) (lf 981870486714236956) (lf 12886352016) (lf 12886352016)) (node (lf 1008921229322191048) (lf 1103489672657010736) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114800375) (lf 891813892027105312) (lf 17114800375) (lf 17114800375))) (node (node (lf 1677910037) (lf 900825487650652224) (lf 1677910037) (lf 1677910037)) (node (lf 11732696719620923834398) (lf 900822186766958650) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 69825364451407) (lf 6125057699778824273932) (lf 69825364451407) (lf 69825364451407)) (node (lf 3318163) (lf 8560289140584953397286) (lf 3318163) (lf 3318163))) (node (node (lf 6375858207) (lf 1117015860944044043) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 981894676641169480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808365639) (lf 828753600833699860) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424565) (lf 999917877686157380) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221601413) (lf 3408231) (lf 13221601413) (lf 13221601413)) (node (lf 12550791339) (lf 126450683002904) (lf 12550791339) (lf 12550791339)) (node (lf 130305886871693) (lf 1103486372243030036) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114718383) (lf 999917874599149590) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288604689) (lf 136347495104523) (lf 3288604689) (lf 3288604689)) (node (lf 12819308695) (lf 900825483422728236) (lf 12819308695) (lf 12819308695)) (node (lf 1531270608053633044) (lf 1103496271069052996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136904835801273) (lf 8781397866791225835556) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 120407194820755) (lf 109960223162440) (lf 120407194820755) (lf 120407194820755)) (node (lf 17114325151) (lf 1008908577824047162) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530023070) (lf 8560054939110678544396) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326221) (lf 1044936280431722544) (lf 3326221) (lf 3326221))) (node (node (lf 87045020344130017658339344) (lf 1144050654123114616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12027736550504854511682) (lf 1035940071327170636) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 135805726941383) (lf 891813891221798932) (lf 135805726941383) (lf 135805726941383)) (lf 3375425))) (node (node (node (lf 614411) (lf 3375481) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 918820090991181852) (lf 7449485359) (lf 7449485359)) (node (lf 6376005711) (lf 1103509462121775126) (lf 6376005711) (lf 6376005711)) (node (lf 1657385142991847472) (lf 7305676349792728727578) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10134659219) (lf 102258474057739) (lf 10134659219) (lf 10134659219)) (node (lf 1107989973884518550) (lf 1035937872303685676) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 12765696389844703002698) (lf 1103509466953613406) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2007261) (lf 1044936279626416164) (lf 2007261) (lf 2007261))) (node (node (lf 1279038238836817932) (lf 9060515924) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115557171361) (lf 1035933474257272896) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890961617) (lf 8781695091172493295628) (lf 123709890961617) (lf 123709890961617)) (node (lf 3162395) (lf 891820490707484740) (lf 3162395) (lf 3162395))) (node (node (lf 1008911880453062800) (lf 5637505048) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 57729796874309) (lf 126450683117652) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274569) (lf 8560181044298291658772) (lf 7047274569) (lf 7047274569)) (lf 3457353)))) (node (node (node (node (lf 548899) (lf 3539285) (lf 548899) (lf 548899)) (node (lf 827429) (lf 981890277923356696) (lf 827429) (lf 827429)) (node (lf 1663051) (lf 9372063002007264231514) (lf 1663051) (lf 1663051)) (node (lf 15906463915) (lf 8191075027137100775446) (lf 15906463915) (lf 15906463915))) (node (node (lf 385041) (lf 3473791) (lf 385041) (lf 385041)) (node (lf 4362477615) (lf 900805694092541980) (lf 4362477615) (lf 4362477615)) (node (lf 5436448841) (lf 1103509463061299236) (lf 5436448841) (lf 5436448841)) (node (lf 1859795) (lf 8191093047033168429088) (lf 1859795) (lf 1859795))) (node (node (lf 10000416900) (lf 918836587893719098) (lf 10000416900) (lf 10000416900)) (node (lf 855786745484361882) (lf 136347495727148) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853197) (lf 6272568601973985820684) (lf 14832853197) (lf 14832853197)) (node (lf 1153061708849987774) (lf 936849888703545382) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8117414155484147122316) (lf 1008926169741606923) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13624729795) (lf 9371864833728054919240) (lf 13624729795) (lf 13624729795)) (node (lf 55531981545509) (lf 7305631310497920057364) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162411) (lf 1071978769453793374) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319525) (lf 1035940071326973976) (lf 319525) (lf 319525)) (node (lf 44535388872717) (lf 1103472078054785036) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 8781442895090918227990) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433759) (lf 112155286503435) (lf 1433759) (lf 1433759)) (node (lf 1466531) (lf 981870487385358364) (lf 1466531) (lf 1466531)) (node (lf 1008921229322158224) (lf 134704671359024) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2089207) (lf 1044936279357980704) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 105562176667712) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 918836585276473402) (lf 140200686117051) (lf 140200686117051)) (node (lf 123710025195727) (lf 8560027917512914272268) (lf 123710025195727) (lf 123710025195727)) (node (lf 3514795) (lf 882806693443436586) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 126450683117579) (lf 14966595743) (lf 14966595743)) (node (lf 918844288368394372) (lf 1008916274405441608) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 131407277777123) (lf 8191102047635353419796) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359035) (lf 972891882009526342) (lf 3359035) (lf 3359035)))) (node (node (node (lf 882795696851353733) (lf 3285391) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 26941055131661) (lf 1144034160575987736) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 1103496267847827476) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976937) (lf 6272613645666841002010) (lf 7449976937) (lf 7449976937))) (node (node (lf 11879456909) (lf 837755301658050588) (lf 11879456909) (lf 11879456909)) (node (lf 12819259559) (lf 981890277923356716) (lf 12819259559) (lf 12819259559)) (node (lf 52232641372183) (lf 1103496271203270726) (lf 52232641372183) (lf 52232641372183)) (node (lf 9187586568371679461560) (lf 8560054952304818077732) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8043492070650799079562) (lf 109957874253835) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 7527172407557188288576) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457250336) (lf 7453277316283856453644) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260687) (lf 8560172052492199690288) (lf 3260687) (lf 3260687))) (node (node (lf 106113677910173) (lf 900805692213133336) (lf 106113677910173) (lf 106113677910173)) (node (lf 927851487757353094) (lf 6711590996) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076870068535266394310) (lf 999900282278887444) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3506497))) (node (node (node (lf 1663115) (lf 3473785) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 85768618213404) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 1103509462390210586) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 909828290133966874) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 112159514787884) (lf 10403111059) (lf 10403111059)) (node (lf 34638576115755) (lf 1008918473160097836) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825607806998102042) (lf 5903624713299868942348) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1810621) (lf 8560199067492894195748) (lf 1810621) (lf 1810621))) (node (node (lf 121506840682651) (lf 136348502523988) (lf 121506840682651) (lf 121506840682651)) (node (lf 141300197695649) (lf 105559827857472) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709622460577) (lf 6493929535256949604372) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326235) (lf 999906881764573252) (lf 3326235) (lf 3326235))) (node (node (lf 3422871587) (lf 126450682658840) (lf 3422871587) (lf 3422871587)) (node (lf 12101532530700077023300) (lf 119853479051350) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7047258185) (lf 972891878654083092) (lf 7047258185) (lf 7047258185)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 11074289796) (lf 1144019866924613656) (lf 11074289796) (lf 11074289796)) (node (lf 12175256455500754599946) (lf 9150621011627589025888) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15235375275) (lf 828752501456273430) (lf 15235375275) (lf 15235375275))) (node (node (lf 9961593105864873607178) (lf 126452897726475) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 401453) (lf 918820092602056732) (lf 401453) (lf 401453)) (node (lf 101553310987325458780586000) (lf 134702523793446) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 7305658338692754096160) (lf 2040053) (lf 2040053))) (node (node (lf 47830836387863) (lf 981886979388424203) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565801365660) (lf 7527136375461634375738) (lf 105565801365660) (lf 105565801365660)) (node (lf 14832738461) (lf 6051225687487578062860) (lf 14832738461) (lf 14832738461)) (node (lf 17249067233) (lf 1071957877524906022) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214846487) (lf 1117012563684425818) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 1035937872303784008) (lf 15235375299) (lf 15235375299)) (node (lf 13134568226422340206660) (lf 6125057704176870785044) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3375405) (lf 7674737355146901635140) (lf 3375405) (lf 3375405)))) (node (node (node (lf 303109) (lf 3539297) (lf 303109) (lf 303109)) (node (lf 7046832165) (lf 123151745450008) (lf 7046832165) (lf 7046832165)) (node (lf 12249124496039062568972) (lf 1103464382010146836) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927727) (lf 936849887629803542) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 9060401176) (lf 1187857) (lf 1187857)) (node (lf 20669939748) (lf 8486511165991677591580) (lf 20669939748) (lf 20669939748)) (node (lf 6107603027) (lf 134704134553680) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 999917875270238240) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590957989897477251082) (lf 105562176782400) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 140200686117039) (lf 102261292957754) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862815) (lf 7453232280287582666764) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227913) (lf 999900283755282474) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 139647037456484) (lf 12819095703) (lf 12819095703)) (node (lf 112163609419908) (lf 9150620998433449492552) (lf 112163609419908) (lf 112163609419908)) (node (lf 131407277777095) (lf 828759098391920660) (lf 131407277777095) (lf 131407277777095)) (node (lf 3506491) (lf 1071975471858434118) (lf 3506491) (lf 3506491)))) (node (node (node (lf 204805) (lf 3457393) (lf 204805) (lf 204805)) (node (lf 11068532859376786292772) (lf 126450683117592) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8117504253868195217548) (lf 1103509461987557396) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449944113) (lf 6493992588950267789338) (lf 7449944113) (lf 7449944113))) (node (node (lf 14027202705) (lf 85767544340491) (lf 14027202705) (lf 14027202705)) (node (lf 16577454247) (lf 1116998268757737516) (lf 16577454247) (lf 16577454247)) (node (lf 136354476007624) (lf 1103509465611436106) (lf 136354476007624) (lf 136354476007624)) (node (lf 1007675) (lf 7453277329477995986980) (lf 1007675) (lf 1007675))) (node (node (lf 1286173) (lf 1035940071326973963) (lf 1286173) (lf 1286173)) (node (lf 106115691421873) (lf 900825485301841984) (lf 106115691421873) (lf 106115691421873)) (node (lf 193520556703776) (lf 909828289194442764) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227925) (lf 972891880533131312) (lf 3227925) (lf 3227925))) (node (node (lf 123705863938193) (lf 85768618082328) (lf 123705863938193) (lf 123705863938193)) (node (lf 1035941177349128326) (lf 1008926169741606996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266164902) (lf 7305793440084505690132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195205))) (node (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 837755299309240348) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 134704671227936) (lf 14027448523) (lf 14027448523)) (node (lf 1007667) (lf 7674728324857902694426) (lf 1007667) (lf 1007667))) (node (node (lf 14161240211) (lf 119852807585803) (lf 14161240211) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 5772050476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510733439131) (lf 6493920523659648335884) (lf 121510733439131) (lf 121510733439131)) (node (lf 14093884496544902529118) (lf 8560289139485441769508) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 103914386186381) (lf 139646433132555) (lf 103914386186381) (lf 103914386186381)) (node (lf 9445602264933595545760) (lf 9150566950839874437184) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005126304) (lf 8559964871516177481748) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3490077) (lf 1044943977549987910) (lf 3490077) (lf 3490077))) (node (node (lf 12013838499) (lf 900822184887795736) (lf 12013838499) (lf 12013838499)) (node (lf 119311039013063) (lf 1144037459110920278) (lf 119311039013063) (lf 119311039013063)) (node (lf 8121032777) (lf 1044953870738718740) (lf 8121032777) (lf 8121032777)) (lf 3490125))))) (node (node (node (node (node (lf 155653) (lf 3260753) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1008908577555300376) (lf 12013887651) (lf 12013887651)) (node (lf 128107668906181) (lf 1144050653250650198) (lf 128107668906181) (lf 128107668906181)) (node (lf 16644907238) (lf 6051252714582900473878) (lf 16644907238) (lf 16644907238))) (node (node (lf 112710479093893) (lf 3473789) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452267) (lf 8043645193033766928412) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 792723702625468452) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 8560199061995336056858) (lf 2023669) (lf 2023669))) (node (node (lf 5704458261) (lf 6711246859) (lf 5704458261) (lf 5704458261)) (node (lf 105015911276699) (lf 6711590956) (lf 105015911276699) (lf 105015911276699)) (node (lf 120410684874907) (lf 7453151215494289850380) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304358887615) (lf 7305703377987562766374) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 103914654638221) (lf 6711590923) (lf 103914654638221) (lf 103914654638221)) (node (lf 4765294659) (lf 1144019866924908608) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 6051252713483388846100) (lf 1892579) (lf 1892579)) (node (lf 3277089) (lf 999913478834339920) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597575) (lf 3539291) (lf 1597575) (lf 1597575)) (node (lf 6912532515) (lf 1035937872303685656) (lf 6912532515) (lf 6912532515)) (node (lf 14698537163) (lf 1144050653250650212) (lf 14698537163) (lf 14698537163)) (node (lf 130857051963562) (lf 828753600967917590) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1695889) (lf 2952986635) (lf 1695889) (lf 1695889)) (node (lf 11879694480) (lf 1035913683047972892) (lf 11879694480) (lf 11879694480)) (node (lf 114912724066449) (lf 134702523875376) (lf 114912724066449) (lf 114912724066449)) (node (lf 8523800679) (lf 828759099197227040) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671546515) (lf 1116994970222805003) (lf 10671546515) (lf 10671546515)) (node (lf 69823350956063) (lf 7527172404258653405242) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690001951) (lf 6272613637970259607564) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162371) (lf 972891879862042662) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 1035951068658057312) (lf 6375596059) (lf 6375596059)) (node (lf 55531042054213) (lf 1117002666804428872) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 972867689397911572) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522861) (lf 972891881875308612) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 119852807929880) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 792714906532446228) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911055) (lf 7674728322658879438870) (lf 16040911055) (lf 16040911055))) (node (node (lf 270353) (lf 6711083019) (lf 270353) (lf 270353)) (node (lf 12416606375) (lf 900822184887795756) (lf 12416606375) (lf 12416606375)) (node (lf 119860928987282) (lf 1103496270666399806) (lf 119860928987282) (lf 119860928987282)) (node (lf 141303956185305) (lf 7305658340891777351716) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 102814874558611) (lf 1116998268757737483) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866543) (lf 981886980059775034) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479582) (lf 7305676342096147333132) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244301) (lf 936849889374634032) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 1144040757645852683) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027664488512367419458) (lf 112156897624140) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 131407143526599) (lf 8781442893991406600212) (lf 131407143526599) (lf 131407143526599)) (node (lf 3277119) (lf 8560289163674697580624) (lf 3277119) (lf 3277119)))) (node (node (node (lf 106507) (lf 3424627) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1144050653250650136) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 1103478675795738646) (lf 1695823) (lf 1695823)) (node (lf 1657385143260479568) (lf 6494019610548032061466) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3422724115) (lf 1116978478555529244) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974287270038) (lf 981894675969933356) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136354476007624) (lf 127557845344360) (lf 136354476007624) (lf 136354476007624)) (node (lf 2105565) (lf 936849888569327652) (lf 2105565) (lf 2105565))) (node (node (lf 10477894764999764770828) (lf 119852807913483) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 141300197744817) (lf 981890277923520576) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025179297) (lf 972888579582279692) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293463) (lf 8781695110963702595632) (lf 3293463) (lf 3293463))) (node (node (lf 1008911880453079196) (lf 105557411594264) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 57729796874311) (lf 123152013983828) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 7674737328758622568468) (lf 57731273498697) (lf 57731273498697)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3424597) (lf 548875) (lf 548875)) (node (lf 6778298403) (lf 1144016568389681176) (lf 6778298403) (lf 6778298403)) (node (lf 1044953874296258756) (lf 1117012562409193562) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960227) (lf 7010483406417541988374) (lf 16040960227) (lf 16040960227))) (node (node (lf 918820095555379338) (lf 3383707) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1450033) (lf 900805693018800156) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 1103496268921569316) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 6493992592248802672672) (lf 2023651) (lf 2023651))) (node (node (lf 85771907383428) (lf 139646432804875) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844221082) (lf 1117012562409111596) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 990912328639266970) (lf 8559955859918876213260) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140203773386943) (lf 882806693175001126) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 8117288054694580748428) (lf 136347495612427) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624713411) (lf 918844281857867848) (lf 13624713411) (lf 13624713411)) (node (lf 1859747) (lf 828750302298767380) (lf 1859747) (lf 1859747)) (node (lf 3260711) (lf 127557845844072) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 112155958018072) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921925) (lf 16443179131) (lf 44535388921925) (lf 44535388921925)) (node (lf 892973) (lf 6494019608349008805910) (lf 892973) (lf 892973))) (node (node (lf 1302663) (lf 105557411430411) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 85768618557468) (lf 1466419) (lf 1466419)) (node (lf 8265082710607389065360) (lf 1103490772168654896) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130791) (lf 909828290536620064) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797335) (lf 918839882200645643) (lf 2214797335) (lf 2214797335)) (node (lf 11732696719070832476190) (lf 8486403096093294919738) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 69825364418639) (lf 6272631652368769122316) (lf 69825364418639) (lf 69825364418639)) (node (lf 3350935) (lf 8781695105466144456742) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 1117015862219309152) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342723) (lf 8486484168583169130568) (lf 112713432342723) (lf 112713432342723)) (node (lf 61029808136231) (lf 7305658332095684329492) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473717) (lf 1044953873959944260) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074183301) (lf 3424615) (lf 11074183301) (lf 11074183301)) (node (lf 12550758563) (lf 139646433148952) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301381) (lf 1103489670777962516) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773452495) (lf 1071975468637208598) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5436088337) (lf 139647037456408) (lf 5436088337) (lf 5436088337)) (node (lf 16577454265) (lf 918839882200645676) (lf 16577454265) (lf 16577454265)) (node (lf 186922681532436) (lf 134704671522884) (lf 186922681532436) (lf 186922681532436)) (node (lf 9445854497302812360920) (lf 6494019616045590200356) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120409073901723) (lf 109956800512011) (lf 120409073901723) (lf 120409073901723)) (node (lf 9371810785588751483038) (lf 1116994970223149114) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1843297) (lf 8781415867995595816972) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 1071957878195994672) (lf 3162383) (lf 3162383))) (node (node (lf 87046200935750735069642768) (lf 85764859985944) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 113812943986883) (lf 1117004865827799116) (lf 113812943986883) (lf 113812943986883)) (node (lf 135805726941351) (lf 909828289731313684) (lf 135805726941351) (lf 135805726941351)) (lf 3408193))) (node (node (node (lf 1155211) (lf 3408249) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 85767544471580) (lf 3154468903) (lf 3154468903)) (node (lf 7449747535) (lf 765696607303057434) (lf 7449747535) (lf 7449747535)) (node (lf 1657384043480219696) (lf 7453250302382673575962) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 10403094675) (lf 105557411594251) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 1117002666804314156) (lf 16711688377) (lf 16711688377)) (node (lf 12765696389844703002650) (lf 1103512766159634536) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2007229) (lf 1071957877390688292) (lf 2007229) (lf 2007229))) (node (node (lf 88521223397525) (lf 6711574539) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115557105825) (lf 1116998268757901376) (lf 106115557105825) (lf 106115557105825)) (node (lf 123709890961569) (lf 5903633724897170210836) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195163) (lf 909834889216999492) (lf 3195163) (lf 3195163))) (node (node (lf 1335331) (lf 5771722776) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 136347495727188) (lf 5436416069) (lf 5436416069)) (node (lf 860263) (lf 7674755343157132083220) (lf 860263) (lf 860263)) (lf 3162443)))) (node (node (node (node (lf 9518817198302440800260) (lf 3359063) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 6778363941) (lf 105559827677208) (lf 6778363941) (lf 6778363941)) (node (lf 99739700883462732043010058) (lf 1035951066443448416) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 8560009908611962896406) (lf 16040878283) (lf 16040878283))) (node (node (lf 385055) (lf 3506559) (lf 385055) (lf 385055)) (node (lf 401455) (lf 8486403079600620503068) (lf 401455) (lf 401455)) (node (lf 6510223437) (lf 1044925281758674980) (lf 6510223437) (lf 6510223437)) (node (lf 1859763) (lf 8560027928508030550048) (lf 1859763) (lf 1859763))) (node (node (lf 85771907383428) (lf 102263641767994) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559227) (lf 139646433263660) (lf 12953559227) (lf 12953559227)) (node (lf 14832853149) (lf 6493929530858903093260) (lf 14832853149) (lf 14832853149)) (node (lf 1153061708313116862) (lf 118759605190694) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 8117414157133615890572) (lf 119853479051275) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14161600707) (lf 981894675970031688) (lf 14161600707) (lf 14161600707)) (node (lf 59930430971973) (lf 972865490374623252) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195179) (lf 1071984267011932264) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 401447) (lf 1144026463994478616) (lf 401447) (lf 401447)) (node (lf 59928820162573) (lf 1103475376589717516) (lf 59928820162573) (lf 59928820162573)) (node (lf 1941709) (lf 855785094336987158) (lf 1941709) (lf 1941709))) (node (node (lf 1695903) (lf 9060384792) (lf 1695903) (lf 1695903)) (node (lf 1466515) (lf 8486484144393913319452) (lf 1466515) (lf 1466515)) (node (lf 1008921229187940496) (lf 1103509463866605616) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2023655) (lf 1071957877122252832) (lf 2023655) (lf 2023655))) (node (node (lf 50031738724379) (lf 105558888153099) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575599) (lf 9371864826031473524794) (lf 12953575599) (lf 12953575599)) (node (lf 140202833862875) (lf 6272640659568023879692) (lf 140202833862875) (lf 140202833862875)) (node (lf 3383707) (lf 891813892698193962) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 136348502524004) (lf 10671579287) (lf 10671579287)) (node (lf 918844288368394372) (lf 9150593976835685220424) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 128108608643271) (lf 8560036929110215540756) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391803) (lf 8560226107782356140102) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1237127) (lf 3375473) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 123152013983768) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 134704671129620) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976913) (lf 828750302701420570) (lf 7449976913) (lf 7449976913))) (node (node (lf 14026940557) (lf 837755296490422283) (lf 14026940557) (lf 14026940557)) (node (lf 12819259543) (lf 1008911876090232876) (lf 12819259543) (lf 12819259543)) (node (lf 12618104422856248672326) (lf 134704671539270) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445854496202495295672) (lf 828759099465662500) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 8043618172539944263818) (lf 1117002667811340360) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028256) (lf 900825484228100160) (lf 175926223028256) (lf 175926223028256)) (node (lf 193520556818464) (lf 8560081960708442816524) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293455) (lf 972886382974910512) (lf 3293455) (lf 3293455))) (node (node (lf 123705863954589) (lf 85767544340504) (lf 123705863954589) (lf 123705863954589)) (node (lf 8486430125394151096454) (lf 126450683002964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 1044936278552674324) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522881))) (node (node (node (lf 1155085) (lf 3506553) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 1116978477548273692) (lf 7449468967) (lf 7449468967)) (node (lf 6375989319) (lf 1103472079396962336) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 936849887898239002) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 5637505035) (lf 12013723795) (lf 12013723795)) (node (lf 34638576050203) (lf 112156897542188) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350227) (lf 6051198665889813790732) (lf 122610379350227) (lf 122610379350227)) (node (lf 1153055660864929980) (lf 972891879727824932) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 86322065875085) (lf 136347495596043) (lf 86322065875085) (lf 86322065875085)) (node (lf 141300197630113) (lf 8265123235300205346880) (lf 141300197630113) (lf 141300197630113)) (node (lf 141302345441441) (lf 828744804740546580) (lf 141302345441441) (lf 141302345441441)) (node (lf 3391773) (lf 936857586492899398) (lf 3391773) (lf 3391773))) (node (node (lf 6644097059) (lf 136347495268376) (lf 6644097059) (lf 6644097059)) (node (lf 114912455614661) (lf 1117012562409111638) (lf 114912455614661) (lf 114912455614661)) (node (lf 860261) (lf 8560226080294565445652) (lf 860261) (lf 860261)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 11074289796) (lf 918844280247222296) (lf 11074289796) (lf 11074289796)) (node (lf 120410416455883) (lf 9371981940512506298464) (lf 120410416455883) (lf 120410416455883)) (node (lf 130857723248842) (lf 7231862349700968775702) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1187979) (lf 85770966892568) (lf 1187979) (lf 1187979)) (node (lf 4362477613) (lf 85767679016988) (lf 4362477613) (lf 4362477613)) (node (lf 114912858317001) (lf 101166210834470) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023543) (lf 7674593220167616217120) (lf 2023543) (lf 2023543))) (node (node (lf 1252017190694215698) (lf 1008908580172857402) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 1564735) (lf 864793388674187322) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 6272586616372495335436) (lf 1826911) (lf 1826911)) (node (lf 17249067201) (lf 7305793449980110340134) (lf 17249067201) (lf 17249067201))) (node (node (lf 4228128799) (lf 1144034161180262490) (lf 4228128799) (lf 4228128799)) (node (lf 8338874188302428700867) (lf 1117002666804412488) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13134568226422340206628) (lf 6272631656766815633428) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3391789) (lf 972886384317087812) (lf 3391789) (lf 3391789)))) (node (node (node (lf 565253) (lf 3375461) (lf 565253) (lf 565253)) (node (lf 860197) (lf 6711574552) (lf 860197) (lf 860197)) (node (lf 12249124497688531337228) (lf 1103469879568367636) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523735087) (lf 118759605059606) (lf 8523735087) (lf 8523735087))) (node (node (lf 139277) (lf 119855827861528) (lf 139277) (lf 139277)) (node (lf 20669939732) (lf 1116978477548732444) (lf 20669939732) (lf 20669939732)) (node (lf 6107619411) (lf 16443441336) (lf 6107619411) (lf 6107619411)) (node (lf 25233924214) (lf 1044953871544025120) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590957989897410068490) (lf 105559827677195) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117023) (lf 1035930175722389562) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612367) (lf 8560036924712169029644) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260681) (lf 7674755355251759988778) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 139646433263627) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 112155958083660) (lf 1630279) (lf 1630279)) (node (lf 131407277777063) (lf 7305703368091958116372) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522875) (lf 8560226109981379395658) (lf 3522875) (lf 3522875)))) (node (node (node (lf 598033) (lf 3482023) (lf 598033) (lf 598033)) (node (lf 11068532859376786292748) (lf 136347495727128) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 1044916485665652756) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449747505) (lf 7453223280784909303834) (lf 7449747505) (lf 7449747505))) (node (node (lf 936845490254913676) (lf 85771235786780) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16577454231) (lf 1144019866924613676) (lf 16577454231) (lf 16577454231)) (node (lf 15034163400) (lf 118761215451216) (lf 15034163400) (lf 15034163400)) (node (lf 1007725) (lf 972874287541518372) (lf 1007725) (lf 1007725))) (node (node (lf 18143888236565) (lf 1117004865827602443) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691421857) (lf 9150485886046581620800) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025212121) (lf 7453340366678639755276) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162391) (lf 999917876343980080) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454621) (lf 1035913683047514136) (lf 123708011454621) (lf 123708011454621)) (node (lf 1646665) (lf 119853479051348) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 7674728321559367811092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227973))) (node (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 8486340029205837201436) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 1103509462792863776) (lf 14027448519) (lf 14027448519)) (node (lf 811091) (lf 8560172040397571784730) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 123154362794028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 123151745450028) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 121510733373595) (lf 828743704692031500) (lf 121510733373595) (lf 121510733373595)) (node (lf 14093884496544902529086) (lf 8781695104366632828964) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 121506572230797) (lf 119855827861590) (lf 121506572230797) (lf 121506572230797)) (node (lf 9445602264933595480224) (lf 1008911876358930496) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746396616225063072) (lf 5903651739295679725588) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3522845) (lf 1071965575314260038) (lf 3522845) (lf 3522845))) (node (node (lf 15235063971) (lf 918836583665713176) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035271) (lf 126450683117654) (lf 128107132035271) (lf 128107132035271)) (node (lf 991337) (lf 5903651740395191353366) (lf 991337) (lf 991337)) (lf 3539277))))) (node (node (node (node (node (lf 548869) (lf 3342673) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 102261292744728) (lf 15235113123) (lf 15235113123)) (node (lf 128107668971721) (lf 1008926170010091610) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638249672) (lf 6125039690877872898070) (lf 15638249672) (lf 15638249672))) (node (node (lf 702640716170477700) (lf 3506557) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819226791) (lf 864776897073512476) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 134702523777060) (lf 16040714443) (lf 16040714443)) (node (lf 2007267) (lf 8781559990880253329434) (lf 2007267) (lf 2007267))) (node (node (lf 5704491029) (lf 126450682658827) (lf 5704491029) (lf 5704491029)) (node (lf 105015911211163) (lf 139646433148972) (lf 105015911211163) (lf 105015911211163)) (node (lf 999920078253867210) (lf 7674512144379207122956) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204310388959) (lf 972874287675736102) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 121506840682637) (lf 126452897726550) (lf 121506840682637) (lf 121506840682637)) (node (lf 5033730115) (lf 9150620994035402981440) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 6125039689778361270292) (lf 15504007363) (lf 15504007363)) (node (lf 3326241) (lf 1044949475108126800) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1204363) (lf 3162463) (lf 1204363) (lf 1204363)) (node (lf 1324114368627269666) (lf 1117002666804314136) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14698504387) (lf 9372063008604333998182) (lf 14698504387) (lf 14698504387)) (node (lf 1941613) (lf 7231871356900223533078) (lf 1941613) (lf 1941613))) (node (node (lf 1302667) (lf 102263641554968) (lf 1302667) (lf 1302667)) (node (lf 105564995960976) (lf 1116978477548601372) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085556881) (lf 101166881923120) (lf 123709085556881) (lf 123709085556881)) (node (lf 8523800663) (lf 972874287273082912) (lf 8523800663) (lf 8523800663))) (node (node (lf 86871553228934) (lf 1144016568994218042) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216705583) (lf 900822185693216826) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909938767) (lf 828750301761896460) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195139) (lf 999917875672891430) (lf 3195139) (lf 3195139))) (node (node (lf 4228112407) (lf 1035951066443415563) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 1144024264971305032) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 8560027921910960783380) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375413) (lf 8191291225207982391364) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000375941) (lf 3539301) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 123151745466392) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 134702523645972) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 8560172038198548529174) (lf 16040911023) (lf 16040911023))) (node (node (lf 401425) (lf 126452897726488) (lf 401425) (lf 401425)) (node (lf 12416606359) (lf 918836583665713196) (lf 12416606359) (lf 12416606359)) (node (lf 186922681647172) (lf 118760007491646) (lf 186922681647172) (lf 186922681647172)) (node (lf 141303956185273) (lf 972868789983297572) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 120407060603027) (lf 1144019867529101376) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551866527) (lf 9150566947541339553850) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918371161129118) (lf 7453250294686092181516) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260685) (lf 118759605272624) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 1144050653854679160) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106405347394) (lf 1008918473428697164) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 131407143526567) (lf 855785094202769428) (lf 131407143526567) (lf 131407143526567)) (node (lf 3309887) (lf 8781650092559614853200) (lf 3309887) (lf 3309887)))) (node (node (node (lf 221195) (lf 3506547) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 864776894657429532) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 134702523662358) (lf 5436465227) (lf 5436465227)) (node (lf 1657385143260479536) (lf 828755800259641370) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 5570207763) (lf 1116978477548142603) (lf 5570207763) (lf 5570207763)) (node (lf 1107986675349635222) (lf 1008916274136809516) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1794139) (lf 134706148081774) (lf 1794139) (lf 1794139)) (node (lf 2105533) (lf 118759605174308) (lf 2105533) (lf 2105533))) (node (node (lf 1279039888305635348) (lf 123154362794068) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 141300197744801) (lf 1008911876090396736) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345490641) (lf 8191264172823892541452) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326231) (lf 909831590682116158) (lf 3326231) (lf 3326231))) (node (node (lf 8265006124671624773776) (lf 109955994976280) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436416071) (lf 1117015860944044116) (lf 5436416071) (lf 5436416071)) (node (lf 7047274597) (lf 972886381095862292) (lf 7047274597) (lf 7047274597)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3473749) (lf 286739) (lf 286739)) (node (lf 368677) (lf 918839882200645656) (lf 368677) (lf 368677)) (node (lf 1044953874766045382) (lf 1144034160576069722) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040960203) (lf 7231844335302459260950) (lf 16040960203) (lf 16040960203))) (node (node (lf 918820095354028164) (lf 3408255) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3288719405) (lf 900805693153017884) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 134704671260708) (lf 1712209) (lf 1712209)) (node (lf 2023635) (lf 828752502127362080) (lf 2023635) (lf 2023635))) (node (node (lf 85771907383428) (lf 864793392096739386) (lf 85771907383428) (lf 85771907383428)) (node (lf 855787295844155546) (lf 123152013983788) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999919527894007962) (lf 8781316788803793485836) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1153061708850118878) (lf 891813892429758502) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 8117414157133615939732) (lf 139647037456470) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161584323) (lf 8486421118188385828936) (lf 14161584323) (lf 14161584323)) (node (lf 59930430972003) (lf 7010483405318030360596) (lf 59930430972003) (lf 59930430972003)) (node (lf 3309863) (lf 130856380727406) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3342687) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 1008918473160097816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 134703731400778) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693645) (lf 828759098526138390) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433735) (lf 109960223064088) (lf 1433735) (lf 1433735)) (node (lf 483379) (lf 1035913683047989276) (lf 483379) (lf 483379)) (node (lf 941365585509941392) (lf 1103492971191943216) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2040055) (lf 936849888300892192) (lf 2040055) (lf 2040055))) (node (node (lf 2214797333) (lf 105562176651328) (lf 2214797333) (lf 2214797333)) (node (lf 12953575611) (lf 9150485882748046737466) (lf 12953575611) (lf 12953575611)) (node (lf 105784551419033653416149022) (lf 6493992581253686394892) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3449251) (lf 828759099868315690) (lf 3449251) (lf 3449251))) (node (node (lf 10805829783) (lf 1144037459715145824) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342661) (lf 9150566955237920948296) (lf 112713432342661) (lf 112713432342661)) (node (lf 108203214782563847118798918) (lf 7674593213570546450452) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506485) (lf 1071975471724216388) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221666949) (lf 3457383) (lf 13221666949) (lf 13221666949)) (node (lf 837765199679471754) (lf 1008926169741606936) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306155323589) (lf 1103490770289606676) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203773452463) (lf 8560289131788860375062) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436219409) (lf 85764859985931) (lf 5436219409) (lf 5436219409)) (node (lf 12416508055) (lf 105558753935404) (lf 12416508055) (lf 12416508055)) (node (lf 52232641470487) (lf 118760410144836) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812360888) (lf 828755800930730020) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 120409073868947) (lf 109960223178824) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 1144016568390025274) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 828759097855049740) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211535) (lf 972885283463266352) (lf 3211535) (lf 3211535))) (node (node (lf 87046201075363972919820304) (lf 837755296490422296) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 127007083520195) (lf 1144026463994675276) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 936849887495585812) (lf 131407143297191) (lf 131407143297191)) (lf 3440961))) (node (node (node (lf 1269899) (lf 3424633) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 981870486713892892) (lf 4228243499) (lf 4228243499)) (node (lf 5302214727) (lf 909811795379175450) (lf 5302214727) (lf 5302214727)) (node (lf 1007735) (lf 8781415875692177211418) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 105562444922924) (lf 12013707411) (lf 12013707411)) (node (lf 16644571321) (lf 112155823800364) (lf 16644571321) (lf 16644571321)) (node (lf 12765696389844702937114) (lf 5534689831825006821388) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1941725) (lf 8560172045895129923620) (lf 1941725) (lf 1941725))) (node (node (lf 88521223397517) (lf 9328951380) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 1144019866924777536) (lf 106115288670369) (lf 106115288670369)) (node (lf 123709890896033) (lf 6124994653782087483412) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244315) (lf 936856486981271620) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 123151745122328) (lf 2885984291) (lf 2885984291)) (node (lf 7047028805) (lf 139646433263700) (lf 7047028805) (lf 7047028805)) (node (lf 7047274569) (lf 972888580119150612) (lf 7047274569) (lf 7047274569)) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 11074289796) (lf 1035933474257109016) (lf 11074289796) (lf 11074289796)) (node (lf 12175202411205714526218) (lf 1117015860944076896) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 6272631657866327261206) (lf 16040878251) (lf 16040878251))) (node (node (lf 647199) (lf 3539327) (lf 647199) (lf 647199)) (node (lf 4362477615) (lf 9150485866255372320796) (lf 4362477615) (lf 4362477615)) (node (lf 6510223433) (lf 1103512761596231716) (lf 6510223433) (lf 6510223433)) (node (lf 1728691) (lf 6494001599448057430048) (lf 1728691) (lf 1728691))) (node (node (lf 10470203524) (lf 102260219002891) (lf 10470203524) (lf 10470203524)) (node (lf 12685107357) (lf 1117019159478976556) (lf 12685107357) (lf 12685107357)) (node (lf 15101305037) (lf 7453160222693544607756) (lf 15101305037) (lf 15101305037)) (node (lf 1148553160883421374) (lf 999900283486847014) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1302559) (lf 1035947767908483083) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 1008916274136907848) (lf 15235342531) (lf 15235342531)) (node (lf 57731139018789) (lf 8191075026037589147668) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260715) (lf 972885284402790462) (lf 3260715) (lf 3260715)))) (node (node (node (lf 106501) (lf 3490145) (lf 106501) (lf 106501)) (node (lf 860199) (lf 5772050456) (lf 860199) (lf 860199)) (node (lf 12249124497688531386436) (lf 1103478675124649996) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 882806692101259286) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 5637341195) (lf 1695919) (lf 1695919)) (node (lf 12550824099) (lf 9150566931048665137180) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 1103512762401538096) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 7305793446681575456800) (lf 2039929) (lf 2039929))) (node (node (lf 85231410240267290920763402) (lf 981890277923356683) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575583) (lf 981886979388637242) (lf 12953575583) (lf 12953575583)) (node (lf 123710025195679) (lf 828753600296828940) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178761) (lf 909828291207708714) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 136347495727115) (lf 12819095707) (lf 12819095707)) (node (lf 109964384813188) (lf 1035937872303915080) (lf 109964384813188) (lf 109964384813188)) (node (lf 128108608643239) (lf 6494019607249497178132) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440955) (lf 999917877820375110) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1368199) (lf 3408241) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 1035951066443415576) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 118757188919316) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976881) (lf 7010483408616565243930) (lf 7449976881) (lf 7449976881))) (node (node (lf 11879587985) (lf 864776894657298443) (lf 11879587985) (lf 11879587985)) (node (lf 12013854871) (lf 105559827677228) (lf 12013854871) (lf 12013854871)) (node (lf 12618104422856248672278) (lf 118760544362566) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1040507) (lf 7010555471708161441828) (lf 1040507) (lf 1040507))) (node (node (lf 8043618171440365453450) (lf 1117002668079775816) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926222913568) (lf 900825484362317888) (lf 175926222913568) (lf 175926222913568)) (node (lf 1585320401457250336) (lf 882806691430170636) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326223) (lf 8560181059691454447664) (lf 3326223) (lf 3326223))) (node (node (lf 123708011454623) (lf 85767678558232) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035937878814244998) (lf 136347495612500) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8781695141208057757862) (lf 972881983049285652) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3547567))) (node (node (node (lf 42334217805837) (lf 3539321) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449600047) (lf 1144000075715149852) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 134702523744288) (lf 7449731143) (lf 7449731143)) (node (lf 1007715) (lf 999900282681540634) (lf 1007715) (lf 1007715))) (node (node (lf 14161207443) (lf 9328820268) (lf 14161207443) (lf 14161207443)) (node (lf 11585104751532957909034) (lf 1117004865827602476) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610379350219) (lf 6124985642184786214924) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089087) (lf 8560226089090658467876) (lf 2089087) (lf 2089087))) (node (node (lf 103914386186389) (lf 136348770959444) (lf 103914386186389) (lf 103914386186389)) (node (lf 7121298999747529801888) (lf 981890278594658368) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9445746397716005191888) (lf 972859992816402452) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3440925) (lf 118760544862278) (lf 3440925) (lf 3440925))) (node (node (lf 11208532131) (lf 139646432804888) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 123152013983830) (lf 119310502125765) (lf 119310502125765)) (node (lf 8121032805) (lf 8781587009179482718228) (lf 8121032805) (lf 8121032805)) (lf 3440973)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 11074289796) (lf 109956800512024) (lf 11074289796) (lf 11074289796)) (node (lf 13893214411) (lf 9372063005305799114848) (lf 13893214411) (lf 13893214411)) (node (lf 130857723248810) (lf 972867689532129302) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1187975) (lf 85763786211339) (lf 1187975) (lf 1187975)) (node (lf 532529) (lf 981870486714220572) (lf 532529) (lf 532529)) (node (lf 123709085573325) (lf 1103509463195516966) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523817079) (lf 972868789714862112) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777031044749778962) (lf 102261292744715) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 35738356244527) (lf 8043645209526441345082) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034775) (lf 828747003226963980) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249018081) (lf 972885282792177702) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375612447) (lf 1144034160575987723) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 1144024264971288648) (lf 1613893) (lf 1613893)) (node (lf 13134568224772871192612) (lf 6493992585651732906004) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440941) (lf 8560181070686570725444) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409392645) (lf 3391845) (lf 1409392645) (lf 1409392645)) (node (lf 860209) (lf 126450682986520) (lf 860209) (lf 860209)) (node (lf 114912724082885) (lf 720657312494387220) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438291503) (lf 999900282413105174) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 2214731789) (lf 119852807421963) (lf 2214731789) (lf 2214731789)) (node (lf 169328146415636) (lf 1144000075715608604) (lf 169328146415636) (lf 169328146415636)) (node (lf 5839151123) (lf 14497022075) (lf 5839151123) (lf 5839151123)) (node (lf 25233924200) (lf 8560289137286418513952) (lf 25233924200) (lf 25233924200))) (node (node (lf 87421711769747) (lf 1035933476472012864) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325103) (lf 1116994970223018042) (lf 12819325103) (lf 12819325103)) (node (lf 140202699612319) (lf 8781397853597086302220) (lf 140202699612319) (lf 140202699612319)) (node (lf 3326217) (lf 882806693846089776) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 1117019160485757030) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 112156897607756) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805324288199) (lf 7674638249566820237332) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162431) (lf 999917878491463760) (lf 3162431) (lf 3162431)))) (node (node (node (lf 598041) (lf 3539313) (lf 598041) (lf 598041)) (node (lf 11068532857727317475340) (lf 139646433263640) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707854109071898132620) (lf 1103512760522489876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315726417) (lf 6272640667264605274138) (lf 7315726417) (lf 7315726417))) (node (node (lf 1204243) (lf 85770967367708) (lf 1204243) (lf 1204243)) (node (lf 16577257623) (lf 918844280247222316) (lf 16577257623) (lf 16577257623)) (node (lf 16644833497) (lf 1103509466014089296) (lf 16644833497) (lf 16644833497)) (node (lf 25502367852) (lf 8560081973902582349860) (lf 25502367852) (lf 25502367852))) (node (node (lf 18143888236557) (lf 1117004867103031372) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 918839883811356736) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025212113) (lf 7453376395475658784780) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211543) (lf 1044953872617766960) (lf 3211543) (lf 3211543))) (node (node (lf 123708011454609) (lf 1116978477548142616) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535120453701) (lf 1035947767908483156) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 972885281584218132) (lf 1908841) (lf 1908841)) (lf 3162439))) (node (node (node (lf 86321394720901) (lf 3391869) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040468655) (lf 9371783744745506291740) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 1103473179177041956) (lf 14966989007) (lf 14966989007)) (node (lf 811059) (lf 7453376403172240179226) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 123151745122315) (lf 1220629) (lf 1220629)) (node (lf 105016045559979) (lf 6711574572) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 7010429357724455305228) (lf 122610245066955) (lf 122610245066955)) (node (lf 14093884496544902398014) (lf 828755801064947750) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88521223348365) (lf 119852807929867) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933327044768) (lf 8486511185782886891584) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1859683) (lf 6272586620770541846548) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 936859785516154954) (lf 3178785) (lf 3178785))) (node (node (lf 11476983971) (lf 102260219002904) (lf 11476983971) (lf 11476983971)) (node (lf 128107668906183) (lf 136347495727190) (lf 128107668906183) (lf 128107668906183)) (node (lf 860233) (lf 6125012669280108625942) (lf 860233) (lf 860233)) (lf 3178833))))) (node (node (node (node (node (lf 155659) (lf 3375445) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 1035930175722176536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972891882211819716) (lf 9150593986731289870426) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 136355080093896) (lf 6493974572352735019030) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 7526974222789667537028) (lf 3539325) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 8486367050803601473564) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 1103486373316771876) (lf 14966972615) (lf 14966972615)) (node (lf 2007251) (lf 8560226083593100328986) (lf 2007251) (lf 2007251))) (node (node (lf 5704425477) (lf 136348502523948) (lf 5704425477) (lf 5704425477)) (node (lf 102816351084699) (lf 1008926169741606956) (lf 102816351084699) (lf 102816351084699)) (node (lf 999920078253867162) (lf 972858892767887372) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204310388927) (lf 8560081975002093977638) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 103914386137229) (lf 126450683002891) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 918844280784126024) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 6272613642368306118676) (lf 15504007331) (lf 15504007331)) (node (lf 3211559) (lf 1071971072872398928) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3244383) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 1144024264971190296) (lf 11745419427) (lf 11745419427)) (node (lf 8043708269824413548682) (lf 134701583917098) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 893029) (lf 972868789043773462) (lf 893029) (lf 893029))) (node (node (lf 1433739) (lf 102258473893899) (lf 1433739) (lf 1433739)) (node (lf 105564995960976) (lf 1144000075715477532) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085524113) (lf 1103486374122078256) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986798679) (lf 882806692772347936) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143619768341) (lf 1144016568389681163) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732417495893935505438) (lf 900822185827434554) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 69825364451415) (lf 7453205258689818394636) (lf 69825364451415) (lf 69825364451415)) (node (lf 3219847) (lf 1071975469710950438) (lf 3219847) (lf 3219847))) (node (node (lf 6375596055) (lf 1117015861950873696) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 8265123239698251857992) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 6494001592850987663380) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 8560226106682844512324) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 6711590936) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849485) (lf 101165002874900) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718415) (lf 8560226081394077073430) (lf 17114718415) (lf 17114718415))) (node (node (lf 663569) (lf 136348502523928) (lf 663569) (lf 663569)) (node (lf 12819308711) (lf 102261292744748) (lf 12819308711) (lf 12819308711)) (node (lf 186922681647124) (lf 1103509464806129726) (lf 186922681647124) (lf 186922681647124)) (node (lf 141303956054201) (lf 8560036937906308562980) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120409073885339) (lf 1144019866924613643) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114325167) (lf 9371927876426256826426) (lf 17114325167) (lf 17114325167)) (node (lf 1144037465621381278) (lf 972870987395973132) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293453) (lf 999900284157935664) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293657) (lf 1144050653250650123) (lf 53330676293657) (lf 53330676293657)) (node (lf 12027736550504854519879) (lf 9150593979034708475980) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 127008828350631) (lf 882806691967041556) (lf 127008828350631) (lf 127008828350631)) (node (lf 3350935) (lf 1071984269159415912) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 3252619) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 900805692213264412) (lf 4228259887) (lf 4228259887)) (node (lf 5436465223) (lf 1103496267982045206) (lf 5436465223) (lf 5436465223)) (node (lf 1657385143260282928) (lf 7010528444612839030810) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1812127763) (lf 1144000076319801372) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287171734) (lf 109957874253868) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232909840411) (lf 130856380227694) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007277) (lf 999900283352629284) (lf 2007277) (lf 2007277))) (node (node (lf 1279039888305635340) (lf 123151745449995) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115557171377) (lf 105559827841088) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025113761) (lf 8560199054298754662412) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522841) (lf 999903583229689918) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880453079184) (lf 112155286667288) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7047028807) (lf 1144037459110920276) (lf 7047028807) (lf 7047028807)) (node (lf 8121032807) (lf 8191246162823429537812) (lf 8121032807) (lf 8121032807)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3490133) (lf 548883) (lf 548883)) (node (lf 6778363941) (lf 105558753935384) (lf 6778363941) (lf 6778363941)) (node (lf 1044953874766045380) (lf 9150621008329054142554) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 16040960171) (lf 972865490508840982) (lf 16040960171) (lf 16040960171))) (node (node (lf 253969) (lf 3441023) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 8043681221830785957916) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510223439) (lf 1103503965503078436) (lf 6510223439) (lf 6510223439)) (node (lf 2023603) (lf 972867690203217952) (lf 2023603) (lf 2023603))) (node (node (lf 10470203538) (lf 864793387331960843) (lf 10470203538) (lf 10470203538)) (node (lf 846779546229620890) (lf 1117015860944044076) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305051) (lf 6051207673089068548108) (lf 15101305051) (lf 15101305051)) (node (lf 1153061708850118846) (lf 909828290939273254) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 8117414157133615939724) (lf 139646433148939) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235326147) (lf 9150503904843137646664) (lf 15235326147) (lf 15235326147)) (node (lf 57731139264581) (lf 7231844334202947633172) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457321) (lf 1044957171689521246) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597603) (lf 3375457) (lf 1597603) (lf 1597603)) (node (lf 3288653861) (lf 112156897542168) (lf 3288653861) (lf 3288653861)) (node (lf 42336231399437) (lf 1103463281961631756) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 972874286601994262) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 112159246352408) (lf 1695879) (lf 1695879)) (node (lf 1532083) (lf 8265123215508996046876) (lf 1532083) (lf 1532083)) (node (lf 1008921229322190992) (lf 1103496269726875696) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783975) (lf 999900283084193824) (lf 17114783975) (lf 17114783975))) (node (node (lf 1261025489527685140) (lf 105558753935371) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115691405471) (lf 918836584202731578) (lf 106115691405471) (lf 106115691405471)) (node (lf 105785658228184424664121374) (lf 828752500785184780) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3482023) (lf 8560081977201117233194) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 1144037459110920203) (lf 12819112095) (lf 12819112095)) (node (lf 112163609419970) (lf 9371927884122838220872) (lf 112163609419970) (lf 112163609419970)) (node (lf 108203214782563847118798886) (lf 972868788909555732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 8560289157077627813956) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 119853479051288) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 1103492969312894996) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712428351662) (lf 6125039693076896153626) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10805715085) (lf 85771235459100) (lf 10805715085) (lf 10805715085)) (node (lf 16577405095) (lf 105558888153132) (lf 16577405095) (lf 16577405095)) (node (lf 47834326425623) (lf 1103509465208782916) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302812229816) (lf 7453250307880231714852) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 6862900449933387776138) (lf 1008916276754251848) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 9150620990736868098106) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556818512) (lf 7231916387398939181068) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244303) (lf 8191237171017337569328) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919787536) (lf 864776894657298456) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 127007486189767) (lf 9150621000632472748108) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 118759605043220) (lf 135805189808295) (lf 135805189808295)) (lf 3473729))) (node (node (node (lf 1400971) (lf 3449251) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 1008892084880769052) (lf 7449468971) (lf 7449468971)) (node (lf 6375989323) (lf 134704671178778) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 7453277323980437848090) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 112155286667275) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 112155958018092) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 5682263784414951669772) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1941693) (lf 8560181053094384680996) (lf 1941693) (lf 1941693))) (node (node (lf 103914654638235) (lf 126450682986507) (lf 103914654638235) (lf 103914654638235)) (node (lf 141300197695665) (lf 981890277923536960) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345441489) (lf 6272568606372032331796) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277083) (lf 118760410644548) (lf 3277083) (lf 3277083))) (node (node (lf 2886000675) (lf 6711246872) (lf 2886000675) (lf 2886000675)) (node (lf 7047094345) (lf 1117019159478976596) (lf 7047094345) (lf 7047094345)) (node (lf 8121032805) (lf 8560199058696801173524) (lf 8121032805) (lf 8121032805)) (lf 3244363)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 1351842) (lf 1116998268757737496) (lf 1351842) (lf 1351842)) (node (lf 12175256455500821782538) (lf 1144037459110953056) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16040681643) (lf 6493992586751244533782) (lf 16040681643) (lf 16040681643))) (node (node (lf 647215) (lf 9059893259) (lf 647215) (lf 647215)) (node (lf 4362477613) (lf 918820091528314908) (lf 4362477613) (lf 4362477613)) (node (lf 5436416017) (lf 1103478676869480486) (lf 5436416017) (lf 5436416017)) (node (lf 1108019663920054450) (lf 828753601639006240) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1237015) (lf 102263641784378) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 1144050653250650156) (lf 12953559197) (lf 12953559197)) (node (lf 15101304989) (lf 8559964867118130970636) (lf 15101304989) (lf 15101304989)) (node (lf 17249067257) (lf 1044936279760633894) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214846491) (lf 1117012562409111563) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 109957874352200) (lf 14161633475) (lf 14161633475)) (node (lf 59930162274341) (lf 8560009907512451268628) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309867) (lf 8191237178713918963774) (lf 3309867) (lf 3309867)))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (node (lf 401445) (lf 119852807913496) (lf 401445) (lf 401445)) (node (lf 12249124497688531386380) (lf 909804098797781004) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 891813891356016662) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842271574581133446) (lf 9328820248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824083) (lf 1008892085149630492) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 108864000188486) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161192) (lf 8560172043696106668064) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590831888008332066826) (lf 1008911878707740736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 17114341567) (lf 1008908577555513402) (lf 17114341567) (lf 17114341567)) (node (lf 140202833862863) (lf 7305658327697637818380) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211529) (lf 936849888971980842) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 136348770959460) (lf 14966579355) (lf 14966579355)) (node (lf 112163408068740) (lf 1117002666804543560) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726957799) (lf 828755799856988180) (lf 135805726957799) (lf 135805726957799)) (node (lf 3473723) (lf 1044953874094161990) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1630343) (lf 3441009) (lf 1630343) (lf 1630343)) (node (lf 11068262641749675245580) (lf 1144037459110920216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8707854109071898132676) (lf 1103503964429336596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944145) (lf 7453205266386399789082) (lf 7449944145) (lf 7449944145))) (node (node (lf 14027071633) (lf 85770967351324) (lf 14027071633) (lf 14027071633)) (node (lf 12819161239) (lf 1035933474257109036) (lf 12819161239) (lf 12819161239)) (node (lf 136904298930377) (lf 1103509465343000646) (lf 136904298930377) (lf 136904298930377)) (node (lf 1007707) (lf 7305703376888051138596) (lf 1007707) (lf 1007707))) (node (node (lf 8043618172539877081226) (lf 112156897542155) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691421881) (lf 8043681241621995257920) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457250336) (lf 891813890684928012) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195157) (lf 8781541988576371720240) (lf 3195157) (lf 3195157))) (node (node (lf 106113677893777) (lf 981870486713761816) (lf 106113677893777) (lf 106113677893777)) (node (lf 1035941177416278150) (lf 139646433149012) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 9076843046387410583718) (lf 8560145015501272629268) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178821))) (node (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 8043618171436002656284) (lf 11879702699) (lf 11879702699)) (node (lf 7449862223) (lf 101165808181280) (lf 7449862223) (lf 7449862223)) (node (lf 1007699) (lf 1044936278955327514) (lf 1007699) (lf 1007699))) (node (node (lf 12013756563) (lf 9328836652) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 1144026463994478636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610379350171) (lf 6272559594774731063308) (lf 122610379350171) (lf 122610379350171)) (node (lf 69826438225983) (lf 1044953871812460580) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506572230805) (lf 139647037456468) (lf 121506572230805) (lf 121506572230805)) (node (lf 9445602264933595545776) (lf 8486484164185122619456) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9445746397716005191840) (lf 8191029990041315360788) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473693) (lf 999907981276201030) (lf 3473693) (lf 3473693))) (node (node (lf 11476967587) (lf 864793387331960856) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147973) (lf 1117015860944044118) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 999917874464931860) (lf 7047258185) (lf 7047258185)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 1351812) (lf 981894675969933336) (lf 1351812) (lf 1351812)) (node (lf 13758980291) (lf 1117019159478976612) (lf 13758980291) (lf 13758980291)) (node (lf 130857723052202) (lf 8560027923010472411158) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1302673) (lf 85771235328024) (lf 1302673) (lf 1302673)) (node (lf 105564995960976) (lf 1008892084881096732) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573321) (lf 1103478677137915946) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147495) (lf 8191102054232423186464) (lf 8121147495) (lf 8121147495))) (node (node (lf 1252047977422454807) (lf 1035930175722176523) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 69823350956091) (lf 864793389747929146) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 7453178237092054122508) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249018049) (lf 8191237165519779430438) (lf 17249018049) (lf 17249018049))) (node (node (lf 2080595991) (lf 123154362826848) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 981894675970048072) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134568226422339960868) (lf 828752501322055700) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3457325) (lf 7674755369545411149892) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483134469) (lf 3424613) (lf 2483134469) (lf 2483134469)) (node (lf 1333122667527847972) (lf 136347495596056) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 114912724082829) (lf 1103472078591655956) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503584176538181550126) (lf 1044936278686892054) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 3288473613) (lf 123154362794008) (lf 3288473613) (lf 3288473613)) (node (lf 20669825044) (lf 9150620974244193681436) (lf 20669825044) (lf 20669825044)) (node (lf 14698569923) (lf 122058139721822) (lf 14698569923) (lf 14698569923)) (node (lf 136905775456473) (lf 6494001601647080685604) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 102815008792731) (lf 1035933474257109003) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 1144016568389894202) (lf 12819325087) (lf 12819325087)) (node (lf 1144037465621479630) (lf 6494019602851450667020) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178765) (lf 891813893100847152) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 1117019159478976523) (lf 1318945) (lf 1318945)) (node (lf 56630687883331) (lf 1117004865827668044) (lf 56630687883331) (lf 56630687883331)) (node (lf 135805324288167) (lf 972874286467776532) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211583) (lf 1044953874765250640) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1188989885655154692) (lf 3359091) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 11068532859376786243596) (lf 1117019159478976536) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8707854107422429315212) (lf 1103469879702585366) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315529777) (lf 828753601236353050) (lf 7315529777) (lf 7315529777))) (node (node (lf 1543675923) (lf 1008892084880637963) (lf 1543675923) (lf 1543675923)) (node (lf 855785096216887446) (lf 109956800512044) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16644776136) (lf 1103512764549021776) (lf 16644776136) (lf 16644776136)) (node (lf 2105589) (lf 882806693040783396) (lf 2105589) (lf 2105589))) (node (node (lf 15944730714125) (lf 9060401236) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 8486421113790339317824) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179345) (lf 8560181039900245147660) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227927) (lf 1071975470382039088) (lf 3227927) (lf 3227927))) (node (node (lf 864779649745649808) (lf 1144000075715018776) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729259987013) (lf 1117012562409111636) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274597) (lf 8191237155624174780436) (lf 7047274597) (lf 7047274597)) (lf 3211591))) (node (node (node (lf 112709673787525) (lf 3416479) (lf 112709673787525) (lf 112709673787525)) (node (lf 11745452199) (lf 7379562406379015110684) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 1103475378200330276) (lf 16040730831) (lf 16040730831)) (node (lf 679987) (lf 972888580521803802) (lf 679987) (lf 679987))) (node (node (lf 1946361877) (lf 123154631229484) (lf 1946361877) (lf 1946361877)) (node (lf 105016045559963) (lf 136347495596076) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610245066907) (lf 7231790286609372577804) (lf 122610245066907) (lf 122610245066907)) (node (lf 14093884496544365527102) (lf 7453250308979743342630) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 103914654638229) (lf 123154362794070) (lf 103914654638229) (lf 103914654638229)) (node (lf 9445602263833815416992) (lf 1035933474257403968) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6913040483) (lf 828747003763834900) (lf 6913040483) (lf 6913040483)) (node (lf 3211553) (lf 999910180299456586) (lf 3211553) (lf 3211553))) (node (node (lf 12013854883) (lf 102260353220632) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013061) (lf 139646433263702) (lf 119311039013061) (lf 119311039013061)) (node (lf 136904835915977) (lf 828747003898052630) (lf 136904835915977) (lf 136904835915977)) (lf 3211601))))))
set_option maxRecDepth 524288 in
private def p33900 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dba3e2c0d709590df641587c486eb0df437283748fe31f1c3f8476990ee1da28a4c063017e095401f8076a28f037c093811aa28b00b41db514380da06dc89d5141835a02da89fc1f504351e4e04f80a30a911d463c9824681331d4404c513d81b211ec05b513b81b244e623e80b6a14f429c03d5137816e0094092513584fa0a9a899c067216544c63ee8734a25f01a4395911c90bb21743ea87d306a9437e86f81cea25b0e1c20c509781b21f823f6c8790fd91f860378277016d1d3e04c909702391d2e04c874b0e9e21dc43387350fc244ae02f8005078544a602a8279016d449e1f58498a17b068403290bca24b028c891c0b50545448601a807aa23f028c153511d88ca0e1c88dc3e5078944662b884b08eab1d5404c51178256047288ac09f222702c415151118e7220023e1c0990ea221443e18326a21f02643a888510f860caa870c12b21c144363a58098a2170bcc195486190fe2184340510987f212c2883c03b07da017a882c8510f851e2e04c878b039d440e05882a68e9b004c04c874d0e491e5e4158796a203014c09281b905c143fe07490fd80a606ec09250fb86be0bb23edc8670fb51f9e3e387e6a1f303a408850a7a14e026287bc04721eb07dc10a508f85e602648478134a1e70db417650f1a1a20d52877c35d05d143b605d807700be43ae39c874284870bcc12150e98976147427550dd8a3a305a3c7c0b121b908fe11f878f10e1439e0758192a1cb0a5c1aa50e3863e0d423d9c87f0f65438606181990392046c86fc75f0f011e564288794a1bb027c15350db8d920bb286cc8050f8e1d221e8c05708f60e241e850d7809604423a3c79710561d1a86ac0d1053d434e06a8279054d42ae03580d12155434643687cc8d731ae4867c6dd10d621fc43e478f90b61e3a866c4b920d9432e34e86b8a193223440dc87f1035431e1fd84aca18b0a741a8486d90de21b23a9c7530131430e40b88371125202643f8808a1830ab415d50bf83b60dea37ec6a50a421bf283fc2ad05714196067907e9113222c4449064a17b039c85950bb88fe02da858c2ad21611e4e04c874d0f251e4643b8790a17307bc2d582248f13219c3c450b78f021ce64338738a16b04ac0e450b38132425c09050b185721e9417b47b191161ec2857c0d70ae2079a3a0c8790e813f8e34086dd1fc6217a856c7330df942ae0238084a15321e43c950a78e9621dc39f472b8fce02643958754a14b1d3c04c50a381320f143a790a190ce1f8284fc38709a20f2284ec071213711e405b5099a12e026284ad09501311d7e433875ea12f1d7c433874ea12b1d44811811aa0ff01ac0be907e8eb721dc3ad50818132420439a509390a21dba848c19f02351dae43c876a8fbb21dc3ee508f8ed61d3643c874c8e4f04dc3b58727211b1d3404c508b86c20d2a844c77d03951e2e840877c82a701b40a947618ec221443c550878eb621dc39a478d8efe1d5e43c87568e531ca43c6508584f6420e06882a2843f1e3404c87290ea5085e10b801b043d055e03680f102ad420643b874aa0ff0114042507d80aa0a140fa822ca0f7224442cc6650e5f1cbc42c50799faa1ada83bc05707120f5283ac01d20e700bc10a50718df61cce444873310f721ec36e506f80da055a3d2c7a50f6107fe0ff82010d2d410e18b8519208541b62638731901e1aec3988872a0d7070c2a9506981021182833c13302c9419634e87a8a09341243d8506390d61e9e43f87a6a0c312dc263505f837a0d2c82ec0b50a8d416e35686990e3e0bac3675059a02a00c282bc1c70aa520ce2a984b71066415640584c6a0a7202443f88308f531b5437e472d8f520d4c39687cc8f4b222c3d250518576405e36e90170f51413e3ba880b90de202a826c6a90e1d412e06b837e8433012c10c481991162062824c88b10d1218e340881d10de218a409c88b1025411e3ba904590de1ea2821c1d70102063a820c3170de540fe140824ca07b18cc81dc5110842115a429c6d50df2198c444888b10a512ce2a7886d10de20ca254c4a9014612ca81cc7170d9940de25b84c4a06b006401683b0a06707dc126503186620c2a817c0ed02153fbe1c88feea05b177c2f78bcea057027c05185408f7b21dc3de5029814602cc0f0502780ae0f42812c7e3204721443b0502187a616ce2d985bd0d2d407e05480af00614076313901b8b3e406636e883f202f21bc440501583f207ec34b501380ae12041e85011891602da807c0ef0985403628a845ca01711f4804c1b10a81401e35586d0a00b00b4089482590ee2092801c0e9021907a628a846083c707a404f81e28da7135c36950018d321aa43674fff8ace3ff623e84b09ff703541524ff981aa3fde1b682a69feb12643ee88770ff93fce35486af0c013fc613e864e9fdf01c424084269fdb15942ae86f28a8701c41c58fec8a7f150c059853e9fdb10f423c84269fd71b741a8887d10fe1f2a7f4c5190de53f9e2748fe58dba20647f1c88b10f53f860fe824c9fbf1ae42cd886b107b21fc41e4fdd84b23f6e36e879f10b6220a294c6950d1a06cc0da82e289e31b5c29484f108e21be27ecc0ef01f206327ebc49f094e02da7eac8691fa7222c4444fd18d421aea7e7c0f902a13f36315829b0cd53f2e36b851d097613a221ac62908693f2614d862b04b12f1e2488495178d) (ReplayFast.packedGroup 6 0xc5417c891e89eb13d491588e089eb13d449f92170eee1dec3fb9229132a1b5c36e44f58d6201940349227123e0cc4388851b245e265428884f709ea256463690bd243548be03280690dae48b67f284eca457019403485130a3225bc4ca8959241a486c3fb881ea44f1b64358806500d2019c91382f906361c44432887b0a361fdc40c84ed132a48a690d851112b1489e3dd86dca44b0ab417d52238c4a488490d863312b1486e0348063243548864d887fb0f4618940318067120a487e107825ca43b433c35d521b892610da384c7090615485e0328063242d48660328063062a238490bc1c502cd485640584c524270e944d85211837e0de2907c86d0d75483625c84eea41701ac06780b6a413006410a50438a32410c18b80b700d6063a903c5110a1548161c483f5204d480e0248086a2731d043ef50258362035c89c487d89a221f48128120a40321dc3ad873ea3ff058403b51fd84ce0d3c19351fb8b06186a3e1c267069e1f0a8fcc0bf085e010403d51f78a2e064a8fac03b07c20f148f9d13100bd47c61f08f4ca3df06cc078814ea3db13fc7e751eb84f60a8a8cfc077233e072a8f4c1a50235479e0608041086201ea0a9c14f02a603e428251e5854602d425651e3808a04428f0c1ad06c2079a8efc1af03cd477606c82a2a2ab162c8aa51db89ca15028ecc47d0a8d475e2e185c90d2d4756358870ca207440c0ef4395872a0e4c34b508f80ce09b4847475180ce09b41798750a3a715c425451d184f60d748e54373871e0ec21b5c37306d61bca8e7c47b07a547360d68124a397036415351c987ee0f4a8e3c15d0391471623487eaa387159c0f351c18096451c10c436786ce1bca8dfc03507d610c402f91bda1d601e28ddc6330c4146e6323870ca1131d6c84451b784fa0a8a8a0c053228146d606c84aca3670d848d8c27b1ff546be13790a4848f0bcc13687690f2246b40068246a29715c48a551ad85e6068409a51ab86ba09ec1535011837a40428d4c64f234f160c31051a587060f0a8acc1b900a645628d1c125005a409a8d0c1cb00f2467e3a0877ea33b0e3c1da518d891646328cdc48707b140461449010a333121c1eb51978eb21d0a8cac1b92161464e85b81caa3230e248c7c487204d46363859178a31700ac088512d84a644b217ac2ad05e9462621880789acf35742d38d66a30f11ec81351858b720f628c1c761044946061c49026a2ff1b2426f517d89a204828bdc7eb211145e6144864ea2ef05640895175837a15028b9c38907b145c60108214a2df16841ec516d85de04d28b5c383078945a62288088a2cf189c41b470385121c0c1a5516587120fdc1da51638ffa12628b0c6330de5457e40b8680a28f00ac08950918eb6424289ec0d3089e0222897c389076944b601f81ed00ee1d1c12251278dba1f4c1a9438f871e0e3434b5121808e1154044511b83461faa800c71720011cce39986f8a22f2204886c8350a9d43b606b84aaa17b1fe444050b181d20492856c3fd07ad429e095909085cf011487c42df85be1a3c173472780d21c9a802c01d2009427e03190a6a0431b54856488b80ae4082443c46d225d090e0338242910b031c893488380d244b243fc271217921f6237909e90f3018c87648778332451a437c0572279219e0cc911690b7119c88d485180c64482426c6d921611b4e34c86d289db1b5c27644e98dae13a209ac065026901ee031807a848b019c122413780ca04da09dc065027501de0318076882b01a420a413980ca04e2209c0690825105e034841680f3018c03c4435892610d2123c067048d106603484188df31b5437c42f58db20bd2277c6d709dd13ae36b84ea85f71b6417d42f98db20be217bc6d905ed1bee36a86fa8dff1b5437f484b90de212a40ac86f102920fe437883e906f21fc43e47f390fe1fca3cdc87f0f351dce43f87728eb3219c3ac47eb90ee4432391c8770e451f5643b87ea8fa71f543e947bb8faa1eea3d7c7d50f5d1e8e3ea87a28ef71f543bd47678faa1d9a41ac8371069208641b8820902f20dc40b480f906e203a3fcc8370ff11de641b8778908f216c42647f790b61fda3f4c85b0fd1210642d88408e4b222c392482d9116211a3e3c7c7105920163e3880490532144414478390a21e0a009c87900251f6643c87d88dbb221c36e4881910a1b7243ec87d0db9219644186dc90bf220436e468190ca1a02392c85f0d01004e39280128e471c8c009515d85e606841368326a123039c8485157832e455a874c6d721d11bf636a86fca07f01bc81f50398d3240e2803c699200d40be025902ea06701bc8194fff81ae3ffa213c071084d0236035808c811301ac044422d80aa08b2126c06f04993f860378fe08d971a6436543d380ae0f4a043c06b010d02160358084811701ac045412580a60492366c6990d991b4634c86d08d9f1a643674fcf80da3f3a0a8c06d02a1053e036814e82ab01b40aa43d580ae0f521ebc05707ad404e1c89012a2b71c643795159851242ea8abc06501c2056c09a51558b1200c28a9c44f095945463d5879f90b61e7a0c5c6850c4106260c586f10311402e2b3900aa21f15c40f1476f80ca1dba292c5270a4a443a8a7c1b10ac607828a6c56303c50f6602b83d88edf04ec3b78246a2971b2427050298ac620ae0d885468f2b40a42a3476f8f2a)) (q (ReplayFast.packedGroup 6 0x4b1e432872f0cc5216642c8864a58b219442085989afb01ac037806d1a3639440b08d7ca587005c013821aa58321943978666a57f0ab482852bd8a3e13aa875c03500be43ac42852bb814e026c15152b98972415682a885ea56f494c26252b58de20dfa959c6b710d64ac641e88370cea166a957c27f03fa08b2956d1072557421c08d52a984f24a92953c203040a1a5a952c1f504594a8e04f84aea543036425751c98712472294fc06908de1faa94ec23d1e2d4a6e13881a921494a6602282a8a52f06d494ac305029d4a4e35186faa5230354947c1af016d4a361b682a0a5170354944c1b1016d4a1e6e683eb1b8d4a162b884daa50712241eb528184ee0a8a93fc277206549f631389a491132224434527b897213aa93cc42d085633fa93bc29b1fd549d6332872f10e147ce8f983c2a193432427552738c4618cc2134e2f825238ba938c0d7019e3412937c035085a01e2936c4e7082549ae0cf80e7026949a641a8880a4cf01bc14080b6a4cb18cc30e45438a86340a92dc0df01ce33ba91bc0f720dd48be027821aa457013c01852218e321c32908c5850d661a5a122c26303da093c122520f88ea168c1e250998902496a637c1992132047a616c31b04820c22154c0d101110a8615480a105411f3682287cc93870cb41578308937f201c7e986f893630c6c90849a58afe166a4cac82d1075256629089058dfa154c470c835112513d638f86f2822b03ac0a7410f822a006408742ff85fe1de403184f511c2019463742ff85fe270c36a8c2c89eb13d44ac862505fe270c36a888089eb241427a899492b326c491b89bf0c4e0bfc4e18959134a145c38e86990daa1bcc432879f245d25664d8806900ca0bfc4e18905132a483c40c893f8daa247e313887a920b48dc4df8513120a1a644ac86f31362189c38f893f05fe270c36a806300ce21943cf922a920b01940338315120a247c15682fb0f6e1e7c315922e92b34884312806900c618cc4ac89b0a4c7018c033862b05363f6c12d52618916193a92fd0bd086d497606984aea4b70e441e943b98ef605a21d7c3af003a0ee292cc8650e5e19aa92bc0d3011149561c583b0a4a7203c44052518a3e154a91bd2371362189c17f89c3249f1b5441b496f901220f42cc867b098925664ac896f249b0e9421c524b896e20242625249873a40f217cc31f05f1491e0318067244d4916314921aa4831ed482290c0a477076c1bc52358a2248d290ac513242948a6418854ea42b051c28352138cae1be2907c51f09d9309e0328069241a261e25c90551039226634e86ba9043071c2ac4777892618a421b42ff85fe26c227ac82124510bfe17f871b127e1c644d284f50f721de490b88e10f6e1fdc3d8806500d2189c43d921b0dae1b644ac8995123e10840a38c6c89eb26c417f8719134a22644358873106a1fcc41e886d0e2e26fc27a8777132a146c31385ef0a9e217c90d848d0cea256481e839d0b31226617f8717184e26fa3bbc4f50a36019403486d7248213b227ac4f5132a2264435877691330bfc38c89a500ca206c87489868eef13d44ca889905fe1c5c4df86e50dbe1ac43bb8697241e247c1a087150c2a0c22907c06500ce0bec33986ba8eef019403382ab055e1dda44cc6d700ca01a425a924109dd13d617f8717137e1c644d2871b127e1b8c370889900c201a403184f5096a1a444c3896f0d42484c4ac84210a12188430d82830c8e483c3ba921711c2050405b808108ba358c25184d8a41f0bfc38b920f137d484e17f8719134a01a403184930c5248543fa843689eb0bfc38c89a50e3624fc371806900c61414283842112b2124c31484370ff61fdc3bd8865242e1b6491d42ff89ea269490989950a1e0bfa921c68d0a09484e36b921324832084616cc2d110148fe35086bb21a343441a9523d83b2074c05b523b923e051c470522f80c6019c18b893f24572414913c29b04b5488e3cf87b6a42713d44d292232452265417fc533245e256417f85090a0a1a1c34686910e221c340da828909ea269444c806100d2018c0338647016e484c3078d4501a6482c2bc5213863618a427a89a50c421bcc17e891f0db2489a17fd22f12b218a44b784f5134a14cc90987110e1a0c6c306861705fe26fc34c86f32456489a91cc10502d148ae03280670db248ac635522780ca01a403188810dba1de43fc87bb086e489c24688e10af206fc0b342ff8c520bfc91bc86b184f17ec35b86a1130d0bfe18d806500ce1ecc41b82f9184e31ac48f82ff0de5484e314806900c61a6c35489bf0d7621ac3f99213087148be27a89a50a6648bc91ac4210a0948be21084f5134a14cc44c80610a121a3438881b50e1a0a2434386330c8e1bcc05b82ff094a054c0ec8578a4570bfc48f522980ca01a4914522380ca01a42879229132931be0b4810512dd13d627a8c2d8c4e26c23bbc2fb123d13d6911854b00ca13d49158995185a24fc917891f0eee1bcc34c89bf2466485c470814709ba31ba919c7750ef621b490cc6dd0cda1aea3bbc06300ce48643bb89050f3e083412e522f8db20194033922e985b01940338c2d123e48c636c922f90f60ab43d882fa985b488c27a922b132a1ac4034831306621bcc38886990d1226fc81889b1130e140435085ef185a1ae2915c6d700ca01a47f29229a41a25ba913c06500ce) (q (ReplayFast.packedGroup 6 0x21044574db1862a4dda457c057091a10241ce88a9015a027402a88c1054e17cc14e86271e0e08c42cf46c185d636c438f88af0d9a1aac36088c5270e01549c68f14917f18bc98048af9b624e2c2a8848d015e02ac02a88bf273e100c24988af27423c5481e8540a74302bc0558015004208c49b0854704363b9a9cfd3971159376602b83e507d637626d8c05327164c24364805505be4d8405780ab0a8e36c400f801502223f141b080150042086c9b5539d87ca0fac7b45139a27201e29cdc023002a0ed29ccc62725f14e362d38f8ea6131ab41759308a717416c056809d002a008470e88a9054e086c9c6829d27153876055809d03ce38729cbc495117d4e563e59393853a0d528fac38323e94e4610889389d87015c02a8ec3046e3c0a9b2c2111d1f49f497182b88aa34d942a88e8f015a02749c6823104664e441538f58a72302b400a80212396086c76d4e8fa6ca02ac04e81e70aa2387600a802104364e3c11880531c3a04ac747538f80aa014c713812b1d394e3602a80150042086c46082111d891b0605780ab0d814e2e1188edaa70b472c7ad536585d615447c480af01564d9438b8546a6cb02bc05586cf0d831aa42a34551815e02ac2a885470d813f160298e299c5204ac0968d729c53362c0948e089c2308943b081209aef007c00a81108d8302ac04e8d770d82365617581e68d831b046bb86c900aa014c7088d951c5135de6bb93649d3f04ac7574e1182563a7a6cac053046a39326bbc0ab0aa202bc2a38fc5270a154405580af0a8e1b0404e8053003e00546ca82eb03ce384409681111aed36562a880ab015e151c6ca86c0a713040c4af4d958156027400f8015025204ac17581e7022236526d8c05500a6007c00a8e29025204446d84fc58d9210147c146c18aa202bc05680ab0d824e242d0938b080a193c2a388cb0c6e3f129c5c6c10aa202ac05785470d924d929c4c6c10d92154405780ab013a23142ff84b10a8e3e0a9c3c0571eed1b062a886c1270b02b4055805500a60b7c35682e526120abc1a55383a21a1ea23e4c6370df11b062a888cb0d821f22886d10d11254e061a8937f8fa622523e4c7c905d622a23e4c05500a61f2418d831f05d20abc45247c980ae015414e83510f923f4c3d486ff0d4618d42ec88c4a6ef144c0a3818ca6d31e9c15d4551a6d21b242a85375815a02741534e9f80aa3a7c11a8ebc8aa31aa41758550a6db0c4c1bd532da0fe229246bc8d72659259610682111201154600f8015022202ac04e81e726de4db49bc85570aa24dd449645579226040c4524551803e005408893790aa225942ab883110721e9c3e9907f046e0d522a8c103117e4ddc2a8537d8a261bca9bcc0551b2e08d46c2536d803e005408880ad013a01549b69379126e22fc08182a7053a4dee6e082351b4d4de69ba81c7114a153c9bbc8310f4e41fc10888c0a6eb24c4454890d26e7040c9af9371a5a243029b7c05500a60d0415782e8a6db22cc4b281c712594da6354903909b610149b09368a6d708cc1188ed2a6d3015478880ad013a0a9c1198f42a6cf015c1188ee0a2e300548b85317a62e48a29b2cf8326c702bc04e84b0a6c30154029833705bd4d7e0819060a2571cec3f183e522554d7630b86190ba147f60cd91fca6b706cc09253598a26064a9abd01f07a54d5624483d2a6a7160c31153518b824a929a7c6430b0617429a6c44526970e2c21353498d621c3a9a3c269017e42929a2c4ff20dd4d0e04280891fd30c547f4534189ce04ea99fc19f01ce048299ec1a70ea54cee1cc8696a67314047f7533784d6089299ac1a502414cce0ee84a50af14cc691e931c93870c4c4e1532fa65e27640818aa0a65f03fc0828a3aa65b226c08288b291af03fc08188d6a26f014c89b532b80aa08b401380b6a65321ac41e8598a64f0c4c37953258d5e1c32991c69f0d6d4c862f790caa63f19f415e46718ce219cc96a531d8a2e15e2965c6b1066e4b2a337c5ef263a21042cd866f0cfa1adc83182bca63b1eac43882bd0ce61ada85fc6ef0dc242fa98dc1af24cd4c663138211057a1eac3d68841101e166c33d84c6a62f189c2f883a312dd4c5642a866aa627108422f53118c6201d443287f7087510d685e8434a28b00648a2425f8c5e083c14b825ea61f012404651a780e201bc8d3530d9e160f847864857907e215a985c6ab26131c7c3665307900e204c26a52fb80e201ac014801725f54c1618d870ea60709546a05301841e167a97ec51125f94bfe28c92fd80e201ac97e84050806116297ec0a9013601c40358029002e12c497dc3b508b14be69348552a5ef12842bd52eb80e201ac01480170c664baa340c681101e131297ac06b004a005c036811103214bce28c845ca5e3362c6bf815d19f54b7e28792dea5df21ac976c7a721814bae22f845d09420ed2974c2bb25cf1ebc43a86baa5cb166c971c8410f554b7618b806b00da4b7268cc2131a310ee61dc86dca02f405c83f52e190d61e9c83f52df80e201b429985089afb01bc6be92df02ba057c6c352df9afa01ac0378cf702b6348a96ec51703b6063a96dc5f30b354b6608182bb25af4b4446dc4b9098d22de46d80ff020a22da46dc89f0206236a96ac4c725a70aec968c7af10214b3e0358025002e01b40888188a59b083442652cb8e361c42964c5b10d2d) (ReplayFast.packedGroup 6 0x215c332507981f24d1208ac1b702293c8634e90790df13c7e1c2842b082539362dc93549c8f03e4281906e9c8b067c0959089214d390e24185010a8938963198589083e186a6eec20d042229c216ec07100a60b7416a81ff0d2e0e640184dab8d161a1434881ff1a9f09e41164d218092021268bc38308ce10c402091e7213e1d0c08c90a107851fa6316859883e71a7c2bf93290d6d008e79081f300a6008c8d08dab07b60f941f3936322fe391a392c5190325159639f83f18faa10520f9c023234236ac1f8856507ce157c2b883db00a607cc392819d22fe3932392c0530e4907ce1f3857100a60f6c0f98725a2fe384a0f9c3e707c20f6c02981f30e4a45fc722472580a6454c8bf8d1683e704b406180370a961c9421481f28acb0f6c6d580232736014c1f083e51c85008e01191a11b560f841f283e71bba15949e28fa68acb008c1ed87e907e204a46d5802307b647a41f881291b560f9c1f08ddd0046037c8d083db015a01542a5855f1a9e030c7128f1f046634842b24e2587e204a47128daaa75305b404351e9a3d21382973c6b509bd49a625c84c4a3e320244188558a3d338942a84fd58df23f5435d4f2386ce0bb2761d2690ab13ade2af91da9d4b14040a84e9d896215be2b4856e85fb0bf48194ddf833203243a7456f8ade1bca6a7d17f1d6d15960cc80df0aca1d7c3c081cb039e05841a691cb1a9d34862a581990186027400a91530aca1d7c2b6c7810396056404245659f6247a46ef43b189861a5a011c3db275236ac1f283e107623e8c01180551e460fc409491a11c4a15942bd856d1d863d622b6c05504663c8a2b2cdab046615921d8cdab07c201548f88dab27520fc4094856d1c4a0ec41ed83e1275602b402a915325ce3fb49da88a91a423a748e582331d4934860948d21278214cc46593c7114a0c5446b53c78262228418f92cc9a4303f40c4889b02c2056c69053b5862e235a1d8c3db1b560f849d591a11f524b9c01193b5076115b69d483db1b560f849d583f1025246842b68567278e4b9c9da88b909a20ec29e3cdab07c201548f8cf1d23a247c21d8cdab07ca02b402a8f2504660ec29d4c3db015e02742588dab07ca0f846ee8fa2a72f0d542ac9385906a1f429b3c68d0d2a0ba28a9c0af013a454a8d0cdab07c202b404e80551bba3c2c11982a31e793ec60d384d102393e6e18d82de9ed33da41f583ed1f653da67cc83ef1f393c6e7cd83eb1f613b0e1b693749d6b060c3794e418a2211726ddc179010936ae056809d00ae005401082a3042a4e1476182311dad31360b08c4c9b43019c0f78012989b02f403c47598eb21db2392c16123411afe01e80bd0d7d0fc602b80550e4a0fc46bb8daa87e31c947908e4107e236846268015004208549b34c4d8ad2015c6bb8eb5189a0d9c6dd4eb580ae02b48e58dbb846636ea6d0cda107e30fc41f5872500ae35dc6f14e419c820fc41f58ddd07b602bc04e805727524e5a720c3f107da1c949e380ad013a015c11982a31ea9386e12a807a8fd315c49b143f18e4a377479083db00ae0fc47cc83ef00ae3da48bf8f9c87e30f6c057809d0962015c6ee872500aa3c6c11a8ddd0e4a015c0298e411e4215c475a812b091a3da47ce83f10d921fa446388710d791c9602e87251bba0f8470d8e2589a222e270dc05500a6389411891711c354f263f6841486cf0dbc1b353c79e424f1636483db09bd4f0e31b85aca78302ac00f906f277f0c540a853bd8f5e0afa9ddc4e71afd4ee66e483e51b993c8679083db23a20f849dc83db273647c611991f0a77301549cd8f1c9e43015c02a8f2123a2015c1198f52a76f1adc83182baa76b1c8437983690aed3ede7cd83ed1f6d4ece1f083e71f5525fe268897ea7630f941f38fbea75f18bc10982bf275b4b8c2cf41f387b607ca9d5d39b19954ea631984aca5cf02bc04e92e6a70b0a2c1198ec28acb1c8405683e5076215949ba8f5887634e147de40238046005428a83b0a74f1aa4365536f8c821c3a973c44d09594746056809d05453e5e0a382af06153d3e358936e8e4b35dc3924de7a5ce43026efcf9723a23d3a6ecc673057536b67d883ef1f6d1c9639280571b5a378c6ec8ddd87b64e6a6d6c0570e4a379c6d0855f1bc936861ed93628e4b0f6c392936307ca36b48b88da09b5b01541188dac8e4b0f6c1f083e5004600543928ddd076a376a6eec55f27363772392d39b1bbd07ce057809d095907c60f981f10e494e9635985daa7471f8c8509023214a001c08e53a18fda1e1a2ecc7a7057d17562ec868b0ba9393e0cc8e4ea73f38d40958ea6a72f3dcc9c6c3e11ed91afe0b086bea70f1a7437c53778842186a9b2c35f03cd4c061c384129367241c10989b2a5df21ac8cbc7a7057135b6108907e915f4bbc35e46c1815602740f38fc48d7f01e48cb81088aa315449c588af0d921afc1ed8057004600541da939c8d7f1b049c588af0d7e1b242ee805500a60b941558d6d0bfe23049b288c49adb22b4360d38b115e1b2436080ab013a007c00a81e702223f12457cd6d115e04a409580ab0d8202740f3801f002a04449bc4d6d81561b0404e88af03ce01540298d6d1c2608d47024d6d80aa014c00f8015025a04446bc82351ad922be2a89397115d40e63549038915f1b042a8848d00ae22b420488b911660e7425b84c5101a)))) (q (q (ReplayFast.packedGroup 6 0x19fc15d43b9820a0ee28f0d0cf0d7947562908f20a37f1a8490e4e8f8bbe3a3a8cfc04f076d462605e919ea11f0684847475183421d42722c0c31c8907ce2f081f2a2d31a8c9e1512b818e44aa885c063268d21f60d3887ca17b09b48854887818e221a85cc62725b541e62469354a09b03548f04e1b807e386a7dbd3b31f6d40c628a92fa9fc3068c9a04fdb8a224c4a79dc0c123113c7e13d92909d0b00f48ff4e43818246fa121c26d0485220e23688829b5709bc85c4879806a21e23bdc5130ef5352e02790f49943119478f4c6d836e390a635c1b71d49313601e8c4c986f09f47fc49bb8a2a4baa4d0c0f126b5264e2ef927c92f3034c8b44851817621424b5c31320611b4e38e86d292cf1c6c9e34957836e41e24a8c5b51b550bf614082fc92971c5c9d348c3836e47b23fdc71720991e8613f8fe08ef7051c2844731828e141c34a830e8cdf0194033922489db122c21cc283016d10de11882331db10d0e243920485f7124c2a7416792ae1894034806300ce10dc36b816711f2264c4b18213074a0974398843882cf059c21b83430db21b5417d895708521bbc370806900c6019c280866f194230dc276808b1e76033c068830506f51cc63d187fa8cdf255c312814711863cec90d8966886f059c28d862500ca01a49168625217a059c17d851b12ae1bb4370862500d2018c90d8439086e259c246849109da076c2bd8731129625ac479896312e63f6c29985ef1e4225e2276c6250dc21bb44ab816705f6018c03484392436259c21b848d092210a408784ed0af607740458951265e0e9446c80ff116913b6398894b11b225ac47988b512e6084c07f866e85f7255c312806900c60bec27686dd10ca1e8c3fb92470872268448144ed8c4a255c17d84ed0ef6259c03480630daa1b5c3d0843918d626ec1d2897898d714cc635925e8f431fec3fb87a327ba491c9e8477ba4361fec3bd87a3242e491c46644ed85f6255c312806900c613b492389030f4221943fb843913430e9447947a18c4a1b5c36c834311f2051c4d044ed8a36255c312806500d2018c3cc87a10f461e7c40c87f90dba4f6c276921b08721b544b383431186264c635c3a512c5230e2998147124d0d0e032806900ce31b43088c6a85f7146c4ab862500ca01a474287990f421e7c40c87f909da486c49a89670a66251c36a886482cf230c0b383430c4a01940338d4b121e0ab4742922305f5352e6a58f3b8ff61fdc3d193d89a97255c37686e10c4a01a4031921b087210dc4b3848d0aea1cc448a88f327b61e7c923416792ae1bb4370862500ca01a40318d4b1e7610e421b848d092215e42ba81bf0e62252c46c89732466059a79dc6e10c4a01a403387f50ff61fdc43687a31d0a21949ee9247279e1c34306860f19413a16031806711d624ee90f893a9a97255c21486e10c4a018c03389670926486c3fa87fb0fee21b43d193dd27c64f5c38643438dde1bb41a181470a0e142434a8611061d0d0e4ab84290c4a01a403193df12ce0d0c4ce8865279618946a58864933b1b5436b899c9a97259c37686e1091a15d44ab84910c4a01a4031879f0fee10e44a5873127a61b5442f886d1a951cc61d287309a9725ac990897286871bb4370806500d2018c0338f3b091a15e41a1860d0c1e35140b68e6a86871bb43708f3b091a15e40ec86ef00c6019c38687130d1e1a2c1a182a51d0a0c3c9398d4b0cb634fa742c06500d20c143088e850cb639ba79dc6e11e764752939c6230dda1b840b6857908f2495c00e92729e770184032806900c6019c306860f0c92191c79d8d451cd6495c069813f002a02da9efc95708521b84312854b0926486c3fa87fb0fee21b43d193df27c21c349f1c60f00d2018c033860d0c8e3cec92e8d44a7c31894031806727af4f3c12d825d0536084c49d48c392ae1894461896724361fec3fb87a327ad4f7e31293dd90ca1b549e953db8db221929ecc62510ca1b644d053d78dde1b8431288650daa1b644d093d306621c4c388860f27ab1a3c18453d380c6019c485921f137526860318067123a487c474498385160dea461c9570dda1b8446185750aee035c0ed89a10852043c04589510206041444e495180d2018c0338cf70c22340a461c9570c4a26849e9873180d2018c398895109220e7c21b87f5101640dc4c1473189ae26d446189830d421cc49af53d392ae18940348063074a10e43fa87f71016131433b88649343255c37686e10c4a0194034806300ce23cc4b5821304ba1e843bc87f9086e12342bc81bf03b6059c46c496792ae1894034806300ce23f44d0821304ba1e843fc8439074a259a9e8c53311f14f3e34d86af0d520bfc48485e70d6d4f360ed931ca4bf4f344d0494b89ae25441d2894a9fb701a403180671fb6096c32d925ea7971fdc21b4957a79618cc4ab53cd8a66264a9e5d3cb0c4a019c031821304ba1e7482287a3057219e436e53cb8c6623ba96dc21125b54f1e19b9348a78b1794107862f1349482601592088e971d2c000800b23e54f063138598a76b1a4c2eb53b1a4e618729d5c69505c9421e843805ea737034c045533783de4cda9b1c7190e2117e602581128bd317c42f485f9183d4d561f28f68a68b2e5c0828a909b5b4ec46d653298bfa17ec5db51e997de0e945e751a18bbe17c42f78bb8a2a72edc2f38bb4a113) (ReplayFast.packedGroup 6 0x54461078af4aa1f0d049a4550d8d421ae2a82c3a52a09530ea61887aa1871a9486186f8aa171fb43ff55098d561c7426b95078bfe1b2a864c6a50a4e12ec86486f8a5ef1c7426b92f6a0e31a948384345862a0d1409f830aaa0b0e8c5c75503874a0e8c5c4449d894a127405b54c9a9923f42a80cc2d06a153fe0a3830aa187430c26a54f58c5e53d2a64c86b10d221cc4048813106a5322444c69d111152be28d94aea9fb1acca2854fb828e507aa7cc79b0f9553de86c8498a9eb084c90c54f38faa1cfaa78c51b0c6a1c52972d2e51295532e422883d0fa621541a894cb0cc953be4049060a9db1c5c90b94df0a8153ae0418724a9d320fc4c953198be64c62a73d2e3217153962498ec2a9c7040c9ecc85f20a2202c9ec546b82064ef2521c51f0a42290a12ec21328d6097242ec85d0cd5538642b866aa62f125498b54df8e2e1fec2459216a317006c8c553f3890615024d2c49b27e5178e2f189a4a5cb0ae42ee92e4a9bb051ca4c54db8a3a154aa6cc39507b149a61d2926927ca167aa6bc2990cd153560c691e3031d4c1e25b9306a8d30c54a3447cf8e5e1f3aa69c6350a36465aa66c29b29995346357870ea99f035c0f380b3095d53369608feb299718d418d87faa993418426a81270aa550c6a1886dca98f0a6433254c585362162960c29b2581530e40c84eaa98314843e454bf80920642a5ec39f256d52ee1638308a937526c28554b985361992a5bc02b005e130aa5ac51b27f54b4e08192d2a9670a6414e8ad2a963028c2a354af8c6a1c32a56c10311b549ee0e38354896712cc35d4fe59fca49eaa55c18d0322033c0445219a4321ebc15c86790ce6487295ec4b9257952a633c82b8a94f0a6412c54a5804622b2a51c2b70611528606b9068a93f049416f549d890612148cb549b8906151aa4cc31529160c2ca4bc1af03195256185830d00de0adaa49c06d00de0c32967c09b014a079c96742b7856a0adc018549183ce063aa47d12506f552361988378a91706340c880cf03cd486643a9218a913117ca43c0d30961521614d8350a9071b5c7f554818dc21c3aa3fc30928fb185434b478d82121e340e5547b8e360cc438854798a3a48a47e553878a4244349c3547783ae0dea429c63710a551d618d9473a7021beaa28c32d055e5142a38c20d0571510ea2182b8a8df49d4865546d8912409aa35cdf50f3951a60a39467855e0d041855465855e0d0418452ef84264ace97792b2a8c71b5ca245427906e1f2c1aa506b8a4241aa8b4c3bd22d13f7e34e8fdea7ab1c5ca0951978e2e509a389c3130e261c6c9ea4fdfa1963f7c435867d232d5186022808482cb070c0b2545fa5c62692a2ec4bb09d14ffe28f93fea63f411498f545b8d66161c34b5459897630025fbc5270a3e2fdaa2bc2331e21515602683b2a5df19cc97754538d320abc3568696a8a30494174544f8966432aa26c62f106d41a628c90689fc7040c263458f8b1e3f8aa25c3a30989512625c92b6a88f0e944b754458a4e2fd2a21c2ab0611510608193dca87f033c042543d8d061a142e8543b9a02134468453d586624f52a0cd419108550e629086f8a5a312dc9685437a5c60afaa1ac2af28671acc17254318fa64392a17c0b103bd50a6a148880a85b040c4e85425862a051ca12542ba08a202c9ec82bca853203c9af52d3a5a64d7aa13c6a90e191cc628983150e614cee1cb933aa77b4ef436e54258a0e508e34386f2a8431ebc15e541f86260abc196830aa83b04149ee541b838a449a991c5e126454f7633893dca833203c265541784222692a0ac7ad0f5e203c36e86770991504e1a086b10e2120ce2908832a823148497c53d5a7aa1c42a07c2af067e0c22a06c69d0d46307aa05d0190b3550268279060a80f1aac2ed5405838a07045295403a6aa1aeaa00c6f90ca6153a923d24715094ffe2908bf0a7fb071424a8558a7f71c5c90b49538046254a494c02312514fe614081b506954e169c28354a453206c91453d18c4e4f429fbc02d003a04429fac02b20dd4fce25180b6a7e306fc1a953ef8d321c7437950f1a1e21aea866c10321994fb61768c84a7d71c6c38653e98db2189c95f53e78db24afa9f2c80f1085418e860906321954f8e35785daa7c30b8c9efc1b301e205429eec6bb27b721ac3d3880923d94f6633f84c6a5a34b4426353d781ae12c2977d2ef0d791c4e1988712a7a717bc33253d18bde47829e7c86b0d79376641b885f10d641146ec86b6a79715fc2ef862725894f1e91984c6a787494c26447c98d461f229d9c9930cca4e9e11785ae9beb411415f46558cbe19546fa4ea39e863a8c2a68f46a6b7041408189dea6ab176443549cf820a040c4e7506d896e41b2417c819105d4d1e0d5837a8e271c6c38944f58d3213d2912c0b103cd1e9691287a520fd222644486ba8b5b0ef42d649058a420c7c0e28904a683041483053218bb6174c2ff9026a3e304140e291f120c14c4e25084d70ae941b608286a120d94bee25192eb875a118262ec2111b49315e62b8c490dee317296dc63725254a460d580b6a4fb08442f9901c9e43169c79052738daa20dc43590caa4bf0a7492c52478386284a919d2d1057d25260118948a45b101491647138c2e1c4a916c3f90ba9488e1fd921b8bb6180a90bc6a90e2147fe075811283cb06ac0f251ed898e)) (q (ReplayFast.packedGroup 6 0x23ec02b805500a6271436a8d950d3a22644348fd31112148437e8fb51e4a39246fb8271099e3c8406f81a50252046c0f89182911336544e2889910d6202434e8d77015e02ac2a3809d00a622244bd895f117235d408181e11bce131c0ac84b511b92226011805700aa014c7da8f251c9237dc7ea88891e4211d41e380df034a04a43f19023023936564e28d77015e02ac2a380531eae262445c8d75015602746ca4f5791f6014c29085511c9237dc09488c6938b35dc4c680ab013a014c4658d7503ce0bac7ab89c4886b18a421a4f63828e1a541854e9f8156015400f82ad28a254a26c2d37f2aad1c26347868d028e485418a870891bb237490a8916897b037c25e84d493733a7c71e48e78a26537237cc1470d370c5418544cd815e02ac3588547099a23ec37c869b0d661ad402b805500a6007c00a811109ba3c947248fb51bee04a479088c48d371a6c4c68977096e53244654861826643a2266c6b109991c4e38985048b230ab417b44cd91f61be434d84cd131a1644a9482ad1c621aee9c492e88b2313344bd851b0df21a6c346921511ba23ec055809d00aa007c00a8e310216078407f81c3280608c46c244cd8d76133447d85210df21a6c7e8886b0f4e202447389250db20ab483f886112ee40dc2c889b891cf1be447d8fd110d62024290897b0a361a3490a88e71ec641844bb4f63820a25da35dc8fb0df21ac435d85211c623d5e7e8886b101226b69af89768d771be4358898d12f6146c47d869b0d1a1aec43587a71c6226b490a9529271243024d6c8fb01560274029801f002a26b446e4f218b563c8237cc6b10df126f606181c9216e017a4d3c8fb134e02bc055854712e2007c00a88c7022213740818df68df323ec35689c5134e02bc055854712e2262402b80551eae3c947da86f9111a20249af88c68df31a6c37c85ab0d6626f27abc6ad09b9266e1f08fa692f723ec4cd85210a3e25ea718c8cb0a4222e24d6c10b03c2070c07f8d6a934f271429089889347015c02a8f0d09a23c524cfc05500a625fe349868b05c9253e2688866926f015c02a805312371accab6869305d123ee48d899f0422189c49b89a70bf623ec3208fdf135924de011894f1236015c0298015004215442ff899f043617cc1088e1f12fe3bba48dc8fb015e02b432789a3133e15fc10890b9108a1ebc83f8f4f123523ee49b8023129e23ec4d38e31134617ac4cf85510a36465c4d68023129e38c44d186a30c6e224496d831b00aa014c17582de912315fc313888d111e224441e884b0e5e4eca718c05700aa17fc2ea48fb926e38c44d188fb12ce26b247dc63711f617ec14c862b28dd24de49b8e3180aa015c2c193a4926f24dc14e809d015a0a9c4d185eb1ec6180c14e805700a6154428d9197135a18dc7ab897f1c613d8e02b80551ec63d542d58f06ab231734aa353138a2a4c4a895c467225542f60d090bcab1f049cac7548d8e36523297bc51525ed54662899518a79b1c849e64e1b817e386a7edc6331fb53a1605e8e84a42f1c5c90b55238a26548a5a3c6d5168d1f0e07491cc88b7066c3e1445988b61bb422c558f83323cca8f9c3eb0076017a433c12b22560f948118867001e000c8f9557f8e32143cabf4373809a0dcaac6c62510bd485e354870d0512485aac5d0352a791936357864d0e1d562608290c0ab0f14e42bc506781ae42ea823d067208e4302827c4b90202131c8279066ab0b0ddcac1c27d2515560619d8339016d42fe38c83390e1e09f485f557f8a6615e2a46c313291938ee0e285529b9f373c0948e3aaafb01240268188aaf718743d085daa92301b40359490aaf301ac038845eaaef1a3434780faaaeb020422e55738ed61cdaab8c5cb0d2d55be18b81db23ed55b635985d6aad702849125569835e0622a4ac03102865252ab3c521222d55561069554968f1b5c36c8b46aa9306bcaa481e6a60701b4037830e9f5b1b940c94f959f5a3e52796cf2d26063b329fad3f50499524604d80a52921383e0388e0eaacb15146369563837a0c2a7d6cfa90dee3eb2a91c1452a4555862a38508aabf09dc13e861c9e77010479d555d836a41ba7adcf2504663d6a707c38b006135d67078d93025635d2880c0070fd53cce06f811c9c1f04a40968e0e872f0e5c2134bf7a2020b925f9cbf717e614846034f319e620f84799472d8e5a0ae2aadcf4504663c4aaacc2850459555e18f8352aaab52143e6907eaaa73e2437b8f8caaa30504283554f8d663c0c34b553f806e017a3d2c20d0f494daea9f936b1d815536172954b81ea1a5aaa4c0a1013e0d2a781c2b11e05549602a80ad2a4944f6024913ca093412435e553f846e54fa781c2b30061388678184d11c41551e143822c9fab1a747ea552baa56522aaa2c1b90695266e4d6899b0a3a2632aa1cf4904663c5a526c69505c1290e5218a4d0a4e2912528ca512a831474525553fa6d63c02a9ec04d022154ee3569530aa73145c9f7553781da03bc34b5535820620caa99c0a30166079aa98c2b305c154be0d7834aaa5b08f411a8f00aa5706c40c655299236148448b5527a5c2432aa92c05301560d2c16f55238982141a2ecc5d910a9548624a84931711547e14e8858aa3b09f4387551b890e10329d6d3ad057154660a3850aaa2f3d147c0865b1f1954561098b14aa2715d42bd85372479) (q (ReplayFast.packedGroup 6 0x26c053829f047608f4038806b00c2005c037802700da0854af48ed31db2396476b8d2d1d9608b416682c708da0e1c1f380bb0b42385c76a83c5033e09b439555e9814e026c00b8027053e085475f55e7a352187aaf2c5dd26113afe11a823d04763afa9dac68f2769578e035806f19ee33cc1278cf8abc3151c287850aabbf05740e555dd815202942a355db80de01b4189830cabb317cc4db55a38d5e160cad153558bea08449aa90caab4317d4ad053d38c4e4f4aaebccdd07ca335aaeac0c723e9574e2809008aba3031c0628caeab9f44a42e954e18c4e0a74a7055cd809e41ce83983b4ab9708441068b0cab93084480e55c78cfa0ae2991c20d2645571634c8608a647084457e501d8c4e167c42287af29524072898d131122d433e8679322a5df18bc97755c383b615daae0c7dd0fad56fe22283b6ab7b113c90155bb818e47ca5e1c6270c522f0aadcc21314b52a960818aa4ab6f177c5f74a5181a2064a521ca4314a2295aadac6b305d156ce2c1861caa4f0844a9355858662537c9fd87fb06261c6cac2547f860e230ca3f5585ab0a5232ad8c6410c3956be36c8feaab5b124492c55ab86920492ad4c2e105ca06e4aa68124ab4f0cc41bb4115a40e0454282530586a218d498255a58c6a4b1aad1c6410ba1568610892b2ab3f19044b3559d8dae217aacdc4910cd5566631a8966ab07122cac155978c82465aa70d4e10b3d5656210877aab27122c24191faaac706dcab14f078d5e19042e94ec79d8e08cc1188edc9d8f3b1c11b8f06aae715340e65555818a098c04c55298dda1bbc0c754dd82c200f405e80770c6231323c6c0df03321e32a64c50f0a2e0542a01c04724ad4e2e1088ac69ca7180c9b28f609a4b4e2c7298d24a76710fc0229256a74b03ac0778506a0cf01bc1419066a71705846924a4d8d1a29329c4c19b01961d529c0c47b07ad4de638d95810e214da61d087e89a4b34940ad8d1c9ca7057c72953658bf617cc2f58c1ea6c318ac92c52e98072017a96dc22d059e07fa968c03500ed0476073811ca02b405410c525d81ce04da90ac317031d484e953824ca403120c280934aa2fb13948be51839be60f946f4517d89064d2a86fc199025626f285bd2a7207d426e35a8608a117099c3c54e0183363802843c3f307a13fa61c3846d07893f7e01a805e9fab18ac3138ae69f8b027c05984ac9a37019c0328d1a9573066455c90df02352ae60938cfa950f2ae44ed81c7150d3ed638e857a9eaf522c0d6818c9e4b12041c883d89e434b6c14e938095e309f488f8ff095df10849034acb8a1e14cc2834ac582064da2419c8330bf62bd2419caef15da177479086ad2612365456589e715e2071c081937326be20cc562880915ee20c438b94130a36154a790c5fd15b93ae635686cc9d6b189c5794e9f879e174274cc62725653926241842689eb18cc27a452b8a560262718c5cd081538760278e0e9c1310fc92e4de790622234909854e9b2b1c7426b86ca9b23139c72f4d77862a0c2c3448d718c663fa24e2c1ab00da035c84d49ad8356053a4d3c1851d6926360d7908a930b05cc0a8497b8b8247224bbc03701c2056c0618969826e55cc02f493785860b3ca6c49258b060f62490c06f04fe02da48bc46d070e0f0a489c0e1032e04da102c24d040a186a1b2c0f118d50d6e1b2835b0de51aee0d3917c8b2f480462644cd825a04ac6b8435f83e20d7c2cb8989099a22e42ee86bd10d61e9c9c490c11e9e245a266c4cd06be22e42cb80531aee13746e744cd86be22e42cb898903e2133402a805312260cdc17489370556261434f86ba92270bb42cbc35f117207c426688fb0aa21c5c28d8711271635dc4af8103122640e42cb93790a36071c965893092271b249b086c08b2f02ac04e9364899f4b44860435f86be146c0f885511e9e133c2cb89211fa221ac404935f1225165e7a784cf26e625c47e8892510d6040c3d3907f042225a2267c8c70b2e22921afc1f1259607c426788fb06be071c7a7890d26e624b21afc35f013a02ac0f384cf00ae007c00a898d06be027405581e712f607c4267897700a6382411a82ed0d92384a4c6c4d1025204446c8497b80ae01540298e0509a23a624bbd2cb1c3924963508de6899f008c0f888ad1e9e229415684cf0b2e231c4a585ff1182231446ec2111d1d165e36c8fd110d61e9c404907f116646fc81b85971181133e0f884dd1e9e229496593fb063622a4aaa88a086bf07c42a8835f118e3f447a7886b114a1e9c83f84dd00aa08c4792435f83e21334055809d00a6133c7c48e4902563ae40f3837106be1c42267c55109b90bde0618877006e421a0f8c1f105ee1ad426e42f79aee133c45c84cf2712133c4c4855112f626340f880af0156151c266855111f602ac04e82f70d920bac49881e7038e4de217bc0ab013a0154029801f1f8a1b0416f82e503c23a7ca28831b0d2a144ca9485070262490417b44cf9aee133c0f884cd134e02bc055854711f602742a8897b0a4223740f389450d82071c3649379020625da46ec8fb0aa21484055809d05d63f140f0851311ba1ed440589ac91bb015402982df05ca0c6c34a82af0a0e249409885909113119c84a44cf911223ea0f8c0af0156151c47d8d7703e2133a444c8c70d3b38c42a844cf80a6373c7188f8883e335dc05780ab0a8e) (ReplayFast.packedGroup 6 0x47d467f80ab014a30bc114960305aa048c9158cf28017150c68585bb1a1a17046808475001634240de81b100b5047e67d823719f20db41ae805b8e9633c2005cd0109a234342d08195023e1d943f3963b0792016c005800f212a09d4b194543813e02c411e8cfb19f20b341638ced0a863fdc67850ad99e608dcb1b8cf8926f341c49b93a319e124de0958ced19f6580405995e9126e342c0958ced19f61b24b1f8d01018606540dc8cfd04ea06cc6778065214a428485684df07b6100caf783c4ac7f0ff426f50ad8b4216ac8568d00a74724dc68593a319f524de49b8cfaabd358fc6834937846a33d449b95e8ac7f11d423584711a023414681963d87f2404a49bc12b19e233ec49b8d06ac7713441e34937926e4e8c6855639a17a33da9d1c0b3013e02c47fc8cf90cb634142029118926f027c05886591fee33e23a5c5431a16030c67e80b3185e1d2c679823719f233ecb1b8d0d274634042e08936ac6f027c8db53a3832a09d423a93a309a234240db8cef24b6019484a53a3a74631bc0339101801633dc1e485a1255d1d2e2a18d0b018602c40fa9351254a34042d085bb1a1a11d48fa922f19fd150e0618cfd032a02ac0528c2f22023434b11823b19e633ec0fa92a92c720b3c16185a10b8a340434b83e70e9634240db8cef24b6429c9568765204633fc3f3873b2456017c260800510b60f14682846d0a85588e11e8cf8a2034404b11527f846e33ca880c0c32c6e33bc0db8d0908ee49fc67e819501560294617823b19e633ec0fa874b25520b3c1618d010b8e1a5c07c922b19fe441c95691010e6958e605885cd25491d2e0618195013e02c41f384d108e61d2c13382a319f158de93f96391a0211d4b1b563981ce49fcb1b846b08e234146818391032a02cc9568cff07e6409ab1bc0e700ca065484a527f84de09d41348cf719fa33e493f823b19e549fe19f927ea76313f49d856358b9a3b52b19d5e319f958be13382752c5d58c6131826f2c5f33e468680d908fe44a216bc3e5018e119c4d08cef00ca58b42d085bb078a343485082d719fa09d40d090a4ac5b4aa4b018cf2ac5703548a0562988ca0e1420a56278c2e33dab12c0070235588e32c8cf8ac4302d405886f50dee3424b078546ac3f09e467c82872be138460d28009214a42cc3c4800d0449002600380091c214cfe1128761267d58761a787eb0efa1d4c1be82cd23fa457467682ef19de04ac84a90b501ba582ab0dc1992c355866b0c8cecaa9703ccaa5561b99da066cb0cc2d719f9585e32b8d0aac2b03646829613046233d405096171a025854116561781aa33c4095819900ce036468280b907ca219c26892e91a121cd439c87eb2c0e09bc67e918d1a19585601780a307b1584e23284671a063c94680561187f2341aaf0c1bd0e16185caf08548ac1f157c683560d85de582e0ac814eac13066c13387eaac0f019c13690a4a12f09941358cf9212e33dab02c47f0e16157c2a35603846233ecb00c2cd19e948ae1c7922aabff57a467d55fd81e20492afdc9a119dd57e632d8cf8abef0d7467d55f59ff657ce1b68cfaabe3196c68655ef870633faaf6c65b1a0957ae3308cf8abd30b3467655e5859a33eaaf1c2c719f5576632c8d0aab7f4abc67b52c9a48216422dbc5b7259155861fb8e4caaa30f841f28fa29d43153475052f18c5e18b457b4d259a4a4bc285ac0c32169344e6d182371b7d343e6878253049e344a687cd0f04a2385aaa1d35b148154b623080510a32043a9f6d3ed01fe040c53553ed93d204144e553858a2655426f5d3851bd610bc6825385886210ac681537b820628ba907c383241d4d4e24495910b9a00bc1ec530381be425247ac06711e9494e26e8cbaa1d702ec87551f18d324fb2897c04502253da60248f68a1f301340894f69871656fa5c8c6f717213b6634c82ed18893b5624483d89d8f01248974ebf801e0f0a72cce591dd208c478b4e59846a08ec7604db393b6040c5514da7aa5a550a2a2c5451b4e02da476d37b11da08cc6d94ddb81ee053a562cebf1d8d27261568ac493832e849a29060936f071c9c285529357006c01783b49333013487c4975863e56ba14fc5fb053d156624985588de301c4037806d061a0c4437886950a1525760829050924b12e408084c69067145c8ad429f853e20cc4db85df1382190472c429f9daa20cc14f80a9014a151c0548029124a26ac4e48ddb1332147c4db89750152026c0388029002e01bc8dd84af12ba0edc24983a51f49376e038806f00da369c28686ed0d2218826d3c0a9014a01c4036956090670a7c054802910660f6247fc6e30dca524247bc3ef07da376a47ac26d212923b611a823d1b4d20ce0548029053e409c2ee93091065233e9299060913f130ca2948339cb2227c14f8ed50152029404d807100d6009400b806d0bba3b641fc920503ce044422c818911da23fc47b88f51066233c24991f0913f3b54052809b03ce01ac0368017004a04440c480a70136227a76cc6ab0152029c038806f12961b2c37091a8913f0a940528025002e009c0898125116e0874af1889f1daf094c1288d9c9dab0a7c05480292bb2409ca8483d89d970c4c9814e5980e201bc9a94dc58d1e1a4c2e84d7d8c5649da6b7c1291b8934b62ee83e71ed10a7e14f95d8913f01bc6be8d871ade04ac44f429fabca))))) (q (q (q (ReplayFast.packedGroup 6 0xf8e4458d010f8233b4032819f01ba025c8598d0709a234243a9837d211a1dac8d682f322ba056422d834d229a33c2139c27f2c3e33dc6829621217903ee67e8131111634043e0801f004a002c2ee80fb050e0f8c231846704e602da1f1c7c1111604c42ee80fb050e173c2e285a119da067c0328d01012e03740168019003e00940058c2f0ea61d5404c837d0fce408c35d8d09091602dc13983e3078a0e1c68196390dea584c2a440fbaaee37142e8869101f549e623d8d0490ff173443f4fe1825633c2445c02d111611ec2448d051a1a341c7f083d507fa585a7f0c88b08f6341468384891a1a0f3c67d86572c01222e016902728fa33d44458cf91a0e0ff47f0488b8056002c445827924f151f611a916fabea342a445c7c119da025c016888b04f209ec13b8cf519fa33dc0d2806722de42940638d052c22409a3b0c761266d222e3e08ced012e0374016801f004a002c61780b710de02e406a8d0519e204ac0cc811b212a408c03280010e7633bc02f80f701f20f6c1f7888b1a1549e69d88d0d0b9a08b28b7c78922de4cda7f0c23d1a152ae61b690af1a0d173e00f8025001602e406380b708fe34122e3c5c70b9e1a5a139cd0501b2588a04bcab91a1a3f846808273012e0374012800b185e0acc93c85a10b76190432184171a1603d42608ced0a92342435d887d0eca340c3f386172c7633dc1f1947d1a0949e61398261212f00ac1164ab984ea2ae467e4fe184e658cc139802d04ea58d46864ab9abc609ca4c6c87d19d9105e2e2957084e733d41358cf704e233f455c8305131a09cc686800b082e342438595e10982152220bccf504d633dc1398d0d0c2e340c1388cfd15720c1467782ef131a007c84b8d05012e03742738fe10ee21fc420c8417070e49e4b0acd01240a341a55cccf504e233f41358cf7005640fa4c6c01f19ea425c682826b19ee099467c827119fa09cc686809104c203740058c2f09163424b0a9619131a0d2c1598cf1069a0d7430a854d2a9a0b6c55c8cecac3309cc68684851a0612246808387091634241358cf704e233f404b80dd05de0c1467784e71fc21dc43f88418ac2b09cc3238d0ca12f09cc686800b08fe425aa3ed63104d633d2383c70728f9584e260954eabf700bc76a83d52bf63432b01c1a703525862afdd6172beb0ff468355f387f6461aadfc60326ca342a99fc27309a216ac99f53b188d611d42388d051a02340c038886ea36333e4143823d1a1616ec952927e801f0694063812b276257cc39a87390fba1d6c08d8007001e46c468693531a02119c42d96070b4256faaf9c0c7185e47cc67f838f00be0f6c1f283ef1a02342c2e083d4a76306940638001000a000c01c811b19e61d943af92a90fce168442d8d010b9a34348d8c46b04ea42926d0ccfd034a33b40d095fa85bb002c09242d780e2120c6d08d0d236233c46808cff07b612340058c2f08120b5c2d085ab19ea4aa413c912912a233cc02892af045a33dc015802f2c2a4ec416e8cec85af0e0c23380c723ea0f1409587e719f633b416b89a119ea0b24677827319fa01949c451b1891a002c06a84070ac657cc0f34da19a0233fc246827d08123684afa8cf09b43119c0638c2f1b4216848fa812b19da014c87e8019005a03d42d8954e9b4300ec1c18467018e185c8c68cf719fa019c0cd826d214a423439c91f3025633b4b1690fd19ea03746d051058b723c9285dc27d217524de49b81a9033a33f467895f7236124de1f280c708ea09bc03380990eaa408c3f38937220a16ac67a962d19da134475f86baa20b019c1378475126e031c3a987290eaa1f9c1f2963b19da58b46d58cf4926f031c3aa87e707ca002c2d0963b19da04943e0d603241233ca3a8c5a10ea233d413c82a70c060bac67d47518b42119c063800b0b563434245827d1fe2463437a8cfd0f821f8405b8cf700da07bc3a88cee8f8309c40298ced034a33ec61b937519e20d3409583290f8244143af9625013121fe32c8d0c8b7f1ca499b400b801633d4b098d070b7e34040058cf507fa08d468545bf8b7e34140058cf5032a02cc058846710fe33b40dc81b3037606b467e8cef1a1233c413880650a9a032c85280990fd6428488287fd07ca1264b1b8d07126e3434b1f85a10b4e193c68586f5080633fc6f596398c2e58e2b1fc3c5046a0e0c685840319fd24de2df8d0507ca002c67a887f19da06b467880cb08ce06cc6778065032a06e467e8271214a1ce485089370b56017c00283c4ac6f002c67a96139a0e08d467d9601a2fe342aaf7c3dd234921fe2df8d0508ce002c67a819510fe33c406595ef09a234240de81b719fa33bc92d827100ca04ac84a55ef8b7e341443f8cf12bd3032c233886690ff16fc6828467001633d40d581b1035e33bc6848cfd018e134443f53a388e6340423b846f1a1a340c1c88e4ca15b08cc67a4ff7880a341a3a5c23319f116fe0058cf5016208cc8ee8cf88a8708d467a411f87f24e0202dc5c10459002eaff80b1001624dc095805d1a1a33c485681ab036207d4952925b1a1256442d08d010d76134423987650fce0f1a005c1950162002c95292af19e642b467b82372c063434033826f19f233b467d811f058e472c3a58d0519e2584c06381ab24b64252005c5431a1616842dd85c10b7e34346808475001633b40d68cf10186) (ReplayFast.packedGroup 6 0x33ec007c2cd058e0b3c1618ced001e33f20f2cd0b19f6341c202917e82770a1c2dd932a826b0e24ab04121895a1454258411980120b7207dc0c319e2031467c80c71a0a002c55c8cfa812f067494f401381b242ea008c0110026474467c401180b2002c008827d227501660048027002e00a4038829f1a06342c2368d010b720fec9ab401380aa42b2008ccf9046646c467a4009985e222c68080fb19de03dc07c800908ea11cc23684671a1a34246818d050c261a5c382960f18d9002607d8cef0f8233b404b80dd003e009400580091a12004400980591a1a04ec24580b702323414938914319e233e40958dde82330164686811919ea0024684801f004a048467895830e95048600980091a1204d4008888b1a021f044338cec80b300246848013026a004407d8cef111634043e08ced003e0ca467c91431a0a01644338cf080b3004c0048d09065233e400887c119da046467a8135012e222c68085ab07c5004e008811919ea222c68087c119da025c02c80131a1a16ac7088cfd04f61d2a02cc011023233d44458d010f8233b406e808f018a33e413e82770242343467b87630b5616fa009c0110f8233b404b80dd05120a0c67e8cf7034a44ca008c11919ea0024684888b1a02002c6838011018e031409a8d0519f202d42af827d04ee15046868cf70b564cdc9d085ce80231f046768d07023233d40048d0901f633bc00f8025002206640d28cf119fa158c009823319f24a2c1b095328027158c05080b52052402419c814503c900464458d010f8233b404b80dd0022343409d908d212a087c1df811919ea037411180590025087e3e08ced012e037484a90a50f12428408c8cf511160b5c6804011843e046467a80091a1203ec677888b1a02025c00f85ab0d76429485087890466089467c801122860f141f28d048d77222c680811919ea16ac31a80091a1203ec677801f004a002c033806905fe33dc68184830a0202dc3c9861927c5087e10f8cf906530464856421f823233d44458d01012e09f413b8d0d19ee16ac03381ef843e4cda08cc0091a12046413f8cf700ce025c13c8cf9018a1f04676828519fa06943aa87f10b9e1d4c1be80b5001607bc678834f034a152437a83288b9f03ec677888b1a02139428088831a0507be08c827f19ee019c04b827919f203143e08ced050a33f40d287550fe202d40048d0901f633bc4458d011a0e158c3b090091a0613944414119823207bc4458d010f8233b406e83e5212e16841e387e320464cd4b19411983de002468480fb19de222c68087c119da025c0158d070d7604640958cf10ac61d8468185cf110d1aee3e08ced03de00246848135012e037435d9095034a58ca3c3c48b0e1640a23b0c4832ba51aee4458d0107ca002468480fb19de00b400580690002340c02f84830a02109c39e8541085220142a5849883df0024684813501f633bc3e08ced012e037400f802500163414812847d19e206640958d070abe15042808d0300d2425209ac01f004a002c05c80c7016e11f46824009801233d40f782850f8233b40d3888b1a02134407d8cef01f203dc04b80dd185e04d4859806700d233dc681861905b21a5a09ac02b026907be0048cf5005607bc0628cf904f204d609a85cf8b4208b20f7ccfd03de222c68080dd0f8233b40d384d101f633bc07b8097216604ec68682e30d621bdc4c741ef9116340406e87c119da1aec3b287e70ebe002467a81a709a2025c0f790b32c0e44020f7c0fb19de03e461780c519f209e496d85a1026900261198cf9111634040f78d0d0b56173c3e08ced034e134404b80dd026a002485945cf911634043e08ced01ba09dc67b87610d750f8e7088cfd19f60d747fd41ef846633e43e08ced034e222c68084d1012e037413e85cf216604ee033806919ee185c68140fb81f633d43a5813b1a1a1f04676819f00ca222c680809701ba007c012800b04fa173c0f780b701aa03646788d05025622220f7c13b1a1a1f04676819f00ca222c680809708c61214245847f0eaa340c6848d050fce0e1c26883e5078504ee09d8cf9018a21f209dc3e3016a222c68080fb19ea1f04676819f01ba002c13b827b19ee33f40f782f3267e36ac43e8d091a0e1e1c063876b1a0a3adc09d487d9116340423a87c119da067c04b80650eaa1f9c3a9872901f633d42d580dd05ae42521f1c88b1a0211d407d8cf50b561f04676819f00ca025c06e81350ea61d5484a87290fce0b5e112801100ba0f1209ac88b1a021f0467680dd003e009400580b9018e02dc682847d08f2342443e8d0281f700ac07d8135018a353c67c4135826a0b5c13f828504f233dc67e83e319f10b5e07d909684e711f42af8540826b222c680801f004a002c23a847308ce34346848d05050e44ec8d840fbabc61f04098957701f6031c0628d0519f209e48e582b305c60db40618cf081f7168467e80fb1a1616ec4458d011a1a11d43e081312aee33b40cf8065012e037400f802500161d4c3aa90b306fa1f9c2688d091a0e09cc09a8cf92276341415982e30d92447426f8d0308060b5a09ac7c119da33f407d8d0b0b7634344458d0108ea067c04b80650ea60df4139802b07c633dc09a82ef049904d64458d010f8233b4032819f01ba025c8598d0709a234243a9837d211a1dac22d8327026a33c41a681592299)) (q (ReplayFast.packedGroup 6 0xc5c91d47518d5a1d2e4d082e2899704149b884ca8e53095c8a882b88d7712dc1d284c48b9f10848dd45bf8dc61b8422b845f0a87034c04243fb8dae3f921f1c6930d160b8219cc46903521faa16ec289251d0b5e0878e2885ab03ac4c242cf862e0dea13fc469018210b427381370ee2424c3f887450826001403c426b84d63cbc1298edc84d709541288ed0844b1b8c7d64223836a55a210fc0cb238907d68d091528233012470740fb8c9e12143104059801e000a005c06b062a002a008c0c3129d003e0689280801b10fc045400b81065252004c41d000f18cc8fd40038006001c67a826504e233e467e8cfb06ba0a82003c00719e2000c007809b0016578c67e82672c5e088c67c4007801e035467c800304ce33f413295e319e9000e00180091a02003c051800719ea003423584651a1a340c1c88235230a342a006c00f1a0a03643a54007801e001c679822500123404234846b1a1234342e68058800f003c05080091a024d4468581f5045a001c43f8cf88013119c23a84731a0a34340088d08800f003c050800b01b24ec46828d0d08ce17346804003800633d4af1800680070464676800f017208cc1188cf919e6036406a8d0519e204ac0cc800d0fd61cd400480032129003608c8ced001e03546788199025609aa004c00f0172028c8f9805f19fe0f94b0a400799fa003c04e8009001a33d410f806700d233dc68181fd000e33fc70e8cf301f6089668280d9044903ee004806719ee07f40348d03001e027470e8cf301f6089611b8cf88277158c3b04007843e001c000811919da069400780b9027633e406c80d51a0a33c41f5812b2556017a09dc21f00ca33bc0338cf7000e046467681a5001e0024005813b24e233c4095834f023643843b1815906fa0ce209dc23d1a1604ec957421f823233b40d2800f017202843f590a50efa42843af822501f6087c67c8cff047a08dc6858cf326a24a9468085a10651089608c8ced034a003c05c80090016341493880d919e233e4853834f08b633bcb0690b4843f003c04e809b001230bc07d8cf919f60b0c167927f03ea48aa07dc00f01aa087a006c11919da33f40d2800f0172028c07d8231046a08cc6798d0b19f20364682826b0fd6429484a87350f12000c00691f300be089467f83e50b424724680426b801e0364682811919da02e4033800719ee046c6a5902319fe1cec8f940fb823233b4007812b19e203543a5405b8abe3ff2007c05b215a016c07d82871a1a003caf641efa1420ca2007c05b001e08f47fb8d0a801f03ec1438d0d00b6576407d827f19ee0a1467e800f19e233ec8a58d0683cb10a420a40fb81f634140f2823d00b503ee02d828b01f657ac68540fb80b603ec09dc5bb2be103ee02d828b001657e411682d72655016e67c80fb1a1604ec16e8d0503de33d413c85c100b507be16e8d0519f204ec02b800b07f607bc23584651a1a340c13e8071016d07be2a183e319ee09ac03382dd1a0a031c67c82d503dd150e67d8cf9235636821fdd12319f10b761fd8cf8827703ec0f291231a020b540058d050b7e340c09d8cf700de1f848948cf50d76014c67682dd110e09c42a142dd8332069416e413b9a020b5468285bf1a0644743f2872902764cdc67a413b848216fc89180fb1a16002c4a8813b0c4516fe6808d0508ce031c891800b00e244a467a85cf0d7633dc153913504f6343467e8da10b7d1aee00593750fc1173e891800b00e244a467a8d0105aa173c686962708ce031c67d835d19fa3684b038789266d173e23380c719f60db41ae8cf119fa066c9408cf70b7f581c3c48daa8a8757dc67e421f843e33c21fdc0fb03c90fc61f8873485bb0fec67e42d585aa33d42d080fb1a1646dc68685ab1a02181407d916e85ab168407d8d0b04f20b5468291cb0c0a56fc202905a85ab168407d8d0b255e33dc00591b71a1a09e499582d51a0224dc3a88d0881f703ec2d085be85ab09e402d927881f703ec02a854281f70a7c004800b185e0b5411a823b0b7e33d46798cfb225209e40fa82cf058e118c16180fb245633fc1f685cf1a0247d416e8ff919e1173e67f8cfd1a1a121c240847b079e342438a84591bd62e422e5c1ff04590b5614f800b04fa02dc16a85bf846a08ec67a92a919e50b56005829f002634142428d030912340488e87e70e7a122c68483ef018e09f411a8cf50b960b54af2805f19da33ec7fc8fe085ab00246178003007600e467f8cf303ea48ac16a898c87f70d8467843e3a50233e219cc3e3029d0ca623383dd22d50b5e68684851a06122c6848069018e118c0fa81fd19e633dc13196030ea61e5c122405b85ae122468696172bf6016a16bc2d700164caa02cc00b090e016413c82d7265501662438cf907b200bcaa395f0801f33ec1948cf904f209b403382dd2c36030c02a800b059a003c6768d0500b231bc47a925b00da450c437943a80b3036413c800b08c64ec489480591a190ca6136806705ba586c06180550012002c11e823719f6342c67982cd2c3a07d46768463065216fc02f833919fe013c1fd45bf88c601540048033007633fc1fdce0f12f6340c2368d0086530d3c39a83290f7a0f8e17791fc86730f6c1f093a31a0234242e091988653002400587350e761ef43c1915d216a582c67742dd825657fa16bc0d519e20364111cd05043f) (q (ReplayFast.packedGroup 6 0x1b494854778dc2186a994c5f32651517e03a8002a8b7093c6975447886201041ee8383065257041d443118a020c4268fc06300d2347aa22c4fd09060e5a188c789062241baa1dc75d0fb20ea286cc465085a126486c807aa17b019c03180691a89428e1c187bf88ea428a3b5c1a1217a0bcc3df876b0271393e72785408c9b1c643264f938d2e130626084bf006139567c6865b1e89116e034845a9c9f152438c870e9c17198432b8f5e8cb319647a14e059e92196c7c94e018c52124c3338635232e146c17d42dd8e324d8c2bb82dd0ae937f66fe8197033e38126fece4f1bf937ee6fd819f0332069472a4dfb9bf6065c0d08e0a9bf738046fd488b820a4ef2188c88b062113b603784eca237019488d4ddb836a0c0c6ed51b781b246daa1cc09f016612c2a1bd445182d50be28f851d17495096198941986260c229fac213202d3b5e76b80029f833f0432c8f58a7e7143c2988508a77f4efc0c453eb85423d0a9dfd35902ad44fe027913ea763019c13190a4a75b03642584d4380ce018c6a153ab8e360cc416747e9874a50643f453a98d1e1a4c2e953a388ba348422b53a1a7422f2c3188b10a74318bc3168af4a72f2cb45dc82111ada1794a2f53838c4e4d429bfc2110be6353a9bbc6b10a664d8a9b8c421000d4d6e324861ca6af34142ed53518be63872827c1c3209d4cfe0818a3ea66f19048fd4aa581822a92976d35b2a8603fc5534dc3a5da1f2a32ac6551b7a194c6e14b318c4e18a459853358ec60a148b7533394fa041459f5165809e4592990c883020a28da552c42d08ca427a51fd37111b527764ee80ff1549277651f810513b938d671f8e190b2a38d2989c1c52aad4c0607f88890cfe414297dcd97047a3622709cd970252384a970c6931d154b4673182331cb94b0618f8f2089970e8c26552ab820a03fc4fe42718c4e28ba136c27104da3bf2954c4bb0a4e134a951cbf3182145fe0cb917ea53f18aca5c4ff78b063fda94ec62d288d0b7606b82dc929f0acc4a74977832e25da947c1bd2c094a26239963aa4ff1a94a1c5279862e51da2fac5f52a4d49d60339554a38706c48e1527184664a72936c46d260149a62159628a1671c84859525b88ce57ba89ac0d9226948ee0d690ae9e0f160c78341fb83f648ba7efc0bb1fbd382623c8e089227056c489492180aa2482244c515091148ae38e93128c971c643254c6d82d631b268dc0631a35055e0d98156a447034cade521fa446182268bc3dd1a2d483e2419564a3fb0c54a4a51f3856655328e8c62b25814716355932088b7032422d51b18c5a49a28d6c62f243d0976317825ca3570ac4a2d51a18a265092244c721266501fe03f92fa87a3404c1e8845c8873186c31084890871461606793a88f8314043e05059809641628bfc0bd2bbd04760cf811ca2e709449684363860a027c05093f486b30d641b186f2a2df1a349d54f1baaa23c6a8b5d39d1ee545760e29396a2b715fc35d85df27ca1fa28a9c5212705454614e89b6a29b0a74a13514b906e125441892c7295e153a8a3c6950d1a51ec27f896aa2871e043af8876a27318dc96343778e360dda2f0c5e10c5e1ae2899c40f22e61032891c5ff26151e560d8879492f718a44bd511d85d65612880c63711221f22876c337059d1ea6352831f21c64dfc3d450e18a2a456a85dc133298542d693a86b6a167145cae150ad8c56217a16ec47f05b9429e2999196a12f18aca53509584263a3a844c59b25c63b2283dc53b0c8e4faa4c2c29913093fde3208fe18f42188a7d6c6b105c256ac172411588420454260810d009a01147ed4f2f8c42186c141864e9e5705fc1b481e29de315c48764d0f809a0ed2685cd0b1a1e3442768c0d503cd081e12582069d930ab415e4eb7a86e264a74ac211286e42e2745c2e305ca0a142e54e899d2e04ac71146ff8c6e1bfa1bbc3770e2138ae198837728f538761088dea9c2b1c6c18995a69bd7219436e88410f5e37aa708c62f04264ac26f5d5c70b35377e2e7869115dd226697088989b670f8c2e946fd863e1bf22cbcda51d2634c470f8ef11dea10b42cb46ffa0f61bfa6d5c40509513686a9684269aa706640e54977825a25da540c0ff02062a026a7c2ad2759192e35785370c961c321bbc71b06f20ddcac1870e82ab053c0aa81b70a09343602693f70769342e0398d0f1c2a09547154d09818200d489c911c9a0f01cc1288f2c9a0b0e548134d038036451a680c0a1285d33fe6d9810501fe28f267ec0cf011533ee024919c99f31c849934cf788f2109a67ac46f24d933ce05992a299e3063c022818c99df012c023819099db217c33a859898df03ac0a84c6d81d606ac0a84c1d808a021a274c553105e13a22f4cbf3183907d62f481f4985f14d49c24b918c664dda55cc02f049a0a0c712498f931e08dc1188e94931f3a2c1198e888e57483c23a872a931b0c144ab49858be618ac31b9089278925ee249866292a3254479582311df5254611a823b1d91253ea0f89c3065a03c495782e88fd30e943f449378c4e568247ac6292979222e9df83089113040482a4883820603fc54e487f961e124c57a487d80e2120c944426b84d6354c698824f1a9121be25081e890cf38e40948dcc8fcb189c60b47c1836e4fca3dec1b720dd1e2615792368ec71a3434a82e28ec3551c30e47558e42) (ReplayFast.packedGroup 6 0x2e34313884e914b2ea45c98bab2a064f2a450cb9b109e2e6244dc62903ea2edc5da884f8d3e1c1a3e7c42b2b491c1e02b86b88a770a0429d86e70d62484a31fcfaf1f42139c73d453b85020ebc126820504061c2c32087070d3207d43008cd918e233a466784e71752540c5c944b3862a3d8ca8c41efaabe435202bc6d500ae19e45ce8ba525a6289a0f6c48b0a8d015e3e7853b0a66146c0f781ed0db6015c25987fb0c8218fc5a98a8b172e2e5456f8b991c76177c10992b1106118fe0f784b30ff6190402b863e8ef7215494f463f8cf219dc3bd863f1525015e29d946900ad1f3e0f793d500ad18fe31f8a668ef7041496a463f8cf22a443e78e8e89b32e6ca828bb683df1dec26c853b0daa226c2d086af0b0619045c88ce7075e12a46668cdb08d612cc3878cc50dc209d48fd863f2026213c0f78cd4913707d43008ce2909b143c29986910d161414309869c8ef714ec38c85332826015a398c77b234218443984813842628823e7c21315211d1e34b8713802a455234ec5332441164628891608aaf43943e7929e8a771b5c33c8b9f17264b4c50f44b38682015a0f6c01500ae19b436d86d70e360c4c19895db03da12cc29985390a6e16445d686b10e1e18d43208649175602dc2f390b503ba260a259c6d70a7616445d68ba703da146c02b866d0aae1a3c345870512d61f0430d84b30c6654822abc6d70a7616445d681ed00ae0cc4189871b0cda1b6c38786350c82122c5d585e7216a0a2c804837a8a7707b402b853b0d3a0bac2ab469d802a0cc4aed8e2b1c2a5234347928b049250922abc0570662155c38d84e119c618047f9936e8b23005402b83312bb644722abc0570662155c38d86af26dd155e0fa85dd09b6252a1afc5eb0be62ed2121c105151107b602b871b282502b6a3d868d0a1e1c4a055c533259502763209324812b14cc38c857680af1b6433c89f9164e4b4c59240558dae3f9a01fc03f04a607b403b87470485014eaa581248047160c31187a1280d005600a809505d6008c00a905b0129008e01180151262015c456402187060e9a00fd023225500561af80950e42152c056809d00aa014c00a802110260a8c10a801f1142226c14c820d03b60b3c70b898f06360cb4722884d1149007e40980ab003e155c08189708aaf007c46b80fd00aa008400a8215015a02741518ac50bba0254390831703b60b3c0c6831b065a04c42ab90490b21007e0108015042a02b404e82a3003e04444b2869c81570254055801f2992145ca0f88e311a2235c2fd88ae917308549b54813a2e2056440980ad013a0a8c029801f002a241c4d982991c2e042c45c88c690270154056809d05462b142ee881325de0834029801f002a0a6470b810b118222e6094869c902724dc480469d80aa36641198d9c83e3135c82d40afa7ca4f0202bc9490046253404a809d00ae014c00f801502220d7c4968dcf0206076c8a78940812b02540f890db22e202ba2a8ce2f1b7d02be057823326ea1542057c0af015a01549c78ec51ff608dc782455180aa3b6c1188f0483e30154056809d054e45c456240af9026529445c831b03e223ec0578d9483e31544a5a869c815f0254a52881311720c6c46081f10bba1b2436285ff26ea2314313829d0afe02bc465870f0c6a199442a883d217122e61af94a5102622e446081f100ae01540299509118a22ec9ba829d1e42388446582311e9e4cb4971899291f71ab440948bba94a204c26b9375125207c4a5288132a12231479088cb053a23043138533290622ea34ec69d11f522ce18a8f96912f1394213481385da0252396c6ad1b291b062c1956c811f023c02f458f8e3253421a9c57f2996166a057c0af015a1bd431b864f1ebd041e2c792b6812b1b0445986c112721cb40f8893d06be041c08283db00aa014c2a588c711721a847e884b710ea1f4c409851b12be02544d18e22812b017c39d8783112e254c04a81cb128a0d4a4afc0c3018a43c24a9c05f0e761ce43c1929b06a621a60ce81ca90273f4443a87d310d2204c350854b09aa25141a98351033203248a181ca928b01540298f9a927b4f7439688c70d831cb402b8053003e005449e81111b9e38a436085632882262408189419ae637242688dd0927b07c402a8053003e005449e81111c5206fc4af82df1fa20c6c868493d8e5a25c249cc939125a03f4396895327ba252249cc05300aa0b7c18d81bf03e21cb44a98023247e2532496c0531c525292396c05500a645bc4cf94532a4a400449894a503e21ab4029805505ca0aac16f831b015a0274153892d053a0824716812b0e5924c626b835e83e302b404e801500420a9c10d81f1125b01549b5492980aa3d6a486c39d1153123481e41f1927222a449e857f03e225149c890b9108a1ebc83f8f4f121922a649488a9128254241af48a983e22514454893d00ae01542c1864127c522a6498869f0bce1adc435880911524d7c49641f183e20bb437a8929015e02b402b805500a6542426b893d0c9e1a8c31b89311f72392c79384d10b4e440449c54af8afe177c2cc41f18dea07c283cc04d297d0c1e34b8307242538ae1898331292638aa4cdd07913363ecaa53c61b0c420a0c90954159da61b2476d53c3a82a0aec33c867f27855256216885080233e3c7bc84731ef23ac47c280111c7d51f6372818ca523)))) (q (q (ReplayFast.packedGroup 6 0x1226440880f14fe04148308b5486bf041c089835f00463f5429d84891592015c9fa44898912041c1af81131faa008c29d858d0a3617cc02b8837106221542be831b0ff618d4a62866515ca0d3c2a9458da7f60c6c2bec29d2b5d14ee7ea805716b22b9ca668881091a203c5d09249206d13d621085088913041c011811306be12242f986a90a664d8c18d805709ea2d546be8ae089eb189c8538057096e18d4963890d256d1226354853326c60c6c5ac8a2115ce0a6c1a889c90f950cee2498629222d054e0a98508822723140898b9685e30a747004113971618a402b8ba128522882083c35f0046015c089833b09122e6c31381072596146c2998bb3174612dc41b92b710620e74454854e820f189c5cd805716b613d45d9883710be20c440581070a362e8c2a7890d206d041e5cd86b115d62e8c08386a71772190438a831b1159041e3588057115a189c42f880b206e12dc36e87a306361c5431a94c5020e16541788fc889eb00542998b5b0c4e255402b88370f961ac434e936306360a241a4849d27e255fa083c1070b1a164c34044898bc2044a19dc11300ae0cec9e88b9a8677044c2f0862700ae2e3c42f880b0d762e8a089cfd5176e015c08942fb802a14443548533242e4fec244833b26f21274a4e93f3279a054a15ec3a50c4e25bc418885505f6534c4bd425989263e8a089d1bf174104062c1957a8047008c5928b970c4e015c9fa8ade80ab0c5c28c84f48047008c12c85e700aa2b8c50f82ad0206084c15e87ab10821e7c4c98bab2172425c2be82410c6656c202ac02300aa044c12c85e71faa12e42f787070f9e1d5429d904f124a04045728811055a084ca1047cf802a40e480086a9062e4bfc1cc4707a00240e435486990e0e043c3aa92cb0a72158c71480530b0618123aac9e513a2204c08292d71d911c1e19b87548bdf015417581128bcf28849b98ba084b33f545948ac30c6627e408182131d2a0afc75b857d0f562cac14c879f0c820964120861c8a77015c4e8810320a9044e08982f5918a2e5a089c11305ea17cc29d42f58be62ca2089c05500460d7c17a8ba916ae2b8c109862700ae531443286350c66044a17ac4b905ea3f5402b86dd0f5e35b22cdc633266d0bd67ea805716b22b9c38394c510f6104431a87b10ff60c6c17a82410c66187a1afc05727062ca202ac055011b02345cb41138f3e21043138fc90b3609042be861c811b24dc5cd40558046044c02a85e11759015601181130c4e12e4011811306be18cc02b86b10dba1eec04685e11772160c99b86410c3a104412080550a361c5418d82f48bc3015c9e8408d8b4202349cb435f80ae4f44596411397522ca41af8bb51faa00543199337083a104432085830c3a1ac425c80570226015482a9463026204cc28d80fd073a2a4404e87150a321b941a49267294206321afcbb700ae179c34f8fd50d71023602b90ce8047008c04685e111a223043148023011a17841af83a50bde2eaca578843101e1aec5cf45ef91760d7e3148023011a17840988ba900ae21ec7f294631032146c906919706be1f3a2f0c6a90d32565c2c18957036e48dc34b408d8bc20232089c6410b0621ec7f288190a36483404e841128ed02360fa884f03ea18a4450862911360e9402b88af28922eaa011c08d0d0e1a34348869502261c5c2f788a52b2e19047fb8023072a121c8e248c1972e18a446041138226178630485e091974a749e745e1ab463c1c7f78ff68227015c0fa85e103ea18a408988a08bdf1a341cb94452371044e0468629096a226c1d28057256d023604686ed0bde22942c193371fde044a452c8a51716231631388c0914b18a44528b971183015c9a848a5914a0e9431488c1175652bc421880f206e2e7a460c8a511770e943149462914b2ca429dcba9267e28821ccc33706ed023602b853b08223fbc2f786990e2e52742138399022602345c48b23170e2e2c5c684b90c4e177c2bf8add0e0e2d4445286f3062e2a24109810521111c1ea6294d300a9044e34c86a90d2e1904a0382d10ff50236314949d084e0e6400e802f0e2e1a64383811317262c945cb8b990bbe2b7c046860d0ff60c6c456896716a522b602b8d7c811b2b7c5cb80570c3a1bcc31a94c516a60c5c545808d043a01d40998d18822718a402b811317522eaca819019295d044e08983a50c5222b2089c629293a109c00e802d0e2e1a6457388c516b2044c452c60d12cd044e57386f3062e2a449a28113011a517a383d49d084e00bc30b903f0ff517be29d8fef114a2e3c5c585ef0c4e1c1c34f88bb1719229629d8fef114a22ee30495a2914b015c45281f50c52015c45d862911360e94a31453b8a76230446588d195ba2e345c5862b11ad232e4608057114a18a446088cb11a22b7c5cc88d780ae219442093c491a318a41d28057289122b61af88ac919718a45cb84b900ae22044078fe31441231e3029038918b0d7c02b94cd106e2154440880f09724a7c31a91970a362e8402a842b206d23062c186410c4517865c78b8b171a1a7c31386b88a7714ec2f086990d521fec9538649049922be02b93ca8bc314ec4608057115e2e3c56e8b8b171a1a7c2f048af8a7622bc460c6af0c82520499b48af8c52015c0fa889b115e22ee5cd8b990d3e1ae2457c3a5115b015c9e5901b04262ba2427cb8f1716) (ReplayFast.packedGroup 6 0x28b667683eb07da3efa513cb8f09262eca511c9a105bd279624a8491145926165108a27144626144f24d099a1216942d38f7a9a133c342d18f189a0f3c341f28f1099f703ec30e42838506093230fc61d0c3e01c43894ced9f560fbc7d14ce799ce08c41198eda99cf3c1411b8ec499c71734941455199c608cc2a84ce39b5e04a47134cdb9dc20f94771478b817a1e2a66ccec11a6a094c77e4ccd9e7e0f8479e4cc5871236b22dec5bd1a0931c605080b103c12ee688981e0976f00dc01a8002976b030c0e7499b9a5a266a5d8c0d923c92eb68b5939d27192c9e5938fc71eba196c7df4bab80d601c422c4ba981ae12ba5d3c52116b5166643288410746166433d92b68fd3177c2bf87e8974b0d049bb4ba38d621a725cfc4931f992e76435886d107a33b204ac50f01292e6e36c86b895a7070c5694b9987fa100c79f95d51e792b3e14c8ace95034cbc6c549cf939e2a045074b2d9a021d52378cb2d280a491c5bd42b78de20ada29ac50f0a6925ae13c896a972b1a949544b5b8d462d6a5c9c0bb22e52d560658b54971b0e348074b8b81ae470a53fc71914fd2e260328d1e830306040874b87860a51fa3a8c2eb0ea104562888114912317cc4484b618182345a5adc5f322012d661458d0696af10b468440c98192582210fc19d043d09fe0d1827e96ab0674ab94b518db2405a45fd493117d2cb654289d9038e2ada17dc68d05f528a61d183a114512cae0418050965321d43e988710e5e0a6c982929e964f382c7e04b2583b6145cab780eb24292c8e18a819295d703ac0884ae98976149c85d4ae79a4a276250dd3ff14352b960a58ae50a121a54ab14ae58296142a15bc315056e53fa29ac1d50a692b8e1d28b6095c31e4c2bc414989820524903478993421e241744adf9daa466c3864add81ea0b8a564c0b100a52b0e28b872120812a56077953c952713748994a91a542412c25745358a6a15e23b0d2af0ec12a3e36c8b3e951b2a1c0e081c514a92a2628e8c1a94ff1ac41a485390e21299e0829054944b27449d14a1f8ec6172a50dd43718090816102861e93f30c5c9ac49d1813e52c24e4c6b509c1271635982e105c608ac09191369383492c44649b38a0a1ba434b49a5879a130c2e349a3868e02da4cfc38928d9263e0958e389313115c67d845c930706f405b4971a596122c4b3496f855e0cb49f0941e92d71acc13d827d1b651f3683f87cd21c525964d082e892bf08a4ab649558a4241844048de68ca31484328495384ce0ce2328cde70ca220da4a6c07f1141252607482e48ca319743289386866b0cd405b478d824e1e324a2c5150af5250639081db059d24f63218645016d24e6321934f090247ea089c11323f524c619883130d624b2c4b3947f138524b605180b303bd24a68f5837892032404216842b1aa924067b584311ab123ee13e837a91135574837853926c517868379214868b0c541578341068a53fca764399893a0e6216ec6a905ba465a2cdc4210b350d7e4d08f5685f71a4434a935685e323ec39880b701a647da046c1b5292d008e04682f100460cc4aed82eb12010966082942c8487070c9cc408d84860232056c0ad0d62507c965894f0a720542121c02305e2090c12c805706be0bec5d18a25152a189c25b888884b30cc4189871b1ae218cc344868328320d14a3d870f002a075c93c80d9010241a468687248487090c271825905f7178417d424380460bc405682431252182499484df021e24b40828df8925b2a545468a8f13a21a8486649298e3635c4304932909db137c670424389da008c1788609265224a41d784df021e3eac6fc83a5048524a619895db03b64eac28b81db0e36137c859857b12ce14e400944ed80460bc40568bb717422ea435090cd144102b629980ac8733145c1cc4015802a13b2492c0152521243600a8f928983005426042dd802a0b72483c01520b110e600a843892030054ac24377802a0dda43ec01510f923ee00a93308017005400548e3802a427208cc0150231004e00a801291af0054aa74545802a1512468c01526f1230600a9066917f0054a5148bb802a5602457c015138922b600a9582915300548fe48a5802a383a24ec0150939228600a8f02913700544d242b7802a0ada427c01526351f8600a87e0908700549454813802a499a3e7c0151e3d1d5600a920a8e63005491e4715802a410a383c0152049163600a90108a77005489d40b7802a02da244c0151fad00c600a803085eb18bc29d42f185ea015c1788b590c4e12241788b590b1a1c5c34c802300ae35c45a883a524f90bc646282f100ae4d143838fd510bd1c1e405906117411aee0e293928bdf48cc9af42f18b1a17bc462869900461c5c6b8805717622e2c3148881106e20d442a82f08bdf163401183150bde54e2340c5330e6117be1a094650c1e1fea2f3c3a51435164e31494e484b312a41d78b8f09b209645d9458d918a0d7a29dc21311150e6600a87192a250d7e5db82fba8822882089d0130bb5041e921869c80470bd4011810702260d7c17d83990d52015c7ea853b207217742c6885f107e202c83d85930bce0e7445f45e78c66108428894892079164e533934115c116367ea839900ae217c40589c08a77041c175835e87330054083802302260d7c18b82fb0d520bac800903925fa0e6217dd2df05f5)) (q (ReplayFast.packedGroup 6 0x2bbc91a81b723b13e4e49e926494a30a947fd8a509bff29fc3588fa09bb30d2c3b14db38dca522a6bcc51901064baa6afc93d00111c06319900d0c3646ec040801483db1c0418a8b4d0d2207b2380c6330a320c54380942316991c060a387008bb7176c1fe85d2998b217c98f940a87970f341e54bc7978e35e46ff4bc7833e068c71e4b9f81d654f25cdc4e319892ca649e8b28969b1084a8c4b298c66499430d82491f2507b628c84211722565457281ec95db146421081410a112a6607494d4917f22fc4544a85842e02b253cc133257928a669d85ab1abd25ee31782131fb922fe12588be8d731b548b3466d8c6a090493242b5856a28a48208a98856b02b451482b50bf61ae433686a10d6e21c4397897b20da2bb45f1497b956e2e7c53846b98bf62a12336ca29155650745e842b594522d342fd8629056a19b435086b70d721b5c36c897b0e321ac453c8b29161129e62fd8a29174a410a336c5fb0cd90ad62fd927315562af435086b90dae1b645588ba514f1081e15a82068cdb19b45c3c10517a12d362fd80ad14522a165428fd716cd2bde36a8b4c92f749cc4bd8bec93471c644d14aed838a2bda4d1ca7f0d623d8c38693490a6e268a514cb870bf62fcc51492ef0cda041457648d78b06235a5c3c62d2b412a362728fee94d31b5442f4a29a5de29a24fcc57f22d127165178a3b073e28822f3ca290bcd25ee082866d9bb219b433c93b68bdf040c2f749318e32561a103c58b040d052600c81488a6b1c8429a46518d4a1942465c2b313891cae1ef872a829302940a44859869a2a323c4c931283d1786313937e86ef1a948a940ad9196567c465885912ce09f419b85fb015a4b2c358831705464aec88a80d106ee25ec3c485e120551e2619b86b1062e0abca0f8fb70f1125ee46583370bf602b418b885912ce09f415180d101b2075c96586b50a264ddc4fc818f028a180c26e93f72a7a2f1c7cd48599196259c32088cb0bf602b419b871b24f2259c16781d10d6a180c0548f62815b02b45f995a0815b232c0568967170e2fcc31a8b9b0cda21644328b510e5e572c106897b15e52e6e35a8b9b0c82180a5cdcbf3173636ca5c3d2cb12ce1ac435a83131386507c5c3810f265e13746294859958e1a7e14c8858815b232c056869e9b672b1c1068c9324391a7e5f9833726ee163c6d9869e815b232c19880ad0b1f19042c7504394f23f5c59c5041a83a2ef2754d58917792bde35e8873106a1562465caf71d5217ec97788ca9d532bdc7548b13041a4862812c67310aa1e9ca384af78bf64092465caf711962c0281bc3e11dc140965f99272a03f4cbc9f6944d10d5406e648823119394066144837aa02f0c5c9be5011862a51924b2c2af12ca0c2a7e8c0c121b12ab699089d68d3f1ae4350869f155a3f445e950098d224b827fbc9c3283e4abc9ef82de9fe706b416f4b25aa6243f416f45e183b6145c59285e09fcf089c67d4fe5866e1ac41bb4e3b880638ea200c401080615d27ebc1050ce24f6c35b4fd1820a3762772cee5046e3d127e3c1b7016d3f062108b911e5e383c7dfc47f27453ee6859840527993ede95794ba9f5f2efc03a8afe9f57266c20480228153029404d80a701524cac562489b91361182718c5bb1c6110de21b8e609c5f1274717875512893e862af849d068e4d8a7cdc60700463edc8e78a2d00453e5e26e840c8227160c0894ad9853a2b627c9c41d016d095ea7c82569eaf18ac7ab4f7b8be62c427b5ccef29553d8e3248647016d3d7e2f98bea9d27011c15446af8d5e190404e870f1d2645d27adc62917892b6614c8ad89d2719042c183cf09063fdc9f147018842144457785090d221c045c84e1f9d2604ac70f4f57853242d27a7c4a119ed16662f885989d93189c7644f278c565312500c6d70db22802717c49d201916fe37085bf2af238ba790d4e910bd2f1ea8d913289b32f1c26c459d97fa41845f544c99102219440788410b3a19ec2bf84c917dd3c7e35882e321fa1c42703c1af0e2113362668d890252381a6cdced71b350ec61c783b09447288c1854ea9a5e23aa2537c1c714dd16be2bf85ae9e0b189c3158ac69e071014201903c9d9318ac5864ec58c664382537c1c114dd3ad6315862715a93aa65e686311625304636a86d7182139ee0e085569ceb160c93287a10ba538ce06c8e329a1704a46854e4b8c56189c58845e7943a179c5104e3b880215ea30fc58b0c3d38e64e881529c67557c1524e2fa67600c2715c8a5201935be315862713dd28968ec8a248c3f1c4c6b7806f0c3d37e66fc8ea69c4f297c31b8a628a17051c28984bf084a142a710d533205135b62718dac9573162455c8d6c9c1f0284051864e9adf1c4c30a860b014e35ba399c6d50e652f8636a86d717c10f2e1c883cb1e5d2f1e5e38e0f17d5384e31991bb0506186a707c39f07462f2a5e3c3a107462efa513cbc7144d382e25081e98c6607a2700c71d0d9d09c631482709bf30f847544de7951a28526e7c5bb0c3936ce36b86d91685366686e8c0c9af3069c73a4d6f8b12187c80f864e9adb107c8dd4d2da936141a68fc6d72571300e758812b1c7d2d3636c8b4c97e718ac3148eb48bd32fcc2f492a30a3a300a662ccc5145934666b78e329a2f44949d64cc5998a0ed2676ce13025a04ac6bc4bb3805a0ed25c7c93d0201) (q (ReplayFast.packedGroup 6 0x3f3c00581d7201e1c92200c9c30c2e507c19683130ea21bcc10b84c10f261002260c0a30626050c93c81d7001e03640c993f7022254f46d04401842e027c63784010bf6130464a8c8f190e30fc37b92ec898310046ee84c10daa432c80f8c56898308447eb8bec8803085c0a6c9dd029901662c186b3055e507c3a894fb00b210842818697042e0ad44ee810f029b30fc0a5c21122a90166359941f029a052c2649451055e3b2c4e1824b098253ec4618687096a05dc124832d06261d44177810f0e960164370872106de0dc48fd84dd0b9a100422dc9dd1dae568499744019bee37b46c98dd51b7e3794239845a80b3160c029810f0de64584312860f042e0ad44ee80591ff233f426c892103c201441d784011d3d13660ee84dd1a2501661bd82a301b201642bc84dd18aa41546ba8faf13a51326a0f814b0d660abc2c194fb02ee270c1248ecb065a0c4c3a885050d2e1b9c36f821723f6564c49e810f08820dec007853b08ba0ad44ee8c3f189e31440019155085a5442220c10f0dce0354460875508ba0ad44ee8c3f046e31020bbd41f055e05dc27b84f909f61104359858313651106374817729f61e2428783130dc616443a8860326ca085c08782b513ba369462d84c922a905de371832d0626507c220817106f61bb43748ac3224a35c4950875102ee050c0bd9169055e085c5f980ad09b2254435985832b3e1a5c60884b5072e47ec2cb85bb28a1165e3a88217065a0c4c3718379283e45a4a7e82cd0b9a10241ce898519da27cc2cb4985a56e3d7a4a8d41f0dc60cb4189817106f644943a886031525253e713895088830c4c196941f0dc645a437486ed138609241578ecb0ea21e244b793df02a231bc7e78019005a235c4a7868b22de0db4151912501b23cbc1ec84270a2a110426e8f1b080e35d44c2516f86260cb4a0f86e322d2054437482af1d963f3c00c802d11ae270c1258fe524121d448b5c603158945a688a9346a2ab083458851538c56531a8a1c1c72a693f8e3d388091fc544ee1758f1e9b0b361437e504786263eda812c0ff0386411a7f1c2bb0cfe3f8a7dbc2af1f6e25925d0c05727062e82708c2110f991dee708877a9eaf18ac7ab9025298d30b66be8c2d1fb91e7610890970f3a411441f9471227319f485c512d87ca447a895c29d05322b52623c6d525da311a88fcbb700bd1ea629087a8a23b04acadd5113850e4b6c16184169fdb01a423690a49e4317cc3784d99ab96071c5a6c211041a2b52543cddd0386572a42cca8710b2070c5be4ae5841a2bf250dc06b00e211724e0cd9914362ffa47ac6271e411a7e28886331f8119b634f866d1fb91f3614e87cc8d031c643404701862a144c3198421169a565457286870d223fb43804877896e23d2269c4b70d46148493f89c12186223444788931012205441a906109a6154c0218877077e50ea880c5fd2b3543c6809938120ee115a874d0e12a1632827fac4311fea0ca27f3c5b9250502fe05f93b08ec34abc7f38760a1c31194215888486070c0c91b50dd8faa328275fc75b0fba13442398ebf1f613a6e01d805f2b76030c74d4d999436366286dc299053a278a86cc1af03624fea868d5331c1e489432750cf853a0a645664adf872a2b7a866d3fb0ff614e47b14acf853a2b3a7dfc0b5223d06460c98fbf032142ee76880b11ff52ece00c8bb28aaf18dc2ab50b5a676109a853d53327ad427613d87fa9c0302dc8a081af0ec5355e3568e009aab355c1f08d54a11337241f08dc6929346047ba410ba00a042c4508948a0fb4664941870ca0f704b47574e37a73e04ac1f08e36a06f40dc76f506d88fe465a833c263225941663588337164a4b2a824c6611f0d34b62898d2c93e756e44f950418d1a4122816c6e325693fde78684731e29308e976863719fd214e4298c22982b305460f8c2317fa392c8064ff3aab2551c3fd4fe5a55e556418446538daa54348ea8653289d3e8e7d192509bb34cd46ec4fbf83563b427d1d05311b5214e4298c1495bb2b7434b4853a81a2f2c5fe93a1183e124c29088529f4313f42a04f1f862e3f9234fc62b0d3d238629087c98a9e23843e44ed78c564fb23a5c2af0e960c2a6e7c5830f42373a587c71f161e0de26daced704592af66da8abc9daf52dc2e54db5820a2fb2662cbef020a2afa417d0e9105e536a4b7cff70d6625ba5fbc6d50cf74adc33d92c49363148435286d5282226c4810497f97ee41f495282e3016204922dac5b512fd287e3568699143e0b7a58bc0031dae09546da4b0f9fe6107a513c02b05623c7a271d0b106bd136627184d9075e289c2548fa28993189c26495150bbe3e841099041162d13263138cc5099256dc1d2902c883b028c20e8fbf04091d46157832d0ea2507a539cb0f13e6070c539504f8dc21bbc1bf4fbd92e2150496544e18a7e17a42548a2709c23ef220fd53b293d0f2e4d08d2c873718cc1e5841f073516662cc83a3015d412e356869920931a4434a95a88b33189c2cc4a8f8daa2a3a821c6d52acd27064e0927ea0831b5489c500d8d4e18dc806503da0260f4422f40af8cea19dc02b944b0be202ba806c5210e653e86107887e95df48d45c885cf15de27440db801499271b546498213162d150e210903d1fb6384c00d85428ba724f42e94f9b883a081224dc633084240f424d8f2f0d22) (ReplayFast.packedGroup 6 0x9cc78c80d71d2e034c69a80d91e0202e404f874908da3fdc787855f251e1f047848e5f069e471a3a4c73500c60324784928f1e2a3afc8588e2288ef035c238ce97013e253a139c0d31a6a00d406b8e970172216423b8f1504e64c34238805f08eb3a2409690ff1b5111c61398f0d08ea11dc78a80d91e0209a40698d3500c6035c74b80b90e6a24e43f581971cbd09ce78984771e2a216478580d91e02034c69a80a3013e0fe4813827320260e042728f0f08e210bc20987f10e920a648fc447781ae3a5c0ce80d31a6a11dc06c8f0110b2442c39c823d1e2e027c4bd930d26d641d4af9497b9d2e25be7ef894f9d12230609688c092731cdc3a0873510b23c2c06c8f0104d2034c69a803500c6035c74b80b9127203243f58f090332388c078894f085e3c3c280836502ae05645c98951860a3bf24a7c07b00f209440ac92971df924e604f80a1013611d42388f0d1e1e4ce4280849d2055216678990871e1a11d406c8f0104d2034c69a806301ae3a5c05c83ff10b242343a083b326d5248674488c1a16236a21d9c04f20ea0eca42cc0d71d2e214e0cb81991cbe1e4e4d08e2287670ecc68784290f1331346d4477b947207144e9472598b21bca340c5df0ef517a635194748b7f1b247a942b9a9ce0ae22cbc21705423b7212cc259143a03fc545459190b2379a29dc813002a393a275c0c922c512ce3588696856f0adc55f8b1517de331421a82f5183d10d633b867925a90ade2c88b4f09d614ec607850b028e144c2df8bcf162a307c60c831504261e2418d84b3056e10448f48cef20f2322421a453b89d630642df8bcf092614ec5c28b150536307c31385968b7f16445a784eb0a762e1458a829b183e189c18a81ed181e545436b897b1fd61b74120831b0f5e510a2cbc6d726ca4962275c5bf0b222d3c2f4831b062a1c9461282af061604c43408c0f0dae21ec40c94590b2e13aa392c5e90d02303c2c88b4f062a1c6460084bb28ce504c098851b09d620744058bef26be297a340c31b0b2222cc5a745e98a762e143928c0f0bd216445a786d50d0230923c4c591169e14ec5c28b151afa1b54a338c248e4b1b5c29d8b850bd335f458a45bf8c4e307a2cbc5271801164636c9383183d14ee60f800b169e13ee313821116a113e621e83ae89ef030c8bd44e1a34e24f216ec4d705b91366290910d24fd1326519849314ad13062808e4888bb0e142178cf529e601e2220c47d13050dc692b8aeb03250dbe6858b171b350d9e03391ae865b139429f41778026122c2bc40599c961cca005c059042e02b431987510016180c18989c304960abc7f28177065a0dbc1b882df06ce085c8b543719342507a1b7c0590bf60c4c4e1824b055e002c7f2901a80b3002c3a8805926ca180c0ebc2170296324202cc3131386092c157800b1fca05dc196875100b2411c34586b106de1bcc67c836706e2075ca7d853f0bd24d9430182171ca63ca41178ef883af4d94301821708823f0429f85e91d7a075c77c4441a7424d943018217182a324c70e436f865a002c18989c304960abc7f28059208e1ac4346941f134205dc1248ecb0ea21b8430786110c6645a4220845d06de14143ca948f0a8d117610b860326ca45a422e85050a6202dc0ee894f0296387a22ec2170c064d94637814b1df6308c6d24441865a1d44a7d84c906df085c301936510a614fc2f482111df1075e54389f280b30cb418982af1445002e0bb89c304920abc765941f065a0c4c3a8800b03ae016437386df23f645a410b8643127a02b41b7837b24f211021b7c00f01b2117202cc6b30b06075c2fd800b00b2567c0bb89c304960abc765941f065a0c4c34b80f9042e02b4319800722c233e429f896513421d2c2dd836f06e213040a8809f274650e426c83ad08be51846768a431df208dc7b044d980620e3c2df44c1800e18cc07c813f098224f4018808127ee1c92260d4eb01062a5422f41d78ea2567c02c8c110016160c3598177055e507c26086e10dbe1a5c0eb80fd152a043c0b9845f2742052c9de41d7a83e0abc2c186b309821b7c34b87210ea2567c02c8c111386090419681d712de230c1b882171c961b743d185e902963a4484b8a7283af507c15785830d661b7c34b80f900161b848fd872100b2567c0bb89c304963b2c1898751027e24f40eb8193010201f40698031072a0e3c26e840709c1130602c85830d6605dc4e182af283e0cb4189875122d213042ee932909b21a5c99380f90c1e53f44d285d089b31d4400584c102964ca41ed821706260cb4a0f916900b205dc1578ecb13860d343738c8523f624f426c80eb021e31b408894fd02b231cc01982cd21be318226ccc3f13ba49e40eb800f03251306189832d283e45a400580590b061acc157875109824f7c6378fcf05d21a5c37389dd23f616ec62c44c99282076c15180d915c11306189832d283e45a40058583055e3b2c2608633000e2ca493c808100264bca260d59f0ea201644e182410981002e02c959f0d66270c1248241055e3b2ca0f832d06261d44308800b099245a405b82171abe24e405685dd09811326a0f82af0b061acc36f869701f24cec02c84c2898330449d0814b08022c4457f8af523622c2a200c2991fb9002e4e1959f0c2201642c186b302ee092c157941f065a0c4c04f80a308021b7c34b933b072e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c240cd960724d218ec77e41e988ea3a5a09ac093017e3c440518c99026a3c5c0f48d3501a2087e3308f0083d332640518093026a3c5c1a18f0b017e3c44218821f1e02035420a86571e3207a4a6c87051fe107a678580bf1e2210c40398093051e02e464c91d70b9207a478784650932152c4e8870b05c1105674b88010ffe1ce43a089210f1107a627e944503d240aa10fc093017e3c4464c80a3043e04d61fe85bd2331024e05f8f110146326478a80930a9a3a5c78980d51e0204d478683c707fa3f9c1eb82fb0b650f1e05f8f11043f198478b4135817e3c4478a8493026a3c3c04f80a1014602fc788854d1d2e1d5469a80d51e02087c1288414843f027c05080a3017e3c442a68e970eaa34d401a80d51e023c4c234828f017221443a190a124e20a4c84f852324b60f1c78585a10806181209ac0bf1e22153474b80d51e02027c05080a30eaa34d4234828f070e10b414c94950e861cfc85087d5122e14742094093817e3c4478a828f01263c3409a8d3509f23a5c06a8f01006a087c7878749051a3f4210fc0d51e02087c05f8f1108d20a3c05c879709321ffc3a0885104a224e23cbc0d51e02018c05f8f1108d202e404f84290862185c7858efd04c620a48548797211a4cf40d18e232bfa397a414c38b048a467c76048278f86388a27cc063017e3c4423480b9033a13e425990a48c77185c78744f9833a087c31a80bf1e2211a414780b90146326c2598801104e1264214842d086610c47878f0b2696185c272826d0a5e41c429644b3837e0a3c04f84f888ef54f4785421f817e3c44234828f0172087c7878387085a12649e487fe843f3c6423b8f0101aa12cc10f44f98e7225ba259c4771e02035474b819d017e3c44234828f0172028c31c863b1fea3c2c2598801104e1264297842909ca4d2a259c28f013e428439c92891fbe2304711421f9d2e018c05f8f11051e027c10f873512f511de05f865b1e2104d60498f0d1e2a02fc78880d11e0204d423b865b1e3111de78780bf1e223c5425984771e1512ce87087ff0fda49a223bcf0f019e3a5c0ce80d11e0202fc788828f08ee3bf413188870b4219847078f171e26100c01144778092034487a936a882b196c20a43978c2e3c6209ac0cf1d2e06740688f01017e3c44234828f017204d424c86610cb610a478b8f190c2e3bf49d8847721420e5a23bc3831e163c4c024840324a90e5e14780bf1e220344780865b1e3211a405c84990852184c0678e97033a028c64c885b0b42185c7078efd0dea49d4414852f09ca0e5c2594135819e3a5c05f8f1108d20a3c05c87fd13e603444c140939e2a11dc09a8f0f012634d406884f91e01024e78a809308ed260e780826904c6105649c8f18812704d47878093051e02e427c8f0101aa3a5c20a8da9025a05848c98fde882b02fc7888469051e02e405189210e7a201420a4921851e027c50e8fde826b02fc7888469051e027c4c188010ffe1ce43f68741026a3c0406880d51a6a3a5c2168c4d12423f7a50ed0b11d1104d6134828b1b4e3c6405f8f11026a49a47854983851e02fc78880b9093210b42158d351e1603447808269130511de05f8f111e2a11dc69a80d1019e3c0450e865b0cc213e478c8f171e1e04d48708f0a943b3a5c05f8f1108d20a3c05c87fd13e7214c88d89851d11214e40087fd0e72087c000805e89f302fc788865b0cc23c648828f1688ef02fc7888f1508d20a3c05c80a300c613e471181a70fd611da27cc0bf1e223c5423480b90146028404d84f91d2e58ac78088531367446c4c2c9a11cbd260e3308f19026a3c5a429c28f017e3c4405c87fd0932196c93884311e3204d47854749806a3c0403180bf1e2211a414780b9014210b47e8849904a21ff49b58efd22360ce48198e5f060a3c2227cc063017e3c4478a8469043e0a3c05f8f110172028c23bc7fd082b12642188f0b07674814789428f851e3c4a1c0cda901d63c3a147c28f01460e049028f0a870302fc1f58f10851f02fc683427390a6423205fc0b901b2034c06b8f011a6a3a5c031803504e63c6423b80bf046e017c76083db13060a3c786930d0766352c3a08efd09f2098c787846d21190a3e1398f1901b23c040698d3508ee02fc93880350172017c1ed8fe6817f11dc1398f1901ae3a5c0698d3501b23c0424680b90e6a1cdc39c87d50e821d241ed8983051e36a44c28f15017e421c78583ed1e2e16e4726909907023c3c217846f082902fe1ed8063261a3fdc02680c9017e3c2477e90f51d82386c8a4842902b2057481a92971cbd261678980350abe2614786930d07ce013478b8dab0852386c03d8ec1134b094487a8efc930b3c4c1ed83431e163f9c1f68f169307216478947498e923c4a075c15902ba397c0758ea49273185c77e474988ee09cc78c80d71d2e034c69a80d91e02123405c8859051e36a43a483f913063c3c49c8f150abe008c4e849838172123406c8f0101a634d406b8e9704e63c6423b8859051e36a4b1e87489273035c74b82731e32216405c848d01b23c040698d3508ee0a3c6d4873b0f061cd404f809704ce098c7848efd127207240ac815d1cbe03ac94a493981b20a54780428f8e761e0c39b87410e6a326c0b08e8529ba072c0e48b93051e3bf430b9117012e3c3a42cc19d03363c549478f088e933c3439d878308ee) (ReplayFast.packedGroup 6 0x11dc784806300f6469485090a504ce02fe1518f00813706fc0968da905ce3a22049c2f300ca1494179806502721dac849852a80f7026c049868f00f63a5c09a8d3503f2056405f812d1b52011408540bf826a34d40688f0101d63c5403d8e97017e3c4405c828f051a3bf2147c19d0a9a11a493a8783053a073a146c1351a6a034478080eb1e2a01ec74b819d017e3c442a6846901261a4c34786950172028464c8203049a0c1c1808e5f1e1201941a7908a83f304d41c08d34826b03ac78a807b1d2e02fc788854d08d20a3c05c81f909321ffc3a08135006a01e209ac3b31b5201ec74b828d013e05640ae813483f302fc788843103f23c2a1d9c0bf1e2203ac78a807b1d2e1534234828f017200f40b084711e1607e4a7b807883f30a3405f8f11014610a4216934b1e1d01ee0758f150126028c04f80a10eaa035469a8f0103f236a41d9876d00f609442598efd1cbe068c101824d02be03848b6407b87661d0c04f80a101461d5469a8035051a02fc78880b923ce525403d8f0b1e1e10a49a543b383f236a404f80a101461d5469a8093051e1ce47ef812901e6388a0fcc093076607e406a936a8767035427c428d89ca0a341d98e5f082a34d40ae815f1d2e36a406a847509f3012c9b544758126139414683b31cbe105469a815f1b5203b48bb4415812613941d98e5f051a05640678e9702b636a4076912e87670a340ac8093013e03dc157814e851b02fc78880eb1e2a11a404980b9070234d403183b31d2e03547808035082a03cc711828d24ba397c259847500ee3c244a9873e851b00d403190930e8a0264146807688eb03547808093051e376c259816b10f204a46d440f381e6473220ac0eb1e2a024c0d381a90b910ece1c08d35017e3c440758f1508d2024c14780b9037e15340ce84151e120b4c71184711e160ecc29687c70f0a3a240e543b381d63c5405184d107663c32238c43129ee3cea20ac0eb1e2a067405f8f110a9a06fc1c08d35012602e404f841503963a240798124882b03ac78a819d017e3c442a6806308d20a3c05c877d0f0a2094402852f09321bdc2168f191e1e185c13687ea870302fc78880eb1e2a11a404980b901a2033c7808e9707020b4c784834f04ce2d544d9877c870302fc78880eb1e2a033c74b854d01a23c0414780b90146388c7448d530f021df439c8ebf1d3611d4786865b1e1647242dc8f1881d7024c14780bf1e2202e42858e970c760e0478584711d3600ec39a87370e761da43a0878309f2397c0758f3b137a072c69a854b01a240ac78084e5069e04dc78480e70b7903ae0758d350a163a5c27c8e5f02b636a404980ed082a44ba27cc3811e160a3c05f850b08e23a6c39a87d5082a024c788809f01ee054463584f881d70e04785828f017e142c2388e9b0e6a1f5420a8e9701263c4404f815d01d6397c78780f702a213946504415882a397c0ac83811e16024c2858e970c760a3c05f8f11017211c474d803b1c861cd439d89bd1a6a1da43c180d103963c042a5834f20563c2427282d3026e039c711441582b20e0478580930a163a5c31d86930d1e1a5414780bf1e2202e40508c9908e23a6c72187391a6a034420a80811e020c1c99c8efd1e1e11949d8463b833606642e4cf090b7b0b4c711438187023c4a075c16101d516de4bb8e5e8703142c74b83431e1a0e04068804901264dac0fcc1f9043511c6238850b8146142c7858f132052158c26e84db080640e2285c09b014602844218f01013e1d5469a80930d1e1a5414780bf1e22326421885b71cbe142c72190eb02be09546d490151d81142e2db8e5f013e028405187551a6a02fc788809b10863c0404986930d1e1a5464c80531c463c4c094819f0ac636a432d902b01da3c643c38f0904ce16f412a82511d823bf40fc8907205e142c12645bd817e3c4432d8f1901261a3c04f86931932014c711803516c22a947868f0f1e4a16e493845b7813e028405187551a6a02fc78884310136210c78084b310a21cfc78987d50ac640ac3e084f989ca13e2259c0930d261a3c34a80a11932094425944f999423c3a259c3071df911d61478fdf1a6a03446d343c788ca3c3a075c0eb1b51024e0498f12826b31bc72f409388ea34d409a8f0d01260a3c05180a101360e0474b88431e0212cc1e3936b0b6e13e478545b78412026c05180a11d2e210c78080bf1e220f1c2ee8035051e0e0c2db874321421f6c92d83290752196c35385af132a264a2dbc09b014602844218f010ac600d405c885100f209440ac8efd03c640cc70a902889f3100c01190288967024c23a809b0146028409a8f0d07023a5c4218f01085211d469a80bf1e22024c2168f0f288a028464c86610cb63c5c78c86130c2e16dc30686970e0a03ea1c0cd35006a02fc7888467051e02e464d81bf0966036c0f487430eda1e043f7880105163f7c39a84f91e160e0424c917f085210b4291ce5f24023c3a1c0c063017e3c4423380b90a9640ac2728381085a10cc78785011cbe05740cb81c902721fac18e95ae870302e404f8c4d00f249b41c044f99fbe1cdc3ec87350fba00d421891e724b63134010862b119d11d609a809301a2033c78081e9082a3c2c024936b047a3c5c2019072882b033c74b80d11e0202fc7888f0d08ce0a3c05c803b23ea017c2d087350e721f5432d8f19231a)) (q (ReplayFast.packedGroup 6 0x1e0c7ef92e9176a34d41488ec121563c02002cf170776008485087391fbe017c69a80051b4e216c684827d21050006788801f021e00840008f0b1d2e07441ed81591c8634d40b98e5f00ca065c0ea40019d2e013400089991c4500060e883f51e1a119c20180cb07b600840cc95e909a2137478a903901de1cec7ef805f1a6a00046d3809904c2420a077c53f09ca06640ac909324ba2e7c72f404d83a20fd478684670806013474b80cb07b601ec08691ff01ba03bc0748e5f1bfa388c03295e909a2137478a90390a7e13940ef9093026e057469a9203088a481a0efc0210e7602641308fdf1a6a420c6d3401f9e2207441ed802100f6077c785804d07ea3c340f0914f021a400c78a80dd1c46134400f8fb083c33c440638f0d004205640be816b1a6a397c01a8fdf0e6a1cdc3b4874100f249bc2148f0f2a7a266406e8e23033e3afc09b917d1e29077e087802102b205f47218d3483ab032c010807b007656ec4de87350e760d343c181cb091e1fac1308295054e3c020e8c4db1e2504d607780ed0712326409a411d80f604720c2c0210a7e290c78a411d88f212ba062c47d095d00fe08e8e5e804b44c47ef40219e26009469a80bb00c60084788803f1d2e01ec2b880c503c2453c0ca81af035a3c547848e23030a0f6c1fc83ff1e1a3fdc78584d107060f0c85090a504ce09b49408f00830b00fc74b807b00423c442b880c528720782062c03f1d2e00847888571004a34d401a80bb00f6056406284b10952118c23d847908523c347878079070e1592079d0871e1903160108f1107fe3c2c1fc8f0d0706101478b829f07b600fc74b8571004a34d405d806300f649c478090bb2366031494081d11e12397c136801302d605c478c8da90e5604a40d48e23051a3c52062c29f1e1a009469a80bb00c60084788803f1d2e42ec8d981d11e12004c0d08f191a1209d43df402580423c440ea843f1e1e1144079803f1d2e00940b68e5f02fa36a4070818502b232640948e231e2648ec147828d06b60dac78a8f091e0211bc2738267018a1c9a0eac0f300423c442548f1300423c4420281d51d2639620eac0211e223c4c2028da681e700fc74b8021014e3c42012c0211e2200fc74b807b004a0784053c5711e25009601f8e97035a029c711402180f6009401f8e9701e600840ef40f3807e03cc74b402185a60094010803f1d2e0754832943f1b52006409481251c450b4e01f8e9700f600940f080f3835a388c01080a7825203ca012c021007e3a5c03d817d030636a40948e231e2606b401281e7014e2c3c26e40a7a09a029a146c1ad21fa03d482c828c851f00fc74b807b035a079c0d181a11e2a3c2487e833701ea0a361e5853e804b008401f8e971e26060c0c2807b193215cc37980251e160124890845505524daa012c021007e3a5c0b68e5f1e26158c78a85730a96009478784e721d1009601f8e970042061464c81830de6031c0be8da902da397c0708159004a3c3423384490c223dac77e936b211e46cc784427f890a07e631c8f18804b008401f8e97004a03ce8328da8804b0094785803f1d2e04a47118f13035a473401681f907fa3c5c0798ed5027103ce01f8e970252388c0d68f13004a3c2c07981f907fa3c5c64c904123ae04e20fcc9a11cbe326482083eb2026468c5d08f0f090e3c54286802309ce2ebc29090e8804b008401f8e9719320e248328da90252388c78980f307ea4104a3690771e3216cc32b8f1680430084053803f1d2e46cc16f402180423c2c01f8e97004a06b45d981248273195c78c402582723c3401f8e970f8636a469a89a11cbe057c05381ad024a00940108f0b00f63c4c2018f170bf607e478780eb1a12175415b86d3209a107a0fcc5eb16ad04e601f8e970f8636a469a89a11cbe057c0d6812501ba0084785813903d30fd47894139a322404c78a827f1e1d03ae13e84852281029e10b936a80430fac69a8431073a123401f8e97004204e405391b301d63fea09cc03f1d2e46cc78480930182018c03d813902b23cec39f87d50546445413082770fd60ce40d281a11e2a49a47118e5f1e1e03c41884139807e3a5c8d98f09012610c4060806300f604e43ff87fd0fda0a8c13087eb067206940d08f1524d2388c72f83651e1d04e6442854b177103ae784806d00de01c4aed8e5f1dfa11641798910804334d478080eb0fb63c0469a802101d710c43a187ef10a2196c1288f191dfa185cb148f0e80433c042188041214249c411e936b01d600847868f1307fa196c7f38f1880430e0c23383c50042496c1d486a729de212432d85ae81d700fc74b812901d6388a09ac5b307a903ae90491cc81374734711409388d611a478c88ad1e2900fe01f81bf1e2607a40968da91d12024c04d810f037205640598e5f1e2a03a406181bf2a7a3c2c01d8a4d05c24e1435693f723c6137426f8d352a5221bc22e84271e1d026e0df894e812706fc4d08e88807f06fc78981e91e2a04b46d48e8901d2030c64c86950d1e1a4c04d8d35006a0b4c15782b11e1254f4785810b007e3c347fb8ac9130a3c540ce80c302ba3c2478a80eb049a3bf41368092807f03a464c81251342029472f815d08ba3c3c1c88f252026241c2ed8ec10c2e00fc77e410b81d254f4785803507b64c341f590131e22461c4d08f0f200a397c0ac845c81d7) (q (ReplayFast.packedGroup 6 0x58f478940c19e260754711813b1e2a069c0008da901be018c0778f0b004201ec78880350182056414984691e1a1204809892507b60ff4130908102b90a4e1ee8467048f3ec426887650fce4692077cf13000236a40108f691a6a0b4c78680ef1e2200d4060816102be3a5c72f8d07223e1cd40ea8e231d7e04ec78a41d581e24732077cf1308f20ffc14a40eb8ace12ba026c48707223fbc2148071000236a403d901323360f6c0268045036e06c40de877f0efa1e1472f8e971e121d04402815b03aa091c7888efd0c2e12642358f18809b160c05b85410a923e4c409864c807b00046d481ad036616dc74b4035806a369c01a8f01060201340278021007a269443c403da2ca341a01ac30101de0c04026804f000236a401a80e11cbe01b406f8e2301ba3c44060803d004201ec0868fdf085210b439c8f0f0716229426081f71e2a3bf423482931d2e03ac8d98f191e1206a41b3404da6d60134180802110f203be1ed8d07071244948134035806a3c4a026c07300f64dac9408cd8806b0c0478880011b5200f401080351e1e10b408683db1a0e0fbc1c48f1722ca409c892936a806b0c0478880c1000236a401e807300420b4c7868d07225a043439a873708521d6c3b487570212013474b8493006a3c547d88e23228a473201ac0010042030403982d31e1a44b439e880508ce0e2c0388563006a1f04077404d9e2200840008da9007a04342198301073a0a4c0268f150a961f04a3189131cbd0c067888f0b0042390a077c4e501de397a169c3f5202507962b881e51d2d0a5621e81e11de23a5a149c0011b5205842a6804c81df00046d4815f01c21cd439b87690e8203bc09b428f800236a472f815f004201ec7858e431e223c4c23c828d8ae212ba077c0011b52057c03d81a303423c547848483109e1f3c07741e1800236a406181e10e761e0c146815902c24e6c69a428d88f201ec25781e58042152c2af81cb033a3c520f0c0c3000236a401b8479004201ec02f83db095907560008da9085210fc0becc4d1a6902fe2688792804b0094788838903d251b478c9027016a01ec32d80be808b00046d48021037606c40db8e231d2e397c0ad8d52804b152c78880011b5200847858f13008a0654add80c7023a1cec787878320260ff401284691e2a158c0db8e971cbe056c0e540259e2e008478895bb0e7a20142a5811d1e1e221433084291e0200947f740459e263c2c2a58f11004201ec08e8f0f00e2404c79283fd008a3c5a09ac96b1b4d0476add911121c1042e24390131e4a14041fe8f070a91011632b893d1e3100d62418e49269a10a469a80c10931009629a878e8003043c000854b004205640128d3502fa05cc74b8e5f032e00d478580451e22032c0e580a78f021ce4add4045806a3c2c0128d3502fa3a5c0b98e5f032e061c00081590a96008403d8c990076030c0e587810e72017c1ed930d1e2611ec25684510add00d60128d35030e0114000803519323c4c4bc856e806b009469a817d1d2e05cc72f819700ca0564000854b00423c4406581cb0f021e1439c8805006a3c34233917b1a0e4ba402582931d823a4c7804035804a34d40be8e9702e6397c0cb80010a9600840ac8f110196072c3c288050f021ce40c3851700f600d49748ec122424fbc0258e931b4e0fdc304404b885211141e38498806b0e240128d351e22011403583db07de3c5c09a89ab00610096000851702b2152c03980251e16012c74b80351e2201341ed80a71a0e1b841c483d128a9013605d80211fbe013439d8f150f0621a201ac0351cbe05d40128f0b0002326478983ff0ade11341d740ef9dfa2e4c780403580963a5c01a80bb004a3c2c00081590a9600848bf87810efe1ce43a08fdf00f20f6c214958a814f145c2bd931d0686341a025c159000205ac72f8827014e010478880bb00421cfc39a926f1fbe3c3c1ed90131a0d01060109090804b02ec0008f13004a388c020839d02b2152c010807b1c863c442b88e971aa61e043bf87390e823f7c8838079261a3c5c214803f88f6431a012cf13000205642a5802101d243f478a8e431e2215c474b819d03961e0439c810b1fbd000601081d107b600040778f0b004a00fc0ac804b085210fc69a8041021b3f7c05d91bc8097000408e8024807f0094000807b007e10fc60e403f83a20004012847923820f6c69a80211fbe1cdc3a0807b1d8212bc21490eb1c36336478091150fc1009600081d1004a03a47898405007e04340258e58807f03bc785803b1e1e07441ed802102b200fc69a8fdf017610bc8de403f9e263c3c00081d107f23c3423684051e2e03bc785802102fa3a5c06185eb23e9009600081d1004a101478940259c463c3c789800103a20f6c01083f91e1a075401289171a6a1f8c6d38e59204600fc85541d5800207441fc8f0d08da3c5c03480ef1e160f6c2688f1508fa07540ac81df1d2e20ac81c84dc83bf11f401d8f0d053e008403d80c30332437c88391f50e6a34243b487eb251e098478480b7063a06dc9358e5e83ab000423e81d107f23c3423680ef1e160e141ed807b02ba1cd43ea81e5095d05760108fdf1b4e39648558d3481df00040e883ff1e2500fe0b9803e80030004789404d8196008401a8fdf0e6e1cec3a0878300f249bc8bf84290a45007e0ce80cb0042200440188530e72) (ReplayFast.packedGroup 6 0x3c3c00a846f033a01a40108c990186024c72f81b301323c5c7899087014e3c34272838727be055c05d84f71fda152c28e90a10792168430386c31ae212a205dc06d00f6098405b847f1e3209d413789511e11029e8438f0d0126397c0df80a7003e3c3c02d80c307b6013400a846f033a01a401084f7211a152c3f6926d085212a2053c0f1036601b4000807b04c202dc23f8f1904d209d41378f011e123bf48e58305252e0c5c00793be81330f9c0794093818600046d4804d003e3c3c00a846f033a01a401084e71226424c3b480990efa0984045c1c9069a0a448e58f0080b7013402d8e5f00da022c0d9801f1e1e0054237819d000236a4010807b006e030c02f87350e761f743ea80970f0609840e580b708f63c341c389170a3a1062045c015000236a40108e23006e030c02f87351d7e03ca02dc015003e3c3c0008da909ce25da026c0011b5205640b092231a69012e0ac804b2405011621786be802b3c4c78a8045009a341c78a801500f6016a026cf15002a00046d4802100f6013401b80c300be1cdc3a0808b08fa157c2558429089e05f2045c021000236a401b80c300be1cd43ad808b1c46037c0cc811a81173c5402680351a6a0124035801517420114786801f1e1e11b41c38021000236a401b80c300be1cd43ee83c50d4e01a403d8c99193606ec04581970c76066c72f8f0901e2163416d8f19071e16a401881eb0e46038c072915f0979022e035801f1e1e11b41c387dd078a01a403d87eb04c202dc24581f8806b00046d481610069013603d804d08fa005404984b0809b007c78780451e1a11b41c380151e16024c026808b078a01a478880cb04e6168413086391e32122c011864e81273c2c00f8f0f0042152c2af811d1e21022e00a801f1e1e0114786838708da1f7c8508801009a152c2af8f11019610ac24c404d8fda007c787807b010e3c4423e84ab0852013420940878fda3284026c4e5004614fa00ac04d07b6007c78780451e1a0e1c23680011b52008403d83ff08063c4478b80cb006e017c14f80050e6a1f743ad83c51a121634784819b2c0e3bf400a81b70376397c71180e1023501361ed801f1e1e0114786846d00d200046d4802100f63c2c026847d080a3c5c06191f5220e0a7c684873510b21fac13080b7036e06ec72f8e2302b6077a026cf0b003e3c3c0228f0d070e11b4010804d1e21011600f8f0f004201ec1a18f0b070a01147888465009b10ac1f895ba808b121c2af9108803f00046d48f1301263a5c00f8d3502c200d4b1e801f1a6a024c74b80011b52058401a80ef1e16010c789802103c210a4986810c803f024c74b804d1e2a0674022843f1e2201340538159008a10fc78880931d2e013478a854d08d2032c21480c1003e1262026c0871e1a024c74b8045087e3c440658f13000236a4809808b07b60ff47928e5f12ee1394026854b1e0e14fa053c0931d2e032c0108f15014e15340e5408b836e042a043c0011b52024c74b80bb1cbe065c07080650116021c022843f1e2210a40778f0b00e201ec64d80bf04c202dc0de8f0904ea0e5c13640bf87ba119c1c180cb00861fac852874d0fae42841d48329041623d205dc08b008a11242238f13193202ec0bc86f30ac21f0205dc07b011631ac00c80848117011421f8f1101de3c2c1ee846701263a5c0658429000236a40108f15014e06742a681cb0932056c4008e5f214202fc92d4087808a10fc78880ef1e160f7423380931d2e032c21480011b520084241841b1e2a029c0ce854d039612640ac815b0ffa397c75f93df1c4501160498e9701de3c2c0008da9004201ec05d8f110196011405984630902120c2428f0d1e2a029c78c819d0a9a072c0ac815b010e397c00c95bb23ea054439a84e5104a18dc2974045811602ec78880931d2e00046d480c1008a3c347f7933909ca16da022c0bb1e22119c0778f0b0706022c28d80931d2e032c0008da9008610440108c9b2b7647d439a87dd0ed2496c35380450a961f0472f806501c2065c0ad813722ae1c8ca2e84bb055a16044314045804202ec78880ef1e1656ec39d878308ce022c0498e97019601c40008da900f6011405b826101ba397c260801d01110376032819702b613da045c0931d2e02ec78880cb004201ec78a819d0a9a029c0e581590115029e0778f0b0042029a060c0ef1e160f6c1ee90131e1902ee0498e9703c23c4a049cf1300f602ec69a809308f210fc146409381de3c2c7898071004201ec78880c70136030478684811e4a404c1fe8f1701ba388c04980b7032a4ab2049c07b004201c47898f1101823c342408f2520260ff406e8e2301de3c2cadd873901623c44063807b026a3c240d2813901261f84b038efc82733c5c10f8f10826b3c5c78882890271037609a9140818300840778f0b2b761cd43ee8739018e3c4c03d83290182388c0ea81ad1cbe019406e81a303423c54784848310fa0d1c81440dd88ce01c403d90a504c209fc05b40c188ce3c4c04d802101de3c2cadd87350eb61ce4063807b1f623c542b187c110fa397c1308065033e429204dc0011b52037406f809a817703bc05d83db20264c3205dc00101de36a405d8e5f02be3c2c0218021021a10a414740bb80c63c4c0008da90042075471180df02763c540d380c1115e09840ae8f0d1fee134405d874e82bb)))) (q (q (ReplayFast.packedGroup 6 0x1d603a86290be212441d09311087619d43fa883f26d1042614e897481e729e428f922881e31b7492c87d3091a0d540df8fb481df0bac075c9672b3e1c5c19b9059144e551a072c1bf2725038e08289d481c334c41188d3a81bf1a8ca3940dd8c62217a062c32f26d90306108820d162501ee108807a817f052c77440bd85b2172a05dd30726bd029e3528521096e1b54a0888cf2086220439990210336032c40b846b04ea4c0c26a409b894a41a204cc105156d00868928020812f17ec35e40938c4e18ac6b7944115f9023e2f9808e81231b549c1408f8c4e0a749c194cb0cea42e2045cafb01162d940058087166d022e0458087166e023c04886d50dae2f9c5ec83410ff651a451c86351cf62a7a048c62b26a22f8a047c5f317c5022e5f285fb25de2f8a043c62b041a2d42042c62704224d4433c8e8e80b70fdc83b4045810a011402d8e9900950216108804480f708344f74045a256016c15080450c060bb47a44045a256012c02d86bd10ea1f4c0228b4d06aa0a842d082ed1e923d14304840307fa101479e8f3f1e86511c2338d4d173204b40958db905ce38b2022d12b042e011202dc5fb009501362f98aba80972b6410b814b008b0a841768ed2808719e4a38403d804a1cc201ac67925c90096299869d05124d8a010c71b054622eca8e401f9c3204ac74640158dde1b84494904e800b028413e95ce80033c4c0028001003e3c3c01083f907ea3c440218f0a800b00547888025000a3a5c03d91191e25005600f8f0f002a3c2c01083eb2b76047439a87370a961f540438023194250bc78a4025802a3c2c000801f1e1e008423d84871e223c541f595bb023a2e8439a851d21b900560e88015004a000200ad08700033c4c01a80051d2e005400f8f0f000236a4010807b239a075407a914f1cbe3c5428684e7155900d60028e97002a06b400f8f0f000236a40108159006e3c4c8e6809b03aa03d472f80350ac615c478a8f111a0e068c27380c712d100d60028e9700f6079c82c8d2d030900567118f0d003e3c3c0008da9004200dc01a8015007a245a00ac0011b52005471180df003e3c3c786838708da00841ed8d07008a3c547d893c90eb901160028fff1d2d00d602280151c463c340028e9709a23c54789803507b63ffc6834035800236a401b801f1e1e3c341c3846d004200d478880c707e2017a01acf0d000a3a5c00f8f0f0042402c01a84e5089e49b469a87ef0e723f7a022c0011b5200dc00a8e2301be007c7878f0d070e11b40028e9700423c2c98682471e2a06c47898563008a3c4480591d909ca49b43f790a10fb63fa41d485e51e2e10140114045803e3c3c0108043ab761cd4020c7d524d100d60028e970ac601ec0624015800236a471180df003e3c3c786846d000a3a5c010807b0852005478880351e164c341238f1508fa03aa01ec7e30fce408c39e808f1e6500d671180151e2210a40028e971e260ffc8e940158852007c78780051d2e10b42158d351e1601248c28e5f018e12340008da90042341c01b805f00821cd2002c015007a3c442a680cb003e3c3c237819d00d20084002917b02b200f401a8d3500863c2c03d8d20800b010c7858005009601344cf8f1904d20114780404d807a341c39c803d1e22032c0008da9004254fa025c03d006a34d40218f0b00920054788854d01960674010807b0ad90116130803d006a34d40218f0b009201ec64c82751e120aa422a845306b20a92002c015007a3c442a6801f1e1e0084002811d1e15001600281e91e1900160218f0b000a3c4a021c01f1e1e005401e8f110a9a008408e400587b600f401a8d35002a3c442a680cb033a008403d8403000a1e04400804b039500f600a819d003e3c3c0008da9004201347858043007a3c4c02283db07f202147864045807a01347858015003e3c3c0008da9008a34d405e842f189a025c39f4045809a0114786930d01150116022805b1e25022e01e80011b5201347858043002a067400f8f0f004202160618fed0e72017a02dc07b1932461c00e847b12f236ec74e4045808a007c787804d1e160e1400a80011b52397c27389130ee21fc467a839f12ed01160008da9009a3c2c0218015003e3c3c01080451cbe03840ad84e700b60422022c0c3011601147118f130ad2152c01e80011b5201347858043003e3c3c00a846f033a146c034802109ee42940ac873927be017c282930d097e461a022c08b0a9600f40008da9009a3c2c021801f1e1e0054237819d00d2008403d80df0f1a01143a781591a6a13447869187003a0212045c03d003e3c3c0268f0b070a00046d48043002a11bc0ce806900f612a4258842908f6030c85287db261a0e9a02dc759122500f604880011b5201347858043003e3c3c00a846f0042024c1ed805f0e6a022c78691f51d7e3c4c711840500b600f478b8f01053e004c6844093809a3c2c00f807b01260fb49868f1708f60f5c2dc8007218d024e0268f13012200046d48f0b0086008402f873b0f06136c0f2815904b100f600f8f0f0366364401e408b87f23c4a02dc07b04ce098c1348f091dfa3c640379158809b00540ce80011b520084026805b1c46024cac7875f0f02026413080910115026600a805b1c46024c0008da901be007c787846f033a01a401080c30e9d024e26880f280b7016c1ed804d003e) (ReplayFast.packedGroup 6 0x13aa0f9c9dd19fe4cbc04981f284b712847d542598dd61bbc56180448487090c7624245842e38fc7588ee91ba6049e093807a8487090c25085150e32091429b93650c061c442bc90fb1981091628a84a10dce286c1218245048e0964373871926ca180c3928cc105da077463d8217192204b403d42598e3202dc9b2860319820bb4965833712ce158c47d42478e3214e47038930848b128428a87190aea14dc301913284871a64762421f84fa42720cbd0d9215d05f60b5810e829305244e589e3038a27b20a4ca6f15a62992099ce0d0252363a08ac77b141d03ce08193c2814f0e9480e4059a0fe046a02bc5210daa0cec122811502b2015c02c80f3048e20c483580a714b103ce31986f50a961444210849b0d3e0eb4348817d246a05245124059920a016402b85ff0d560454319858302b20bbc36a80f308424dc42e787a10a8618d412085d707ea0fcc93f86cb1c82223438f80730f36459c75a8ad52256096a079c05900ae17fc355858301e604cc43090c9103a18d440a85d107762e52079c5ff0a421b549848b750486284202bc6d52706016410f80f30d56045400485830c660bbc02b849509b218d471292650c3647148138dcf26b903ce1228247106241ac0538c0900ae2fa424a80f2814f0bfc3138197014e2f72123c2450daa206c8b388611811087e02c8699022a18cc0ac82ef0dea152c2888421043e1a7c34886930d1648d44e88ffd1311087e21085110d3218cc2c180090d562bbc34a8989096250e471c4059822a091410f82b70a421a9436a8059048e20c4835938314b5091e10f86d51036459c4308c0a80b34dc431a8058848b18dca608ba703ce224c41a906b09a628ea08ac245048e045412c85210daa09b40e1939904c22f22136ca3104c317fc98442598daa096437e8b5d22ce20c48358a0c84b31b54446889522ce1f4c9898b5c848f1b54123938300ad091e29086d5092a153c41887a722ce3aa2122c21f12b61b545e593a122ce20c483580a7177d087e29086d50ca2194a08ac3db0c6e2e9c2698bbc8217042c0b6892c80eb281403a809114150276355950680eb01d408d8a05004a28049c14075940a27f44ff809d139a189c03a8a012556233a03ac245043e01d44fe82bd13f6189c4ff84b7013a273408a92ab18b6299a03aca05043e01d42ff8a07048e27f48ad89fe848f087c03a85ff140e02744e689fb048e2804781811525563152123c21111e901d6313821f0e2e1aa412281f500ea27ec8a5863303ea087c500859b0a2227fc8788a07077a33543648cb680eb07d404e89cd00ea278204ec9ff013a281c10f8245048e27ec02a89f7140a27846b7829b04260d4a123c09d140e27f48ad8a04813b152c10f8717048a160c320809d140a146c4fe931703ea1abc5c882bd13f509162f98a04843f281450485fb25de2782105c5df278a215c8a9415d842207d42f88d6f02ba167c1d189e882bb05744f882111ade211441f820b14d227d2105c7af20fe27843e9858f06360cc486289e282bb08440fa85f11ade1c742bf85e31076211441687af13d6057483f89f90c6a2784a8789f483f3085ca0a859683eb231402b41e9a65e0f6c1d083a30bce03fc54b41e7892a23820f2c07b16a107860e38d8483bf1a1c17d410b8356042a0eac12905ed0656345819483a30094444400d81a600320e5c58712bd072638081ec829300ac0a441a7836a0c0a004c6430011068e031878a83431a944aa419faaf2226a0cbc6d715d106563429008830b18ac913417d8b06187a0bac4d72001059607f816482c342b41068df480af288402b8fd5174250a45cb415f8f9643120aec6a70bda16b20adc6332076034c7ed41538c4e3d6a09dc6e50dc6294209cc62b110104d66f983eb1bc104767df91b48237046c04581031405046e5a481119d2a19d49c1410da5a619e4a144107896e4f1a055c629220102566e686c91be100f6082808a806717c49974025804a14cc38c809c804b14cc08d93fb007a025426b92df0a1e1aa434c8ba32afe21340558013020e043436480250dde0b0416386970a06188417e8ac4804b046c01e809509ae143c299957f004a4b7c01993fb01562e8c90b871927de0bc43068ba502a5043608d803d012a135c4634107974a143c08d8ba30a6600f4abf80330a1218349f7802525be485c04a84d727f602ac05b80d303120432055c1b509ea3f1203bca291ad100ce299850f08f211fc0834025821e0094354811a804b00f4abf850f0a664b7c012869d006614145658c2f02ea122424e9099084a183441993ef03ea1804a2a802319ae0f846674033807a55fc34e847f004a14cc38c871102b2025428793a525be1a1c34a8adf015605d40da817326fa122424e8013016e0dcc05c860f0046137c1b890d7006604dc6668d55206e2d6403b873f0f22091479840ab8d2a1c643438adf0d2200f4abf869d0a661c440ac850f274a0254055854b0a12185c210860d1066061c89a811d013e129c1b980530222435c26f8033004604d409bc2c70d922b1209acbc71bf233346aa8b591c6e462208ec025007a55fc28785330a12238c34e80ab007a55fc23f92df0a66143c57684ad05ba011201ec03d023702ac022410d81560c6201ec6b1174614cc38c941314fe02ac96f850f0c8e00f40a9860d06324fba085c16d1659)) (q (ReplayFast.packedGroup 6 0x483c0b68f39008e3b3412b808319ee07da12bc0671d9a01a479a80631a8206f40fbc1f7041a23f2023c06700d23cd40318d41008e06f40fb89af05ce2642102c1030115080e0bc8147062a1a6435682af1166080c18782c70496239c10c869900ca01a403180e10d8a4df41508611086d0386562820501c1080e157831500c2019403480630a261be40a3833f067a39c468e830f08461d54125861919e2243206ec8eb02f2019c10680dd126a1b5c315840081bb0abca3481c911ce251c49580fd0daa37d406e4179840605e4032806704ae097417c831f0f661f2c1a89557052e23f40e388a284bb019403387a51215095e08d88e900c6019c03a81c7052e083412b90e4840b09dc86a420391d60bc448741f79d423cda0f7c8a3053622aa0dec43f24ad05e60bc949d03de06f49fd9197242e185c1a48061016e01940338d1b1cca034416392d0837b07bc0bc806500ce06f468d81f704063944067956b10f9080e03380651cce019403382a11cc60d3c14c88ea83ef05e40f781bd0e16019c0328e6d03ee059c30e41f780ca019c2c1858b05fe3c9473485ab2ab239720ded49d0d521a6430b87fb037a3e8485b41ef82f21aa434c81ef0c2e465c3fd898d216d07be0bc825d0f821aa434c806300ce4fec8cb81b51c8e350416086130d2d05e638b869905f605e40f7806500d2019c735828103ee059c10241f780d201940338e6b03de40fc10187a11cc219047388e7f05fe1c5c354869900ca01a456f86c91cfa169c74141ef85f6019403480670ff60c0473587a10506183c30a8e6103ee07bc72d822f1cdd0c0617d825d8e2e1a640bcc17902f6097217dc6a90d3201a403180671a8a2e2417d93fb0ff6255c3078615294d0bee38b86a900c601a40338d4517121a6481f90b7040626346b295971ab22b7c1648d5d054234542688acf1aa10bde16087fa85cf149c4c0425d82ce1bca0b4c13906020c540b4831504b905a6173810305f605a447442e780c6019c45588a3114e19bc3db879f03090976032806711e61e9448a416980c6019c081825d05f6247209cc13902d20b9c45a830d11b203fc17d830285cf0b9c17b830d11390bde173810305f60bdc186c3170603059ca9c42e785ce1dd4822880b020a47b2173c06500c648e20b4c909136a019c3ce4165a41a25ca09cc13902ca05a44648165027205a44cb89730206309a0b4c2e7060205a441187bb0cde0c0e3a88914860301a4032920d10461eec40f87f7103a202c613871f0d32018ca5681050cde229c44e8d710eee22c2173c2e712f90bee920866e85cf22f44b193730ea224620b4c06500d248347e5896082cb04e44d48991130212ec032806909de208c3dd866f0ea2046a09cc16502721d4438f869902d2249c36a82e7122a019403183b902ce405c46942e78c5623a20b4c66f0f621b6403280672462247c315890280ef0bfc031806700ee0b9c6998d370c2e168c69e407785fe05a403180671a92185c03b42e780c616942d38d610c2e350a0b4c06900c6359c69c413982d223940b289c713521b5417381c912b649143fc813912110b9e4da8165124619bc3d8893f138d05a60b289c70daa01940318169077225ca0b4c62b12110596173816502d2248c33787b70f3e0b760318067136a46b448441698e360c4c1989147131605a447281472a321c2418686170e1d05a6032806312e60414a04923882cb05a416e82fb02ca043c3a8806725560bac82c87a11b6d0bf62dd954682cb05a416e82fb00ca018c33787b90ef248e40b288b485f70bc417bc75111a50bc633782ad0f6a4114a38416982ce1a6438d9017119a019403182f702d20bc43ba42f781fe041445a42f19016411415d867f098e23ca173c9a911fa0b7446f820d00ca018c0458105247250ac3ba42dd8d321c6c18b816726f90b6e35a804485b302d47cd42d38cc653c42a742bd9b7204a471642a986660cd2152d0c100e90a567538eb10b2a3a32149cbad03e90a46997820f27d90a3e087829f116e374a146cc450de50a262f585f314b108d6ae5807b03863772070c0e1047608d4694427f9a9e01d2139c29927d909be34c86a915bd09b65a8807484cb0834108938b099e2bf2130c5671751096e10b8d75095207d44f2807b1de5069e10881a684b336b483b8a2c848f0eac1cd4245a412435a121c5d922a5079e290863703ce1f242498ba709a507ce315810c834f08345814175a182046a03fc6b10a2a12841ed84290e3200942a581750d1201fc388870d245615e40d391b305820a249b286031cee3d247c28f8f1b6a033423480010932099488d87fc80ff05d428a84a10e3207cc4a28243019e0ac415986331c1601fc715424382ea1a4c28a84a10a6e091c012853b03e61c644a291bb1e4a21f4203844326b507ce28a84a1048e05d4344869300a6135c2b193650c06091417682c1208e2ae44dd8633129a268a0bac5150942090c12381f309ae4bdc0ba85150dde286c1cc81d9068e43320bac1f302ea090c97b83690a2a128437784d7245614dc38c86eb1436091c0128d011b6a38bc12c8341063109663fd82e90c26014a0f9c51509421c6412186eb15be1bbc50d824707b6152c9b2860304b2096c1ce81f31be637a46e9846705da3c8c1ab836912ce37046eb8d9704c2036c7b14261885211146f780c700d2) (q (ReplayFast.packedGroup 6 0x56c37a802707b6023c36b82b504121e9c41b907f16610166ae58058814b11fc3e2406384fa4062013d09b0bf64b2c01380a5043a018c4e482171d7608d477b421d804e426c35a821d003a2e6c011421d8046426c4b8959f07a61ad40138d6c814b009c0ad80a51f79009eacf909b04b2009c00b821d257602a212cd59f14fe259c84d8023150a4b9c12c8649093908be7148ae682b7002c54292cb0a7a259c1178f6302b60e74049809710d620242fd8837173a1b6433b84c5167108be036806f1bbd083e049921c84171c6c87641a99bc60fbc6f4413f97f62f4c52480cd82060442034c0cd16ce2b340348b69053217cc10785970bfe0c045a940cd819a2d9a034cb6700d203365b594f5159901a60348b6d019a18d43fd834105fd03361058acc80d3168437a80cd00d204fa066c6a30c6e224494940698c6e177c31380cd00d2198a066c6370bbe189c066866500d301a442a40cd88d206a435186370bbe189c13380cd05720df419383030f5608bc2d7884900d320f4034422f845e41fa181c6a30c6e177c2bf8841108e4e9c4c9425d84260972180c05d141d0bfe58d82ad11b90bee4e7811116cd0be6359834126dd0bc61be82b8808f011c8bd42e7808e428a064c04701910b76023938885ab011c3f542b9808e1d4a15bc299053a2b6a140d383042252a213bcb8315c62db212fc29926c109763178dea84b71bd40574257836a06dc9fd42558d922eb2129c5bf1ea9092e1758337040d02be070808f0746189c2f883db015e19ea01ac6db00690906087807e83e72f6ca0e8ab081bb024c8f040a78422029a047c1f701ba023c02240dd83ee023c0fb81f31616302c3ce8241138603745a241f3926e2c242fd95991ead023e0f980e1011e092c5f885ef041a2c22128cc092a123012125c08f149d07ce0118249004628440f9824916dd07ce07081f304930cdc98482eb0bfe081a0f9c1f315a1081e38b86a90e22289c7f98b2484070a6414e8ad083ef068460641ef84021d820f6c3152a7107260818fe283434e0c0c2c6750cf2084415c417b8c560714a18417982f2094c12a8c9e82f331fc1288c8082e73cb45ac82531da505b6a6a810e82d3040c0d0416782ce41247a541678cae19620b2cf8f0b4e3dda0b1cef507ca3bba09fcb6716da2d6c5b44139838e022a070cbdb01c213ec59a40e197b608442f9862701c24acc5ef40e197b61d445b1808f17c24e0a067c47d1f8d031618b832f027e03140c6818f1aee4a62025ca5b0122298c0258a17019e01d406ec2ad2b3e237415b40cf8096002c50b4077a0fe01d2034c5e5282d019e4ae867f14cd012e1a6804a80cb0a64336406398e21c1a030c6ef08aa54a45cf8192808f011c030886b012d018603b879b00c2018c033806504be23ca032c0670f360184031825f11de01a4032881b241a23e43d9877300c619bc91c88e903922332033c79b00c2018c03380ce80ef1e6c030806300ce01dc067c185120501de3f98077008e17ec97788f280c3011c030809680ef01a4031862d2499018603080770c4e5684023407790d61ecc337800b12390186475862b00c6019c030886b0f3624ea030c0470bf61adc3508932808f018403b813900c2011c3ba880b125e4d044994061819e011c032806300c2228a067c20d0536018c03380dc808f011c09c806300ce233446a80cf041a0376394867924c5033e023813911aa0a5c4664077808e04e4032806311aa48e44974061838203fc0b187790fa24e4a023c04700d2019403b8799103201840b2899680c301dc3cf80471212018401289c70daa18ac4324077808e0b72030c0471212011c03089970dae04e4931894280c3011c032806700c21e944914061808e04e44a181ed28d222cc4ad89c7063618c436a9276808f04e40b4820302f21a6435682af008e018403b933b019d01de023817903ee0c140b380dd062a1a64034806300ee35646ad80e11a4e05c437986c71ac50386034806302e501de023817903ee0c140b380770492080c06e83150d3201a40bd816d0de61c5c09d899d01c23d94755834f1e81038603186c70d8a43dc0f78d75059a03820f7c067114601ec0f78d6f1fb907de0238179055e0194034869b03ee2e2473882c721ee39841188e5a83ef018434c8179055e1ab499d8203008e033e30c889e80c3059c03b8179008e092415786ad04060c5434c8061003200b40a188bf28ce0cfc29f814300c2019403494990dc614640fb90b5016e36045c48e81019e290c0968e5683ef050c00c80a32a664d0c0c441278d5a3eda03bc179008e092c10180770432092406e806900c6049c5c4830518da356c6938173869e0a846a8412780ca01a40b990d51cde08dc72d407782f2011c15786ad04061a6499d861928a654dc261404782f20abc3568203062a1a640318067061e503c1848047058e049c16a90bd1a8e1b1c3648d71216a3fbc9a78076824f085c0bc8315055e0c241018047058e0c3c0a186ad0d32018410381270e2600c499d81670c41049e0bc8315055e0c24101804705920b1ca07830f00c6019c0fb8d111a56049c76882371a7d049e031800300ce049c69141f780d2019c0bd816d010607dc77f82311d9d07de00e86991fde33dc0b386f30d8e1b14206825a808f0abc18a830f20221ab434c806900c6019c79a8d412676) (ReplayFast.packedGroup 6 0x4ca41fc8027001a1e8434c809380160112006c3f9004e024c143847f00be0a7c10b86e90dd61b9c06a91a901b20314069800d1c1206f405b8571003a33c40a08f4e81b3017c2fd86991ef6017a06ac05f042e001434c8173029608f464040c5800a05e461a8c31049e30ca049c3f900be177434286830d3217449b2402780be17743428683004d017e02f809f080a024a02fc217000a1a64304805e813f085c6468005046e32c2049c217000a017e6598039846e3242013c5d70495004e002823d1945001602f80050026036423d84ad00be001480986e90dce40f4007818a8027001402f90130dd21b9c00980272079004e0098005075e00e202fc0052b8a001434c84ed000a07d434c83e709be334a01cc00503ea1a6426f8ccb07da3382013cec708ad004eae28005a5761ba434186890dd61b7c34c86e7000a0354009810f006e075c1b68361051a0b8417189dd04f244a4092802b004e0024116403781aa440a009c00500261a64176821723e208c4869800080271a641b680c4800b004c002821702b217741ed828b0d061a2434c803905da0d341ae805f18e6321c0cd8093047e26f4110803705d205b461f409398e6067c133405f800a004c10b803900be01ec34c82ed04221a645fe8beb26e6002c5a5405f8d32085c01c82ed00f6025c435880902e61774108820d2646030408188db20c62c24a7d825880731a646158039009632141088a470d42083a01cc123013d004e08780050bba0f6c14586990026088402f8039265e084411f40398d32012c110828b0dd21bac36f86e718760a3476c82cd069a08fc61c82110072437c7eb8a3a80bf043c37486eb0dbe1b9c02f8c3b051a04ac1668c3880bf04a4096824118e9004e08780050bba0f6c37486eb0dbe1a643738013009605342a58e3b012630ec1468c4b018600ec02f82ed0e760d341ae8783039e066c624409382e60a2c37486850d061b7c976809710e21cbc049946f0cd618d4611848d0bb615ea0a6c699009605cc08786830dd6137465d8c53265e4bb4176835d0bea259403a4013821e1a640a6801309ba31e40968c52829b1a0c34486991c5243bc1764013800a1ba436f810f002615ec1fe85791c761a6437381bb21fa027c015801904360bb40bb827d091644dc068886f015a05320bbc6850d061a6490d4013800a1ba434286830dbe1a6420285771aea06ec009921e82db1ba437589a11531048e63a86e90dd61b7c3738255025a06cc14680e902d9027e63a86e90dd61b7c3738255025a42c414640058d32027c8798245000903160ed9252813f001412280c5000a027c34c83db0d061a2437582ed06ba17ec04b8c7b10d61e9c0ea8c6905d2048c0959129054a05dc7db41d5859a049464e920904623242062c00502e60f6c14586e90dd61b7c373878f03ae09141ae85fb012e331c63d88710e5e03140878725265e4bb409181bb19d21bdc9e9412383aa31a2062c09710d61e9c2fd8c7b0f1e1ba437586df018a048ca6a81b318d204ac0ea82a4824717ec63d920902463244634812b00f509162fd8cc083af02cc05886830d120db41b0962b05c5067e63986e90dd604b41228c3f0366048c0b641778dd21b7c34c83cf287a11fc0bb8f96800b001404fc6990142027c06a80d103ae085c0cf804b029631cc133c245025a42c461f419f8dd21b9c056819f04ce01ec2fd86e90dd61b7c3738c7b025a04ac392899918d1099e2fd8c9083af035404f869905da33040eb82618bf6012a0ebc69905da31d4096825521623b62026c6990099001634286830d32445489282a303ae00149b24245825a04ac61c824518c1095612a8c64847f012c11f809684b3083456341d78d32075a12ac12b18e9092e34c936484830b3462f42358a4245420f4c1c703924e520d4d18307ce06a2043c10f1dbe07a46cf4023810e00945ed86d702e62fac3588afd046a008c26b8d9520b617740348241265e0582120c62b05321b5c120423595fa18ac14c821715ca021c0128bdb0dae05cc5f585fd046a145c12580690542165c76986c901e1092e11a817317d625b489d42358bfa085c5728087004a05cc5f5823500d2416c087932f1b3e1b246d242358bfa2bf43158299042e2b941a682350542165c3648ed28483145c078423597b61b5cad680f10a2a2ef2043c17317d61c5c11a82f91672021c57e4235811605cc5f58235049601a211aca3b038e0d3414e93930fa62bf45728217054218ac64186dc843b1e9c140420980de01c48dd41dd8c562bf20d8c49505a505ce01082da82b7023c5858b79156a125414d915c817f09544cd4063ab3e018a054cf2d02e6516c6a6406381de018c05493650042085c05f40a981de180a031c0ef0c06259c32392cb04c24b2c0d8836d042e02a403181dd1ec5018e324864701de4b2c0d8875526ca0db4010814b1dea21fc56292af04d50166388848b0e1d009e90480ac8043009c18b815b0e361ac44b883372596259c02c92dd03b62504005806300422a1202cc09710e620d443587a72596146c0138967066e25c4358831702b61c6c542800b0a32016497a8209059e018c010c519062e445401087150102439c3de4209837e154a013c0270412087404b886b0f4e21b4005815b0dea0f6c04780592b3a3c146b790251bba41fa10ed59f0481082604b886b0016))))) (q (q (q (ReplayFast.packedGroup 6 0x18d424684d703ea1eac39785fd29ad027603f855f0e3a027403f93ed0d52157c9b1801b20720b242b884d703ea009400681f9040617c4676420380ea28fc4f441f980fe157c38e9412813b27bc581802326e6504c563401b80fe157c8cb84d70d923f9c00d809c81b70cdc89a409d83ea46dc66682732111006e03f855f0d92135c06d95cd076a01fc364855f232e006c04e40dba32e00bc917809da36e0bf49b5407fa002252c04e8a7f0d5207e43fd80db2162049402982c5003200b42d880d900fe0eda06dd05b03f20a849fd809d14fe085c11f820f044214542ae930f1296036c101420f847e07e43fd894b20b600943548d01041e06f62dd81bc841f40040fc87fb186e083a11fc1f90ff640044a58a7f042e145c1108c3703b2080e67387fb29be16ec101422183f21fec800809d042e416c012871d0af644d411090db044f01ec76d422199ce35d45c681d4841f085c67341f9a0b6400416382170542339a04ed00112961aa438e81f9013a083c83e409d83f2416c1509001042e1c7404e826f0586339a0fcd05b054229fc10b871d03fe07e40fa809d094e127c1018ce6841f192c2dc82f702b5080e7f98227265507e6800894b07b6339c16382c303f218120a8c0250d52095ca6481d1164605420ffcf1b080e07d20fcc6a90ff616c42dd80532b6907de1638ac4826b23dc09a41f38d9217049b541d789ae157c069906d095905760ae89ee830b06245d987bc817b2dc40c2938316e1001600280bc83ab001488941cf800a2b720e2c0050b9506f60028db48363001446b41a5800a405a0cfc0050e8d066e00283b0831700148b0417b800a2b0a029c00500a505e6002830682ef00146b8416d800a3a2a0adc0051a09053600285c68297001420b4123800a42da077c0052425038600289a681b300148ce40d5800a47ca066c0052a6d031e00291aa818b00142b740b5800a07fa057c005072902b60029210815700141c7409f800a1bca04bc0050d2d023e16193b480e725ac8e54067a07a11eca43405d8a220032013c0b50839008605581f4801b00340fa802700ba293a006c00d07b60244047400d801a00845ba8bf1149e2f6c9b987511685017e313804d8be6087414e9314801b0034013c027019a0382021c05d03e9009e01381f704b6293a006cb09009a18ac0fb86d5001a08343e68b43062a0abc021404d8dea0a6c047834d041a17f415081f90041010e106829718590086022804300be00840058b428043010c01081f71612083444c4043981617cc02186d504ba2c2a021cbdf011e0f6c2cc8c0a807b12440fa400d801a293c006825b03ee009e36a802680270e8c0fa400d8026010c0064013801a00f4006805d011e03fc9aa400d801a01cc5ba8067001a01cc07f8ad100ba07d4009804d2a122ddc1098eb680e701cc313805d00ce07040fa8013009a00343568d950422080c2ee835525621f2a039c05d011e019c0e0804d03ea004c2a5872d0bba09442ab8b0880cf0134536805d011e07d400995091566003454186370d022ac2026cc0b156a017404786d516160bd45ef4043a8822f6a01ec88327ba2a72009c013001a00f45418b1d05f604142678b6e807b004c01e804314ee0134554829d0f510136009803d008601340fb40438086019c0478495053a4572033c1c5168636145f8404384b62d1c9c1403d802600345b9811b180a38440574013802607dc36a803d27062ac201ec013007a07dc36a9383161100f60fb86d50c5600f40bd8067011500f6006806700d1004e37a808f0682004c0218c07155e1fec31a85fd160e083401e82428087004c02186f5001a01340e2815b0dea023c24a8341001a4fec28d855510721f4c1018354809b096c55840438dea023c1a0800d16f22dcc3fd84950c6a17f40218855040619a2021c00d0f4e2b44021825e8027004c1a082ef0dea023c04b8873106a00340268ad1160e4ff4536404d8dea023c358809710e620d4438872f0bf618ac02681b116e50136047809710ea1f4c438872f0bf63f3494f90e5290a11ac24b827503360bc41954013812e21b443581f70daa459c8568b08801b0134009800d00bf025c43580210d7207da026c01303e6003201cc1c91061004e009810f0ea20bac0778b470a7e009c4418dd127062702013d383149d004e0f881f50ea2017403a8a3713ae132c527400d98162ad45ef81050221001610b800d000a08dc1198c7c800b00146408231192d00360028699001a180c9b28cb3042e00e2006c013013e01cc013800d00be0132039c00d0d320f6c30495d680bf085c02f85bb0071017e0fa82170d0a1a0c2e8840300be196c672404d8d32027c10b80270026168400680ad0b76182402683db00e63342056d5d7081207d204fc027002600342e085cd19ba196c6754073800a574466f8cc904d20b9c65c82c7059a330c0d28c6680bf08dc645404d8cb608dc64a4027802616840068005196632bc2e085bb018e32ac65a83e5004e30d465182c7059a329c6318275034a0b9c443804d1951009e0028cb3195e085c64083e503ea1ba434c86e700e601140a580ad08c2100c6584013800a08f40068caf07de07d42ee8657196a17342068027002501367b48cac804f1a6432e80051852009c17684dd0bf60b1c4a08f5f26020132013c69904c1003604f805f0d32) (ReplayFast.packedGroup 6 0x286209cc24f1ee504560348139022905ae0b581e284c3147c522403d807a497a12fc23f04bd091e6e890b1137104de7b781f51ee904d6058905c823b1a944df90608127414c82b404b81f2083a012c11d009604dc0498103004a4fa409a4137826e04760258025023a048e313810c823b189c049811d16a2084c0914059a3b6016419642459c3204a46cf406780ce12a2117c13f0a4e2a2210ac24b04c1006600c8dc684174e0c117405d80ba07cc22b41d19d0e3f0c2738fba837b3db40fa8f72833f1f4c93d418d834a00320bdc2af05361f4c3d1817a80cb160c032417baa023f22099c485112d02861348f7c8113051c0d281fa80fb276c52a941b142901162f389c4802b00546e9401983ea372200ac0151b8e41dc1258dc8802b091c1228dcd27023722007c00f002a07c422d4015801e116c00d92ed04421b549f6825d265d003e07e872103b6145c18b956f002a0bac390851703b6003c2bc80fd2ade05ec2289403062e44f40c680451f7226840258ced00320092022c4df2165006607e812d025204cc2ca8e02801f03f40ed8517062e0634390956f001e034493c837f041601f405181b725ba002c16582c112ae067c10a80a0801f03f40ed8517062e0634ab781b70e42003c0e8800b040600640198088801f01140ed8721062e0dec15180fd0a2e06340db912502f609ac13e82792ade003c4d08215037a09bc345862284df03f418b818d036e0dec8928215037a003c17486930c4509ae35890be802b0dfc04f80d1002909a67c184e71ce5099e18a8147061d098612a8f8484b701740f981fa84b30f6c1d441f587c207d212ac3e503e909461f581f4849f0fbc0fa424b87ce07d2123c3e903e909161ef81f484830fb40fa423f892a07d2111c3bd03e908862fe81f4842b13942a4420f89ca130a101c4e520dd0036283800c83f7142400641f98a1a00320f9c421001905060a0800c83af13f400641d18a6200320e7c53d001906f6280800c836313cc00641a989fe00320a3c14700190696289800c8337143c00640278c66009a0c3c63305b1061600d8344819f01b4067402380462fb20b9c62717ed058e0878c46800b0a1400241578566073a0a8c589048d05162f881f481e7046cae58b5081430514006404786420c8c18d84b902b21a6c09883fb241a13c437b834f0cce0b7406587f1008e49a4079402581420092025c0a1009504de0508bd4826b02845a0412381422bfa08ec0a1167903761098b5081b70c149fc40c5aa46003205fc2af012d02860b980a100160b6a05ccb87155502b614c829d15ad02862fd893715ee037204ec0ad0361026e32d8f46810f069400640818a0a003203fc39f03e9011696e82a8804b0094022800b170101161a680448067146418b818a804b2d2c01290c100661eb2030cdb1001900ce407859c80531b6408192be804b296c0818bea803b047482d8608803701fc26b81f50036018405f802500fe00cc26b918f005e00740149039042a2b1467182c70ff500a603f803309ae463c00e802f2332009436485c1117100960308033003601fc26b81f5017e0094014918e804b087c01985390a6e02dc068806100fe158c00d84d703ea02fc8c7802d27ee05440c4809d00fe00cc26b8061003607d405f918f27ee00943649287042e0a44043406180fe009426b83ae804b01fc01280a10036135c81889a2804b01fc00d84d7206200cc2ad85630a6e14e401280b70172020404d806103da4bcc1c58d0f0309026e319809a817301fc00d84d7206200cc29c8537016e02e403f86c9006614dc00d84d703ea085c0629199240a404c22c80d103e5031610b810f19b60a449dc40b980fe043c019801b09ae07d410b809d068606a499782910bee058a04ec217021e04d499782910bee3bd41f58eec8067465c3549363003601fc26b81f5006602fc3549363013a0b1c03f86c90172135c38e9217003607ec1d785150af23fe4562409da42e465c01286a9207206f405c869300fe135c7d68bb3013902e603f84d70d524d8c8cb8337242e009404e80b92072573415081bd26d502e61608bb30335027603f84d7003607d43549363232e00cc05f406b8f42412c09140338d523f9ca369039058202ba00dc07f004a1aa42af9363232e036c00d93f7201e00cc066809721ae0b04168936a806701fc26b801b27ee157c8cb847f004a403c0fc8d0f0d524d8c0919187021e056406d856903ea182c2c58613018a08640c3845f095a02e409b8d55206e33348338f308037006c03f855f242e1aa49b1857100d60274354807f0abe465c23f801b00664d8c06d857109ae07d4012800d0dae1c740eb94130312055c0e88e29099a1b2489585f319d907464f589e910ee279a04ec01b00fe157c3549363063615c438e809d03a2504c03a81d7031204c496641d180fe1aa42af801b26c6485c2b8806a813b1aa403f855f0036485c9b18571013a01ae0e8806b1bfd07460c4822300da127204ec6a900fe157c8cb847f00364d8c06d85690ae2135c01281d7095a064c0c48363062a055c0e8920906dd00ce96e88d101a655ba00dc6a900fe157c9b1919701b615c426b81f5003640e4164809d040633b401982c711d9080e03f855f232e18d42468025001a1b5c10191d12612273a101c07f0abe1c7410194130549080e03f855f232e)) (q (ReplayFast.packedGroup 6 0x3ab403188671f02060403c856302fa02840fd4079805a136c7c0406380b63ab40d689a1024a03d47c0805b1d5a00b426d85630ad600340509013176606f202dc02d025a263c6e68999052642c405993f7204d00b6001802d1d5a04b44c78dcd01d2435c8588ee30f1e08dc7a1402d804a000c03181ad0d5a26843e1812500a600b47c084d703c654ccab590bb1e86016c7b983fd07b2170c0b38f8480b700940018f8109ae00b403c8eb900b636ca03cc025005601e2031c003004a219c7c084d72ad642ec8c58f4300c601e62ff822d28ad018e01280031f02135c85d8f43047a3e1202dc0251f0a40e437181a50a321b3419686ab1f06028411781330b463e1a02bcd570049015600190db27d500f610b82211db900a6001821701820adc1508c82804f000c10b80c1056e0a8476d401580260514ae4400b80060094034810f0016022c0f18115002a03fc61e8d8b1b261b246cb829d0d7645743e5865d106d005600180690d761f2c10e8a3a8017009400d800b1482024451d400f844218a401e400b8086009400180ff00d2070400d810f2a12135c6ab800f002a4bdc91584a11a023fe49308655001500560438bc0801f000c07f8069038218a4005c00300d24e4c08887cb249e008a002c00300d208749ca4003804a0bac0318025001600140018029001e12dc00a804303e2131c9b9880710223f4c3b38027025e1d4408d81c314fa530453d4027804a001408780271b92005402181f1001600a408b84d11ba21e5416b4027804a416c00a804307fa4c2200ac0250016003c25b84c710221ebc3a882a4801f00940058005021e000c82d800f147a009c0f880150446372402d811f1b8e09446e64027804a00a40078a41000a274c005808b0ea2015c03a400f804a4c240128005021e010c0f8800b0bba00640078313042e09946cf40198222008a007c0250116002c002810f000600a438f85211ba21e546c5837f06f2070c145831b15462a8431386fe8017002c0148bd7000604fc0078af9041a18dc2f58242801f002c0028a3501fe2a6a005c0050016040c071400b800a043c10b81a71b3d000e0129123005200140058003004e015400c8abd0172003c11f8ee3004a14847c191232b9a41d48c781bc801f003c04c808a803301540058029000a024499986d90031018e0148005265e02449764055804a009c891800b0006001402a8063241257342fc82511b8d018e002810f1b3d0156012930b000a3b8c8e08094804f002c106821115ca27bc581937327150066014800527062af2001c02520b6000c2b880d7096212a423f8186802b0014007810f0029000e0128029000a416c1a680270a96003c2af8569021e362c6e8819d00aa372400c84732446000c031813123de0b5c6b980750346134496483251495018e0128005021e003c82d9223176e000c6c580c30abe37440ce854b069a35fc6928e45039a35cc3bf874100f210a481a8fc5024901566e89013230e372c016839302aa4eec0404027804a12a402a844f28724c2401393ad06ea00145d989ab029e40fc0314027800a12a402a844b004d018e2ee839d005200145d989ab21f248bc69280a914e229ac0b98a7480ab345c246802906ea085c18d806300aa0304ae58377034d018e827902d00cd015677081f51dbd00a60758024800b0014014831700c6146497a8f1e805300943a880288067081431b811c8053009400281bf0052034401982470daa164c02a808781222ef2019c0d100521b5400281bf0b260a7c0ac8025062e1c7c4d88a2a805300940688005037e00a403a86d90b2601545194029804a034400281bf0e3e00a459f81c9106215640198b32805300a401286d9261217741188025055a1b6438f810325b2430404390452b1900a601282ad0e3e008c01492d904f9034600281db0116046c15680d114ae4b4c5fc40d18db200140ed80d12706294a068c02501161c7c08180d12182021c822862514d1091e01286d50e3e040c7d1827d27b108c612e8b0082b3009402a827081a3081451f808a800b0094002829f075e0c5c38f837f176244941bc908520b60a4c26d902727ee47da025c04b028d00160128005062e448c0f8829f0e3e0de41bf827b02b2416c88a912505462a440689215031206949fb918b232a476c44b82192ab2028400082a90002396411884031a5e390c76f4193a0f6091a002c0250ea20012035c217003e0a344dc4005804a0924012871f062e0de41bf827b0546009438f831706f20dfc13d91231342065435681b502620c6c0688e0f00d6085c67d86230dda391c0c9800501fa00049648075055308c400f429f80aa0092135c26b14aa0cec518428d8182147cae54215849e0852140c1f51f6507460e88281049e09047cf84e71cf10a0612782411f49074631f825103a1085612882551f3904e610a81391ef1011e01280470e3e1d4408d8a3f27ce09f63128086808f011c08d8ec927cd011e5bd86d5055e3b2458688650dba21ec828829b1afa1cbc3e98fd3103219cc1aa831b008e09e60a3869a84eb1b5476495cb111509be89c931882d309bc01285dd207217cc0b480bd03d22f420b4c5f304e601a40b48b8284e70a740e389b7272614843e581c9004509be2f9808b17ea3b24086426b94aa2984290813e84c30984aa08a5684c3149c1304269853a) (q (ReplayFast.packedGroup 6 0x11e020803300ae028419082f7239a06b401680c5060e08bc04d4041810a000201dc6e328f900ce0008163270500460aa805700020e74201833b0dc61b940088999060a058c9e581c319fe0732008c05702aa100c19d86e50dc60e740008011152a0e343b1831b00660234160804b062500ce0e1816305ae189c9e5807c8023055402b840306760fd41ff8001006600ec19781350022010415582b105660abca9e8e2900ea011c36c86270bbe33fc82840478dca1b8ca6a8203044a0464040404180b605b201dc05702aa100c19d86e50dc61b841ff805b008200ec97a8047071603246bc809281930cec02d83b7009208940e280f880770e7400081c302c60b5c01d805702aa016c201828f075a0eac049c8a102d9011e020803300ae0554201833b0dca1b8c160804705ba38a409d81ba808f015c0aa840306761b8c37292f50dc20ffc02d8547016e0204aba914504061d2c06d95e68083016ca9e80ed02d900ce0aa8057080600ca01dd3cb04d500ce058805b222a07146d340018002291c5e88bff02061b549ec862b160500060008057050e146c05082530066297460b812d0072008a019c033298218dc4468eb3101200ec0f38a3a80774d7c07d4001800200ec290808b14a6081413a8047156d00ee52e8c17025a067c01140018002297460b812d0046024c9af4001850e0004019c08b0066294a000c28702aa047c7bb83c1077e015c0008405080600b47b8803b00823dfca6086370926224c7c88259106a0bbc24291790fae3d1c7b380c90aa5056671e89a1218612d425d818c808300ec1df842b04b201043eb4001850e055408f8f77067605947c786e10002168c0ac8f90823f015c1fe8f25023e0fd419d8f8f1efe00b47b886e10dc610ac22b8bcd178a19748064287827e304c0c08c2114b2450c5f441d183a207ea136c3031501092e138826c847b20c40f7d27b0cbe20820e6c3371b1504c634d8279026220ba0aec173042e572c0ae8ed2807300e482b419fa6be17bc4088237033d06ee10b807b06323b4a0afc0132039055626d80568137026c7c84137a4124daa07dc1c700d1019e0428a5c80af015c07d8247051605540be86e10dc6057c0dd8e55005a019c09b955b227e3b920ddc0fb051605f48928d17005a09544a4824a82bf03ec145817d0b723dd40af91b704aa00b20afc0fb051616ecaad40fb85d203ec7c489d1026a094c0e6951705d2274409a95dd23b211040dd830c81f703ec0f7813f05d2146c65e8287047a304c60d821d2aa6057a143c52105034e0c61041ef85d20bbc7a282872ab605660f7954681f705647c5828105d203ec177955a850f146c17486e10dda18340aa802706661a34293808081f70ba495782fd050e016c10080fb0dc20552140cf8d0c6e0ba401341598bba05620cdc51b0a4e066c124857684a704d4930424b84a23dba07cc2e505be0abc17f40f781f203dc04b415980b605620facf4d03ea094a079cec901e509060058aa283e309040f8414d85860532120c241050107c67d3824b1f3101fe034801300fe07c219cc33900f505a60be959102962a542044003800605a2134c00304d1057600194b2804b0574012407d800601f200dc01b0049087e10f8024815b000c056433b9d72009219cc0031b3101ce001807283db07b401243378006164212bc257004900d601a8024840f081c0124335800638ca093c127004909de00182768667000c56740db8006036a198c003221d094e1298024865f000cab54191800606420cbc003032e009215bc003056d042e001810a8293000c0a4413b800604ea078c0f100490cae00195488653000ca6743278006429a192c00321750c8e00185968643000c868431d8006433a18cc00321b50c5e86c80248627000c6ec43119fe60092187c00309c50c3650f8024860f000c768430580060d7a181c0030de10c06001892c830b061401242ff800654ba17dd41500490be60018d0085ef000c91d42f580062d32178c00311fd0bbe0018af085db000c5c542eb9f6a0092174d00100490b9e6ca802485c3000ca4842dd800654ca16dd53b00490b6697b802485a7000ca9542d1aa120092167d4df00490b2ea4e80248593000ca4c42c580064b3a160c00329150ae68cb8024856b514c01242a9a7f60092153c003215d0a960018ffa854740e401242a19296009214fc0030e050a4e001905e851b1fec012428ba00e009213ec4d7004909ee365802484cb1b14012425d8e2e0092124c71d0049091e3558024847b000c5be423180062c62034c00300d1088e0018b5e83e3000c5ae41e3800629920edc0030695073600182a68387000c0f141bd800628320d1c003142506760018a18830f000c50a418180062dfa0bec5ff004905ce00182a082d71b2401241598da200920aac6cf004904ce0018ad4825f000c4f1412d80062e0a08ec6c7004904560018b1e81ff000c56040f580062c82074c583012d02560128095000637cc15080e881d7000c79040e9847a36f2071c003225500de001803681a302f4061c003009a01a205ec00b154102e600589d28143000c7104099855e1a6c09892bd028d021e00180bc80f3000c0b540638006477a02ec63300b9016e356802480ab009400182b300561ab411682e52a8a54ea016c055005a018c433805b202634340de405b80b6) (ReplayFast.packedGroup 6 0xaa40d481b103ae073c0008217009205ac562801b00822a543488051030a0b043d086ef0c41013e00082c7009705cc5624049842e00040b5804902e6012c204804f158901460e1810f00a1014e00d80eb18ba0c0a027c001058e4d4c146404b80920fe402580012316013c0b58219158a568c188404b8002013c0cb801b00960b1c02082cf05521a44029818512ae06240698e09095e11443d0862080a70004027819702d6006c028c02d27da052497d404f843e4772025c00102d6085c56240498036136a023c01b04ba011a020c001058e0754146403b8daa003a019c173021e002c10b8d9d00f607041aa87cb101241840d3402d805a00cc14b810f02e6310c0b04033805a01a404382f5020d00b614c8173042e4cbc14885f305f60c8a00fc00103fe05ac10a81f08007120405980a30c6610e2000c003009200b400082a3003e05f4020803b1c5200cc8f14041805a0004151801f02fa081c1a3834900820492024c02d00020a8c00f817d040e0d1c1a4801b05ba1d52016c05700020a8c00f8405005a100c024806f00e22eac96192bb120202a447840498092014c028804f00960004151801f02fa081c1a3834100361b6408d829d038e32941528c7680a7013c025800100362f0c0a9862704e50146027804b00020a8c00f817d040e0d0418d801b10be449c82281c7040a05d2027c04b00020a8c00f817d040e0d0418d807504e215f2025c0010546007c0be808700d2012c0d181bd22b6061a025c01f00d2021c00082a302fa081c1a0804b26e608c2025c01f00d2021c00082a302fa081c1a09373020604543f480f480930004151801f02fa015c103834706820d2400d84050806016c22c82cb016e012436b91db057218cc30990690066014c0a781c3021e082a024c0010546007c02b840508060172023c059055100ee00082a30b6a0652019c02b00b60354aac81568003000402b827d003f010c001401182ee4ebc109810304fd00360058aa6800300040b19383006500060008154800705cc0dd40018006011c000805b00ae05f419d82f1002200344d082e31b8a0f341fa88a1003e05cc0dd81671805007e0858079042e0142006c00102fa0cec37286e3008e007c00681ad061d003602b8047000205f419d801f0142000c008805b05e21b8c370876305c600346e283cd114235e454691fa803f1b94371805b29aa00ec15982e2802305f402b805b07f2371417182f713420182001c00100b60124027801102fa01cc2c1801f065233cc02981bb0006300a00fc0570092013c008800108fe011c25188cb02fa0cec37186e107f201cc1ff804b058a123402d864500aa53540df82f7003e0bb4700825b02a21b5c450808319de117c208935d01e651e40548ec30c4e2c0a02ac0010092013c008817d06761b8425184e10c8a01cc23f80cf0366249402a814080230004023804b08fe016c02b84b1095250e4942858301a614640c5863302ae08940c7953d04060042027c0010dca0cec0b982170b764daa024c001005a0124372833b02fa08fc0ae4049808e013c16d82df0092000402b91cd09b601860be803b0675013e0248001008e016c2dd82290b9a171419d81390812055c37190792a7a53548e6821b114a0b4c192876303f2018412282370579012600080470096013c05881ab036e06cc0a08529027a445416f80c70b76173419d8139081254f40248e29043601861308f47046e3b9a027c001008e016c02785b10b76014c16f404f808e00040308229009d018602d82df07c6014a027c33b0dc60004023804b00b608ac2e685c5027210240ab81252a7a080c3b18049114a02044e8848b0a89012602387630dc6016c0278049032203bc0dd836f048a34649c580c1063e0bd2025c05b0e95011e000815502fa0cec37186e500c2019c187806b055e50d41148047029617340b4840905920e340254047800205540be8061008e0c9401681671c09011e000815502fa0cec370804701b656ca023c00102aa05f419d86e50dc6019c187806b29aa3f64023406b8676076c14f822b275250ca033c00102aa05f419d82f10dca1b8c0d781b529aa33c41598fd901390186000815502fa0cec37286e300c20cac1498067016206e40da808d031e4ecc0fd908300a9019e0be833b00ae076c14f822b2459018602b8155000205f419d86e50dc60cf419f82a7061e47642c1800123ba05f419d86e50dc6016c05f8fd929aa051c02ac06b0375011e2c182b48067043c0e1826c803f016c17282e3050a0bfa008c1f308bd000602d80010066011c008920912fe435c1578e2909f601d2008c047000200441088e8c80230004019801104223862008c05702aa00040088033008e0154202802d01960ff40cc801f04223b8476f84672bd244748fa84d10e6a019c77382d504a618f4775401f8422007a02ace35052a04ac10882891dd1011e02d832f006603e40e18195045a4abc015802f05620b8c04b832b041e099a020c02b045a420c09b40338066011c020832d026a43f487f806100a9010602b8155134200cc023803b06761014020807d045e0314092911502ba02b4751407d80ae05544d08033008e00ec19d8405005a010409f8117002232fc7b8807d02b20a0201dc6e30dca2a6401d407d9d5e015c065865708d6196c7c78f4707fa44547bb819323e9)))) (q (q (ReplayFast.packedGroup 6 0x640158005049235bc008802114ba05dc03a80dd13e900461248069034605dc03a82ad025e42540c382d1002605140084021800a006400f8249004205dc7088074804300144f7829b00b60b9c0b9807b0079007e00282710056007c0ce81a30daa4d4200fc00500b609c400c802b053a008400f8a5d09920132010c00500b60b9c11083af008a05cc7a8401f8daa0a747f5886510f604249c1831b0e5e206403a8a2f1476008404c82e714a5006600280b9005a0064082811113dd0066002802b003d001600c810300b600141738030800b00640818069040a071c00286d500a218ac3138afc800b00640818069004a08140e38005004500fe157813080030c540004019804a006200dc2af04f2261c04c4019803601a401f8019002e07243388831111a500429080868037009400d803f80321b5400e4031863a00c41088145064500c618e8ae504420c8a00dc0190062006436a81c90f96006a018c6d5038e4e5441b862b046a2be200ed5cb1d924ef200dd4e3039208f200cc019003600ac00e802580b60b9c021401d803a07a45fc401d839220c43e5810d03de1f9200dc02b00d2021c830880d108209bc0964017886a4f62000c127000100261328000800f05ac00040038002005c001816b02fa002400383af03fe170478e817304663d3200bc00302fa0944000800302fa001c00b816b001205cc7ac400b801629aa003c00302fa001cae6804702e60c6402040078002000c0b5817d001207fc2dc9013000d0026000800302fa00242ee816b01ae00fc00e83af03ea005c25480a51ffe000400d817d02d60004021823304d23c741638f94802f0a7403f4009802e000c31280090b721704123817d0225005e0008003251a12340b585dd037e005c10b8edb10ba0bd200bc009063a0004001817d02d6038c0098fff0b720ae415b80d708f604842e08025210e005c1994025a026077c04040178a4e3ea2004c0d7000605f400493d7002e000c0be800927ae00b40238024803f276404889de802f000431985830412000c132824703a605dc5c740038002091c0df8049023a000c2b88197054e0bb417b83310356005c0bb85190b06062c3198e75066a096c0709285042e3cac1fc83ff011e072c22f80f3012e0a0c20884b500a5005e02480030ae20ca2001c0030386007c0d286d70a322fcc0df802b006203cc00b92f90a3e12e495b914d04ed00c60008003003e0cbc7fc81c3042e05c415781f70d35007e00181c3048e00c43778315009604040008003065e3fe4018802b03860c540c18f2b0096023c16e86c1029603cc25a86ef039609348d48411059a013c0b78217037e007c1ce882b00a6096c5f992b7002d014e27482610a3e14741b78b0480970004001832f1ff2085c5628003038600c418a86ef0f421734ad940318002012408e809f0002091c018804b058602bc055801f8812007a025c5850092000c12385d7079a136a018c0010006085c1978ff9158a000416182c700060cbc0e1824700620c2418582790b0605e40a1820e8063000411482cd0c4a000c0e182e1065e3fe40df804b0062085c015804f01e6014442f92f9208a146c0628d1f0a3e0adc0608e17025201da025c00100960b0c31280030386091c0df804f00a203a40278217096a4adc1ce8b2b229a0bd4a35824a80a301a418e9426809f00ac0144017805603cc0348017009d012e0248003037e012ca9e84db000203f4312802b0812053425a805100531b540144051906e41543e58069063a0d52025c2470b06033200bc02b151e164c04540038092091c1738017202615ac2b185830006014c0e880f700960abc05f80af02b6083c04483008097160c12380f7135a160c0e981d9009624f47f04003875e48148188002802f000412382e700920474047801f01b20ebc00b805503a607640284055848e0b9c00f8d0d00aa00b49f64055812a093c12a8de880a701b403881d080a324f40bb8e74809f0c745e08b2f0f522eea025c2470b06174a024c24704f609240b98049064e012c021831880973d641278f5c80930004123827b0492070c17882dd065e1b841508049011e072c206840b0652035c21e80ab075a450403188a912361e84af34049848e09ec12481c30092091c13d824905ba070c178832f081e0ca406b914100c62494123804b0d2a4d9c34d8e311ce9012e000821702e6012a024c00102e6085c024804b829a2b12024c21702e6012418c82268093091c13d86e50dc6092454a830507e605cc2a89353164d011e0be8042808301ec17d402b82e6085c015804119cd00d66df82331b5d00be33a80348057000402082a1058e0a3417e918b0002016c02082a1058e0a3417e80b50552011c0c28957040207f4017802b0036083c0eb81cf0362188437782c0808f000416382cd00b60104150828d05fa02d415488c30036070c6fd8d0303fa07ac017802b041e00b40b9814927da35ec6c38d891ad6363407382f304c61dba020c00102d6012410b8051008e013c54a80410095011e000801b00b60c9418b8ac5058e011a027c00102d601241ce821700a2014c0c2805b009e011c88a8257158a0624abe82c3008202ac348820f076e00ac2228e1280a7006c0e1810f00a501460b9805080a7014c99785f32b91014e0298d970476360a028c00102d6085c56282c70082) (ReplayFast.packedGroup 4 0xe001801100862762008c00b000602f4082829d0065000e00f800900220014003800b0006251424680130c4e0342009c211000a177400994e0802300142ee800b0422057c045823f00bd0036015801501220032005c005001601a400082110022004c0be8173042e02b417d40118012002c31380050bba08442cf88450f5e178400e806902e6085c15f8105002203fc0bb81e280230044002401d801600142ee8069003a004cae4401d800a1774034800102fa029c111400b834600040c0804700090006000802d0015006e14e8dbe80170004005808514e2041409980e3006500060158001010a2c4c0158001056e05cc002820d042e0bea000c021000218dc36a8085004a0c6c18f80e3003a040c00d401d800a17740428f2713dd006e00285dd02e6085c36a82fb041a4e2c00d801d03da1894a8f40258c6e1a8c06f86fb052e223444789ef0f4e212c08182bb057e19f411c93a68043000431b808502660bd40d18103000a1774121400180d218dc04285a100422bf459c82970bd20002011c00902ed0086960806880130024002401f8c0a001200cc17d0009004614c82fa800b00ac0028011033a02440d140118022006401580051ade079403a8315003e00840d08a5c80430a6c36a86dd284e0ce40bd401f93de02444fa4011803e)) (q (ReplayFast.packedGroup 3 0x14352800d04fa066c6ba8117017500360008005001a04fc00780111826048c00740118a4200e4005400f80d2090404581c703c2256459d831b007d00360008005000f1b549c18a58800b0004006800f000a001c013400f80220012006c02b1841000e015802900064e0c00f800d0016003c081937b000a17746b789ef00f60192001d3830056000c005829d001e05845898af300462b1c6e190e2801b00ac0064011800e08440179382801b00142ee800d0daa0244008808b04be2bf2008c0910daa000c0ee8005000e145c005829d0bba03c2006c04314810026004809e8007003401580030016010c517803b14b9) (q (ReplayFast.packedGroup 2 0x640028001001a002c00480068017000c13e806904822fa431385170186087424687cb01ca0baa004c001027e000c0068103001e002416c8bf3002d00260068517001600440bf80090c4a005a008c1730006003413e801a801f000c081800d04fa043c007803705f236fc01a8237254a368a007c003021e) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33900 : (runProg 6 (evenMask 217) (s33900,get4 s33900 0) p33900).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [36] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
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
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h20 h26 h28 h30 h44 h46 h56 h64 h68 h76 h84 h86 h90 h91 h106 h107 h114 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33900 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3691,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),(R Z4818 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1856,(R Z5809 u107 107),Z1856,Z1856⟩,⟨(R (R Z2713 u114 114) u120 120),Z7179,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨Z288,Z3876,Z288,Z288⟩,⟨(R u71 Z1169 71),(R Z4981 u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z6358,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7385,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z453,(R (R Z4230 u86 86) u114 114),Z453,Z453⟩,⟨Z1484,(R (R Z5276 u86 86) u106 106),Z1484,Z1484⟩,⟨Z2336,Z6894,Z2336,Z2336⟩,⟨Z3245,(R Z7578 u28 28),Z3245,Z3245⟩⟩,⟨⟨Z691,(R Z4595 u107 107),Z691,Z691⟩,⟨Z1659,(R Z5641 u114 114),Z1659,Z1659⟩,⟨(R u57 Z2522 57),Z7062,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3471,(R (R Z7759 u28 28) u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3739,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R (R Z4843 u76 76) u114 114),Z917,Z917⟩,⟨(R u117 Z1905 117),(R Z5856 u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7216,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z3982 u76 76) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R Z5015 u106 106) u114 114),(R (R (R Z1230 u84 84) u86 86) u120 120),(R (R (R Z1230 u84 84) u86 86) u120 120)⟩,⟨Z2067,Z6471,Z2067,Z2067⟩,⟨(R u57 Z3021 57),(R Z7424 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4414,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,⟨Z1562,Z5516,Z1562,Z1562⟩,⟨Z2407,(R Z6928 u44 44),Z2407,Z2407⟩,⟨(R u126 Z3306 126),(R Z7614 u44 44),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4651 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R (R Z5674 u107 107) u114 114),Z1724,Z1724⟩,⟨Z2613,Z7090,Z2613,Z2613⟩,⟨Z3533,Z7806,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3780,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R (R Z4867 u76 76) u106 106),Z1023,Z1023⟩,⟨Z1955,Z6126,Z1955,Z1955⟩,⟨(R u117 Z2862 117),Z7265,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4026 u76 76) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1368 91),(R Z5222 u86 86),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u121 Z2128 121),(R Z6562 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3107,(R Z7491 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z629,Z4462,Z629,Z629⟩,⟨(R u91 Z1592 91),(R Z5557 u107 107),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2449 u107 107),(R Z6972 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3373,(R Z7691 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z770,Z4704,Z770,Z770⟩,⟨Z1782,(R Z5716 u106 106),Z1782,Z1782⟩,⟨Z2649,Z7126,Z2649,Z2649⟩,⟨Z3609,(R Z7845 u44 44),Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z194,Z3835,Z194,Z194⟩,⟨Z1129,(R Z4897 u76 76),Z1129,Z1129⟩,⟨Z1976,Z6178,Z1976,Z1976⟩,⟨(R u56 Z2897 56),Z7326,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4103,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1389 91),(R (R Z5249 u86 86) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6694 u44 44),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨(R u126 Z3201 126),(R Z7524 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z663,(R (R Z4555 u106 106) u107 107),Z663,Z663⟩,⟨Z1640,Z5607,Z1640,Z1640⟩,⟨Z2486,Z7021,Z2486,Z2486⟩,⟨Z3427,Z7730,Z3427,Z3427⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4770 u76 76) u86 86),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u4 Z1822 4),(R Z5767 u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2668,Z7150,Z2668,Z2668⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z4824 u76 76),Z864,Z864⟩,⟨(R Z1867 u68 68),(R Z5823 u114 114),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7192 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z296 u86 86),Z3880,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u71 Z1175 71),Z4991,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z6371,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2953 121),Z7398,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z462,(R Z4247 u86 86),Z462,Z462⟩,⟨(R Z1495 u125 125),(R (R Z5286 u86 86) u114 114),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2345 u125 125),Z6898,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3256,(R Z7588 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z699,(R Z4614 u107 107),Z699,Z699⟩,⟨(R u65 Z1689 65),Z5655,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7071,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3501,(R (R Z7763 u28 28) u44 44),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R (R Z4849 u76 76) u106 106),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1924,Z5911,Z1924,Z1924⟩,⟨(R u62 (R u56 Z2786 56) 62),Z7224,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3998 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u120 120),(R Z5021 u107 107),(R (R (R Z1234 u84 84) u86 86) u120 120),(R (R (R Z1234 u84 84) u86 86) u120 120)⟩,⟨(R Z2077 u120 120),Z6502,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3045 121),(R Z7446 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4422,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1578 u27 27),(R Z5526 u114 114),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2415,Z6946,Z2415,Z2415⟩,⟨Z3326,Z7630,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z725 7),Z4667,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,(R Z5681 u114 114),Z1735,Z1735⟩,⟨Z2625,(R Z7097 u28 28),Z2625,Z2625⟩,⟨Z3566,(R Z7812 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3786,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1064 117),(R (R Z4871 u76 76) u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1960,Z6134,Z1960,Z1960⟩,⟨(R u117 Z2866 117),(R Z7287 u44 44),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4043 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1373 91),(R Z5235 u86 86),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6610,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3117,Z7500,Z3117,Z3117⟩⟩,⟨⟨Z638,(R Z4474 u106 106),Z638,Z638⟩,⟨(R u91 Z1598 91),(R Z5566 u114 114),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2453 u107 107),Z6980,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3380,(R Z7695 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z779,Z4732,Z779,Z779⟩,⟨(R Z1791 u3 3),(R Z5738 u114 114),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2656,(R Z7130 u28 28),Z2656,Z2656⟩,Z3614⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3858,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4926 u86 86),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1986 7),Z6226,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7336,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4199 u86 86),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1393 91),(R Z5253 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2316 u46 46),Z6702,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3205 126),(R Z7529 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4566 u106 106) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1644,(R Z5612 u106 106),Z1644,Z1644⟩,⟨Z2491,Z7036,Z2491,Z2491⟩,⟨Z3441,(R Z7741 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4774 u76 76) u86 86) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1830,(R (R Z5774 u106 106) u114 114),Z1830,Z1830⟩,⟨(R u56 Z2672 56),Z7156,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z4830 u76 76),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R u117 Z2755 117),Z7199,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z305 7),Z3884,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u20 Z1187 20),(R Z4996 u114 114),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u56 Z2042 56),Z6394,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u121 Z2961 121),Z7408,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4380,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1499 u125 125),(R (R Z5301 u86 86) u114 114),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2382 126),Z6905,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3260 u125 125),(R Z7592 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z703,Z4623,Z703,Z703⟩,⟨(R u65 Z1698 65),Z5662,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2570,Z7075,Z2570,Z2570⟩,⟨Z3517,(R Z7767 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 (R u4 Z973 4) 20),(R Z4854 u76 76),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,⟨Z1937,Z6046,Z1937,Z1937⟩,⟨(R u62 Z2792 62),Z7247,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4007 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5030 u114 114),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R Z2081 u120 120),(R Z6518 u44 44),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z7451 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z599,(R Z4434 u107 107),Z599,Z599⟩,⟨Z1583,(R Z5536 u114 114),Z1583,Z1583⟩,⟨Z2429,Z6957,Z2429,Z2429⟩,⟨Z3337,(R Z7644 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),(R Z4675 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1760 u106 106),(R Z5687 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2640,Z7104,Z2640,Z2640⟩,⟨Z3589,(R Z7823 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3823,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1079,(R Z4882 u76 76),Z1079,Z1079⟩,⟨Z1966,Z6150,Z1966,Z1966⟩,⟨(R u56 Z2879 56),Z7295,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u71 Z363 71),Z4066,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1378 91),(R Z5239 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,Z6634,Z2207,Z2207⟩,⟨Z3121,Z7510,Z3121,Z3121⟩⟩,⟨⟨Z647,(R Z4491 u114 114),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5587,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2476 u44 44) u46 46),Z6986,(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,⟨Z3386,Z7710,Z3386,Z3386⟩⟩,⟨⟨Z787,(R Z4739 u76 76),Z787,Z787⟩,⟨(R Z1813 u107 107),(R (R (R Z5755 u106 106) u107 107) u114 114),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2660,(R Z7134 u28 28),Z2660,Z2660⟩,Z3618⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3862,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z4931 u86 86) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),Z6286,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z7356 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4212 u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1458,(R Z5261 u86 86),Z1458,Z1458⟩,⟨Z2321,Z6886,Z2321,Z2321⟩,⟨(R u126 Z3209 126),Z7555,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z682,(R Z4582 u106 106),Z682,Z682⟩,⟨Z1651,(R (R Z5619 u107 107) u114 114),Z1651,Z1651⟩,⟨Z2498,Z7042,Z2498,Z2498⟩,⟨Z3449,(R Z7745 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4779 u76 76) u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1839 u44 44),(R (R Z5790 u107 107) u114 114),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u56 Z2678 56),(R Z7163 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z4837 u76 76),(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R Z1897 u53 53),Z5845,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2764 117),(R Z7205 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3955,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5006 u114 114),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2052,(R Z6410 u28 28),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7416,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z500,Z4391,Z500,Z500⟩,⟨(R (R Z1547 u86 86) u90 90),Z5510,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u126 Z2394 126),Z6918,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 Z3293 126),(R Z7596 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4644,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),(R Z5667 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2581 u58 58),Z7082,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3527,Z7798,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3764,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u20 Z983 20),(R (R Z4861 u76 76) u106 106),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1949 u46 46),Z6102,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 Z2832 56),(R Z7252 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨Z334,(R (R Z4014 u76 76) u107 107),Z334,Z334⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5037,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2089 57),(R Z6550 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7483 u44 44),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z623,(R Z4446 u114 114),Z623,Z623⟩,⟨Z1588,(R (R Z5545 u106 106) u114 114),Z1588,Z1588⟩,⟨Z2437,Z6965,Z2437,Z2437⟩,⟨Z3353,(R Z7649 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),(R Z4690 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5700,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2645,(R Z7118 u28 28),Z2645,Z2645⟩,⟨Z3595,(R Z7829 u44 44),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z155 4) 20),Z3829,(R u20 (R u4 Z155 4) 20),(R u20 (R u4 Z155 4) 20)⟩,⟨(R Z1098 u30 30),(R (R Z4889 u76 76) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1972,Z6162,Z1972,Z1972⟩,⟨(R u56 Z2885 56),Z7309,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4083 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1385 91),(R Z5245 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2289 u106 106) u107 107),Z6666,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7516,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z652,Z4535,Z652,Z652⟩,⟨Z1634,(R Z5592 u114 114),Z1634,Z1634⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6995 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3415,(R Z7723 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z799,(R (R Z4745 u76 76) u114 114),Z799,Z799⟩,⟨(R Z1817 u107 107),(R Z5761 u106 106),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2664,Z7145,Z2664,Z2664⟩,Z3633⟩⟩,⟨⟨⟨Z269,Z3868,Z269,Z269⟩,⟨(R u71 Z1161 71),(R Z4973 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),(R Z6334 u44 44),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2944 57),Z7372,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4223 u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),(R (R (R Z5268 u86 86) u106 106) u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2328,Z6890,Z2328,Z2328⟩,⟨(R Z3232 u64 64),Z7564,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z686,(R Z4587 u106 106),Z686,Z686⟩,⟨Z1655,Z5630,Z1655,Z1655⟩,⟨Z2504,Z7051,Z2504,Z2504⟩,⟨Z3456,(R Z7752 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z845 65),(R Z4814 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1849,(R Z5801 u107 107),Z1849,Z1849⟩,⟨(R u56 Z2683 56),(R Z7168 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3692,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z4819 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1858,(R Z5816 u107 107),Z1858,Z1858⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7188,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨Z291,Z3877,Z291,Z291⟩,⟨(R u71 Z1171 71),Z4983,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z6359,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z7386,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4231 u86 86) u114 114),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1485,(R (R (R Z5279 u86 86) u107 107) u114 114),Z1485,Z1485⟩,⟨Z2339,Z6895,Z2339,Z2339⟩,⟨Z3246,Z7581,Z3246,Z3246⟩⟩,⟨⟨Z692,(R (R Z4599 u107 107) u114 114),Z692,Z692⟩,⟨(R u1 Z1663 1),(R Z5642 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7068,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3472,(R Z7760 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3741,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z921 20),(R Z4844 u76 76),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u117 Z1911 117),(R Z5862 u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7217 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z3983 u76 76) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R Z5016 u106 106),(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R (R Z1231 u84 84) u86 86) u120 120)⟩,⟨Z2069,(R Z6494 u28 28),Z2069,Z2069⟩,⟨(R u57 Z3029 57),(R Z7434 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u91 Z531 91),Z4415,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1563,Z5521,Z1563,Z1563⟩,⟨Z2408,Z6934,Z2408,Z2408⟩,⟨Z3317,(R Z7623 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),Z4654,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1726,(R Z5678 u107 107),Z1726,Z1726⟩,⟨Z2619,(R Z7091 u44 44),Z2619,Z2619⟩,⟨Z3534,(R Z7808 u44 44),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,(R (R Z4868 u76 76) u107 107),Z1044,Z1044⟩,⟨Z1956,Z6127,Z1956,Z1956⟩,⟨(R u117 Z2863 117),Z7267,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R Z4027 u76 76) u114 114),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u91 Z1369 91),(R Z5223 u86 86),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6582,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3114,Z7494,Z3114,Z3114⟩⟩,⟨⟨Z631,Z4463,Z631,Z631⟩,⟨Z1594,(R Z5560 u114 114),Z1594,Z1594⟩,⟨(R Z2450 u107 107),Z6975,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3375,(R Z7692 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z771,Z4707,Z771,Z771⟩,⟨(R Z1787 u3 3),(R (R Z5719 u107 107) u114 114),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2651,Z7127,Z2651,Z2651⟩,⟨Z3610,Z7846,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3837,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4903 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z6190,Z1977,Z1977⟩,⟨(R (R u56 Z2899 56) u64 64),Z7332,(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u1 Z395 1),Z4114,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u91 Z1390 91),(R Z5250 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6695 u44 44),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3202 126),(R Z7526 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4559 u106 106),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1641,(R Z5609 u106 106),Z1641,Z1641⟩,⟨Z2487,(R Z7023 u44 44),Z2487,Z2487⟩,⟨Z3428,Z7732,Z3428,Z3428⟩⟩,⟨⟨(R Z807 u76 76),(R (R Z4771 u76 76) u86 86),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1824,(R (R Z5768 u106 106) u114 114),Z1824,Z1824⟩,⟨Z2669,Z7153,Z2669,Z2669⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3710,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z873 26),(R Z4825 u76 76),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1868 u68 68),(R Z5826 u114 114),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u117 Z2746 117),Z7193,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R Z297 u86 86),Z3881,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1182,(R Z4992 u106 106),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z6382,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2955 121),Z7400,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4251 u86 86),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1496 u125 125),(R Z5290 u86 86),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2346 u125 125),Z6899,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3257,(R Z7589 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z700,(R Z4615 u107 107),Z700,Z700⟩,⟨(R u65 Z1692 65),(R Z5657 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7072 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3503,(R (R Z7764 u28 28) u44 44),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z961 91),(R (R Z4850 u76 76) u107 107),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1925,(R Z5915 u28 28),Z1925,Z1925⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7227,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R Z3999 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R Z5023 u107 107) u114 114),Z1235,Z1235⟩,⟨Z2078,Z6506,Z2078,Z2078⟩,⟨(R u121 Z3046 121),(R Z7447 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4427,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1579 u27 27),Z5527,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2418,Z6947,Z2418,Z2418⟩,⟨Z3328,Z7632,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z733 71),Z4668,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1739,Z5682,Z1739,Z1739⟩,⟨Z2632,Z7100,Z2632,Z2632⟩,⟨Z3568,(R Z7813 u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3787,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1067 117),(R (R Z4875 u76 76) u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1961,Z6138,Z1961,Z1961⟩,⟨Z2868,(R Z7289 u44 44),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z343 7),(R Z4046 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1374 91),(R Z5236 u86 86),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6614 u44 44),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3118,Z7501,Z3118,Z3118⟩⟩,⟨⟨Z641,(R Z4475 u106 106),Z641,Z641⟩,⟨Z1603,(R Z5575 u114 114),Z1603,Z1603⟩,⟨Z2454,Z6981,Z2454,Z2454⟩,⟨Z3382,(R Z7696 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z780,(R (R Z4734 u76 76) u86 86),Z780,Z780⟩,⟨Z1792,(R Z5741 u114 114),Z1792,Z1792⟩,⟨Z2657,(R Z7131 u28 28),Z2657,Z2657⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3859,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z4927 u86 86) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1987 7),Z6247,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7337,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4203 u86 86),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1427 91),(R Z5256 u86 86),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2318 u46 46),Z6710,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3206 126),(R Z7530 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z679,(R (R Z4567 u106 106) u114 114),Z679,Z679⟩,⟨Z1646,(R Z5615 u106 106),Z1646,Z1646⟩,⟨Z2493,Z7038,Z2493,Z2493⟩,⟨Z3443,(R Z7742 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z811,(R (R (R Z4775 u76 76) u86 86) u107 107),Z811,Z811⟩,⟨(R u4 Z1831 4),(R (R Z5777 u106 106) u114 114),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z7158,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3716,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u26 Z882 26),(R (R Z4832 u76 76) u114 114),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1893,(R Z5838 u114 114),Z1893,Z1893⟩,⟨(R u117 Z2757 117),Z7200,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z314 7),Z3885,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),Z4997,(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u56 Z2044 56),Z6395,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2962 121),Z7409,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4382 u106 106),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u126 Z1530 126),(R (R Z5302 u86 86) u114 114),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2384 126),Z6906,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R Z3261 u125 125),(R (R Z7593 u28 28) u44 44),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z704,(R Z4627 u114 114),Z704,Z704⟩,⟨(R u65 Z1700 65),(R Z5664 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2572,(R Z7078 u44 44),Z2572,Z2572⟩,⟨Z3519,(R Z7768 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R u20 (R u4 Z976 4) 20),(R Z4858 u76 76),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,⟨Z1940,Z6054,Z1940,Z1940⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7248 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4010 u76 76) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5031,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2082 u120 120),Z6526,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7452 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z609,(R Z4435 u107 107),Z609,Z609⟩,⟨(R u91 Z1584 91),Z5541,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2430,Z6959,Z2430,Z2430⟩,⟨Z3341,(R Z7645 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R Z4686 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1761 u114 114),Z5691,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2642,Z7105,Z2642,Z2642⟩,⟨Z3591,Z7825,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R (R Z4883 u76 76) u114 114),Z1082,Z1082⟩,⟨Z1968,(R Z6154 u44 44),Z1968,Z1968⟩,⟨(R u56 Z2881 56),(R Z7297 u28 28),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z364 71),Z4067,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1379 91),(R Z5240 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2210 u44 44),(R Z6638 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3123,(R Z7512 u28 28),Z3123,Z3123⟩⟩,⟨⟨Z649,Z4506,Z649,Z649⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5588 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6990,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3388,(R Z7714 u44 44),Z3388,Z3388⟩⟩,⟨⟨Z788,(R (R Z4741 u76 76) u106 106),Z788,Z788⟩,⟨Z1814,(R (R Z5756 u106 106) u107 107),Z1814,Z1814⟩,⟨Z2661,(R Z7135 u28 28),Z2661,Z2661⟩,Z3619⟩⟩,⟨⟨⟨Z247,Z3863,Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z4935 u86 86),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1995 7),Z6294,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z7357 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4215 u86 86) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1461,(R (R Z5262 u86 86) u114 114),Z1461,Z1461⟩,⟨Z2322,Z6887,Z2322,Z2322⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7557 u44 44),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z683,(R Z4583 u106 106),Z683,Z683⟩,⟨Z1652,Z5625,Z1652,Z1652⟩,⟨Z2499,(R Z7043 u28 28),Z2499,Z2499⟩,⟨Z3452,(R Z7749 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4782 u76 76) u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1845,(R Z5794 u107 107),Z1845,Z1845⟩,⟨(R u56 (R u20 Z2679 20) 56),Z7165,(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z4838 u76 76),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1899,Z5846,Z1899,Z1899⟩,⟨(R (R u117 Z2766 117) u125 125),Z7207,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3974 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1197 56),(R (R Z5012 u106 106) u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2057,(R Z6411 u28 28),Z2057,Z2057⟩,⟨Z3018,Z7418,Z3018,Z3018⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4394,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,⟨Z1553,(R Z5511 u106 106),Z1553,Z1553⟩,⟨Z2401,Z6920,Z2401,Z2401⟩,⟨(R u126 Z3294 126),Z7605,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4646,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1706,(R Z5670 u106 106),Z1706,Z1706⟩,⟨(R Z2582 u58 58),Z7083,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3528,(R Z7799 u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3775,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u20 (R u4 Z986 4) 20),(R (R (R Z4862 u76 76) u106 106) u114 114),(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,⟨(R Z1950 u46 46),Z6110,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 Z2834 56),(R (R Z7253 u28 28) u44 44),(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R Z4018 u76 76),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5045 u114 114),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2095 57),(R (R Z6554 u28 28) u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7484 u44 44),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z625,(R Z4447 u114 114),Z625,Z625⟩,⟨Z1589,(R Z5546 u106 106),Z1589,Z1589⟩,⟨Z2441,Z6969,Z2441,Z2441⟩,⟨Z3355,Z7673,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),(R Z4691 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R Z5708 u106 106) u107 107),Z1765,Z1765⟩,⟨Z2646,Z7121,Z2646,Z2646⟩,⟨Z3596,Z7835,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z160 4) 20),Z3830,(R u20 (R u4 Z160 4) 20),(R u20 (R u4 Z160 4) 20)⟩,⟨(R Z1100 u30 30),(R (R Z4892 u76 76) u114 114),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1973,Z6163,Z1973,Z1973⟩,⟨(R u56 Z2888 56),Z7314,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4084 u106 106),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u91 Z1386 91),(R Z5246 u86 86),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z6675 u44 44),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R u62 Z3181 62),(R Z7518 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z653,Z4547,Z653,Z653⟩,⟨Z1635,Z5596,Z1635,Z1635⟩,⟨Z2481,Z7003,Z2481,Z2481⟩,⟨Z3422,(R Z7727 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z800,(R Z4746 u76 76),Z800,Z800⟩,⟨Z1818,(R (R Z5762 u106 106) u114 114),Z1818,Z1818⟩,⟨Z2665,Z7147,Z2665,Z2665⟩,Z3635⟩⟩,⟨⟨⟨Z270,Z3873,Z270,Z270⟩,⟨(R u71 Z1163 71),Z4974,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z6342,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2945 57),Z7375,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,(R Z4226 u86 86),Z436,Z436⟩,⟨(R Z1472 u30 30),(R (R Z5270 u86 86) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2330,(R Z6891 u28 28),Z2330,Z2330⟩,⟨(R Z3233 u64 64),Z7566,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z687,(R Z4590 u107 107),Z687,Z687⟩,⟨Z1656,(R Z5632 u114 114),Z1656,Z1656⟩,⟨Z2506,Z7053,Z2506,Z2506⟩,⟨Z3458,(R Z7753 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z847 65),(R Z4815 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1850,(R (R Z5802 u107 107) u114 114),Z1850,Z1850⟩,⟨(R u56 (R u20 Z2684 20) 56),Z7173,(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3696,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4820 u76 76) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1861,(R Z5817 u114 114),Z1861,Z1861⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),Z7189,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R Z294 u86 86),Z3878,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u71 Z1172 71),(R Z4985 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R Z6362 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2951 121),Z7387,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4235 u86 86),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1487,(R (R Z5284 u86 86) u107 107),Z1487,Z1487⟩,⟨(R Z2342 u125 125),Z6896,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3254,(R Z7584 u44 44),Z3254,Z3254⟩⟩,⟨⟨Z693,(R Z4602 u107 107),Z693,Z693⟩,⟨(R u1 Z1666 1),Z5645,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z7069,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3475,(R Z7761 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3750,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z943 u3 3) u27 27),(R Z4847 u76 76),(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,⟨(R u117 Z1914 117),Z5868,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2772,Z7219,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z324 71),(R Z3994 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5019 u106 106),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨Z2071,(R Z6495 u28 28),Z2071,Z2071⟩,⟨(R u57 Z3030 57),(R Z7440 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4418,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1568,(R Z5522 u106 106),Z1568,Z1568⟩,⟨Z2412,(R Z6936 u28 28),Z2412,Z2412⟩,⟨Z3319,(R Z7627 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z722 7),Z4655,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,(R Z5679 u107 107),Z1729,Z1729⟩,⟨Z2620,Z7093,Z2620,Z2620⟩,⟨Z3563,Z7809,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3783,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u53 53),(R (R Z4869 u76 76) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1957,(R Z6130 u28 28),Z1957,Z1957⟩,⟨(R u117 Z2864 117),Z7270,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4030 u76 76),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨(R u91 Z1370 91),(R Z5224 u86 86),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6587 u44 44),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3115,(R Z7497 u44 44),Z3115,Z3115⟩⟩,⟨⟨Z632,Z4466,Z632,Z632⟩,⟨Z1595,Z5564,Z1595,Z1595⟩,⟨Z2451,Z6976,Z2451,Z2451⟩,⟨Z3376,(R (R Z7693 u28 28) u44 44),Z3376,Z3376⟩⟩,⟨⟨Z774,Z4730,Z774,Z774⟩,⟨(R Z1788 u3 3),(R Z5732 u114 114),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2652,(R Z7128 u28 28),Z2652,Z2652⟩,⟨Z3611,Z7847,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4924 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),(R Z6194 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z7333 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4115,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u91 Z1391 91),(R Z5251 u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2295,(R Z6698 u44 44),Z2295,Z2295⟩,⟨(R u126 Z3203 126),(R (R Z7527 u28 28) u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4562 u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1642,(R Z5610 u106 106),Z1642,Z1642⟩,⟨Z2488,Z7024,Z2488,Z2488⟩,⟨Z3430,(R Z7735 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z808,(R (R Z4772 u76 76) u86 86),Z808,Z808⟩,⟨(R u4 Z1825 4),(R Z5772 u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u20 Z2670 20),(R Z7154 u44 44),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z4827 u76 76),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R Z1869 u68 68),(R Z5827 u114 114),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u117 Z2748 117),Z7194,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z298 u86 86),Z3882,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u20 Z1183 20),(R Z4993 u107 107),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2030,(R Z6386 u44 44),Z2030,Z2030⟩,⟨(R u121 Z2956 121),(R Z7401 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4370,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1497 u125 125),(R (R Z5292 u86 86) u114 114),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2347 u125 125),Z6900,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R Z3258 u125 125),(R Z7590 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨Z701,(R Z4618 u107 107),Z701,Z701⟩,⟨(R u65 Z1694 65),Z5658,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2561,Z7073,Z2561,Z2561⟩,⟨Z3505,(R (R Z7765 u28 28) u44 44),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3757,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z4852 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1928,Z5931,Z1928,Z1928⟩,⟨(R u62 Z2789 62),(R Z7238 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4002 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5024 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R Z2079 u120 120),Z6510,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7448 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4430 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1580 91),Z5530,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2423,Z6948,Z2423,Z2423⟩,⟨Z3333,(R Z7633 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z736 71),Z4670,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1751,Z5685,Z1751,Z1751⟩,⟨Z2634,Z7102,Z2634,Z2634⟩,⟨Z3569,(R Z7814 u44 44),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3789,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1070 u86 86),(R Z4876 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1962,Z6142,Z1962,Z1962⟩,⟨Z2869,Z7290,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z344 7),(R Z4055 u86 86),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1375 91),(R (R Z5237 u86 86) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2202,(R Z6615 u44 44),Z2202,Z2202⟩,⟨Z3119,(R Z7502 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z644,(R Z4478 u107 107),Z644,Z644⟩,⟨Z1606,(R Z5576 u114 114),Z1606,Z1606⟩,⟨Z2463,(R Z6982 u28 28),Z2463,Z2463⟩,⟨Z3384,(R Z7708 u44 44),Z3384,Z3384⟩⟩,⟨⟨Z782,(R Z4737 u76 76),Z782,Z782⟩,⟨Z1794,(R Z5742 u114 114),Z1794,Z1794⟩,⟨Z2658,(R Z7132 u28 28),Z2658,Z2658⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3860,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4929 u86 86),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1990 7),Z6271,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2938 57),Z7342,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4204 u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5258 u86 86) u106 106),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2319 u46 46),Z6884,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3207 126),Z7544,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z680,(R (R Z4568 u106 106) u114 114),Z680,Z680⟩,⟨Z1649,(R Z5616 u106 106),Z1649,Z1649⟩,⟨Z2495,Z7040,Z2495,Z2495⟩,⟨Z3445,(R Z7743 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4777 u76 76) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1834 4),(R (R Z5778 u106 106) u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u20 Z2676 20),(R Z7159 u44 44),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z4833 u76 76),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R Z1894 u53 53),(R Z5841 u114 114),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),Z7203,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z315 7),Z3886,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u56 Z1191 56),Z5000,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u56 Z2047 56),Z6398,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2963 121),Z7412,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4383 u106 106),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R u126 Z1536 126),(R Z5305 u86 86),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2388 126),Z6911,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3263 u125 125),(R Z7594 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z705,Z4631,Z705,Z705⟩,⟨(R u65 Z1701 65),(R Z5665 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2576,Z7079,Z2576,Z2576⟩,⟨Z3522,(R Z7772 u44 44),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3762,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u20 (R u4 Z980 4) 20),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,⟨(R Z1945 u46 46),Z6058,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2825,(R Z7249 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4011 u76 76) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1279 121),Z5034,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,Z6530,Z2083,Z2083⟩,⟨Z3071,Z7461,Z3071,Z3071⟩⟩,⟨⟨Z620,Z4439,Z620,Z620⟩,⟨(R u91 Z1585 91),(R Z5543 u106 106),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2431,(R Z6961 u28 28),Z2431,Z2431⟩,⟨Z3351,(R Z7646 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),(R Z4687 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5693 u114 114),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2643,Z7107,Z2643,Z2643⟩,⟨Z3593,(R Z7827 u44 44),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,(R Z4884 u76 76),Z1088,Z1088⟩,⟨Z1969,(R Z6155 u44 44),Z1969,Z1969⟩,⟨(R u56 Z2882 56),Z7298,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R u71 Z368 71),Z4071,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1381 91),(R (R Z5241 u86 86) u114 114),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2212 u44 44),(R Z6639 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7513,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z650,Z4508,Z650,Z650⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5589 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6993 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3390,Z7716,Z3390,Z3390⟩⟩,⟨⟨Z794,(R (R Z4742 u76 76) u107 107),Z794,Z794⟩,⟨(R Z1815 u107 107),(R (R Z5759 u106 106) u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2662,(R Z7141 u44 44),Z2662,Z2662⟩,Z3620⟩⟩,⟨⟨⟨Z267,Z3864,Z267,Z267⟩,⟨(R u7 Z1149 7),(R Z4936 u86 86),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1996 7),(R Z6310 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2942 57),(R Z7359 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4216 u86 86) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1469 u30 30),(R Z5266 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2323,Z6888,Z2323,Z2323⟩,⟨Z3211,Z7559,Z3211,Z3211⟩⟩,⟨⟨Z684,(R Z4584 u106 106),Z684,Z684⟩,⟨Z1653,(R Z5626 u114 114),Z1653,Z1653⟩,⟨Z2501,(R Z7049 u44 44),Z2501,Z2501⟩,⟨Z3454,(R (R Z7750 u28 28) u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4783 u76 76) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,(R (R Z5796 u107 107) u114 114),Z1846,Z1846⟩,⟨(R u20 Z2681 20),Z7166,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z4839 u76 76) u106 106),(R (R (R Z915 u86 86) u90 90) u114 114),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u117 Z1900 117),Z5852,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7211 u44 44),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),(R Z3975 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z5013 u106 106),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨Z2058,Z6442,Z2058,Z2058⟩,⟨(R u57 Z3019 57),(R Z7419 u44 44),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z515 u3 3),(R Z4399 u114 114),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1555,Z5513,Z1555,Z1555⟩,⟨Z2402,(R Z6922 u28 28),Z2402,Z2402⟩,⟨(R u126 Z3302 126),(R Z7608 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4647,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,(R Z5671 u106 106),Z1712,Z1712⟩,⟨(R Z2585 u58 58),Z7084,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3530,Z7801,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3776,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 (R u4 Z989 4) 20),(R (R Z4863 u76 76) u106 106),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,⟨Z1951,Z6111,Z1951,Z1951⟩,⟨Z2843,(R Z7254 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u7 Z336 7),(R Z4019 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5046 u114 114),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u57 Z2099 57),(R (R Z6555 u28 28) u44 44),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7486,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z626,Z4450,Z626,Z626⟩,⟨(R u91 Z1590 91),(R Z5549 u106 106),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2443,Z6970,Z2443,Z2443⟩,⟨Z3359,(R Z7689 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),Z4702,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R (R Z5711 u106 106) u114 114),Z1773,Z1773⟩,⟨Z2647,Z7123,Z2647,Z2647⟩,⟨Z3606,(R Z7843 u44 44),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u20 (R u4 Z161 4) 20),Z3832,(R u20 (R u4 Z161 4) 20),(R u20 (R u4 Z161 4) 20)⟩,⟨(R Z1101 u30 30),(R (R Z4893 u76 76) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1974,Z6166,Z1974,Z1974⟩,⟨(R u56 Z2890 56),Z7320,(R u56 Z2890 56),(R u56 Z2890 56)⟩⟩,⟨⟨Z387,(R Z4086 u107 107),Z387,Z387⟩,⟨(R u91 Z1387 91),(R Z5247 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6682,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7520,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z654,Z4548,Z654,Z654⟩,⟨Z1637,(R Z5602 u114 114),Z1637,Z1637⟩,⟨Z2482,Z7016,Z2482,Z2482⟩,⟨Z3424,(R Z7728 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z804,(R Z4749 u76 76),Z804,Z804⟩,⟨Z1819,(R Z5763 u106 106),Z1819,Z1819⟩,⟨Z2666,(R Z7148 u44 44),Z2666,Z2666⟩,Z3642⟩⟩,⟨⟨⟨Z284,Z3874,Z284,Z284⟩,⟨(R u71 Z1165 71),Z4978,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z6350,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2946 57),Z7377,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,(R Z4227 u86 86),Z440,Z440⟩,⟨Z1475,(R (R (R Z5271 u86 86) u106 106) u114 114),Z1475,Z1475⟩,⟨Z2332,Z6892,Z2332,Z2332⟩,⟨(R Z3234 u64 64),(R Z7568 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z689,(R Z4591 u107 107),Z689,Z689⟩,⟨Z1657,Z5633,Z1657,Z1657⟩,⟨Z2507,Z7056,Z2507,Z2507⟩,⟨Z3469,(R Z7754 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4816 u76 76) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1852,(R (R Z5805 u107 107) u114 114),Z1852,Z1852⟩,⟨(R u56 (R u20 Z2685 20) 56),Z7175,(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3707,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R Z4821 u76 76),Z859,Z859⟩,⟨(R Z1866 u68 68),Z5821,(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2717 u84 84) u120 120),Z7191,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z295,Z3879,Z295,Z295⟩,⟨(R u71 Z1174 71),Z4986,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z6366,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2952 121),Z7390,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4246 u86 86),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1490,(R Z5285 u86 86),Z1490,Z1490⟩,⟨(R Z2344 u125 125),(R Z6897 u44 44),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3255,Z7586,Z3255,Z3255⟩⟩,⟨⟨Z695,(R Z4603 u107 107),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z5653 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z7070,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3500,(R Z7762 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3753,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z954 91),(R Z4848 u76 76),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1919,Z5907,Z1919,Z1919⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7223 u44 44),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3995 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5020 u106 106),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2074,Z6498,Z2074,Z2074⟩,⟨(R u57 Z3032 57),(R Z7445 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z547,Z4419,Z547,Z547⟩,⟨(R Z1574 u27 27),(R Z5523 u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2413,Z6940,Z2413,Z2413⟩,⟨Z3320,(R Z7629 u44 44),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z723 7),Z4666,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,Z5680,Z1734,Z1734⟩,⟨Z2623,Z7096,Z2623,Z2623⟩,⟨Z3564,Z7810,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z4870 u76 76) u107 107) u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1959,(R Z6131 u28 28),Z1959,Z1959⟩,⟨(R u117 Z2865 117),Z7285,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4042 u76 76),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨(R u91 Z1372 91),(R (R Z5229 u86 86) u114 114),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6594,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3116,Z7499,Z3116,Z3116⟩⟩,⟨⟨Z635,Z4467,Z635,Z635⟩,⟨(R u91 Z1597 91),Z5565,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2452 u107 107),(R Z6978 u44 44),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3378,(R Z7694 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z777,Z4731,Z777,Z777⟩,⟨(R Z1790 u3 3),Z5736,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2655,(R Z7129 u28 28),Z2655,Z2655⟩,⟨Z3613,(R Z7851 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3854,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4925 u86 86),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1984 7),Z6214,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7334,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4118,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1392 91),(R (R Z5252 u86 86) u114 114),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2310,(R Z6699 u44 44),Z2310,Z2310⟩,⟨(R u126 Z3204 126),(R Z7528 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4563 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1643,(R (R Z5611 u106 106) u114 114),Z1643,Z1643⟩,⟨Z2489,Z7025,Z2489,Z2489⟩,⟨Z3439,(R Z7738 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4773 u76 76) u86 86),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u4 Z1828 4),(R Z5773 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u56 Z2671 56),Z7155,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z877 20),(R (R Z4828 u76 76) u106 106),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1870 u68 68),Z5830,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u117 Z2749 117),(R Z7198 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z304 7),Z3883,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,Z4994,Z1184,Z1184⟩,⟨(R u56 Z2038 56),Z6390,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2957 121),(R Z7407 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z4371,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1498 u125 125),(R Z5296 u86 86),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2377 126),Z6903,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R Z3259 u125 125),(R Z7591 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z702,(R Z4619 u107 107),Z702,Z702⟩,⟨(R u65 Z1695 65),Z5661,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2563,Z7074,Z2563,Z2563⟩,⟨Z3512,(R Z7766 u28 28),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3758,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z971 20),(R (R Z4853 u76 76) u114 114),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,⟨(R u62 Z2790 62),(R Z7244 u44 44),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4006 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5029,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2080 u120 120),Z6514,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3055 121),(R Z7450 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4431 u106 106),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1582,(R Z5532 u106 106),Z1582,Z1582⟩,⟨Z2425,(R Z6949 u28 28),Z2425,Z2425⟩,⟨Z3335,Z7641,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z739 71),Z4671,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1759 u106 106) u114 114),Z5686,(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨Z2635,(R Z7103 u44 44),Z2635,Z2635⟩,⟨Z3570,Z7815,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z4877 u76 76) u114 114),Z1077,Z1077⟩,⟨Z1963,Z6146,Z1963,Z1963⟩,⟨(R Z2876 u120 120),Z7294,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4056 u86 86),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1376 91),(R (R Z5238 u86 86) u107 107),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2204,Z6622,Z2204,Z2204⟩,⟨Z3120,Z7506,Z3120,Z3120⟩⟩,⟨⟨Z646,Z4486,Z646,Z646⟩,⟨Z1614,Z5579,Z1614,Z1614⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6984,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3385,Z7709,Z3385,Z3385⟩⟩,⟨⟨Z783,(R Z4738 u76 76),Z783,Z783⟩,⟨Z1797,Z5745,Z1797,Z1797⟩,⟨Z2659,(R (R Z7133 u28 28) u44 44),Z2659,Z2659⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3861,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4930 u86 86),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1992 7),(R Z6278 u44 44),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),Z7347,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4211 u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R (R Z5259 u86 86) u107 107),Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z6885,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3208 126),Z7550,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z681,(R Z4571 u106 106),Z681,Z681⟩,⟨Z1650,(R Z5617 u107 107),Z1650,Z1650⟩,⟨Z2497,Z7041,Z2497,Z2497⟩,⟨Z3446,(R (R Z7744 u28 28) u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4778 u76 76) u86 86) u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1837 4),(R Z5781 u106 106),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u56 Z2677 56),Z7161,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R Z4836 u76 76),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z912 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R Z1895 u53 53),(R Z5842 u114 114),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u117 Z2761 117),Z7204,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3895 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1193 20),(R Z5002 u106 106),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u56 Z2049 56),Z6406,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7413 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z493,(R Z4386 u107 107),Z493,Z493⟩,⟨(R u126 Z1542 126),(R Z5312 u86 86),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 Z2390 126),Z6915,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u126 Z3291 126),(R Z7595 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4643,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),(R (R Z5666 u106 106) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2579,Z7080,Z2579,Z2579⟩,⟨Z3524,Z7773,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u20 (R u4 Z982 4) 20),(R (R Z4860 u76 76) u106 106),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,⟨(R Z1948 u46 46),Z6079,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 Z2830 56),(R Z7250 u28 28),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4012 u76 76) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1280 121),(R Z5036 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),(R Z6543 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7466,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4442,Z621,Z621⟩,⟨(R u91 Z1586 91),(R Z5544 u106 106),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2435,Z6964,Z2435,Z2435⟩,⟨Z3352,(R Z7647 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),(R Z4688 u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5696 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2644,(R Z7108 u28 28),Z2644,Z2644⟩,⟨Z3594,(R Z7828 u44 44),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1097 u30 30),(R Z4888 u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1971,Z6158,Z1971,Z1971⟩,⟨(R u56 Z2884 56),Z7301,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4082 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u91 Z1384 91),(R Z5242 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2285,Z6646,Z2285,Z2285⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7515,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z651,(R Z4531 u114 114),Z651,Z651⟩,⟨Z1633,Z5590,Z1633,Z1633⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6994 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3413,Z7717,Z3413,Z3413⟩⟩,⟨⟨Z798,(R Z4743 u76 76),Z798,Z798⟩,⟨(R Z1816 u107 107),(R (R Z5760 u106 106) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2663,Z7143,Z2663,Z2663⟩,Z3632⟩⟩,⟨⟨⟨Z268,Z3866,Z268,Z268⟩,⟨(R u71 Z1158 71),Z4971,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1997 7),(R Z6311 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2943 57),(R Z7360 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4220 u86 86) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R Z5267 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2325,Z6889,Z2325,Z2325⟩,⟨Z3231,(R Z7562 u44 44),Z3231,Z3231⟩⟩,⟨⟨Z685,(R Z4586 u106 106),Z685,Z685⟩,⟨Z1654,Z5627,Z1654,Z1654⟩,⟨Z2503,Z7050,Z2503,Z2503⟩,⟨Z3455,(R Z7751 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z843 65),(R Z4813 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1847,(R Z5800 u107 107),Z1847,Z1847⟩,⟨(R u20 Z2682 20),(R Z7167 u44 44),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R Z4841 u76 76),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114),(R (R (R (R Z916 u84 84) u86 86) u90 90) u114 114)⟩,⟨(R u117 Z1903 117),(R Z5855 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7213,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z3976 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1229 u84 84) u86 86),(R Z5014 u106 106),(R (R Z1229 u84 84) u86 86),(R (R Z1229 u84 84) u86 86)⟩,⟨Z2061,Z6450,Z2061,Z2061⟩,⟨(R u57 Z3020 57),Z7420,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z518 u3 3) u27 27),Z4403,(R (R Z518 u3 3) u27 27),(R (R Z518 u3 3) u27 27)⟩,⟨Z1557,(R Z5515 u114 114),Z1557,Z1557⟩,⟨Z2404,Z6926,Z2404,Z2404⟩,⟨(R u126 Z3303 126),Z7609,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4650 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5672 u107 107),Z1723,Z1723⟩,⟨(R Z2586 u58 58),(R Z7085 u28 28),(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3531,Z7803,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z4866 u76 76) u106 106),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z1954,Z6114,Z1954,Z1954⟩,⟨(R Z2851 u53 53),(R Z7255 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4022 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5049,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2126 121),(R Z6559 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3105,Z7490,Z3105,Z3105⟩⟩,⟨⟨Z628,Z4451,Z628,Z628⟩,⟨(R u91 Z1591 91),(R Z5550 u106 106),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2448 u107 107),Z6971,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3372,(R Z7690 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z758,Z4703,Z758,Z758⟩,⟨Z1779,(R Z5715 u106 106),Z1779,Z1779⟩,⟨Z2648,(R Z7124 u44 44),Z2648,Z2648⟩,⟨Z3608,(R Z7844 u44 44),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3833,(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨(R Z1102 u30 30),(R Z4896 u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1975,Z6174,Z1975,Z1975⟩,⟨(R u56 Z2894 56),(R Z7322 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u1 Z389 1),Z4095,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1388 91),(R (R Z5248 u86 86) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6686,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3200 126),(R Z7523 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z657,(R (R Z4554 u106 106) u107 107),Z657,Z657⟩,⟨Z1638,Z5603,Z1638,Z1638⟩,⟨Z2485,Z7020,Z2485,Z2485⟩,⟨Z3425,(R Z7729 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R Z805 u76 76),(R Z4750 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1821,(R Z5766 u106 106),Z1821,Z1821⟩,⟨(R u56 Z2667 56),Z7149,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3644⟩⟩,⟨⟨⟨Z286,Z3875,Z286,Z286⟩,⟨(R u71 Z1167 71),Z4979,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),Z6354,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2947 57),(R Z7384 u44 44),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u26 Z452 26),(R Z4228 u86 86),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1476,(R (R Z5275 u86 86) u106 106),Z1476,Z1476⟩,⟨Z2334,Z6893,Z2334,Z2334⟩,⟨(R Z3235 u64 64),Z7572,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z690,(R Z4594 u107 107),Z690,Z690⟩,⟨Z1658,(R Z5638 u114 114),Z1658,Z1658⟩,⟨(R u57 Z2509 57),(R Z7058 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3470,(R Z7756 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4817 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1855,(R (R Z5806 u107 107) u114 114),Z1855,Z1855⟩,⟨Z2700,(R Z7178 u28 28),Z2700,Z2700⟩,Z3690⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33900 ok33900)
