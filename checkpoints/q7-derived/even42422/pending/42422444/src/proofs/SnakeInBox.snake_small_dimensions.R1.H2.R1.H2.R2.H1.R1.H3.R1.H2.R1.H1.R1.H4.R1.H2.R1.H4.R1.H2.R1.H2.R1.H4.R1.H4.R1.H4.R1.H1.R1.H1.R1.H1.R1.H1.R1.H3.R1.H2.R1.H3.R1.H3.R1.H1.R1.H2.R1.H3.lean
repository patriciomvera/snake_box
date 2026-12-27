import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s30674 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060024331) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 12483117114) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 1103492970386636836) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941681) (lf 855768595756744730) (lf 1941681) (lf 1941681))) (node (node (lf 9731907717) (lf 15435874311) (lf 9731907717) (lf 9731907717)) (node (lf 103915460059277) (lf 9150593966940080570422) (lf 103915460059277) (lf 103915460059277)) (node (lf 647241) (lf 7231790284410349322248) (lf 647241) (lf 647241)) (node (lf 1941725) (lf 8781623046772594769956) (lf 1941725) (lf 1941725))) (node (node (lf 401425) (lf 1117018061242564708) (lf 401425) (lf 401425)) (node (lf 11437260579116744491030) (lf 1026930673317609544) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1117015867454554312) (lf 8191246156226359771144) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178785) (lf 8781623067663315697738) (lf 3178785) (lf 3178785))) (node (node (lf 10404224882845128286218) (lf 139646433148968) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 96111964126363120197550110) (lf 1103472078054785036) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789605) (lf 8781623033578455236620) (lf 15369789605) (lf 15369789605)) (lf 3473749))) (node (node (node (lf 1597573) (lf 1008892087766876188) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 136352864600136) (lf 56627600613411) (lf 56627600613411)) (node (lf 5973286983) (lf 1103490771766001706) (lf 5973286983) (lf 5973286983)) (node (lf 2007219) (lf 101166075904032) (lf 2007219) (lf 2007219))) (node (node (lf 3020005381) (lf 1008906381149601846) (lf 3020005381) (lf 3020005381)) (node (lf 4228259887) (lf 954865382698156090) (lf 4228259887) (lf 4228259887)) (node (lf 12544308436063486623764) (lf 6272586614173472079880) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140204243140798) (lf 999900283486847014) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013723795) (lf 116558702215196) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 1117009263874359380) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810645) (lf 8191020978444014092300) (lf 1810645) (lf 1810645)) (lf 3309867)) (node (node (lf 1279039888305586188) (lf 11543593004) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581121) (lf 1103478675661520916) (lf 1581121) (lf 1581121)) (node (lf 15504007335) (lf 891794094777696276) (lf 15504007335) (lf 15504007335)) (lf 3506533))) (node (node (node (lf 1409392645) (lf 116553870016523) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 126458870415456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 1103500668712976446) (lf 13490495625) (lf 13490495625)) (node (lf 8121147495) (lf 972885277557686304) (lf 8121147495) (lf 8121147495))) (node (node (lf 253963) (lf 1008916276754251848) (lf 253963) (lf 253963)) (node (lf 16040452263) (lf 1144016568390074426) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 7305649318299359805448) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 7969849217236121141290) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 1116987273641295912) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 9150621013826612281444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 17114587295) (lf 765688905285763084) (lf 17114587295) (lf 17114587295)) (lf 3162431)) (node (node (lf 6375612447) (lf 8412670155297269645356) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1103490770423824406) (lf 4765294659) (lf 4765294659)) (node (lf 2040009) (lf 7969885233938512265236) (lf 2040009) (lf 2040009)) (lf 3482023))) (node (node (node (lf 1105927) (lf 1008900883591462956) (lf 1105927) (lf 1105927)) (node (lf 837764100167843978) (lf 837769592020877366) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 647243) (lf 5682227753418909384712) (lf 647243) (lf 647243)) (node (lf 2039929) (lf 828759099465662500) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 123154362794070) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 1026926275271098432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 7305703361494888349704) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277077) (lf 972885284000301124) (lf 3277077) (lf 3277077))) (node (node (lf 12416376969) (lf 105558888153128) (lf 12416376969) (lf 12416376969)) (node (lf 12685107357) (lf 747672313188892680) (lf 12685107357) (lf 12685107357)) (node (lf 7181475939) (lf 828755799320117260) (lf 7181475939) (lf 7181475939)) (lf 3457353)) (node (node (lf 53330676293661) (lf 105565330604086) (lf 53330676293661) (lf 53330676293661)) (node (lf 6778560579) (lf 16443179040) (lf 6778560579) (lf 6778560579)) (node (lf 892973) (lf 8191102048734865047574) (lf 892973) (lf 892973)) (lf 3375485)))) (node (node (node (node (lf 548869) (lf 116557292929035) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 1103475378334548006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 6272631660065350516762) (lf 974947) (lf 974947))) (node (node (lf 1138699) (lf 1106026) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 9371981917422762115126) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 8781316786604770230280) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 7453250308979743342630) (lf 2089087) (lf 2089087))) (node (node (lf 96766755176584) (lf 136348770959466) (lf 96766755176584) (lf 96766755176584)) (node (lf 11437512784544503480342) (lf 9372062992111659581512) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14832787659) (lf 5682263784414951669772) (lf 14832787659) (lf 14832787659)) (lf 3293473)) (node (node (lf 12550643867) (lf 1117019159478976552) (lf 12550643867) (lf 12550643867)) (node (lf 140200686117047) (lf 891789699885613068) (lf 140200686117047) (lf 140200686117047)) (node (lf 9003074083391570215076) (lf 6125012668180596998164) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490135))) (node (node (node (lf 1204363) (lf 1116978478555529244) (lf 1204363) (lf 1204363)) (node (lf 56628540137507) (lf 125358553464916) (lf 56628540137507) (lf 56628540137507)) (node (lf 4899512329) (lf 1103489672657010736) (lf 4899512329) (lf 4899512329)) (node (lf 1859795) (lf 855775192826560544) (lf 1859795) (lf 1859795))) (node (node (lf 95117487743109) (lf 1144014369970962486) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468971) (lf 1116994970223034426) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 747672307484590088) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 7305793449980110340134) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 126454307012636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 1117015860944044118) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 7453160222693544607756) (lf 14832803997) (lf 14832803997)) (lf 3522861)) (node (node (lf 103914386137229) (lf 8264979109117012951084) (lf 103914386137229) (lf 103914386137229)) (node (lf 1441187619047604256) (lf 1103490770289606676) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16577781959) (lf 7305649324896429572116) (lf 16577781959) (lf 16577781959)) (lf 3424615))) (node (node (node (lf 4630814725) (lf 126452897726504) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 126459138850916) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181295691) (lf 1103500669115629636) (lf 7181295691) (lf 7181295691)) (node (lf 8523800663) (lf 1071975465952673824) (lf 8523800663) (lf 8523800663))) (node (node (lf 647199) (lf 109960491778120) (lf 647199) (lf 647199)) (node (lf 35737416622121) (lf 9150485886046581620800) (lf 35737416622121) (lf 35737416622121)) (node (lf 65427317907479) (lf 7231871349203642138632) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195149) (lf 7969849220534656024624) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856606773254) (lf 14227767336) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105016045559963) (lf 9372063008604333998182) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018337) (lf 891789696731185164) (lf 53332690018337) (lf 53332690018337)) (lf 3375425)) (node (node (lf 4228112407) (lf 1116987273641639980) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 134700509429786) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 7010456384819777716246) (lf 61030076604459) (lf 61030076604459)) (lf 3473779))) (node (node (node (lf 581639) (lf 12214919222) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 7379562420672666271798) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 6272523563778688778248) (lf 5302214727) (lf 5302214727)) (node (lf 206716307144792) (lf 882806693040783396) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1695919) (lf 9329000534) (lf 1695919) (lf 1695919)) (node (lf 3691405331) (lf 1144019866924957760) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769417) (lf 891813890416492552) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277079) (lf 999917876880851032) (lf 3277079) (lf 3277079))) (node (node (lf 14563844233) (lf 1117002666804314152) (lf 14563844233) (lf 14563844233)) (node (lf 864795044787617948) (lf 1103486371437723656) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7181459523) (lf 828759097855049740) (lf 7181459523) (lf 7181459523)) (lf 3440973)) (node (node (lf 10625756967207516225552) (lf 123157516910646) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6778691653) (lf 134703730999328) (lf 6778691653) (lf 6778691653)) (node (lf 1957999) (lf 7969786155846221561878) (lf 1957999) (lf 1957999)) (lf 3473789)))) (node (node (node (node (lf 286739) (lf 774704906874748956) (lf 286739) (lf 286739)) (node (lf 125905692565667) (lf 136352327729216) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 101166210834470) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007699) (lf 828753601236353050) (lf 1007699) (lf 1007699))) (node (node (lf 614411) (lf 16643981323) (lf 614411) (lf 614411)) (node (lf 8707709976289488486564) (lf 864793388808405050) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839151123) (lf 6124994647185017716744) (lf 5839151123) (lf 5839151123)) (node (lf 14093884496544902398014) (lf 7453277330577507614758) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3422724115) (lf 954848888546983964) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091735) (lf 1117009263874195540) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005339) (lf 6272559594774731063308) (lf 14967005339) (lf 14967005339)) (lf 3227943)) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 140200551866543) (lf 1103500665357533196) (lf 140200551866543) (lf 140200551866543)) (node (lf 61029808136231) (lf 7231817312605183361044) (lf 61029808136231) (lf 61029808136231)) (lf 3342687))) (node (node (node (lf 1597587) (lf 1105960) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 139652204838996) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 119310502125765) (lf 1103503966308384816) (lf 119310502125765) (lf 119310502125765)) (node (lf 991349) (lf 891806189405683744) (lf 991349) (lf 991349))) (node (node (lf 702640716170477700) (lf 900825483422728203) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702699) (lf 9150593969139103825978) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 855758700152094728) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3350935) (lf 8191246172719034187814) (lf 3350935) (lf 3350935))) (node (node (lf 1243008891726479364) (lf 8264961085922410414108) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 136902151184567) (lf 1144039658134208598) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153249393488019486) (lf 6272586616372495335436) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3359031)) (node (node (lf 990895282651873428) (lf 8412580083304722071596) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 106115691389105) (lf 1103466581167652886) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941383) (lf 7305658332095684329492) (lf 135805726941383) (lf 135805726941383)) (lf 3391851))) (node (node (node (lf 13221568645) (lf 136348770959400) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 15435907174) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113263322349706) (lf 1103512763877933126) (lf 113263322349706) (lf 113263322349706)) (node (lf 7986667575) (lf 7969741127546529169444) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187975) (lf 116557561380948) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 1008911876090413120) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 8781397851398063046664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3211535) (lf 7969885249331675054128) (lf 3211535) (lf 3211535))) (node (node (lf 84023517546408279781031942) (lf 15435874344) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 102816351084699) (lf 666607519493423112) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025212121) (lf 828752500785184780) (lf 123710025212121) (lf 123710025212121)) (lf 3547567)) (node (node (lf 12819095707) (lf 1026915280154820652) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 1103475377529241626) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261412394) (lf 891795194289324054) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3408249))) (node (node (node (lf 1630343) (lf 13422878792) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292772) (lf 8486367065097252634678) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449731143) (lf 7305541231908302716936) (lf 7449731143) (lf 7449731143)) (node (lf 1040507) (lf 999900283352629284) (lf 1040507) (lf 1040507))) (node (node (lf 2214731789) (lf 1026943869403299936) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 8412670170690432434248) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 7969849198544423469064) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195163) (lf 7969903271426765963326) (lf 3195163) (lf 3195163))) (node (node (lf 118757323341960) (lf 1035944469373550632) (lf 118757323341960) (lf 118757323341960)) (node (lf 69823350956091) (lf 1103500665089097736) (lf 69823350956091) (lf 69823350956091)) (node (lf 1035953273856082082) (lf 909828289194442764) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3211601)) (node (node (lf 2886000675) (lf 136351656640566) (lf 2886000675) (lf 2886000675)) (node (lf 125908377182341) (lf 1103473179177041956) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503584176538181550126) (lf 7305793441184017317910) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 954848891969896476) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 123158724870216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1103500667102363686) (lf 1646665) (lf 1646665)) (node (lf 111830139851395718072385586) (lf 972878684917268506) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1663115) (lf 900819990092513334) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488437388) (lf 9371810782835944980538) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 7305586267904576503816) (lf 1728659) (lf 1728659)) (node (lf 140204310257855) (lf 882806693175001126) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10403094675) (lf 8264916049926136627228) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 9150593983432754987092) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060556288154) (lf 7231790286609372577804) (lf 122060556288154) (lf 122060556288154)) (lf 3162411)) (node (node (lf 18143888187405) (lf 11543429164) (lf 18143888187405) (lf 18143888187405)) (node (lf 7084410014100092207262) (lf 134700106776596) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13208400238163494748198) (lf 765693303332274196) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3375461))) (node (node (node (lf 872488965) (lf 100064886702120) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 868438) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125705) (lf 134703731900490) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007269) (lf 118759604551712) (lf 2007269) (lf 2007269))) (node (node (lf 139275) (lf 1116998269764829248) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1035930175990972474) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 6272631650169745866760) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3383707) (lf 7305703380186586021930) (lf 3383707) (lf 3383707))) (node (node (lf 14295408787) (lf 9150539909450900865052) (lf 14295408787) (lf 14295408787)) (node (lf 1531963) (lf 1144050653250650198) (lf 1531963) (lf 1531963)) (node (lf 15101321375) (lf 7231817308207136849932) (lf 15101321375) (lf 15101321375)) (lf 3359035)) (node (node (lf 1302559) (lf 900814489246040108) (lf 1302559) (lf 1302559)) (node (lf 106115624304816) (lf 1103475377260806166) (lf 106115624304816) (lf 106115624304816)) (node (lf 2040039) (lf 972878684514615316) (lf 2040039) (lf 2040039)) (lf 3244399))) (node (node (node (lf 11074183301) (lf 819749699509993516) (lf 11074183301) (lf 11074183301)) (node (lf 102815948431523) (lf 17046683754) (lf 102815948431523) (lf 102815948431523)) (node (lf 565261) (lf 1103512765085892696) (lf 565261) (lf 565261)) (node (lf 17114783975) (lf 7305676355290286866468) (lf 17114783975) (lf 17114783975))) (node (node (lf 1302667) (lf 1035944471588290644) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 1144019866924793920) (lf 12953460911) (lf 12953460911)) (node (lf 48934106603593) (lf 7305676339897124077576) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326223) (lf 891817192172601406) (lf 3326223) (lf 3326223))) (node (node (lf 819742003734659206) (lf 954865381221548072) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 846779546229620890) (lf 1103466580228128776) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101313240) (lf 6272640659568023879692) (lf 15101313240) (lf 15101313240)) (lf 3227975)) (node (node (lf 14966841503) (lf 9371981911925203976236) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1103500666297057306) (lf 15235375299) (lf 15235375299)) (node (lf 893035) (lf 828752501456273430) (lf 893035) (lf 893035)) (lf 3506553))) (node (node (node (lf 9740205138888510980100) (lf 15033491552) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511147) (lf 8412670160794827784246) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714443) (lf 6124985639985762959368) (lf 16040714443) (lf 16040714443)) (node (lf 208915397509228) (lf 7305793448880598712356) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 3288473609) (lf 3288473609)) (node (lf 34638307680279) (lf 1035937872303800392) (lf 34638307680279) (lf 34638307680279)) (node (lf 136904298930377) (lf 7453367386077380771848) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326235) (lf 7969885260326791331908) (lf 3326235) (lf 3326235))) (node (node (lf 118759605043336) (lf 123151745466408) (lf 118759605043336) (lf 118759605043336)) (node (lf 34638576148527) (lf 1103463281961631756) (lf 34638576148527) (lf 34638576148527)) (node (lf 13134604253569890156580) (lf 7453376395475658784780) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342673)) (node (node (lf 12013838499) (lf 116560715481146) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 101166076616740) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1144045712428351662) (lf 8191327228716233981974) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3506559))))) (node (node (node (node (node (lf 90117) (lf 1105931) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 136351925076026) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 1103500666968145956) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973843120) (lf 882790193923620890) (lf 15973843120) (lf 15973843120))) (node (node (lf 13490004101) (lf 15436144742) (lf 13490004101) (lf 13490004101)) (node (lf 103915728511141) (lf 8486529194683838267446) (lf 103915728511141) (lf 103915728511141)) (node (lf 6510207049) (lf 7305577260705321746440) (lf 6510207049) (lf 6510207049)) (node (lf 1941693) (lf 6494019617145101828134) (lf 1941693) (lf 1941693))) (node (node (lf 9731940489) (lf 1144039659006836836) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578662) (lf 9150611991234194735176) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967087315) (lf 8191327221019652587528) (lf 14967087315) (lf 14967087315)) (lf 3211553)) (node (node (lf 10404224882845061103626) (lf 1117015860944044072) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96114251522628260181950494) (lf 1103473177566429196) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15906676933) (lf 6051207677487115059220) (lf 15906676933) (lf 15906676933)) (lf 3490133))) (node (node (node (lf 1204359) (lf 1026906486276390940) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 139651399532616) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528713) (lf 1103500667370799146) (lf 4899528713) (lf 4899528713)) (node (lf 2023651) (lf 891802890870751264) (lf 2023651) (lf 2023651))) (node (node (lf 3020136461) (lf 1026920779927552054) (lf 3020136461) (lf 3020136461)) (node (lf 7449485359) (lf 9150539925943575281722) (lf 7449485359) (lf 7449485359)) (node (lf 102762974708232082422267924) (lf 7231817306008113594376) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140203706269886) (lf 1071957877524906022) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14161207443) (lf 10469687324) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 9372062998708729348180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810589) (lf 8781316788803793485836) (lf 1810589) (lf 1810589)) (lf 3326251)) (node (node (lf 86322065875085) (lf 136350985551916) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 134702523645972) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577847527) (lf 972858889278324756) (lf 16577847527) (lf 16577847527)) (lf 3539301))) (node (node (node (lf 2483134469) (lf 9060401192) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 15033253984) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270217) (lf 1103512763341062206) (lf 14564270217) (lf 14564270217)) (node (lf 8121147479) (lf 972886377069330464) (lf 8121147479) (lf 8121147479))) (node (node (lf 385035) (lf 1008916277022687304) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 9372062984415078187066) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 7969732104954111623176) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 8781505956480817807402) (lf 3293449) (lf 3293449))) (node (node (lf 47830836371475) (lf 12214255656) (lf 47830836371475) (lf 47830836371475)) (node (lf 11585104751532957843482) (lf 1117018059967381604) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1144037465621381278) (lf 101164465258508) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3244351)) (node (node (lf 2080595991) (lf 954857686116761644) (lf 2080595991) (lf 2080595991)) (node (lf 5033730115) (lf 1103500666028621846) (lf 5033730115) (lf 5033730115)) (node (lf 136354878750920) (lf 8781541973183208931348) (lf 136354878750920) (lf 136354878750920)) (lf 3359091))) (node (node (node (lf 73735) (lf 1008900883859898412) (lf 73735) (lf 73735)) (node (lf 837765199679471754) (lf 8412553067204515938358) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 647239) (lf 630578716770140168) (lf 647239) (lf 647239)) (node (lf 1693419988264583256) (lf 7305703376888051138596) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695879) (lf 123154631229526) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 9371972915721065496640) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 7969786148149640167432) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162391) (lf 999906881764573252) (lf 3162391) (lf 3162391))) (node (node (lf 14563860617) (lf 1116998268757737512) (lf 14563860617) (lf 14563860617)) (node (lf 12953559213) (lf 1103475376321282056) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 7231889365801174908940) (lf 7181492323) (lf 7181492323)) (lf 3490121)) (node (node (lf 53330676293649) (lf 109963377180726) (lf 53330676293649) (lf 53330676293649)) (node (lf 5704851525) (lf 134702925594656) (lf 5704851525) (lf 5704851525)) (node (lf 1941733) (lf 828755799991205910) (lf 1941733) (lf 1941733)) (lf 3391869)))) (node (node (node (node (lf 155659) (lf 9060401163) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 125357211287616) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821735768226848774) (lf 1103478676869480486) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974931) (lf 6493992588950267789338) (lf 974931) (lf 974931))) (node (node (lf 106507) (lf 868363) (lf 106507) (lf 106507)) (node (lf 103915460010125) (lf 9372062982216054931510) (lf 103915460010125) (lf 103915460010125)) (node (lf 5839167571) (lf 5682272789415183171592) (lf 5839167571) (lf 5839167571)) (node (lf 69826438225983) (lf 828759099599880230) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 139647305891946) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1008922871206690900) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832787611) (lf 666609712812425228) (lf 14832787611) (lf 14832787611)) (lf 3326241)) (node (node (lf 12550660251) (lf 1144040757645852712) (lf 12550660251) (lf 12550660251)) (node (lf 140200686117039) (lf 1103490769752735756) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892455) (lf 6272586620770541846548) (lf 1892455) (lf 1892455)) (lf 3277145))) (node (node (node (lf 1335435) (lf 1116978478823964700) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 126458065109076) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 1103490772168654896) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 891803990382395424) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 1144014370239397942) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 1144016568389910586) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237829) (lf 765686706262507528) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227907) (lf 7969876236634862157862) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 10469851164) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 1144037459110920278) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 7969669056758351577100) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 121506572181645) (lf 8486340038001930223660) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926222913568) (lf 1103492969312894996) (lf 175926222913568) (lf 175926222913568)) (node (lf 16577781927) (lf 7969732111551181389844) (lf 16577781927) (lf 16577781927)) (lf 3457383))) (node (node (node (lf 9463472261) (lf 126453166161960) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 15301689444) (lf 1400875) (lf 1400875)) (node (lf 7181262915) (lf 1103512763743715396) (lf 7181262915) (lf 7181262915)) (node (lf 8523800631) (lf 6272640672762163413028) (lf 8523800631) (lf 8523800631))) (node (node (lf 647215) (lf 1117002668079775816) (lf 647215) (lf 647215)) (node (lf 35737416605737) (lf 9371846814931498893376) (lf 35737416605737) (lf 35737416605737)) (node (lf 65426780905495) (lf 7305658325498614562824) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 7305793455477668479024) (lf 3244301) (lf 3244301))) (node (node (lf 10256777031044682629126) (lf 704552) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015911276715) (lf 1144050653250650218) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338081) (lf 972854491231813644) (lf 6510338081) (lf 6510338081)) (lf 3408193)) (node (node (lf 6375596055) (lf 8412724198492798189612) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1103472078994309146) (lf 13624713411) (lf 13624713411)) (node (lf 58830516477995) (lf 7305604289999667413014) (lf 58830516477995) (lf 58830516477995)) (lf 3506547))) (node (node (node (lf 1122439) (lf 12483354682) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 7822284278442500816950) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 6493884492663606050824) (lf 6375989323) (lf 6375989323)) (node (lf 16712130745) (lf 891813892295540772) (lf 16712130745) (lf 16712130745))) (node (node (lf 7600842271574581133446) (lf 136348502523990) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550856883) (lf 9372062987713613070400) (lf 12550856883) (lf 12550856883)) (node (lf 12691792317210438565960) (lf 972878683709308936) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293463) (lf 7305793463174249873470) (lf 3293463) (lf 3293463))) (node (node (lf 14564139157) (lf 116554004594728) (lf 14564139157) (lf 14564139157)) (node (lf 1564735) (lf 1103489669972656136) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 7305703363693911605260) (lf 15369789635) (lf 15369789635)) (lf 3457357)) (node (node (lf 1335331) (lf 125356540198966) (lf 1335331) (lf 1335331)) (node (lf 125907571876035) (lf 134704670638112) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324327) (lf 855785094336987158) (lf 69826438324327) (lf 69826438324327)) (lf 3506557)))) (node (node (node (node (lf 548883) (lf 10470088732) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 139650862661696) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035937878814244998) (lf 1103489671985922086) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 811091) (lf 6494019610548032061466) (lf 811091) (lf 811091))) (node (node (lf 1155211) (lf 16644137080) (lf 1155211) (lf 1155211)) (node (lf 8707655931444491223180) (lf 8412580091001303466042) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1745107) (lf 6272568599774962565128) (lf 1745107) (lf 1745107)) (node (lf 14093884496544365527102) (lf 7969786164642314584102) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5570207763) (lf 85767678656540) (lf 5570207763) (lf 5570207763)) (node (lf 101717107859607) (lf 1144030862041071700) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966939803) (lf 6493920523659648335884) (lf 14966939803) (lf 14966939803)) (lf 3260711)) (node (node (lf 18143888236565) (lf 105564659515436) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200551866527) (lf 1103503963892465676) (lf 140200551866527) (lf 140200551866527)) (node (lf 65427854647335) (lf 7305604288900155785236) (lf 65427854647335) (lf 65427854647335)) (lf 3440993))) (node (node (node (lf 1597603) (lf 1138728) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 15033172054) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512069) (lf 134702926594110) (lf 13490512069) (lf 13490512069)) (node (lf 958565) (lf 891809487940616224) (lf 958565) (lf 958565))) (node (node (lf 774698310208405636) (lf 105562176667712) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702695) (lf 9371954898024021098554) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 882780298318970888) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3449251) (lf 8191327237512327004198) (lf 3449251) (lf 3449251))) (node (node (lf 10182981046450943836164) (lf 7379562406379015110684) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 1117019159478976598) (lf 16711622839) (lf 16711622839)) (node (lf 12913288357382309134366) (lf 6493947545257412608012) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3408183)) (node (node (lf 990895282651873420) (lf 8486367059599694495788) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 106115557171377) (lf 134700240994326) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407143297191) (lf 7969741118750436147220) (lf 131407143297191) (lf 131407143297191)) (lf 3441003))) (node (node (node (lf 10000375941) (lf 139647037456424) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 136354877866086) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 614469) (lf 1103500669518282826) (lf 614469) (lf 614469)) (node (lf 17114800375) (lf 6494019616045590200356) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302673) (lf 1008922873824018516) (lf 1302673) (lf 1302673)) (node (lf 11215908654132681342992) (lf 1035933474257289280) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511432038939215052822) (lf 6494019600652427411464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3244303) (lf 8191327243009885143088) (lf 3244303) (lf 3244303))) (node (node (lf 10671546515) (lf 868392) (lf 10671546515) (lf 10671546515)) (node (lf 855787295844221098) (lf 1103463281693196296) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709958095064) (lf 7231862344203410636812) (lf 123709958095064) (lf 123709958095064)) (lf 3457347)) (node (node (lf 14966579355) (lf 9150611975841031946284) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 134702523695130) (lf 14161600707) (lf 14161600707)) (node (lf 109412288167125515646877738) (lf 972859988789952534) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3424633))) (node (node (node (lf 1122313) (lf 13422911560) (lf 1122313) (lf 1122313)) (node (lf 11068532857727317475340) (lf 9150449851752004452406) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449862223) (lf 5534689829625983565832) (lf 7449862223) (lf 7449862223)) (node (lf 1007723) (lf 1071957877390688292) (lf 1007723) (lf 1007723))) (node (node (lf 3288473613) (lf 1035951068658057312) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 8486457146985404858440) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 8191210127429340741640) (lf 15101272277) (lf 15101272277)) (node (lf 3244315) (lf 8191327250706466537534) (lf 3244315) (lf 3244315))) (node (node (lf 118759605059732) (lf 116555346772008) (lf 118759605059732) (lf 118759605059732)) (node (lf 35738356211759) (lf 1103503963624030216) (lf 35738356211759) (lf 35738356211759)) (node (lf 1876069) (lf 7305766414088694906892) (lf 1876069) (lf 1876069)) (lf 3244369)) (node (node (lf 6644097059) (lf 139650191573046) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276696404162) (lf 1103475378200330276) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 17114718439) (lf 7453367393773962166294) (lf 17114718439) (lf 17114718439)) (lf 3408255)))) (node (node (node (node (lf 1138821) (lf 954848892238331932) (lf 1138821) (lf 1138821)) (node (lf 125355399856260) (lf 125357748158536) (lf 125355399856260) (lf 125355399856260)) (node (lf 4899528773) (lf 1103503965637296166) (lf 4899528773) (lf 4899528773)) (node (lf 2023669) (lf 747687700647411744) (lf 2023669) (lf 2023669))) (node (node (lf 1155085) (lf 954863185889493046) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 900822187169611834) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 7969669054559328321544) (lf 1744981) (lf 1744981)) (node (lf 140203773386943) (lf 891813892429758502) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 100066027552796) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 9371954912317672259668) (lf 100617327796375) (lf 100617327796375)) (node (lf 120960373571738) (lf 7305577262904345001996) (lf 120960373571738) (lf 120960373571738)) (lf 3195179)) (node (node (lf 1279039888305635348) (lf 123156845821996) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 9371810785588751483038) (lf 1103472078591655956) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208400242012120989734) (lf 101165002129428) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391845))) (node (node (node (lf 1409359877) (lf 102263909990440) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 16643981398) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 134704671424600) (lf 13490512009) (lf 13490512009)) (node (lf 2007253) (lf 891817184522125344) (lf 2007253) (lf 2007253))) (node (node (lf 253969) (lf 1144019867529101376) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 9150620990736868098106) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 6493992579054663139336) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 7969786166841337839658) (lf 3178761) (lf 3178761))) (node (node (lf 14295474325) (lf 1116978477548617756) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 1026943867457142880) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862863) (lf 7305604284502109274124) (lf 140202833862863) (lf 140202833862863)) (lf 3391803)) (node (node (lf 2214846491) (lf 900814490588217388) (lf 2214846491) (lf 2214846491)) (node (lf 106115624272048) (lf 134702523662358) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892553) (lf 7305793440084505690132) (lf 1892553) (lf 1892553)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 837764098019508268) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 139654620758136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 892941) (lf 1103512765488545886) (lf 892941) (lf 892941)) (node (lf 17114783927) (lf 7453250307880231714852) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433739) (lf 116557561544788) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 8486511185782886891584) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882133) (lf 828759097586614280) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178773) (lf 972881985465417790) (lf 3178773) (lf 3178773))) (node (node (lf 10134659209) (lf 102260353220648) (lf 10134659209) (lf 10134659209)) (node (lf 855786745484361882) (lf 134699301470216) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101296856) (lf 828753600296828940) (lf 15101296856) (lf 15101296856)) (lf 3260743)) (node (node (lf 53328528793629) (lf 1116987273641803820) (lf 53328528793629) (lf 53328528793629)) (node (lf 8338874188302428700867) (lf 134701180551200) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742765) (lf 828753600967917590) (lf 7315742765) (lf 7315742765)) (lf 3539321))) (node (node (node (lf 79791760605864921497911300) (lf 15301927012) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 9371900852629469298742) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 6493920521460625080328) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 7969876235535350530084) (lf 2007277) (lf 2007277))) (node (node (lf 139273) (lf 1117015862219309152) (lf 139273) (lf 139273)) (node (lf 30239992635415) (lf 1117002666804428872) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272265) (lf 7969876220142187741192) (lf 15101272265) (lf 15101272265)) (node (lf 3391773) (lf 8781541999571487998020) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 125351037157416) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 666609718919331852) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076771388835266596) (lf 7969885229540465754124) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375445)) (node (node (lf 15235063971) (lf 123157785346106) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276495052932) (lf 1103486373316771876) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1958125) (lf 747682203089240090) (lf 1958125) (lf 1958125)) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 100064618266635) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 109964048269376) (lf 15235113123) (lf 15235113123)) (node (lf 56630687883331) (lf 1103503965503078436) (lf 56630687883331) (lf 56630687883331)) (node (lf 958515) (lf 891797393312579610) (lf 958515) (lf 958515))) (node (node (lf 13490069641) (lf 15435874315) (lf 13490069641) (lf 13490069641)) (node (lf 97318390243469) (lf 9150611981338590085174) (lf 97318390243469) (lf 97318390243469)) (node (lf 794697) (lf 7969660047360073564168) (lf 794697) (lf 794697)) (node (lf 1810621) (lf 828755801064947750) (lf 1810621) (lf 1810621))) (node (node (lf 11879456909) (lf 1117019160485757030) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578646) (lf 9150620998433449492552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967087307) (lf 8781623031379431981064) (lf 14967087307) (lf 14967087307)) (lf 3244321)) (node (node (lf 10671595675) (lf 1117018059967332392) (lf 10671595675) (lf 10671595675)) (node (lf 106115691405495) (lf 134702523580428) (lf 106115691405495) (lf 106115691405495)) (node (lf 15906676901) (lf 7305586274501646270484) (lf 15906676901) (lf 15906676901)) (lf 3359063))) (node (node (node (lf 1335431) (lf 1035913685531148316) (lf 1335431) (lf 1335431)) (node (lf 56628003282983) (lf 14227783764) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 1103512761998884906) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023635) (lf 792724797103849504) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 100064887128118) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 9371900854828492554298) (lf 3154468903) (lf 3154468903)) (node (lf 12544308434414017740820) (lf 7305604282303086018568) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3162371) (lf 7969849215037097885734) (lf 3162371) (lf 3162371))) (node (node (lf 12013756563) (lf 123155772080156) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 1026943867054456918) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305045) (lf 7231799293808627335180) (lf 15101305045) (lf 15101305045)) (lf 3391789)) (node (node (lf 103914386186389) (lf 139649520484396) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028272) (lf 1103486372243030036) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 6125057704176870785044) (lf 16040911047) (lf 16040911047)) (lf 3359079))) (node (node (node (lf 2483200005) (lf 123154362794024) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 136354475212896) (lf 22542605918217) (lf 22542605918217)) (node (lf 972888033719779464) (lf 1103490773510832196) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121147447) (lf 999907975236206624) (lf 8121147447) (lf 8121147447))) (node (node (lf 385031) (lf 1026930675263766600) (lf 385031) (lf 385031)) (node (lf 8781505959783715651750) (lf 8486403099391829803072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65427317907527) (lf 828753600028393480) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326217) (lf 972878686393663536) (lf 3326217) (lf 3326217))) (node (node (lf 47832446984211) (lf 12885426216) (lf 47832446984211) (lf 47832446984211)) (node (lf 11585104749883086422042) (lf 1144039658134257764) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 855760899175350284) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 4228112411) (lf 9150539918246993887276) (lf 4228112411) (lf 4228112411)) (node (lf 5033746499) (lf 1103503964563554326) (lf 5033746499) (lf 5033746499)) (node (lf 59930564976683) (lf 8781623037976501747732) (lf 59930564976683) (lf 59930564976683)) (lf 3391859))) (node (node (node (lf 188423) (lf 94567328989228) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 8486340043499488362550) (lf 1417261) (lf 1417261)) (node (lf 778319) (lf 6051162634893771505672) (lf 778319) (lf 778319)) (node (lf 206716307161204) (lf 7969786163542802956324) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1433759) (lf 125353386082390) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 9150620994035402981440) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 8781442887394336833544) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 972886383511928902) (lf 3211543) (lf 3211543))) (node (node (lf 14564139159) (lf 954873077803057192) (lf 14564139159) (lf 14564139159)) (node (lf 12953559197) (lf 1103478674856214536) (lf 12953559197) (lf 12953559197)) (node (lf 6913024067) (lf 7305676342096147333132) (lf 6913024067) (lf 6913024067)) (lf 3195211)) (node (node (lf 10625612834976808796176) (lf 116560447045686) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6778593349) (lf 134703328296992) (lf 6778593349) (lf 6778593349)) (node (lf 1941677) (lf 7305676347593705472022) (lf 1941677) (lf 1941677)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 123154362793995) (lf 286731) (lf 286731)) (node (lf 10773096719422698307588) (lf 126456722931776) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217821735768159698950) (lf 101166210785318) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974899) (lf 828752501724708890) (lf 974899) (lf 974899))) (node (node (lf 221195) (lf 1138794) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 7379562422871689527354) (lf 130303739076749) (lf 130303739076749)) (node (lf 5704933443) (lf 675614713043927048) (lf 5704933443) (lf 5704933443)) (node (lf 14093884496544902529118) (lf 7010555472807673069606) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1543675923) (lf 1144050653854679160) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1026937269984608340) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832722075) (lf 6051198665889813790732) (lf 14832722075) (lf 14832722075)) (lf 3195173)) (node (node (lf 12550627475) (lf 136347495776296) (lf 12550627475) (lf 12550627475)) (node (lf 140200686117023) (lf 891789700288266252) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029808365639) (lf 828747003763834900) (lf 61029808365639) (lf 61029808365639)) (lf 3277151))) (node (node (node (lf 1597579) (lf 1144000076588236828) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 14227947604) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286921) (lf 1103492971191943216) (lf 5973286921) (lf 5973286921)) (node (lf 1728691) (lf 972868784883023904) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 1026922978950807610) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 8486511182484352008250) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 792708304429383688) (lf 119311307415701) (lf 119311307415701)) (node (lf 3285391) (lf 8191237165519779430438) (lf 3285391) (lf 3285391))) (node (node (lf 46731190509587) (lf 136349911810076) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653868811560468630) (lf 1035953265466703958) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825498701911) (lf 6051225687487578062860) (lf 69825498701911) (lf 69825498701911)) (lf 3244337)) (node (node (lf 846763051944411276) (lf 837764095804915756) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691421881) (lf 1103500665894404116) (lf 106115691421881) (lf 106115691421881)) (node (lf 15503777959) (lf 6494001592850987663380) (lf 15503777959) (lf 15503777959)) (lf 3539303))) (node (node (node (lf 10000343173) (lf 9329000488) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 136354743648356) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174300739) (lf 1103500669249847366) (lf 58829174300739) (lf 58829174300739)) (node (lf 7986798679) (lf 828753601907441700) (lf 7986798679) (lf 7986798679))) (node (node (lf 81605370723245044590002182) (lf 1144024265575612488) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055115281) (lf 954868681233039424) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511432038939215151174) (lf 7969741112153366380552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260685) (lf 7453367408067613327408) (lf 3260685) (lf 3260685))) (node (node (lf 10256777044238822162438) (lf 15033172008) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015911276699) (lf 134704670924888) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288929) (lf 6125057699778824273932) (lf 6510288929) (lf 6510288929)) (lf 3440961)) (node (node (lf 6375858207) (lf 1008900881645305900) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 1103473178505953306) (lf 14161584323) (lf 14161584323)) (node (lf 109412288176133265261609034) (lf 747680004065984534) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3252619))) (node (node (node (lf 1237127) (lf 12483387450) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 864791189785149494) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 7010393326728413020168) (lf 7449731147) (lf 7449731147)) (node (lf 16711884985) (lf 909828290805055524) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187857) (lf 136348770959446) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 954873077937373256) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987498056) (lf 7231979435594699227144) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3326231) (lf 7969876249829001691198) (lf 3326231) (lf 3326231))) (node (node (lf 14564139145) (lf 1008922871206674472) (lf 14564139145) (lf 14564139145)) (node (lf 35738356244535) (lf 1103490769484300296) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 7969786150348663422988) (lf 15369789603) (lf 15369789603)) (lf 3490125)) (node (node (lf 2617548835) (lf 126456051843126) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182403) (lf 134705073340448) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438291535) (lf 891813891356016662) (lf 69826438291535) (lf 69826438291535)) (lf 3539325)))) (node (node (node (node (lf 548899) (lf 10470121500) (lf 548899) (lf 548899)) (node (lf 94569074278532) (lf 116561655005256) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177416278150) (lf 1103490771497566246) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 811059) (lf 828755800259641370) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 17046757502) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488486540) (lf 8486367067296275890234) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916739) (lf 6493929528659879837704) (lf 14295916739) (lf 14295916739)) (node (lf 140204310388959) (lf 8781442903887011250214) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1812127763) (lf 1116978477548240924) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 8412724220483030745172) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060556353738) (lf 828743704692031500) (lf 122060556353738) (lf 122060556353738)) (lf 3309863)) (node (node (lf 18143888236557) (lf 109962706092076) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833775) (lf 1103512759985618956) (lf 140200551833775) (lf 140200551833775)) (node (lf 13208400242012121219142) (lf 7969687075554907602964) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490145))) (node (node (node (lf 7158066364012550996100) (lf 100064618266664) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 15301640278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 134703329247300) (lf 110514274869385) (lf 110514274869385)) (node (lf 958549) (lf 972874282441244704) (lf 958549) (lf 958549))) (node (node (lf 774704907479523466) (lf 1035933476472012864) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12819243183) (lf 1026922976736215098) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 891787497707929608) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3514795) (lf 8781623047872106397734) (lf 3514795) (lf 3514795))) (node (node (lf 1243039678052057092) (lf 9150485866255372320796) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16711688377) (lf 1144040757645852758) (lf 16711688377) (lf 16711688377)) (node (lf 15101321423) (lf 828747003226963980) (lf 15101321423) (lf 15101321423)) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 864785693569187884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 869299194305118384) (lf 1103472078725873686) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9076870067985174806694) (lf 7305703368091958116372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457387))) (node (node (node (lf 11074117765) (lf 11543830572) (lf 11074117765) (lf 11074117765)) (node (lf 96218878664867) (lf 139653412798566) (lf 96218878664867) (lf 96218878664867)) (node (lf 893003) (lf 1103512764146368586) (lf 893003) (lf 893003)) (node (lf 16712130791) (lf 828755800930730020) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433745) (lf 1008922874092453972) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681310224) (lf 105560230510656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1777753) (lf 7010528434717234380808) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 8781623053369664536624) (lf 3260687) (lf 3260687))) (node (node (lf 12282159251) (lf 16643981352) (lf 12282159251) (lf 12282159251)) (node (lf 855787295844221082) (lf 666607519896076296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709958095064) (lf 7305649320498383061004) (lf 123709958095064) (lf 123709958095064)) (lf 3162439)) (node (node (lf 12819095703) (lf 9371972904725949218860) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1103486372645683226) (lf 15235342531) (lf 15235342531)) (node (lf 1941613) (lf 999881586956828694) (lf 1941613) (lf 1941613)) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 14228185172) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068532859376786243596) (lf 9150485880549023481910) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 13893198023) (lf 666607513789169672) (lf 13893198023) (lf 13893198023)) (node (lf 1007675) (lf 7305766427282834440228) (lf 1007675) (lf 1007675))) (node (node (lf 139277) (lf 123154362876000) (lf 139277) (lf 139277)) (node (lf 837769598262853778) (lf 9150539933640156676168) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14564368585) (lf 8781505937789120135176) (lf 14564368585) (lf 14564368585)) (node (lf 3277083) (lf 8781623061066245931070) (lf 3277083) (lf 3277083))) (node (node (lf 972878684649324680) (lf 1117009263874179112) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 69823350956087) (lf 1103512759717183496) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134604257418382426180) (lf 7305793435686459179020) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3260753)) (node (node (lf 11208532131) (lf 105565599039546) (lf 11208532131) (lf 11208532131)) (node (lf 954873085387358340) (lf 1103478676735262756) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114718415) (lf 7969885235038023893014) (lf 17114718415) (lf 17114718415)) (lf 3441023)))) (node (node (node (node (lf 1204357) (lf 85770967367708) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 126457259802696) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964805) (lf 1103512761730449446) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007267) (lf 765702099425329184) (lf 2007267) (lf 2007267))) (node (node (lf 24740957921293) (lf 100064618528822) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719403) (lf 9150485882748046737466) (lf 3288719403) (lf 3288719403)) (node (lf 48933972254741) (lf 8191029983444245594120) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204243271902) (lf 909828290939273254) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14161191059) (lf 105563585773596) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 9150611997831264501844) (lf 105015642742935) (lf 105015642742935)) (node (lf 122059885199514) (lf 7453151215494289850380) (lf 122059885199514) (lf 122059885199514)) (lf 3244331)) (node (node (lf 1279039888305635340) (lf 125355869110316) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 9371810785588483047582) (lf 1103473178103300116) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911075) (lf 855765297221861396) (lf 16040911075) (lf 16040911075)) (lf 3424613))) (node (node (node (lf 2483101701) (lf 109960223064104) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 17046683734) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270277) (lf 134705074077790) (lf 14564270277) (lf 14564270277)) (node (lf 2023543) (lf 972881979022753824) (lf 2023543) (lf 2023543))) (node (node (lf 385041) (lf 109960223178824) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 9371981919621785370682) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 828752500516749320) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 909828291207708714) (lf 3211529) (lf 3211529))) (node (node (lf 14295408773) (lf 1026906484061798428) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 9150612004428334268512) (lf 32439015923739) (lf 32439015923739)) (node (lf 140202833862815) (lf 7969687071156861091852) (lf 140202833862815) (lf 140202833862815)) (lf 3440955)) (node (node (lf 2214846487) (lf 9150485875051465343020) (lf 2214846487) (lf 2214846487)) (node (lf 106115490054320) (lf 1103486372377247766) (lf 106115490054320) (lf 106115490054320)) (node (lf 2040037) (lf 7453367392674450538516) (lf 2040037) (lf 2040037)) (lf 3309935))) (node (node (node (lf 13221798021) (lf 900814492802809900) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 7379535399074901999670) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495254454881517580) (lf 5460866824533992112136) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 16577781943) (lf 7969759141945038684196) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695883) (lf 1117009264881107028) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 1008911876761583680) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348809) (lf 7010555456314998652936) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195157) (lf 891820490707484740) (lf 3195157) (lf 3195157))) (node (node (lf 12416376981) (lf 102261695397928) (lf 12416376981) (lf 12416376981)) (node (lf 12953559227) (lf 1103472077786349576) (lf 12953559227) (lf 12953559227)) (node (lf 1859683) (lf 7305658327697637818380) (lf 1859683) (lf 1859683)) (lf 3293511)) (node (node (lf 53330676293663) (lf 1144008871808679980) (lf 53330676293663) (lf 53330676293663)) (node (lf 1613893) (lf 134701314785312) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 7305658333195195957270) (lf 893029) (lf 893029)) (lf 3187075))) (node (node (node (lf 9740205152082650513412) (lf 15301640203) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103915460059301) (lf 1116992771199778870) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 828743704423596040) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 7969885242734605287460) (lf 2007261) (lf 2007261))) (node (node (lf 3288604689) (lf 1035953267949748324) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 8486511190180933402696) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 8781532959386884407304) (lf 16711950553) (lf 16711950553)) (node (lf 3490077) (lf 7969903274725300846660) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 7114244136) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216705591) (lf 1103464381473275916) (lf 69823216705591) (lf 69823216705591)) (node (lf 13134604257418382180388) (lf 8781559983183671934988) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3391829)) (node (node (lf 11476983971) (lf 125356808634426) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276696404100) (lf 1103489671851704356) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040960177) (lf 765696601867157530) (lf 16040960177) (lf 16040960177)) (lf 85771235328007))))) (node (node (node (node (node (lf 286725) (lf 102263909990407) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 116561118134336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 1103512761596231716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007735) (lf 972862187813208090) (lf 1007735) (lf 1007735))) (node (node (lf 900799099506311300) (lf 868359) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511117) (lf 9371972910223507357750) (lf 103915728511117) (lf 103915728511117)) (node (lf 1513262256589701136) (lf 8191020976244990836744) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 134156258083004) (lf 7010528451209908797478) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 11879456905) (lf 1144040758250029158) (lf 11879456905) (lf 11879456905)) (node (lf 11437512780695877238806) (lf 1117002666804592712) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967087259) (lf 5534689831825006821388) (lf 14967087259) (lf 14967087259)) (lf 3277089)) (node (node (lf 10537361555) (lf 1144039658134208552) (lf 10537361555) (lf 10537361555)) (node (lf 140200686117051) (lf 1103489670241091596) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369543845) (lf 7969669061156398088212) (lf 15369543845) (lf 15369543845)) (lf 3424599))) (node (node (node (lf 1597575) (lf 85771235967004) (lf 1597575) (lf 1597575)) (node (lf 56628540153895) (lf 123159530176596) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286981) (lf 134702523875376) (lf 5973286981) (lf 5973286981)) (node (lf 2023603) (lf 101166210138144) (lf 2023603) (lf 2023603))) (node (node (lf 86321394720901) (lf 1116992772206690358) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243499) (lf 102261695627322) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530437) (lf 738665108095631368) (lf 119311307530437) (lf 119311307530437)) (node (lf 3187075) (lf 8191210143922015158310) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 125354795368476) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 123152416637014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101304989) (lf 7305586270103599759372) (lf 15101304989) (lf 15101304989)) (lf 3457325)) (node (node (lf 103914386186381) (lf 837764094462738476) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028256) (lf 1103489670777962516) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040911015) (lf 6493992585651732906004) (lf 16040911015) (lf 16040911015)) (lf 3408231))) (node (node (node (lf 4630683653) (lf 125353654517800) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 139653010145376) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 1103492972534120516) (lf 1663051) (lf 1663051)) (node (lf 8523800679) (lf 999917870841004064) (lf 8523800679) (lf 8523800679))) (node (node (lf 385055) (lf 1035937874518523976) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 900825485704495168) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 7010510420318724866056) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 7305766433879904206896) (lf 3178765) (lf 3178765))) (node (node (lf 47832447049751) (lf 13422362664) (lf 47832447049751) (lf 47832447049751)) (node (lf 105016045559979) (lf 9372063007504822370404) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510338137) (lf 882782497342226444) (lf 6510338137) (lf 6510338137)) (lf 3350935)) (node (node (lf 6375596059) (lf 1026915279752052780) (lf 6375596059) (lf 6375596059)) (node (lf 97322144410151951708749891) (lf 1103512760656707606) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61030076801099) (lf 693636808134836246) (lf 61030076801099) (lf 61030076801099)) (lf 3424627))) (node (node (node (lf 319495) (lf 1116987274916986924) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 9150422830154240180278) (lf 26941055131685) (lf 26941055131685)) (node (lf 909391) (lf 6124949611188743929864) (lf 909391) (lf 909391)) (node (lf 1693419988264583256) (lf 855785095276511268) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1695903) (lf 126452897726550) (lf 1695903) (lf 1695903)) (node (lf 3691405347) (lf 9371981922920320254016) (lf 3691405347) (lf 3691405347)) (node (lf 66526426865737) (lf 882806691161735176) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227927) (lf 999907981276201030) (lf 3227927) (lf 3227927))) (node (node (lf 12416360585) (lf 1026930672914726952) (lf 12416360585) (lf 12416360585)) (node (lf 12684992669) (lf 134702523547656) (lf 12684992669) (lf 12684992669)) (node (lf 6913024035) (lf 7969759128750899150860) (lf 6913024035) (lf 6913024035)) (lf 3342667)) (node (node (lf 10625756950164884652048) (lf 12214517814) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042054213) (lf 134703462531104) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676909) (lf 7305703369191469744150) (lf 15906676909) (lf 15906676909)) (lf 3441021)))) (node (node (node (node (lf 548875) (lf 85771235426332) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 12885770304) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 927851487757353094) (lf 134702523793446) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1007715) (lf 6272640667264605274138) (lf 1007715) (lf 1007715))) (node (node (lf 352267) (lf 16644104312) (lf 352267) (lf 352267)) (node (lf 6936768500368374268044) (lf 7822284280641524072506) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5839151171) (lf 6051207670890045292552) (lf 5839151171) (lf 5839151171)) (node (lf 14093884496544902529086) (lf 7305703377987562766374) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812111379) (lf 10469310492) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 116555346788436) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967005387) (lf 6124985642184786214924) (lf 14967005387) (lf 14967005387)) (lf 3162407)) (node (node (lf 6862900449933387776138) (lf 139646433312808) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866551) (lf 1103492968776024076) (lf 140200551866551) (lf 140200551866551)) (node (lf 56631493189671) (lf 7010456383720266088468) (lf 56631493189671) (lf 56631493189671)) (lf 3318163))) (node (node (node (lf 1335443) (lf 94567328481320) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 136353669906516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101460469257547055112) (lf 1103500667773452336) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1108019663920054450) (lf 101166478606368) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6346382602072256233604) (lf 1035930178205564986) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 1008908578226700346) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 101164196823048) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 7969885243834116915238) (lf 3318163) (lf 3318163))) (node (node (lf 46731190509573) (lf 139648446742556) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526455) (lf 1117018059967332438) (lf 12953526455) (lf 12953526455)) (node (lf 53332690001951) (lf 6125012663782550487052) (lf 53332690001951) (lf 53332690001951)) (lf 3309873)) (node (node (lf 990878240020267148) (lf 9371783753541599313964) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691421873) (lf 1103512760522489876) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143526599) (lf 828753600833699860) (lf 131407143526599) (lf 131407143526599)) (lf 3359083))) (node (node (node (lf 11074084997) (lf 136348502523944) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 139653278580836) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328513094792527882) (lf 1103503967784779846) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7986798647) (lf 7305658340891777351716) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187979) (lf 116557292945492) (lf 1187979) (lf 1187979)) (node (lf 91880723694654925561987088) (lf 9371900858127027437632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 8191102041038283653128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 7969876242132420296752) (lf 3162383) (lf 3162383))) (node (node (lf 10256777044239291965446) (lf 15301640232) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911211163) (lf 1103458883646619656) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457315872) (lf 6272631652368769122316) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3522881)) (node (node (lf 10671579287) (lf 9150593961442522431532) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 765696606900404250) (lf 15235326147) (lf 15235326147)) (node (lf 109412288176133265261609002) (lf 855766396733489174) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3375481))) (node (node (node (lf 1368199) (lf 12886007872) (lf 1368199) (lf 1368199)) (node (lf 59926403915789) (lf 8412580088802280210486) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989319) (lf 7231754255613330292744) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 972878685588357156) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1140957193) (lf 139647037456470) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 8265096218100487585864) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 7305766411889671651336) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162395) (lf 7969885257028256448574) (lf 3162395) (lf 3162395))) (node (node (lf 101165137297544) (lf 1026937269984591912) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738356244527) (lf 1103492968507588616) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 882806691430170636) (lf 15504007331) (lf 15504007331)) (lf 3178833)) (node (node (lf 2885984291) (lf 12214681654) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 134706147213344) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503516619794991923246) (lf 972878684648833046) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740903416971292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642914) (lf 13422477384) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177349128326) (lf 1103492970520854566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 679987) (lf 7453250302382673575962) (lf 679987) (lf 679987))) (node (node (lf 1400971) (lf 837769595577647158) (lf 1400971) (lf 1400971)) (node (lf 8707709974640019669132) (lf 9150449853951027707962) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 7231799291609604079624) (lf 1728707) (lf 1728707)) (node (lf 140204310388927) (lf 855785095410728998) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10134659219) (lf 94568469331996) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 1008922871877861460) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060556353690) (lf 7010429357724455305228) (lf 122060556353690) (lf 122060556353690)) (lf 3326247)) (node (node (lf 15944730714125) (lf 116559775957036) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551833759) (lf 1103464382010146836) (lf 140200551833759) (lf 140200551833759)) (node (lf 13208400242012121219110) (lf 747678904554356756) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3514795))) (node (node (node (lf 1089541) (lf 100059182333963) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 15435874390) (lf 127005875298467) (lf 127005875298467)) (node (lf 14564270279) (lf 134703463465030) (lf 14564270279) (lf 14564270279)) (node (lf 2040053) (lf 108863999754272) (lf 2040053) (lf 2040053))) (node (node (lf 774704907278172292) (lf 105562176831552) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16040468655) (lf 9371972912422530613306) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 972852292208558088) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3547567) (lf 828759099868315690) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 954848890023739420) (lf 10537312403) (lf 10537312403)) (node (lf 136352328261814) (lf 136347495776342) (lf 136352328261814) (lf 136352328261814)) (node (lf 17114603743) (lf 7010456379322219577356) (lf 17114603743) (lf 17114603743)) (lf 3522871)) (node (node (lf 990895282651824268) (lf 7822320301741961707564) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 106115624304824) (lf 1103473178237517846) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 7969786154746709934100) (lf 1892581) (lf 1892581)) (lf 3162479))) (node (node (node (lf 13221601413) (lf 11543863340) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 16643981418) (lf 102816082665643) (lf 102816082665643)) (node (lf 614413) (lf 1103503968992739416) (lf 614413) (lf 614413)) (node (lf 16712130743) (lf 7010528450110397169700) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 1026937272333533268) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 1116998268757917760) (lf 11879702701) (lf 11879702701)) (node (lf 53332287348821) (lf 7231889363602151653384) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293455) (lf 882809992917844030) (lf 3293455) (lf 3293455))) (node (node (lf 100615985488019) (lf 17046683688) (lf 100615985488019) (lf 100615985488019)) (node (lf 855787295844155546) (lf 1103464381204840456) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101313244) (lf 7969732107153134878732) (lf 15101313244) (lf 15101313244)) (lf 3211591)) (node (node (lf 14966579351) (lf 9150620983040286703660) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1103489671180615706) (lf 14161633475) (lf 14161633475)) (node (lf 7315742821) (lf 6272631657866327261206) (lf 7315742821) (lf 7315742821)) (lf 3473785))) (node (node (node (lf 9740061023700435124228) (lf 1106006) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292645) (lf 9371846809433940754486) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 6051198663690790535176) (lf 14966972619) (lf 14966972619)) (node (lf 1007725) (lf 7969849213937586257956) (lf 1007725) (lf 1007725))) (node (node (lf 2214731785) (lf 123154631311456) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 1008916274136924232) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 7305793433487435923464) (lf 16711885013) (lf 16711885013)) (node (lf 3293467) (lf 7453376426261984362564) (lf 3293467) (lf 3293467))) (node (node (lf 118759605059720) (lf 1144030862041055272) (lf 118759605059720) (lf 118759605059720)) (node (lf 69823350956079) (lf 666609718516678668) (lf 69823350956079) (lf 69823350956079)) (node (lf 13134604257418382426148) (lf 7969876222341210996748) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3293521)) (node (node (lf 11476967587) (lf 109963645616186) (lf 11476967587) (lf 11476967587)) (node (lf 1026930679425286276) (lf 134702523777060) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114718383) (lf 8191246163922941165590) (lf 17114718383) (lf 17114718383)) (lf 3473791)))) (node (node (node (node (lf 1335429) (lf 1008892087498440732) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 13422641224) (lf 30239321546787) (lf 30239321546787)) (node (lf 40136939708425) (lf 134702523826218) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007251) (lf 792723697592205344) (lf 2007251) (lf 2007251))) (node (node (lf 3020038157) (lf 100064886964278) (lf 3020038157) (lf 3020038157)) (node (lf 3288719399) (lf 9371846811632964010042) (lf 3288719399) (lf 3288719399)) (node (lf 12544308436063486623812) (lf 693629111553441800) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140204243271870) (lf 972878685722574886) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10403111059) (lf 109961632350236) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 9371972926716181774420) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843421) (lf 7969660049559096819724) (lf 1843421) (lf 1843421)) (lf 3260715)) (node (node (lf 1279038238836817932) (lf 126455380754476) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9371806279240076607646) (lf 1103475377126588436) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15504007367) (lf 882786895388737556) (lf 15504007367) (lf 15504007367)) (lf 3457381))) (node (node (node (lf 4630585349) (lf 116557292929064) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 125359358771296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502109321) (lf 134706147819630) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523817079) (lf 891820483057057824) (lf 8523817079) (lf 8523817079))) (node (node (lf 647185) (lf 109960491614280) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 1116994970223198266) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 7231862342004387381256) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 972878685991010346) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 954857684640038952) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104751532957909034) (lf 9150621011627589025888) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 17114587343) (lf 747674506507845644) (lf 17114587343) (lf 17114587343)) (lf 3473723)) (node (node (lf 4228128799) (lf 954857684774584364) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1103489670912180246) (lf 1597507) (lf 1597507)) (node (lf 1876169) (lf 7969876226739257507860) (lf 1876169) (lf 1876169)) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 954857688331354156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 837765199746654346) (lf 7822257256844736544822) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695823) (lf 5534653800828964536328) (lf 1695823) (lf 1695823)) (node (lf 1144050661371723958) (lf 8781415881189735350308) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1302663) (lf 1117009265149542484) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 9150593972437638709312) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769431) (lf 7231916385199915925512) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227925) (lf 909834889216999492) (lf 3227925) (lf 3227925))) (node (node (lf 14563860629) (lf 1116994970222805032) (lf 14563860629) (lf 14563860629)) (node (lf 12685107373) (lf 1103473177297993736) (lf 12685107373) (lf 12685107373)) (node (lf 6913040483) (lf 7969741114352389636108) (lf 6913040483) (lf 6913040483)) (lf 3342663)) (node (node (lf 35736342732817) (lf 9372062976718496792620) (lf 35736342732817) (lf 35736342732817)) (node (lf 4899512387) (lf 134701583253536) (lf 4899512387) (lf 4899512387)) (node (lf 7315693613) (lf 7969741119849947774998) (lf 7315693613) (lf 7315693613)) (lf 3219847))) (node (node (node (lf 9740205152083120300038) (lf 15301959780) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 95119232770189) (lf 1144014369366655030) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 7010429355525432049672) (lf 16040845519) (lf 16040845519)) (node (lf 2007229) (lf 8191327236412815376420) (lf 2007229) (lf 2007229))) (node (node (lf 270353) (lf 125353654567012) (lf 270353) (lf 270353)) (node (lf 65424633159703) (lf 9150593976835685220424) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885001) (lf 7969885227341442498568) (lf 16711885001) (lf 16711885001)) (node (lf 3522845) (lf 8191327255104513048646) (lf 3522845) (lf 3522845))) (node (node (lf 10404098780955983101962) (lf 136347495612456) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 69823216672799) (lf 134699569905676) (lf 69823216672799) (lf 69823216672799)) (node (lf 15369789637) (lf 8191327223218675843084) (lf 15369789637) (lf 15369789637)) (lf 3424597)) (node (node (lf 12013854883) (lf 126456320278586) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1103490771363348516) (lf 1630279) (lf 1630279)) (node (lf 1958065) (lf 101165404782618) (lf 1958065) (lf 1958065)) (lf 85770966892555))))))
set_option maxRecDepth 524288 in
private def p30674 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc78143db8ad60f6a7f4cfe900ed412e046810f032605f2393c7c10e4d1afe35f87cd0e5a3fda7dfc0f91f7d06be1b18290835b06bc34281ac859f0a8407e83a3059d412612182d09fcb071403382fd1fc9411e2c383f68deb023437a441780e2105a7ecc6e70e851bd60c182531fb21bd23a2c78f0e891d9e3a387668ddf1f7437750459f0e08d2821c10d0291410601883faa07f170419b503d83ea0b04814c06f205140ee01983faa07307d410d4f13812e3c4a81bc2bd0bf11b56035804f010d033636a80cca06b0584196503389f6156a818c025003e40be21d80868dc31eec370502d84ca0b42815c3a303c91abe23486aea053169c11d5027811e3f0a262c4c509823c52812c7550d751abe03180910d5e404a811c3c520153ebe7d780cc9f0b0a947c250218ede121a3b2c7df0ec9407e04b82b101d51b3e03180cd0d9e1f7435d807b000e400a80ec2dd01d53ece0668fb30295406e03782b301d54046031901092670e8c499501985fa1c5236bc0cd0dae405e3c787bd0be1404e2308063078a404a80ac0632027108c20446d3819a1b4c7e2807aa023002403c46d98db20332807c063029540362db821aa01717242274f198a963c62804cfc50ee5401e36780cca00b16dc10b50039f0e08ba3e2c7e50f8a1862800c545090d3ffe0318245007a01da7fec2db07713fee7e2872c9ff303dc123829f0e293fde1d182d49f2b152c243471580c63edc3c78715045a00440038f949f6f018c36186eb1f6d3ebe7d782329f3303347cc81e89feb09941704f9d802e03347ce86a88e431e3c3904f9f812e3e7a7f9c1f705291d7e3a3875e9fe31d143c786f69fdf015413f81f704291b4636880cc9e3303342438f190d9d1b7601d806301ee064c03c86dd02613fb67ea83aa9fd704141704fe99f8e07927d2c1f51f493f9e03180ef014a01e47e286ca9fcb04540a4424f8676093a7bdc06f1ef53f8e047824e9f9b18c47e64fe185960eaa7efc37107491cee3f2873a9fbb018c07b81bd03ca05247edc6e70e093f663dd871e9faf041414282e09f63024c08282851f613f563e9874c9fa70acc11c4fd18cca3f3e33c87d10fca1f8a35ac6b50f053dee1598f7a9e873d0c2a74fcd8c7e19923e9c7d50fa53f2e36b80cc9ebf0cbc1db47f98f121e5c3fc477d8fca1df239ccf5f0e711a46324852d0d213dae0e8839e8fdf1fc43f78f6a8dbb1b743ef86bc8d63040c35847198fba1c627e4c1f10b2208d2388c7cd0e213f1e3828fc58f9a1afa7dfc067048e3efa7e1c065019a3ecc0a84fc18fe21ce2059c09301653efe01d80768d931f7c3644f819f020b4278ac6190cf23c543e146b98d721a427dcc6310d723daa7d8c055015d1c6e3ef871a9f5f3ec4388470f80ce3ee2358c093009602ba0dac04b009a06d2357c75f019a1ac436c46a78e1e1c5435386af0d761d747d74fbd8da603327d7cfaf00f53eee1e080cd08121b4c3acc7cd0eb13ee60f8822e9f6f01dc00281489f6b3ecc06646ad8d5a0332373c7cd0dcd3ece3738fb18f9a1b4a356c6ad0da91cbe357872e9f5f00242044fad8bd6267a371c7dd0dc53eae0258fa98b76021a7d3c065007a03dc7bfc077019a3dfc35d4fa5857e01bc18782388dd31eec37a46ad8d5a1ba40a440b1812602c27c8cf910e1d3e8e0e181489f431f7438746f18fbe1bc27cfc1f704c51d563ee87549f3b1f7c3684f9b8e02079a7cccf7f0e013e5e06982e08e271ba43dd87129f2b052403b8f938dc63e463ee86ba9f1f1c0c7c6c7df0db9087604b821c9f171abc38a4f898fe61ec63f287b09f0f1c5406686af0dad087615d825e842f085c00f821c9f0b07c41164f83859e3e06066872b1eff1f743674f7d81a603541cf4f7b83ea08e27bcc63f0d1e3c2678486629eef01c41e484129eeb008401982149ee7191c7b8c68f0d731fbc35c87e18fc219e2785c63f1e151cde2f9869e8d6f1adc39b420183fe08043174ddf844e377a7b7c65309ee18dc19a866e8d6b1ad43ec4f6d8c82198a7b5c63f1ead1e4e3c986b38d661f4c3314f698fa61acc3a683a49ecf193420184cc9ecb195c7b1c637066619ba198c6570c6e0cc43374f6183f600d27afc6b90e913d7632586908e631fc43984f5b83c20e9a7acc13b03613d5e33886908f8f1f1c30c477f8faa1dfa7aac6530d3d3d4e1d886030d0219b42ad47858fe21e127a8c35506ae0bc412e4f4d9e9a18ba7a7c2df05b203aa2fdc5fb0d0d3d3601780310ae13d2e10282bd04b93d261b286869e8f0aec12d4f45857209727a1c7d30faa1e4a7a0c64b06ea0c0a79fc63509b2122c24f4f3d86aa0d6404b81f70576097279dc1f704fa096a79cc38706a93cde168870f0fba1caa79ac35f06b11d063ee87409e670d8c343440f80e2103a000c009000a00042318421097e101c0a58f318eb63cbe3dd86e89e5b1044795c59f0b5218ba794c0dd01c600d2793c6330afa3c9633c879d0faa1f9a0fdc1f903f618ba791c07108ea103a790c47f01d53c7e31b86530cdd3c760358107010d3c6e0358441010d3c663ee876e9e2f19e41d287e30fca1d2a78ac7f10fc13c4e15e825e9e2318c433285771e1f1f443cdc7e50f353c3633c87270f821fa2785c6650d1e3c263e78f078fe21fba782c63109d219a2333c6310c8a199a781c1fd05720902331c6310cc5) (ReplayFast.packedGroup 6 0xfce1f9802107f943ee3c187e2a1f3148424984b2a18b175c86250f78efa1e6c2ba8613093d43d624984b6a1e70dc41a145d18fc21ebc2e850f187de12e2877c7c90f6a174a876c7d30cc943ae2958516a1d3148c873c1890a2d43963c190e38fb2198a870c77f0941437e31f8662a1bb1f4433150db8926145280ec2d7203943661af8686a1af17dc0754fd59faa0e9a86ac4f30aa5434e09d84b2a1a3136c33150cf89b6430a866c7b50f91432e0b581b0a1930b6c30150c783ee0972862c091011e42f2861cfcf0cc5430634c8354a17f07840ce50bd8ac2174a7b5c2bb069e3daa85dc09108da1e5a85cc01d042942de1e48431081d1d4e2cb87ab0ea542d602b80b087070cec1c150b380b2086a67ac409204a01ea672ccf519ba0abc67250b18082019407890af0fbe1b8c36350af83320292856c2a107460e02855c639043533d615182a119e942a629381b6a14f00fc20f84091afb409403c4d799afa16446bc506989f615627c2c0a520d2079a78dc1070f77014478d4565874606fc7f4448d83920bf40a44135848e0a940f88063011e00ec7df810d0d761af43528fa10e323e347c2870f04a6193c17d82fd0aca0d0409a873d091a1eea852c58707ee0fec21e85210965428e0c781270a294286027909f8886021a84ec0570165426e2fe86868b6300f403d45af8b5e16c43175099850e1a1a1eac5290d0d0f4e1ea83d30c5d425e7c8822e9fcb0bf47f28713045942562fa869ca12707b47ff90919f2208b2847c4650f2d423603681d501d5422e1d98686a11310b403c90878d8a1de424350858c021a1a841c05301653e6e3718f9aa103075415a83b106220e6283fc2b705c141f61548fbca0f70064058507983b20e6283bc053016141c6082805520e105f619d81c502f941d61758358a0e70d9c2f28296a0e30a14059506f83b23c82836c3c1080d41ae08b8158a0d31b24381506788f6105a1e3c3c70ea53c861618f20a0cb11ec20a50639f8e079a830c3c920bf11ec207505d8f921dac22e505b8866103a146c5a5082d0a2e146828b0d0d416634d85f8a0af3f043f050558792103a829c3c907e9414601983f6a08718dc3434fdb8a9212f40f38fdb029540be2638150a04712740995003a0060e6280ac3c9082d403e0128214a017162c20b500780aa02c2801c2c30d393fe61e084088527012c058428f85261a0c1474ff78d360b0c1ce4fe79e4a15ea7e4c58707f118663c486189f7304540dd86cb0d8e1b3437386ef0e0e05240be81e505ee0ce41d083989f5f0f241fc4fab8a9a079a1e7c6790e9e0e9a1e6c3cf079a18ba7d4c07706573e4c7d143238646189c1954fa780ce400a7cac0671f5d1ae633886b89e5b01c479646a780d21a9a7bcc1bd1f4d093e047824e9ebb11947ca4f0b85423fda3f8c09120151fb604890228fd701a47e446dd821e1b723f4c6711f711f9e0458fe68fcb19c478547df837a410a3eec06b1f551f560358fa88f9b01c481747cb837a403a3e3c1bd1ff11f0623190148f7f19c47bc47bd8ce23d7203dc06300f501de031807680fb018c03e407980c601e203fc06300fd174633985d08ba719cc2e945cf8ce6173a2e6c6730b9915e631985788af718cc2bd417d811a05f2116c06704590946047825082ff02340bf4183811a060a204c0690811029604580a4880f01a4203440d80d21032205c0690815060604681808463019c118423580ce08d2117c067045d08ce033823282a301940a8414b80ca052a0a6c0650299053e032814e829301940a444a38c6a128a252c6350949128631a84a084a7023c129444f8122113a332c6310cc91a36338868c867f19d419f43458cea0d121a1c67506850d0633a83408cd318c4334449f8c6a127a347c6710d1d1a4e33886928afb18cc2be45758c6615d22bbc6330aed1eee3ea87c68f531f543d447878faa1e1a39ac7d50e691e763ea879c8f6f1f943e547258fca1c9237dc7e50df5005e3e680168dbf1f3436f47978fba401a352c7dd0d491d463ee87b68e9f1d443a747298ea21ca237fc7510dfd1e563cb87948f131e5c3c447838f2e1e0a3b6c7970ed91d8e3cb87628dfb1e5c37e43c78f820f1a3dac7c10f691eae3e087aa8ed71f043b547618f821d823cfc7c10f3d1aae3f886aa8f5f1fc43d747a58fe21e923a3c7470f7d1e463a387908ef31d1c3bc478f8f1e1ef23c6c7bb0f191e2e3dd878a8e0f1eec38346a98fbe1aa2386c7df0e1919e63f686788fc71fac33c47cb8fc619e23e4c7e90cf11f0e3f386788c331f2c30c47538f921862355c7c30c310f1e3a983c6802f1aac00b46a98d52005a352c6a5002d3fa607b80631fd1413e19d81c5054e0e02826c2bb070e098a7c2c0671f093e8e08a80651f453d662948f58a09706ec8254fd380de3f4a348c6710d213d2e04b8f4a9e8b025c7a24f47812e3d1a79dc0971e7502de04980b6847301bc11c445181321142120c06f048108f6037823c847701bc11d423f80de08fa131c09704c5096e04b825a84bb025c12e425f812e097a130c09704c112ce31d84b2882301c4208415980da0562057c093015d02d604980b48b1318e42c444b98c7612e225ac63b096912c631d84b0896f18ec25b408780d6021a337c6370cdd063e04a818e882701c4209441580e21052791c3d11e453c760278f1c9e07)) (q (ReplayFast.packedGroup 6 0x37604f80dd0cde13548b886751036217c31a848b102e1f8c3c1849f07c613fc42e481b813e037433791710cea024c04b85e1105a206c46d80a3049a3582416c63521f620b206ec0dd01b2026404a86250ca6150c28e482d8916135c24f84ff07c621ca413d1370a9d112628d862506f713f4337409d8cea18c442b809d22c645c444d889f068b190c867409d90ae027404f91750892209c1bd824d0bb60b940498097068a35840ca8e2e86f7027447b88570892026404a85e11b161464485916906f5209e41082e50c62209c6a2837d1b1620b2224c857013a45d428f809f1042028c049809708923582412c783093d205612688f6813b02748ba881490470fa424f409d904602748b8889a86f714ac3f4409d979e027c42b86450c6219d404c80930112025c04a85e10f6e1f4433184df11d20b941268d451c2a378c6b08ebd06f60de404e84612299208e42b84e50c6219d44119163114a1f843db824d0f5e1f4433186090c7a183431f85cf1a8a22ac2f4836b0d3d208e31886750cce1f446ce87b68e6b366c6c681951a29027e19a8893013e1cd42e388590c8a19d43188fd1102f1764432480f8126006c04b802b04360a5a3fec093012e0a5414785e722b91cf627784b08e6b027c42d85c786c6024c04b82db22d5027e04f886c88970d948af421f88da1b5a050c78f1f95027e5e791750896027c050880f10fe3502050c02b04ca006c10a80a101b600ac11c80cf0036025c72585c71ca6091c10f8cb88b8f025404b8e0901b600ac11c83b11a61028606d802b0472026404980970b8e1cd40508e8908ae3562050c093012e09140508c9318d20ec466a8cab05fa065440b473582ce350440a45c7819e006c04b80951c1e0914650821f8b7e021a04fc44b013e0cd444991750056099400d82190e6a087c2e38822843f0994015801b0432087c40785c79066025c04a91791c11087e2ef809701321a041058e5b1cbe087c2e385770f461ca413882c70c051cd6132802b003608642258bcf066a224c8ba863101b6036404b85e90ffa20e439a87e5073e240c1058e568e6b0994015801b0432036c11c8097012a1cd41058e091c9645e440b85f3044e209239ac8a30c8a0b9419f873d0e6a0c0c11385f311f920e6132802b003608641b5883301b600ac11c8097012a34c470447fd84ca00ac00d821901b608e433a80971072211c17285df0ffa0cfc1b5883322e51ff631890568897027c19a88930893093410fc6750c62229432285210a3e45842f090c2814309141218cd2813f2f3c8ba8265003600ac10a8d371a6623fc69680db005608e404c80930112025c8bb85e3111a20cc72991791cb6353c7258e1d1bae0a7c40b87fd101e1124225809f014206f408a821f1f3934de69988ff1a5a036c0158239012e0ec48bb85e3106634c68b99179102d34b6126888c91ff34cc698824d04ca024c00d802b012a45dc2f18827109a086469688fe9a6302640498097012a34c422b8e169a67024c04b80950766382c69b8e130126025413582671a6534de1d6881510fe34dc6a04e0b875a0ecc40a8265003600ac10a8e0b22f221fc69bc33b1a6d21fe8b89164906720cc105887e9b3315842bb4d8b8132025429b85189a83025c6c58d41032a065c6cc4d419b16024c04b8d11032635028bcc093012e353c0ca8e1ca2ef026404a86870c3e146a696c0a3041634b28bac3650126025429181b2a2e7395c6eb82fd1c9545c604c80950a4245c2709cd3104da384a705c093012e02546968e0904d2382a8b8c4930a3545be00d802b04292f3e06c802902b116762ce862e868b19d404b8095068a2f3c82b516da1560a5a8b5c5e505291cfe3da873e9bfb1f243cf85749b17024c04b80951a6237f40cc8d8aa2d322941be890aa2cf0a5c8aec01b0056086a866d0cd0b9d455e33a87b69b3b215c2ed888c9a8b19d48ab4d37812602546a28d36860b19141824d45a2ba36740cb8d449a6f34dc7004305860a198c35b87daa2cb00a400d813ea2c7176c452516191b6139447b515f8126025429381b2a1c343843e14d8fa1f6127a69bcd8f033234da8aec193032a345a6a5c1971a95456e15c81fd047545667c9814892df0acc8a7496592de0f944b24f738ce2176c2f58f72a2af176c12687e11f820cfa8aac203040a18ba8a9c62f040a0d628a8c08f053a3f2a8a7c1f50475453608a8fb2a297041413d80b2a29307441a7818ea28f191c347514588523b828a1c47d08294506158827703ee096a3f7c7ef0f9d44fe78786648af715842bd513da26a03ac04a8358918b0fa41f188c4a277115c2298d189afb3f3c33343099afa101a180c3010c1a0c2289cc7470e4544de3ca87e2a047011c8115135812e0aec0755133857e08e2898c10d022a34227d9c0651f6544be13481f11fc544b602e912b8b0e086a894c05d0069449e0f7826b1fc5449614e81ef04ce0942891c0e901ae08ec00f8086a243073c08f8158a20311d48804fb5837a3ed40a7511f83a20d3c15d8398a23b0d3c7a3511b820a02ca88cc38505d60d4a88bc36b076d44561138e96a227157c2bb51118916135c250510f8f4a1e62886c48b09ae1a44250877f0fe9442e2928686a21304640c7510785760e72882c53508a1440e24984b0a2030f4420850ff8f3a1eca87ec5e30d0d0ff61b385e50d0d) (ReplayFast.packedGroup 6 0x231646283e511ad239e64288e703e5321e32d8d8a990b2d540f9841900e205ac279884918ff009c00c83f498fb418c7ff4b55890a21e25a8c36710c1239e038806b02d633a22a8ce730aa2239a47ac07100de385475748e7885a39f20f9c485083201c4037806b004e00640f98db11906230447383f70b0e15446d448e783e6202e038806b190610b46e088c10832128a2c1c24710891546122884483e7108c0f944a3804e00641d6c4f307e90b8e2108c8483e701ac63a806b00de31e4643806d18e62d4c63e841900e201840138019037a05c426a81f30aa213f427988c108c6106c07f83f91cda160c2bf8c770d0e07b42518c890b220ab417185b50cb219741d68c7f05fa201482244a380d601b40b888c109e61064013801907f203fc20d846309fa135463984a3080616dc17144a38bd201ac0378c7900da31cc5a88061101623ac72d8c7f0fca1a6c47742e3920a236447384c30996439425141f389aa01b40358c73037a2d540378c79190e2d445a984850832038c06f807100c2051c40688e10a8623e428084030986132c20084930a4223cc25b865901fe198c3e8879b11ea18bc2da82e30d361f1463f81f305560bf482248f587ba15742bf88f111ea175c2ba4f658eb61d647978fbd0016052a427c227109d3af62b085d70aed1d8e3b187d89d2b20a40f088b89d1f157c2ba4e8985564062739c587216539b601380191f9135862c38d609c0b034483d4d3b9a7638140cb8d489a7706640c98d3a9ccf18e487e4e5f8c7e1a32143c28705c1396e17e82ab1f69395e1b0839a9ca7038c01384509c27070c8a64c9f827e05ba1d6c0e101be0eb41ce4c63816231866308c63032e327a630c199032631820a3c1471bc719b4640ce1309ee1064038806b004e00646408de319d1320620c806b004e0064211841b190138be20c866d00e201ac013801909ee23842dc85bd11e60fe42018e0f909233a267ac015000e33d2410c5df1041382e2458f669c130d8c16d83bc9bc7108c21485bd07f23b726b1c06d00d605ba640ce2f19cd230603888c1084610a46dd48c180e201ac641841b1901212621184291db9160e01380190b060fe2421c21b106b179c3434147918201c40358d631bc60ccc7078843106a16f40a385c11c1633fa0a3c0fb10862114400807100de01b40308019004a086c70485c1107a120c2118df50b72051c4248eaf1ffe1aec11587969c9f122c24f4e0980e239f42118e089c1f01c40378019004a384c70784231d5e16f4122821b1cf9383e037806b199a16e47074e138b8221c26b1c8c100e201bc0358019004a340c7598eff084638241228d591cfd23067098f650b822304038806b004e00642de8d63084210b421383f719ed38be2de83f89c3b0f0485348c18b82230270bc07100de01ac6658dcd9c9e092474748c19c2a01c403788c10a9a38ac037806d117a12fc6e64e1580e201bc0358421085a332a709c8451c1213744214e0f90d2089c4414ce3848609146714e0d9ff60b42705c5b9107a100c4244d63913216e46b148a1914223cc11388449c13170441e4c9d80e201b40358d03193a12fc6804de381c6037c33786530a85054611a871302a137661ba87bd074a375e3a787fa9b5714a41fa4d9d84ee0b826cdc38706ba0ee26c6c5230d0d362e037806d071e0bac1964d83848e09147304d63844e231a1b9c3730605358600c8025043535662de821a9a9f19fc8b64d418d821d6c2119011080d34de0df90ac9a670a7c7d346a78d4e08ba103c6290c5a081a698c26304ba0bac696c35f06a934961e0841d080d32ae0f68ca1855a08ba649c47d08212f3e2d6914e9217035c06a90589213196c34f490380ca072c7e5490187b218ba47fc0d1019e0f2c02d803491fb0a9411a48f78246056246dc103010d0b360348591012217240f882cd045e236c38b42cd859a23a6128872311b71d1c2f742cd859a028605085ee91873f5433448bf834a4422457c62f115b11e41ec84509157111c28c48a58f921ed42e6434182f60d02451c35d2231227e036806b02e1226e6d48dab097e360a44bc06f047600ac075487f8fa21e6c2ba487386ba1a1a436c5f30cb21a7242dc5dd10b521961f388638ac215d242fc5270aad217632d83890d41216e1f2857490b317347c4868c90af1a0c34081b3210606c2423c01d208120ce2ef820b059609d2416c375074d201e27990f88fab015c05b421f89ee19ba04fd09700f5027631884e92185022604f809d10b6225c5e780db019e024c00d802b047220ec4168223044e22bc3ea85b7115a08641058cbd1aa203bc6ec80951c1a026473688af100e225c06d80d901120bf4733839f03861a242f9821f1ce520b642d80990126006c04b802b1d0a356c74e826b1c9a08642c3882b88a63a62224c5c91d2903763c284ce813b037404e809f0a3e026404a8448813b0374225809d013e219c41580a3105a0934484482d8126025c6b040dda2e2037239bc6590e6d037604e80dd013e20b42df8832907309b46b0483390a2237c433802d003600ac48083fb04320fa41058e68905b23ec24288ca9043082c2be40dd81ba238c2e08485117d206e04c80950a46146240bc45708a6349206ed17501b920561e28f9c81bb45c4049802d0036025c2e083f501ba230c431882111aa0f8c05188151ac5))) (q (q (ReplayFast.packedGroup 6 0x120c0f980f700761064038806f00da10a424281e70e0a3f1436f807718e20bec7df8ddd050e3aa217dc07100da3b2c6f382879cda043424d8132844732cc2428483085a10a41118135050e07cc07b803b083201c4030802700320f1c08681bd05f60ec40f387050dbe1b9c09987df09360bdc1fa83371df213f471742fb850e088c241842905fe07cc20c83c7021a04d407b803b0256038403882fb0742113424d8529026606dc36d86e11fae1b8c360848d1ffe39d2226c41903e6120c09a8429050e088c17f83c7021a0bec1d081bd01ee01c407080d100c2009c00c82e10bca17fc1fa8e151dd63bec34382ab05fa119c29386ad090a203217fc071083201bc0138019182a0bfc75443c780e201b40138019178237c417fcdab21090bee07b803b00e206f47ee81e51fd20bf438282451dd61b7c73a8133093639b2111c135050e07cc095806d00d605c426a87ff090607cc07b803b08320184214883f0a8a13cc27e85831032207441481c108ca122c32181e70cc61c1438087cf1f8a1b9c3cb878500ee13443ef822300e201bc60a8ea911ea421209ac1f30332064403880d100da006409a80b11a4d04d60c881f3033201c4068806f003204d40588d5c826b06f40f9810d0322008c241842910c210b40c98199050e03dc01d8071083201847028b8d171235d45c58d7b11ea42146b58ca51f7e091c3e390190d761af417f82fb1ae61b8c8a487cb1aca023c09a88a10f2e123c2268569078d32960388023053e0aac1528ec722923ae2430c19100e2034400c8d32850f120c0f980710832034400c8685050e156c4308ca5032210a466f8d33816234ea652c48303e60a1c342855b0aae14ac2c188610a8a03dc01d841900e201b42148cdf194a01dc360870703ce06f40dd8dca994b0d941b380e101a2329266fc071004e006464c83ad1ae9218634282870aae14ac2ad848303e604ac20c80270032026c0cc8583035a144c21483ad10c133661b88d8a90c301c422b8ef68b07135427984fd10322074414848b0c8613343c490e2850f32cc2c181f3025601c414381ad1a7620fe242881e850f1a1433f8683090620fc242884518e2422c1434583890601c40378c9910c235742428cd90b0635aa66cc06f00e23574342867f0d060384068908b108a0b8412282831aa932ce0f98b558256358a430c1f3033232644308483007612140de80f701c203447c2881f16aa09941b28ca585c22364638486183e601c40368ded1a4e12144304c9981be03440118019034e34cc05748618d060384038806d004a066440f836106ce096c4308de504d209ac342867f00e223642648e62850f0384068828698e339cc0388e1711e3091473148d98032403a264c0e101a2422c170448380d601c40368c9903e6132465a81bd021a052c373870501fe12140f38191033231c4035807100da32640de810d02961bac39780d1003202bc132848311b23362241c0ff00d601c40368c99037a04340a586e70e0a1b9438d806f1996037c011808f054a07c47d98fe309060ce40f3818f0326329246cc0d1003202bc132806f00e201ac66588d904f633046708243053e03f416848d981a2006413f80ae9143023c0f886a890131a241ce44c980d601c420c84c9101233fc2138cf71142156a462d0f907e9228601380190a4a0fd2404c1f3099213cc0358071101232d241fc019004a0a2c10a480980d601c407f806d193206f4086806f19961064013801907ea33dc46285b700c212041f1880911b220fc11282270d591326035807119d201b464c8cb319fe19b4035807103e601b464c8cb3196a337c2a58465099203fc0de810d00de332c47c8763101a01841f288f10b6e23cc450884505ee08943564cdf80e201ac0368c99196633fc0f9812b0832051c242850111f2124c2908643096e0f743b1c6630ec610ba659c4bd09ba13840a388f8993701c40358cb3083632d2405c41b18dd0b8e20d8cde83e7202c0f9807100d60b8c67488c18836339a171c2e303e605ac4604c7580da01ac20d8c96918b10644624c7385fa1f1a5aad06300ed202e214842303e60b8c0388edd02d636ea0f9c2e30832009c00c83f5095a202c0f9806d00d613cc2118c7316aa31d2641c0e101a2422c84c82e0901707cc0388c9b1016152c6d0480b80e201ac6418db508ca01b46c2806f1b62106401380191b420fdc4058587101a36a41228f789b6b01bc0388db1053e0ab46da85ff1b85326e64d816b05c5326e20c802700320fd417184ad1ac523d6013801909560fd2473c4031d5d1546321866285c707cc2958071004a0b8c2ac8c9b11ce23d42168e430852152c2a88ef8993714ac2ac84210846326a820c0f9048e0a7c3cb8fb30d76001403b42e380e20b8c211842d1b810b8e038806b05c6320a7e4c4231c2b10a46224c9b80da01ac65b8c9b16ab152c26388e091cf01c4036806b196a33fc2a68c99097a23820f9ce15084607ca46bc1f11f4d07ce0f98b5511ae38542168071083210a44738ef88e1f0a943874f89848a424a739c2c7048e385a70ac8d716aa07cc20c807100d6385467f842711ce33da70ac06b0832108420d88e719f5362e3f78fcc91cf239c2ad4d3386be063a644c711045d32161218d3291cf009c00c84af07e9235e0f98b55190a239c0b584f3083601ac673841918fd) (ReplayFast.packedGroup 6 0x3bee52c869114713bde7ea86669d8f1f4c7e64eb98c6218d45174e758f6e1f447e64e7380ca3ed2736c67321dd38ee19783229c6304cc4384e2f945228b470bc6331bcd066e0f0819a9c0f07f415c82629c0b194c3504df1823204fa6dac603057a16dc2fc4aad955a17ac5594bed9b6a151c2a68bec9bcf19cc2eb856121dd3796338863f218537767e786689b9b29342eb8a569b9707840ce4dc38cea19cc5004dbb89ca135c51d4db597d6152c62b45d18ce617426d8c337187536ae27184e5144136a6338867314b1361626f90c2859b0a741664d7580ba42926b9c0f11f0935ae0e08fda903f03ec40f46e181ee1b82111c0fd0445353e33d8d4e9a8303ec6a04d6382020b526b0c0f703cd0e0e15383829abb0aac7f246af81f61aba43fc5d710fd20fe049883e9a97071c0c148658bae21926a4c041215d093e153824e9a7b03fc7ae4d3381fa3c2a3f8c46d0fe11fb623487ec8fd70aa43f547e780721f9a3f2c6310fc91cf6292873c992f148c64b4c718a4231c25a4c1ff1691202e02e880a8af7175c2bd47bd86ea1ef2693c1d91fed1f7608187dc8fbf01943ef4cf5820e1f3266fc35d1e71160e2d08582878f0aec1e348db8096236a664cc8f194602ca659c45109260f2c25b4ca588a200cc1eb90e704c1328e00f802119430974074845099371a0434e86a30c4a0d3c28b4c998b221a9a64bc1890a31325634186811923062428b862d06b131d63408c74991f035406b825d00661142646c47f057a03aa645c47b216d32162498c83827612da0cec6790dfe067263fc62706a531d6277855298e306244044c6f83ea08e262fc2eb06492f9e1c48908971b082c2ef911297130acc11f4b51805e007410d4b49861608f247ec1f5047923d630b849e91e703e435348f18c5a0ca2470cf9300f1159601d856491a741ac0bc42cf84ce0b3a353ccf50d4d233e0f888fc9143016409f487f87d215ea182c3051a96381a430c64d0c8619245a4484586b209dc79e483f80d6040c790481f885a1534243480d8e26053a149c1030525202e13b858703ee0862404c4930a2d0f7e31f83de8fff0e7c1ce835d06b11f1e2d28c928e3b07f47a247099b9a091c47846e183863e6c7d146df921e245c105892687fb149c1fe46cb813201b4190831b040218bc1ec8034848307d412045838c46187431482010ad30acc11d44c980ae02ba251c08d022a070c7ce444d8bba15d217fc6410abe21fc33242d385a6234c26f88ce85a7139426d88e083e71644650413385fe04cc211806b05a601b45ab81f3094604cc20c844d11ea12148428c9500d601b40378c910832009c00c83f70b0e323c121884483e70b4c09981f307ba107c63a41f3894601b403582d30266108c6468c9700d60b4c0368cb303e612146b08c8f099232542b48c5f19320a1c64583670326207a2b4c48503e606641368b51107d1326342867f0d0601b40358c830992317c1b38199103d088e0cc822289a31aec03b44a3883204cc16984a3089b108c63a43df9e121a321d6c1ed19090b4e17f82d30832009c00c83ad07bd10067b4866887bf04cc1698419004e006424288e1080623cc2db83f6878f0d1c79d42e3842a1622169c133078e0f7c035844d05c60a7c64d80fd037a07cc08680d10032106c24282d307420e8c67684d103ce06440cc80b110150b4e14f80fd037a01ac030802503d21c1438484010dce1cbc047808d091a0b4c66b8ca319da099488e44d1837a043403580610e0a1004373808f011a1f7c66b8ca309070bdc88f44018e0a1c0437387970802052a226c13300d60f1c0f98cb30bfe113423883df0b22326c0de810d0032120c07f84d1011e022c66b914b18dd134615680e101be01ac03086ad0db20bdc17e874719da123e2f883b11011120e20d8132889b106c67e43df80de01ac20d8cc8878f108c09943b390ee100c441438187664212182c199032634f217fc1f30256227a17dc1cb0513131c0a5422384da029209ac3e709b23be2099c48303e601c403781351c6e38ac1118e3302660a1c14482851c4609140688019016201c45f38c830a4e1214422428781a20064059413380e201b46e8810d00de38ac01d841900c2009c00c8d49011603bc14382fb0d96029413288d91c463ffc0f686bd0d523e341ef81331c7e126c1fa42fb850e01c46a480ef00da3744086806f1c5600ec20c8fc50dbe3ffc0998e23093639b42148e3e850f01c46a480ef00da3744086806f1c5600ec07080df01a2008c0c88d3b031e0ce417d8e3b03920aac17e848d20321bac12287451c460e041d082e104ca09dc1438e3085f7008c06f818f067203840688071076245247188ff5050f01bc0388e2b03e20a94077808b0832018401380191fc61c747e280171ffe388c1ef90471c7d088e0f9807100da04d46e8810d00de38ac24180df00463efc14f86bb0e321b8c2468e3b044606441438d491a7645240c78e31067244ba143c1f3090604d40388223032201bc7158fbf0d861cbc14f824701f2034400c902d015d088e038806d1ba204340378e2b1f7e1af47c6803b083204cc24d8c7f07c638fa09ac1f3090600ec20c807100de01b409a8223050e031c0de81bf1bda37746f38429085a12147df82471be237d435d86bd0cda3e847c68c7f093604cc0088111045a0c1427988f8850f)) (q (ReplayFast.packedGroup 6 0xaf43014ca181d22c9e1708f3c926f18d46d490e70e9a379c2dc915e913302744168205049622623a6c6350e9922666d48635088e43444d08a59164e17846f2482d805e00c4650474d9342292c2f083e901464172102cca3040a00cc359c3d907960b8a102c4511e5208140fb83a8833b26842f080a303390ea62c485bf07e9095e0998898813b0d7c04c893704ae0274821850d06ae0d6417882eb07521acc7df8451004e008480e8d5905211ace7fb8fdd07390ea606980e708a200840588d59052d027604e835f126e095c1d48c7f19be0dac7cd874d145e18c43398a071242289c2ec850983c20f3a1d4c09d145a24dc04e8921126e02741af82571fba111c3398a071d7228c42ec86790f921e7c1d48a271fda18e45148561114a216c2f58a150b7628aa1d4c74f03c20ea4175882d13c902761af893704ae1acc63f916319be0dac7cd809d1b6a295a04ec9370d663e6c04e886d0a1216fc4928485123d14262ec85089e13158477bc3e908991426496892722d624a204ec6b304ae0d7c66f916310da24dc7fb809d0a1218e486c823f0a1a0d64313909508a20f2c2df8337141a27844a28a05044e0f8c74c45098bb228445048a0b141a13941f48fb51ed902761af8c7f06d6458c43684470a1216fc04e8a4511eb1214510409d8ce618d404e8a41143219042ec84e72185027633981e109ca3bdc4f689e30bb2190404e450986be19cc31a88f50a12176427281e10f6e3bdc3e88f6d13d91ace3598f0914863fb431c86351496295c52c8fe522313c267848f9b8a3e155a784c6b30ce618d45228a470c7e1764861891d89b628ca359c93704ae1514359891d125624dc1af8fdd141e295c0f084e506be18e452c908321b227bc2869074923b0d7c12b89371fba15147848f9b12393fde06a80e905ae114414a802101613f7616d8f3d05220a542288055006602c406a90c9201a17e27cdc92d09ca24bc31f86630f9e3c1c7ee891b06ea3e6a7eec35f05d60d4c1b58f9b8d22248a784c2570d663c245088a130bb218fc27286730c6a430a7aec5eb14193c2631a8f090ce6296c2ec86790fc20ea478382eb0b6e27c452985eb0d1d3c2627286730c6a176433c87b70fa2121433383a905d616fc4f143a98dfe1d3c0f0835f1e6a0d4c0bd836b217e0ea404d82c705291ace12b84470d66290c1af85098ce618d451f85d70a111ace3598a5709ca18d489746b384ae111c359835f11eb19cc31a8a4d1b9a14263f187c907d21db43cf845d0a1215ea359c67309ca17643594827889a3c3c86f46b38c6a3772284c20901360a5a12bc24b126e0d7c22388270c723fb412b886d0a12337c86c850d1f360dac35988f50e991ace3598a570d663e6c1b591631b6b290c4958a0f1e1227ba359c24b088e1aca12bc8270b7a095c51685b70b7a092c22388f59d723f745154257904e45a431c8fed04b2095c49b835f14ae290c4958a5909ca18fc86c85b70a1a29446da8a0f05b63fdc4f785bf21be254c50f83b90fa21f3c11383e306d61df439888f5060536d652c863f1eba3cf46da516d9e7a11428b4c4470496209c31c8fed0d653d761638f5c9fdb147c86c4f5d89ca07847f646b38bb218d47ee85b714a6290427286b2904f0d7c413916919bf0e1c7ae86a10a1a189c66f5169904e092c1af84471b520b6c717863522d20fa42ee87e30eda117404d829904123c9a8b4c635149617442f490c8904f092c1af8447104e14248b4516b87d20bfa8b4c86d1c5e439c31a915f1c2e29448b2c3e9115f177417f45098c6e194c70290430d3a0d2c28488aea2c70e3c8b0c65b0d41457e5258a491fbb17647ee4b2789aa2c9c8a6c51f0aa5451e2ec90c2904f092c49b835f088e38bc8a390430a3e209a8a2c3e91c9d209e31a8da9228a290c525892b141e296451c81e109ae14b42ee8826a28b18d46f38a0b147e28d426b9144a28f111c1258e2f21ce18d46d490d1149628e47f2848b07d217746c750d18c6a17646f38e6d0f6e28d430487d121a145162ec8de7124e28fc51a8a4f03c244de2968826a25f292c52c91198bba37922e8c5d90ba143f61eb8450a1f70f4423a84509cdb176473650ef9dde106c7764b2789ca136c5938de7164943b633985d90f6d439e5268e1714ad43964a8895712a617ac8a349378a46062449b4c7f98fe1a82871c5e91149433e19b816ea17b19cc2b085d721673c942bb50af8bae3792452c6730ac2175c45250ad9c2e21f2853c1e11c8d429631d90d88d6718c43398e6d0f861824359509981ce0e723c9c7930a9d425e3d9879d10c5424e31886331499421609988cca1070dd477b507b8c62223a831c6431b093fb67f68662a0b3137c58650578bae42f2347c64b06ea1a3a823c3dd10c541163c187a0a01f1a8432d89ee9d8f3b1c3fa4e758ce239d27fbc3851a613f9626d8a389fc718fc87687b2834307840d04caf8cda32ba7eec5631cd92bb626f84e915d93f6e24f841b09993efe32990949e8b3d1484a4fb5a1ee1f427cdc6a10c4e34b27c2d14519d53da6010821a9ebb1a847a2c61b0d0d3cf623c86029e77234c0bb4f39804a038413147ef8fde198a790c4030b293c2e3218a3c96430f9c79f4b1781c200d2566c7830fb23db249bc5170c3e43623a6cb17126e2b345908b0f1eb6190c26f86b30e993c260f084e51ded) (ReplayFast.packedGroup 6 0x249485784df1245209e49386311c2e32420cfc45d013a124c2908517031618ec439876d0bc617942ea817b0ce6111c0cf8dcb1c5e027431d852110e617942f184470ce6124c28b817b0baa067c2b088270c7e13d425883dd10c5209e6488827132938be223809d0ce6124c290851702f618ec43985d50c6215ea70bc4d5215d372e2f289a50c6242f41058956833f18c48c1819e8ed73c3c331419f8f9219e43b586ff033d32462908493096243e41e5805b07ed31fe7f18e2e8edb0e1c63f445d813a14843b6845c9253436448dc5e3192122962f18c910bc645fa3b6c5e31922178c852445d813a31c48c084930a42145c22e8673212637344d1892d142205ec86a8a450146372a286c5d70a1915ee3f180a30dfa1db40cf445da30202746388f5d08ba249c04e8c71088e15ec49486310ce61f0c3ce85610b76216c48f457b8ce618c43f087af1c5e39b44979163123511768c0809d0926148428b83391eba18c40bd8673088e43543e187e30fa61e7437e876d230a117485f819b230604ac4528e17096612dc65982a909aa0f7422f8f6d1bca15ec2f89139224d117622e8992a30b266c22ec0a3033f11740cf83dd025612da8c1c0a3133946062f2917f813a1484852517d89ea12ca8bdc12b21f145e6290849300ba016425b46b38bc61aca8bbc3751e2d45d61658f16a2e718dc17586570c5d43262f290c8a27f0bac1ad48638bae44fc431482789aa0f94413516b8bbe1eda8b4c3e710ca209641287a0a2bf3c944315119847216d2871c5c11486420e2428a1e90471f443be88229fdb17741f48d8e9fbb138c1f3849e9fa3121450d4fbf948e12145114c9b8bd6191c3464b2b87d243da4d8c20b1e2120b61f4916b0f02127a3b4c4db16551d362ee87b68a1b176c4d8409d813a175433d86810bc61d342869163122e28b44368673145228ac4f28e6d145d143604e874d0bc617542238da9145a28c4514850d145e178c5148633145a111c841450d8ac218cc3308fdd0f861e74286474d813a178c2f284470e9a21b464a882d0ed224aa64ac681192a329423c8c9a98ff394c2f2868301321a8c63f84790bee323c07549178ca638147df869d08a222b41eb8517069a18ba416c09d0e9a111c339886d0bc617544168fed0c6a44648af482d90da18d42f185e50baa20b44d186530d3a17a47e8482d8bca178c43685d5122d1d3604e85e5088e438c416892b0bc617946d4874c9947007c7e9482d994620b4339809d0bca438c2238fed0bc6249c05185e30baa111c8b4876b08ba0f8c2dd8a1a9947328c416c82d0139438e340855d1929328e339809d0bc6111c8718447013a328c33985d50ac617343da91698c6a1f22651c5e30ce6328c2f590e39fda2922651c6731fda293a416c5e30bca111c4ce89a50ac20fa441683e90b7216ec4d1899509ce209a416c5e50bc626742b085d5105a173465187b29fb7082c4a94fd1914a457a7aec5d70bb62672790c5630bd63c823c4c7890f0619247ae4fad8a5a1ae27aec48b0a5a3f6a7a2c4db09ce2bda6c7c6351b1d337e7ae8a12905b3eb44d242058ca61a7204ec09d040a337c648882d22c621b42238997145a28a451589e50bb619cc3198e6d21c628ba736c64f0c663f42648c6b31cd920b604e820522d218d4648892b105a249a648c52306c232447a28ca4a2d3081404e9168a2d71e7c431516990da111c8b4876899bf0d7466f4769934224dc5258a5107d2028c2af845d19461da28b4c86d088e44642ec863510da33248afc673149229342b187c90ca61ed434e85e90b99438e32990e30d3944662ec86730c6a1edc3e88cc91492439e3208664922f26748b5899e840b08145168205088e245c2db85bd14623f7633985d914563ae47ee4917840a245a868c055016d245e2238917146228a45178633210722942f585b9145541d63398ff78c623f4248bc6310bb219cc5188a290ac222943e185eb0f3a28ac286c85b0b762852102c205192202742868635088e36a44978917125617647fb85b71fba24a27fbc92b1b52111c4938fed87d2176431a87e30f86379c3b6879d08ba09ac43f4c918a460d84648450d813a14347f6490187ae24027f6c635088e36a44d085e101461d343f1876d08ba0f8c2df8a1e9fbb1f243da8e2e9cdb2c9c228489989b61394592482d8bae36d2286c635040a027444c86b308a220b47ee86850a1a0d5c2de85b706d6268c52d8f7314a520b62ec86730c6a111c41687e30f921db43da85b70b7e39b47178de509ce28727eec63910e62c9a359c03300421aca593c0e901ae2c9a736c447014611741f185bf144520b64d285d9105938be2b185eb0b9920b631a882d133136d61f48d598ac219cc6fe4899913202742ec86731ab218d42238a4d133a028c3f1876d08ba0f8c2e08a1a9ab3176466448998bb22264664c3e90ac219cc31a8dfc99471e7422648998c6a293c51a882d89b637922aeccc90ab917461b081890a2e187c343455d86c206240d94205888e0274125882d040a38bc04e882d040a1c7412590fb088e174444c8ca30aba24aa651c523031221cc30f851699430d74175838506a924de2ee85e113a1174604e8ca08abb18d42e88e6d1bce17a42ae892722be148c0c485b50c4a145a44cc09d113220b4102824b088e24da650cc8f19421144019825d0562)))) (q (q (q (ReplayFast.packedGroup 6 0x6c41ac871d0066157429a855b08a2057c0b5851b0c4a0ca2455c19d0a4e039c29c8ca5192d226627e855a89f313e42ad47f98c921fe4346482187ca2082416c3910bee1a7a411c53b0d451db60ce85270a6e325c64a85d0896f14a4259419d833a245c51f8917033a292c416819d122e22ac58a8917033a208c1b081890a460d541b5876d0bb627044ea89c7096e44323b6c36103120d541b588230eda12242918917033a20b444c86310ce61f8c58687832321226644c905891570bac4ce88ab146926c631890629157137c8c04823904620b43188673033a245c4f58f5d1afa137c51a482d922e067478747e99e9e0ef21a2c467055203320cec19d13a218b40c4876d21d214fc2918cb2833b0674521819d133620b41a2863f0fd225321a2cb15033a0d14523482d833a20b23fcc7f9099d1fbe3bc870a8fd315842eb89b085e318fc3f7419d962a067206ec0dd0f9d06761788689033a0d840c4852306aa0dac3f48997096e3f423f4c36103120d64125835506d6148c2ef86890ce218cc3db87c90fd21fcc3da852b1df622ac82b42f1962a0bc2542c38f0cb6372a0cec189150a067258ac189150b0d841aa863b092631c43b68699163d1bf62eb8d9885e30d1452c819d068a28c4272836103120d6412585230c6219cc2eb87c31bce1dfc223851b091246420cec345033a245c5a586fd168e274c58e8b430bb618d458a862d0c560bc417587b70fe62a143258b4306c2062429190e90a3614ac64d868d168217a487d8c74962b1bf40ce8917068a2d2c5a38b3d163a18d45a189d30bb61edc3f9836103120d541b58691165d1bf637e89d1868a18b43b646fd83120d841ac835506d606744e58633068a2d2c37e87c30efe148c52d855d036214ac09583e90d72182c25249cb8bbe175c4ed46fd833a28ba1a2d0970dfa274448b8b1513962cec2ed86730c620d1459249d1a12e1bf448b8a29233227443398631138e24dc1a25199a12e245c37e8a2909ca0d840c482ff1496460631886730bb635f44f550978dfa245c787c19d1499270e84b8fac90470d8441146fd8dfa289c4168633148628cc33985d7068920b60ce8a449047062417f46fd922e24dc37e882d06c2062417f84e5138627bc51c86670916208a4e1c67306c2062417f86331afa46644f3482d8dfa067451d8dbb14ae122c41646fd833a28bc4e1836103120bfc37e49c38bbe175c4e146fd8c661bf26ccc6631e1e36626dacf4f077121fe822887e833b36d40ce8917147d36d60ce8db51485372e1758dcb18bd36d62918db50926411a6dac5d70c6606746da8a26a2bf18041de515389ae4512823c13b09ee12ca4d9c5eb13653eb62b085ce963f454c492455d8a4606242ae85188edb148c0c4836121d2146c3b69180961b2c7c58686491f593f464d2910d13313d6615e8f549993089c2cb419d833a170448b8fd0833b33241b09047145a3d640ce4cb38a3604ec6595047922e24dc82383e50ce618cc8af5047922e170466489370ce618cc3e1879d142a411c0ce4cc98b82245c7e889371992420a8ccc3e915dd24de2ec8936a32f0f4c20b50bd8c6642f28cac6730c6a3c9443f4efd87c63bf422b8d76a32718c46f24f8d9f1a1d5a8c8c4b70941441e1ac910706a937661658dd88dfb28b44f28a250ce61bf28c7c0d70a853d2e1c38f4a9ea30e747a84b4b8ce219cc5a549178a46245a8c6c47708a1462e1f18f3ea31319cc3db512f8bc217644e14f458bb217844d04dab803e00cc1fa4b298c16363a4e6c5d90bc2273258cc2cb07491db606c876c9623196c19b4aef8916363a576caef1b562bb45884b0ba2720d4a577caef1e8a2ca2577cb0b163213845774b2995fe13645944b119622137457a42e3806600842b582e29eb314a409d84f71eb206dc84e8103225e05e41999120a30f11dc23c8204a30b19148c1c64313cd460623b8542a2ff0d840d84ddd8c6237728bdce3d0a963bca89cc2f105e600d2897c1b7020605c263ece3d1de63a9467881c118f93d2e1ab8355012e189c7a55127870e0eda857c01f01653d2e1c38f5106ae0af434f4e6d86a63d2c3174d85879611424eec5d90bc227720cec529033924a62ec85e113b5245e1b08e66914b14a409d84f509711db607281d91ea11bf63228d848af707ec10a419d89ee067225bc12b03610bfe175838f06a9067e320845c833b04ec25c418b813a148486a809d0a42062c0ce835d2086178c736419d813a18ec290818b214a124c48b851702f631c40cf8929141e24ac5218a4b1b520784319819c8317027429084930a2e062c0bd8c71033e18ec22382ff10e617542f285e30eda24ac4d090931b5215ea17fc09d0a42124c28b817b18e2067c52b8a0f1256290c4528a4b0bba1bf44368a5121ce0bfc3e883dd0df612dc095819a8dfb292c2ee86311b521f8c89786fd09aa45ec0cd50a58bca4362494c5e312513f8e2ef8de4833f02740cf85bd1cdb170427b8c909c5f0dd4348456f8ade18ba70bc1050c05320e2948c829b971c741a94c75924a189c2da91190e3a0afc1ab492586b20d5415d825c904f19043218b3488bb18c4861419f8ce6027431d844709261484638851702f6117443985d50bca178c0cf9093125a15ec4d1419f813a124c29085170316117431d88730eda178c6388631033e249c497882718ea) (ReplayFast.packedGroup 6 0x1acc228485981d221624eac19d15321a36318868c939f093419f49cd81ca3e5a4d4cb4120fd216606b82e08ff700bc85c47e5879600d23c3c52b1b151c9600f803307511a367a28de48ad7052c00587968acb04340a5445585b60a6205ec0bd059b148c16643838576098a1bbc9df13450b362f1836505990d0e2e48250859b18e434340bd817a21640c2c529190902f605e85e30c720d845928aed017a21640c285e30c720d8459282cd0b1215ac2b6850106850d5e5728968868702b446d834302f206ac86c434391b6024c19b8343026e3cfa1a1cc9502e201b401a42cd817a21640c285e30c720d8459285b70a0209fc1b088db06860b340bc4343850a09fc46d81a306863cd433482eb066e23f46758f851d8a3a7c123896886871f3c783828504fe0d840d18f3506ae0bac1b5833711fa43946758ec5048e3a7a166c33702e20bac1888352830b178c31c8361164a067205ec0bd0a4e061426a855a830b02f442c85e30c7206142c4856b164a069c16642e390c22c32166c6290a4e275428b41fb864a05941964185817a397c2db85e30c72015410a802f0412149c46d809b164a06a42ab855b0a5614e40c2816f02b20b340fa81f900aa3a0419241858a56015410a81f503f2082404d833702ca06140fd82cd8c7a0b34171866314b50b8e3e78785147a28c452a8e0b14450b361668cdf14210b361668a2f05c63c3c34642e38fea1fec3c3874f05c60dc47ae42e395522aec7058a9c859b3f3422a8d8b07be1f443e783710bd21c943c28603058e32f413a85db154e2ae47058aa0830b1894740832c817b2bb41718e5f0b6e061405e4187858617e20bec10f02fa3fc41c1418580aa08540fa8fef0a46236c0c880b301a6035c0828d7d1682114420885011f7e150c28c81a3030e2ba40c28ef51daa3ad47248dc51a0a091c2b241879de606143f28ef4830b1a2c2398e3d1d923bbc7608ea5059a3bc205ec8590b6e397c17185e30c7216242b689cf0c52148c46d81911352061c6388517014e111c22888ad030a03a4170839b04760d0c28080bd15a614b44e68add15be31fc56d40bd994a2ccc05e83771cee45ec63e49a98a4646344d44343833e05ec5748aad13be0d0c4aa49cf93ba296c31886690fa2455c55949a9939e146a4b0cf0514111f962808ef306e22ac47e687e50fb60dc43a789a719b6152c2968fe112c1269e4d4852d134d2d1e5a38a3114460f8c66c4e13898e384a820cac306da2a2a59ec10516793f7e6ee8a5a9fa30dc41d34f5d93462c644aa42e39cbe21642f182e29de7391c77983a31da53d468c6851a9e7f38c401a41878a4631c428b8451030e3ca2787cf5706e2366266fccdf07bd3c162968485142d336e66d87e49b0725a4242898290b316dc42c4a738cba0bbc3174a6794ce29ca65ec7d10fb61c943a782750bb62b1c7ef8a9a94bb0dc452e4ab1956214b45544739807601e21a1ca0306e22c6439c834295cb2b9465e8d831c993bee2498c709d0302cc6bec0d501a60e6a678c2ef064933665188a231e7e28f259ecb410c05277e501824d14ad276658f8aad19bd216602b8e5f223621624ebc4f30ab5273e0d386869367272429689ce88ab11541ef42ef85da0bba4d7c06f01c22cf242cc5e319e2180a22ac85919b211524d5c1d702ed11564d585eb1359067e0cf845510b22ab44ed85eb13ad21664d989b488ab19c41ef89db13ae1a4c4e789290ac6191c22a8858833f26bc4ef89d913ba19d40cf4cf19cbe015c5a080b2992b05540b84b4181aa035c2fc4b33866e0bdc599868b1cee33c4764917b01f231f2599ce811daa341475a81011f112b966be8c9485df0bbc01a42cd83820b324b0c97f12b62ccc4b04ad7858208ea349c68d0d26191c55d837115c92b56033904088ab3c1c242845515ea18d43f04a9995322d045754ad395a62b5456b85d918fd2a5e29484930a36068c87c4a73952e0df45394ec79d3e39bc1228cea9cbf0d9c2f186391b19372e07d8f8895d3337c58f8a1095332bac54c8ae90c6219d48a34aad87be362c1b88dcb1559379e2f1860299bf337c5074aad955a2aba6e5c6710c7e362c1b8845d090a176454d4d99957e17ac55d4d7d8492090c6624b478f061f645238f0514452ace5a38ab299b70dc44fd4cb38c5a0c92530c37106ea2982652cedb1d8a0e8c71c4c959d16360c66d4a8f85ea0f32535ca8f06fa29aa533c37506e2299a551caa3153a13645544c75823604743174c718a4614525a3c485153d2d063208ae6967f260c1138b3e967b01b406f839b06452cee05581b2904f19947e68826966b190459a4b3386e21f92592c5270d0d2c7e7638e5e962b02ac14a49bf8a0205c24dcc019004e01ac03883fb088926de4db84e709b626e24dbc9bf09c226da586c64716652756882851a93a30354069839c938f149c2ad45cd8ac217322fec5fd0d0d245e15a839c8abb06742ae862d138e149c0c4851b1ca6112c2938361031243a429c8535122e1fa22fec387077217f434f49c7833a149c31083610d0e18b44e889c703392746175862d033a149c1b0818921d2146c29c80991ea2035442b49c78a6e43a24e0ccc3048e394248bd0cb0ab515760ce876d0aba0d842938189124a0d648bf81b3003e452c455c3bd02d6156a2aec36103120d64455910706c206742938189124a)) (q (ReplayFast.packedGroup 6 0xdd409988cd09fe19ac76d465f8cbe0d0443c890d0cb6051432c89050c4a0cdc45388790a56038406f807100de01b43338ded1d360bf4355839921d23a5471b466780de01b4263884f1bb5197e43c852d0ca6195c32a88a90266233427f852d120e01bc0368b1710a5166e43c88b9028e194c45d852d11650d060a2886f0b3614ac43c86250cbe21a433387d10fb61bec39d877d0e9e21dc1a0836b06da21ac874881306aa05ec85f8b250a4221d4438c4591c9d0d5631386250a2e1a141aa434190e243a4291886b0a2e0b941a048719eb6204a355c07100da37ac2638ed88cbf196c59a88768b3721e40a2863d01c6037c33187cf1e0e166c32e865b0a86197c45a88bb193622da32fc65b0c7a198c3ec879513b2189444a881305e20dc4874886a8b37166c7184617821a1244267459b90f218f433187d90f2a185c4ec88770fa21df40a286251026166c17c88748b3719842cd4617828a21ba2cdc06d00d6444409590ce8a9f06241b08354880b14a4869438580de01b475982fd1bf10c1e06f806d00d6008c1978307070a063c09d816e860f01bc0368e3a85f314a409d917c828b21dc43c81450cbe2d1c29584df0c7a198c3eb87cf0f561cc417c8c710cb621a432c88830c7a0c1c180861506d61a8c2f4859685f318f432c88830cb621a429584c715be137c33187cf0e621f5c3d582f906d60e1c43583b385ca0c0a17cc6a30bd2166a0a2c65f168e21e443b84df0c7a01c40378c71028a3abc718855109ea1f3c43a8785091613320a2c879168e197c638865b10d21964441887709be18c431e806f00d6198c3e787310f0a0ecc267814516c2333c34a869919a2331c2c682f90d550ece30b84c3060d051631e8b4710f221dc26f865f0cb2220c32d8869076621c433187cf0f0a10144018061099e051445788750a9e19cc44448af968e197c32c888309ea2abc1ee83ef115d153e26f86310fa21f3c3ec877d0f2a393c2a7803f01ee01e435d86a505ce159c3554c718cb621a432c888315bf089c418465f968e21e443b84df01c6037c2a188950a5a197c03780711d6201b46fb82f11dce0bf419788688cbf21e443b88950a5a038c06f8543168e137c330806f18e23acc1ef847100de01b46f0806b199e21dc7188adf087a0cbc756865f01f6162c70e4c718c7a31c4441865d10d2037424584c310ea01b46fc84f51c6131c62c883de81bb0bc417e80dd0aa12d1e43c888f10ee051c3298b358a5a2252599c0f703ca3f1c03c4b278f96333a429cddf10a52c967298514962f01c4037852d098e12f44838853044e3aba466c8bd0a5a2332586c5291e912436486852d11d52bae44e852d115122be457887a95d313943c94adf80e201bc74d84c71d41188e037806d0c56188c1944adda21e166256dc2e506da0c0a569c5d70f361ec48898ac7956608241258290958b1f443be8e4e91f30b4c46e84d711f12b062d98ad6844701041114abb8546358a2e6c5d70b992ae629490469567175c7d6483f83b220fa558c0f11a9106163388184955f1484881437b8cae0ccc1bd4aad80ce396a356c0650d592aa60328f648acb06f42b247cb885200fc03c43099a82108c79787cb002600141844aa7809e3d82551c63322d5277e28f89de9543100c77247e99e9e1fa434186029537016c1fa4a999faa19924fbc5f521ad0e361c6838b01d5277e29b855693bb0d7489349d983c2153a4eac0950132146a4d9cee9098e3b92430c1030165209e1b889f68f0f2b142f58ac68e93036c58b47258de21af2346c1ad224205ba1acc36521510b8e8208aea817b397c05e42cd8ada1c920d2c861166902f62db86390bc60b3429180bd09aa1a341718b2512360692171c35914b63ae416683590c72178c3468749017a13542918aa305c615542958929142212261b886b8834b124c87c81a50a350d661ac86310c72178c346874913ba06147e7882684e3093413843598c72178c3468749017a148c166835909121e1a403c6311ce91e1e26a880706e21e1c2aa43598c620d644d9468d8d1a02f426a813b21f11a3657680bd8b6e18e42f180bd0e921a344ee81851fbd1a3605e86930d19201e3188807135926ce31889b5100f176473a468d817a0b342f186390e921a344d18eb91422280c1b88a531ee6295a3a4c36116491a4e09d8806817b02f452d819d13ba37740c2c6750ce62b0205ec5b70d26061405e4693833a0b343a48a110d2629123a4c0bd059a1d2477d852b033a27623a4c2cd0bc62c9c6c2469394060dc47ae87491e0e1a4451d44898c620d662f08e74833f025404b8358817b02f452d89b3017a2d2c16689290b6e148c0cf8489145e363c1f18a20833f067c5a589291d721f847e087b70fe60674638851b0a5605ec3498ae91b32277c87947258bc61c920cfc19d033d26ce166891a93532164301419f9366067a41cceb7107239523f2c0990fc9269e0ec83548f131e2475d8d6d04d639923c4c78904ce09b46b347899aae09a472e40bd968e06742db80bd0bc626a455686030bd21efc1b889a70c6237943c4912e93530b342db89d492c3033c06d82e08f13437c3ec863f0ce218c486185db155e2a6c3c48aa6817b2584166819d10b228242db89a9058e02f433487db0e9e0e947df8aad0d1614046c084571e012586166819d0b6e2a644b08ae89413) (ReplayFast.packedGroup 6 0x17fc67a85bb088608ec705901d08be37fc8198e3b97c230ec2a68d89146537fe085867d0c6e0cdc0b082f7206636546268bc318b230645f58591055a03fc0de88850d5936566ca8d898c6e18ec6c484d709be28ba6c4c6371bfe3622705c61b0c4218dc30f81531c1a0cdc0b38e0b0659383661f8c3b177630dc60784bf0b2228da705c1d1025134e65e08c4d1a72364a6a3c47d082d159616d801d1c0605545ab82f70c722d445ae810b006218dc31d8b5b0aca10641fc85c30bfe06f40a48b6b0b162dd4375841b1f162db42d68b5f055a07b411a456585ba351c2b24e038c6e0cdc5b34d47826e00c400e86390c760fec0588b6b08b22d3a2b2c63905b60b7400e8031004600a431d82d70aca0fec5b5845308b22dbc5a784771a8e02c22b2cb5316b603fc33e855716e634f42a587730eea1b9c38381c1021600740f381930aca2f4c5b3811f010e2eec0b982fb087230da2b2c637066e0bdc0aa87df16ae36240b68565178637fe26d8a4497d3115c0cc8be89bf3456c4b782969a9f00cc0108d4e9bef0fcc5c34d4980ae35226f5c6390c760fca6f2cb87188a43ec22b8c4695b303ec5b087cb17f92b3e7d98aa91557004c2034aa5824a063a52ec37514b929ee53d8aa506da2b3a53fcaab14fe0db456c48e3820e2356028808691a3234426d84e511c5234646884df11a932f624584db09410c161828cbc9bc313bc2ad4d3f8126025c8394d3b854e1ab265dc3711ee120562348814832f065c69f4c9d9a763272634cc69197631941338c6a997709a41358cba8113036c06c80890731377e28f851a9baf025c04a838f227d37561be86b899a706540f34cb98eb21022634cc69197209b46694dc9806600c417a456f8cb215ba2b2cd93178615945f54dc587d228ba6d0c42317fd067e310867f0cf6025c049819f052a02226cfc423189936665e08bbf01f638726cac6370c7636545124d979ff60b52118c1ed048a08c26cacdbb1465266e4a68a3f0416266a6c9cd9309aa19f431b8dbb0ab628ca6c9c63b14491eb635b87ac9b2318e4027821b03ee085c33f867b11b63c7414a4d8b8cfe19ec21d8cf511b60a526c4c63b144d360602e8d7fa076086a6bec1ed1adb0a7c1174d67a04a01f26b1c43316d535662af8dfc9aaf03ec3e54a998bae3562475c64515310b4e16988ea9a9318e431d8fae9a8f03ac0e98cd8912718dc4494d4387e62daa6a0c67d0ab534e625f84bd189d33263278cc89a6b0d442888e6c9a5f02ac14c4d058cea3c5a1eac63b06ce0f5266fd0f721b92c2e00f9050934f074c4d343b3844e0eca1b0c0330056009400f83611615336e1c483ba996718ec2908686990b1a04342829490c3012c430486590ca139c3b54c7f996631fc64240f384da03cc79b4cd98cfe19f40d84cb383323212573c199032634ba54ac625196529c65738a9506fa29c264cc4711931334615e826295b7193c1138ada999f333c0cb81931a8d333e69c81991c05327664e8d1a992b32546874cbd9a3e36540ca8da2994b36440ca8d9e993b36840ca8d92992b36240ca8d96990b350c0c98d3498ff065c6ff4c7d84162932639c9eb04162642638c04f0af523262e488c8958f00f45634b61807a01e25a4c23f04760c541004b47822a05fa59ac36503652c9e8aa825a964b06f45994b1783fa40a2588c2a11f312bae2d0862e95bf06fc6e44ac7849201da562c3c508d21022547c03900f1275e0eb88f6921b007401883f6920f00cc0188a8e920b14944eb48f39d360bf476c48ef81fe3eaa472c1fd057208e246ec47507a2105a466c3cb231906be2f281ae917b147c29b851691770b0411f48b981f2383403d46b58d6a154245bc6290a2e146c1ec918c8fef1eac3fb47b5865e0eea2bbc5610f3e1ed45638576916b0d8c7fe48b389b62b1486f48af853e23ca369c0630da522a6100823c905f025c049828f105d229e2d690148e4b00ec087819301ee05fc3928078912b2d2420b919700660c5411e486b88de3492429c463097e3492427c469078a101a404c10f037605fa355c54903823582335c1cb205d0e162908808860f148c82141478bca3cca071c0f900f5037643c80e301be150c1838147070a225426a85510f9e3c1c348852d07be0abc71888030f0a1f443be864300de01ac03084f510ea122c8888e4f15d2133c2668617037a03fc2318fbd0d5a3f1406e8b268b3703dc3ef803b11c10e161838147026622f447784d50c6237942ee85bf11c9051e18388790266223c0a384ff11990c1e44f88950256038c06f854310f201bc036802300320094183813f032221dc2968c9d028e23e47598df90266391c07b859b070a0aac6398f891da639fc10a8265050a1f9c6bf459b8a5a0bc488688dc868301b40358176860f21e407180df0a8601c4037806d0926148428b8341028e21dc324888f09be3bfc7598df909860374434840510260c1c853886e868321e42968876828b05141a084d500da01ac3358176828b21e41a0814509be21da0a2c341028a189443c86ab0b363a52355c14506821354036806b02ee2c44475887901c6037c038806d121a150c6ea84bf1c89166e2cd88ea8ccf375c7e8459b89aa101447c43418682166c0a3888e8cbf189c312818921d20d84860459b828a0d042cd887901c2037c32f88eb0ca6195c1ce8aeb11de))) (q (q (ReplayFast.packedGroup 6 0x83409b827b066e1f9c48781710c7602ec0aa81a305ee09940f7815317c62ecc2b28bc882a70274039863705b6083409b827b066e1f9c48781710c7602ec0aa81a303220bdc0a98bbd17aa3104370c54d0dc1054e09b81ef013a01cc31b82db041a05c431d80bb02aa068c19b82f704ca054c5e18bd90acb15947d14153826e07bc04e807302e218ec05d8155034609945be8bb1049e1c8c3bc815296fb06fc04e80730c6e0b6c10681710c7602ec0aa8191066e0bdc33e854d1ac21c143738847029d243e17b815d06262e645cf8ba5173a03dc1538f888fcf0b6c31b820d066e0bdc04e827b026e01cc33e812b02e20c4c7058beb1846306407b82a51f111c660478d3a8e1b119c6ff45658dca1c6c127420d97c203dc09b809d04f6307c0f78063041a091460785ff00de30fc233870d0d762d843e584190846159461a470d8552023c13287190f2e09440dc81c10b92031c61e8477187108365f080f7026e027413d8c1f03de00f413280770d7a1c3410645659a9230da04ec137007a0b6c2b280fb00f21aec371809d170a18dc19b87e705ee2de4487816516fe1f7c5be490f8cfa382c5c848478ab636223f3c637066e0bdc33e816b02ba2e445be855b171e2dfa04ec565017609943f3845908ae211c16d856504ca1f9c0c880fb026e00f403c84590d761b8c05d867d0c6e18ec19b82f7121e027409f816b02ba016c2ad8be518922efc5c7cd89037a053a04ec56504ca1f9c0c8845708b202ec33e863b0c3e2e9c04e8baa921f064433e863b0c3e06645f4809d17c9211e0c8867d0c76187c61a8c39013b0f2c04e4725897e364a2b2c6370c7210642e185ff026e03ec2118565084610a420c86390c76115c1f98c471e4631122b2c58b172a2e2c2d68b83048a3ffc7c88caa87c311e4228409d88a24634073809d0657063c28b420f88ca151c6ff415580a604fa0a6c0570c7218ec0aa413785ae0b6c09b80f701de2f6c7eb8b7e826f04dc0a68419041e0a145fe8d491b41083e20c8deb084637920a6c137017618ec132814d041e0cac5f28b870fce06440cc88a1174d0cae13b8d4f0c7218ec02e83fa8463117c0e980c6841f18ec5ed8bfd17021f9c0c88199173605d602d813e829b04dc31c863b050a2ff402b814d02ab0f2c1fd414d826e0a145fe805717b602ec33e863b0c3e30040a6807900762e6c09f81a30a35053623086390c761b143bc881f180610f41f9413785ae0b6c01f8137029a0a1421480790d8a05542298c0082ab0a1405d87791a7a30142898bcb037618ec03c87250d761b045cd86ef0e0e014c09f819111de05fc601811502be2ed20a6c2db05ae04dc01f8459170210a413b8d4f00f21b143bc8d3d172646342298b8e826f2f6c7eb845916fd04a65cb8ab116f9031e31c867f05ba179480e901f0126459a05dc6390c6e0b6c5a885650176045c08c80c7066e05ac17b812918062ed45e58fa31e5e1b0431c863b085a211c56c41298c7218ec423856505b618dc063833705ee02ec09b8119022e007416e8155025205345eb8bbf1f463cbc360842d16c1055607b80ef01622dfa0a6c2db0c6e031c19b82f7017605ac08b8565021619f4094842b16c21aec36286e30ef2156c6c4814d1766054e2ff8bc708ce207a094c2db0c6e031c19b82f7017605ac08c81170aca2f647238bc306562d82063c565018e03dc5f040c78176045c2b2863916a22fdc06380230052407422f80730062007431b863b02ee05d41fc820f1869031e05d811702322f4c31c8b5117ee1594017867d0c3e0b5c06381d90a2d031e5dd861b0c420c9c6198239181e09140f68d5c8177031c310861f02a604a431b81d3017619f431d85570a020b5c01780c70c42187c0a9812903a2186c16d86370aca01cc0b78337065a16ec11d40c78176159431c8b51005e0b5c063815502ca047c11c8be119b22f4c5fb8ba3181e064c122890e818f042c31c8b510aca02ec0118029203a03ec018801d0c76031c5cd8bb5007608c420c843700f22ffc35d86e305f6301423b83fb1802114c5fe423188be18e431b863b07f22ff4107c429041e1f2a063c6210c3e04a416d810b0c72159405d82d7004600a480e80fb1c8a00c400e802f0c7605d41fc80c6841f1b143bc90010a01031e22f86390c6e17fc2e1820f018e1aec5b08fff0f96108c60985ad1889031e31b86390b86162c22f86e30ea208c41f080c708ea16b4420cc1708a6304a063c58b0c3a186c88c82f70292031c0e581c90be20bc47e4863714410f862c58c4b183a38742d68c5084633e843718245091a08c4655870f05ee310c88f8c24841f162c5e38bbf1b321f2c2d686bb176e3e841228caa82eb159401e845f021600c400e802f0c7218ec16b8265083210dc03c86bb0d7a1b8c7d083fb0bfe16ec11d8175178e2f045db85911b3105d60ba8c1518260bec2298c1b08ee305a0bac70d007a018c31d824503da083c0ba8c4507d20f8442086a882eb0bec0f98c4b18b6114c23b8c54817739142b280730c722d4408582db180600f46d882f702aa05d45e180bb02923cbc3608e4701f601e2723c5650062007431c863b08320fe42148c4881770bdc06380bb03923e24620830f183136c631b8db09c8b135471ec67d1c17156c6ca4dff81f642222b2c01d004600a4017867d05ba0b5c16d8565010e) (ReplayFast.packedGroup 6 0x4041568247078f108c64c43ad853e019c7d383ad1f0207ac0f88d0d04ca34441e3911d1e8e0d2c4924a6f9a1604240df906f1a2d027e001800d013d299e7918d1c94cb40646834a638a26211e68481bb1a151fae1e28d1d0782346400783bf0546040423180690db23f2c3bc87470e421fac2f7858b0b22343c4238d210a1e35d46869125121f456c68848479a7a342a3f5c3c507822ddc5bd85d920b91f9e1d18d168ee334748c68d208e6b3454392c16102ca31742128d1e8e47342c0dd91211a11168e0b08d148b3b168c2ce471988661f1a202c4b3080a4422372c9f70c051b3620d842319f51b2663f8734865329c455e836d15110b8e5438ae306da2ada142c28514de0df4549428586ea0dc4531427b94e20dd41b88a648463299c171415397fa11645c0413781ee0792063c459013b114c68e4001813a00045ad8001018e05b471e8bea818f00045f040bb98062ed43928bfe8003027405d86370c760b7416d800105ee0cdc70180c7009a056c043813f02d22eec20c81911b6206f407f854d11de1c2c3bc8565090e30dc23090fb1871031e16d863700020bdc19b8ba304ca031c5c2809d1c0619f409b8bbb02c6382c6d8413795621b343838199008218dc19b863b037a35cc47785451b62140421f8152818f0b6c00082f7013a380c33e82dd11b6012c8198d95213e36c2000c09d05b60994000806f065204dc7018b5701fe06f4118816f16a60c3c858810d0fbe2da45a786e504f60a1438d8b6316ba07bc38c824f08be11945ac80c703a62dca118c2db013a04dc1948b571c0608c4000806f0176186c310867f05ba0b5c2f2816b064e1b242d68df904761c8c019845f082d1b2630d862106520b6c04e81371c0608c40b5832716ae000403780bb05ba2db423187230002027409b85e50cfe37e45a7823100de16ec36481d9018e11dc22b8b6e8e4706f407f863b012609ec0aa81a316c606445ac808f022a3e8c35686e705521c145ba81e720de152c5b94137846205a40008137046205b4194867f0bca1c8c4728fd317762fdc5d18297183e07ac032810d0fbe011446d808f0dca10e421f86a9186e0f0461a4723800204dc118816d065201bc05d867d0c36188433f861f05ba1794193909f00960a5c0db914908861b240ec80c708ee146a364c67d0c6e18ec1a2c5570a0104de0278136865308c404e8163041908c633e855b1c76027433e82311c162dc2118c167046238f45d6423182ce18dc16d8001066e0c3c189806f04ca38f45e18345188206f408687df04f60a1446d86e50dda308c60184190e361de40f7824f17b203fc69e87190462315a094c47d025104de31c903882532b042d98033082d000604e826500022d7c0948c19181e059c0b08b9d176e364c85884bf1706305421d88da825305b46074001813a00040948137041b05945b34137813a38f45b841298002058c6a081611c75000613281370e460004094816d177642c40b4816d174504a60b68b8480031c8c106813701760b6c1328329000204a45c58bc121622ea2094c0ff0aca1dcc3b886e70d9204a43eec1bd097e053a000c63b02ce013409f8191170a2eec61b81bd0a9a00046b943298c3618846d8834502ce0ca2391c20d026e027430d862105b609947018b5716da2d3c19481bd01e242c45a9816b16e212fc0a786e18dda1de42b2c4630a9a1084243420d826e027433e86370c760994106856516ae2d3c8588b5302d62dc42ad84591ac62bb22b2c137041a059c0b682651c7a0d165c88bc321622eb2106c09d0c36188416e82db04ca0ca47018b85177642c45d1804d010e10d40a9c459186904de09b85ff04f6027430d862105b60ca470188db0fba110c1068e0c826f04dc13d85ff0aca02741a28f1b041a054a1a2c67d16ae2d8c1a2808f01fe119c0b58e73108e2dc2106c04b1b15054e2b2867d0c72187430d86370b6a170c8198153068a110c6ca820c868b2d5c5b18b53037a023c07f846704a30434356420d80ce308c6268bc3011e1fac23180ff037a3e1a0a9c16702d6111209bc5ff013a19f45ba88db088640cc6ca8c58813b02ec31b82db026e027413d820d066e0bdc0a9830f0622094407b85ff068a3e242b2c2a5055a30921a2c0f700c630245db8565183a023c0de8f2f0689159631d8bb70fbe3e8c5ce8bcd03460552128c20d05b618dc19b8153061e0bdc04e827b026e2f7c5ee82a51b95054e106863705b6054c0b28251176605ac5cc810d17c607242b2833705ee17fc07d8bef08ce1c62128c565011e08340a98165013a04dc01e806301ee09445de81bf054e17fc5e384671f7a3f1403c87cb0832108c5df8d491781094607b81370aca07bc106815302d6027413281bd0dc22e94153808f00c617fc5d784670da23ef438d8fc504a21f2c2e48ba7029a2eaa370c0f7026e15940f7808f0c42186c16d8637041a0cdc0a98165065a01bc17b809d012600f403180bb0c7204343ef86e51e5e1aa436083bf00f210642e182370b5a00d402b87cb084631122b2c6210c360b6c31b820d066e054c0b2832d02d60bdc04e827b026e00f431c8bb9173e2f7c3ef80f71e5e1b0403c84190b8616b42118c2082a70b6c31b820d066e0bdc04e827b026e01cc05d863b0fce243c0b881550322068c0a98bd11772308c3708bde82a70274039863705b6)) (q (ReplayFast.packedGroup 6 0x346c25f840b029e0c2c187807501ca074c20681fd1a6110360e98d091a2e214c688414f80ea039411c88e503fe2df46888d1b029e341c68a816d1a3e12fc20681d903a6345c684885386b60cec4ad440d80ea2394072823903fe2df468d814f1a0e34540b68d1f097e342c205cd210a9215644bc414f9a2207540e781d702c6345c684835b1a42347c19d84bb12b501d60a78d070b4601d20a7c40b029e01d2205c0e5047e16b4072823f0b4e346c0728239003e034c03a808711ca344404781b91a4611c415484191a16110c62d8d1e829f053c2c585a70b5a348c68d80d30f76346417b8d0b08e20f0407f841b18a2102468b875b03a2076479791310cd634820a7c0d301ca08ec11f801f00660bdc0438d0b08861eec5e38d1f1a32346c3ee8f3110a501d60728c5d00ea453c11f8d0d173e341c68a830f029d01d662e80630372162c2d385ad1a46346c23880751a0e07540e781d71a2e34246908d0b055e1a2c04680f70dad01d62d38d230b5a346c2388c5d081601d469081d9029d102e072823903ea343468a840b0b720cda205cc5d1a2a092468983b1029f225468540759a36131c691858b03720bdc0a786ed0ebe102c2068075001e004c35682af05522b8c68b4c7f81ca40a2205c4c7081515be17b88e51a220aa404780e5047207d4686801f047e06e40698d150ade021c5be816d0832346c68f847118b712fc07f8ace8adf31747bc84710add225662e80f71a2e06e40728063112a0bdc63788e5047e343468885ad0b4e346c691847117563f142118b60912b317407b8d1701ce2de45e78d0d0492344c68a85ff1a46314468d85ad112931460dc82af08e231442638d2103a634248988c55811a1ab2628caa91ce6023c625c00f1a2210342c5915a979f317407b80e503ea2f3c8a78d1b0b16169c69184711c3a44b468c4c47813a3462621c8e5011e3442611c2f7047113467d38797000e13422b7c5ad1a35050e0fe8d11011e07d46868d071846131c69081eb0b162de42b781431a3915be11b81fd03fe0afc0ec850f0ade144c3ff4c3994e231720a1c3c500d200f480986af0eae050c3544c258b4e07f468881f51a1a00cc01580251a8e346c2638d2120de2f540844c2383fa34440fa8d0d006600ac01282a91a46308c8378d21098e346c2d98d4698470aa4691829d1a26169c5ea4c2183aa0562571cae31a21307e2b28d0a983b0acc4b7823f173e3432604c049078203fc23180690ee61de43ac88531a4a102468384bb0b1634848ad81d71a22023c0f782a9002e1b64085831d02b1300614f8bef8bfe344a5f4c58b0572344404782b31a260b046918065053645443cb878f0e0217c407480e50d121a2c69085430a8a342c1d181e897cb0cec0c14be38392019417e81511f7a3f0c388801104690546005800d02a12f7e15f87711a1d2f761d187970e023f2c3a282f7062634dc8278d0706723424356813702162eda18ec1bd037e341c18e8d1697b30a7413382d097ab2f64076810718ba342c5ea8d0f01aa2f7c68d8bdd04752f7e685810718ba06f4047806301da035c06984230612131c5b08d210d761b147e287970ef22eac1548d171a461a6c800854297bb00cc06b841697b311842318bd79a3a237468d4bd5811e06f415282451f123de474482f708ca119c68a8d171a42348c5e9c3b11a4d2f462638b82979b07046854bcb88ca3c625e4c34f1c0d15ae3b9876f0dce15aa5e3c43b0b5a448c2084bc1803602640678d1d010e10ec5c98d1a977b01ac08380ea9773342c041806300e603b468f817906260c446878d17055606fc3cb80031bfd2ede0c8818e976306fc15087969757023c1538fbc8107020c5d28baa975f11842338d1b1a3a348c2d288dc974b059468a408382c201b4231846108ce346c68e8d2301320f4446e8f23174a19742d9808319e12eae22f8b7902f20c5c186846308ce346c6918ba98b4a465a5d3c22d1f2201fa5d2c45f0132118c23284671a36348469183d1081e02148374b9f848a34541898d0e973b0f348944ac780de2de456380771a1a00dc0fa803f006a0f3468c4b99839234541898d0697272e645c98d1297333c6c89d4b978bfe348a5cac76f1a792e4e5c981bd0b46341a5c9cb1700d2024423080ff0f2e1dbc53880ff0aca347a58bc29b053a0a7c1518d111a1e2c5c6914b8b853e118c034810108fe11e46908d1d0122342c0e08fbd0eb22e2c5c7c421150d2e2e42784c70976341c0b18d1e970b344c12481010546456c16882671a2114be2978486970705646834b7f88ce348a5bed03101ae10ec019840e96c7103c06b808696b3040424347b984ce41223a8c7711a1e07d408087510ede1ee43ac878f08e201a421184870a5e162c8ad914f1a220afc8a88d170392341c11e87eb86263452297c42308e21f04809840b0fd634742978a631a412a56651808691d30aa4474498b85620b84316827716b2381c6878d0d0c52189487e80e708f211d423b8d231a3616d469090950b220e6c68b868b0652262c54a832d048a058462e4b598a1e062a571c8e515830c3c68a4abd9f46342255bc3c50786346c68c843511a9235e04788d695630bdc549cd111513447c68447718b2211c4080892518ba34540b68d1f1a16159421087730eb2102420583bf078a12ec3b84a879a3e29c60b68d14924b) (q (ReplayFast.packedGroup 6 0x348c38f80c51a1e00c4129859117aa346a422c47108da2f5a38fcd230b16094e08f8d09038a0dac0628d0f0242005c017871d1a2207c419d871f049e094c68a82650b92058468e8c5d108a235c12287fb1a192116018845f08a11c7e085871f0dd2060a38ec2631a5a0972062c7eb0189103619c8262818b00bc11c4017802e0a6c0178239002e031469182af08190d6e2118b8f18b9031600b829b005e40a2061cd2d0e3a0d6a00bc29b004600a401780751a1e0a7c1528d131a22005c80e825c802f343c1528d11053600bc13182ad1a4611e468e847d1a360f1423f8d2100460a94688829f1a260aac68b80c50186042c018801d00520ce489c834f068e34246a586f308a634644228d0d03da005c01e8f1b18b907360e687230622345a604c06308ca08947de8fc50f9530060198bd591ba104c5ea8d1c97df07045e54bd5886644ea11bc1eb003e162c5ea82f7046e343c67a82ad046a31747d086bb044a1f2c7ff8d191a1a161c2198b0a97ab00bc03a8158979f0e7434485f0973b06f4085800522622edc7f4490f839201941128b9d178e1aec7e287550dc60524005801314de348c0948d1b08c61f045d5858b121d2f1e1128b790f9634641e680790832108c68d85ad08252e760e48065044a000c0048005007a052468686ed0dce25bc3af858b0f82346c2d98d2314df119c1578fbc8fcf345c0df8d0a81c7091c07146cb9a361064365858b0b22343c221896f1a3e34346048d3c8d97346c1e08463083210243ac87731a79017e68c8d1b0782118c03480990832089403a84770bfe348c685805f00d6041c5de901b203e0ad46878d111a2e16440df8cb91755017e04c84770bfe348c68d8d1900ea2de462e87e70b161644687896f0566406c686805f22b62e2411d8d11005e2f5428786cb1a0d1f9e23182251c391c36112870d0aca346a386c4190e1a34f4690470d9a32153421d87e718ba348c01f870c8fcf1534112847d00e20b1c21d85a5202a31740848d190f961b0438380c7013229bc83787e703d108ae2c5822a96fb11f403a82b7177a006c67a4531897a019c04881c108ca1534112829f0db21e442984ae3950e08946878d1b03da07cc38b8779183d2af607b807895531c5c7d0875f0d761024004807c91c32f34211822508e201a4154808f019a1e5c36c8f2f0d761d7c55488e10b22343c4b78b891a1a0bdc01e807b183a341c2638aab0cd5238604782a908e201a411286d90ebe1e5c35d842311c12aa603482250db21d7c3cb86bb0846162c470d0110f811b8620d8fba86870aa41a146cf811e099c7c0465d9552101a246d05f039f0f441e48c4681cb01d414d82a3177a344a03ac0e518ba01d420c80d31a2a05b468f88d5084e3462072c07501ca346c073842d0852197468f41b98f96346206cc4391e4501d603a80e5175d01d60dc8d0b00ea345c0ea81d103b2341c8988d2101b2347c25e814b0dc21bb206cc48d187101d611280d9091a31740e78d0b00ea343c03381b905561b3c68381d717963482367c0751a1e019c11281cf03720aac7de871105fa08d400886ac839f08940728d1b00ea343c0738091011a030c68e8d0907a2073c0e881d31a0e345c6908be3097a103c21c8d1e891b089403a8d0f0d9e0234001800b1a12073c0e88d071a2e238424648538d8a1b863bc8d3c8d9f01d468786e11a4630043708d23044a036403a8d0f03721b3c1238bee8dc308940728d1b00ea343c03381b901ce0ab47de8fc50f963464167c3c920b50a265cb8d12844b03fc68540d98b16039468d80d918ba089421a8d1901ca346c115c8dd018d08960728d1b01ce105206cc28900ea343c155822b044a345c42980d88513162c0728d1b01ce0a2480a8d18851301d46878067037200fc3e582cf0d76089c3718797011a002c6848149039e341a072c0751a1e019c0dc80e51a0e07540e781d71a2e34246908d0b0556023407f828918ba108c5e5428981ca341c14481630dc11f7620d906c8dc303946838d0b03ae34842a58d1f0ab2108425d8af68513039468381cf1a1202340dc80751a1e019c68580ff03aa345c15581d71a4210645e540e588c601d468781b91a1603fc07284c71a4207640e98d171a1244c415582fd18a90396685846301fe0c2462e8a871a1603fc37080751a1e1f74072828892b7168c62e446b88de11ac68d489582da347a235c47308d6348c68e83d10f8d214e7c9807e8cbb42dc68c42cf80ea343c03381b91efe023468481cf03a20b3a2b7d15504c50c6e35d807e859f299468b428985fa345a0abc3390305053e07e8d0a81cb06e40ea81d103b2341c89882891a4103660ea81d1157a341a03ac2cf00ea31743f5814e80eb03641678d0b01ee018c0eb8d2103aa345c03a81b900ee3f1407288e51a2211945d540e58fd60b3a06cc2cf01ca037c06c8b79007a00fc6868d1903ea08ec11c865d0636055c5ce440d9582345a205c5ad04750b3e1678a7108150b3e6858d0718ba01d407b840d1a4631fc0fa81fd1a1a344401e80770d761b0c371872f0ade345c1678bee8adf06e40e88c252262052a206cc5d08ce103401e8bcf1a19103603a856f01ee06e4206807700164562206c06300ea06e407b856f1f523dfc68482af03a2345a205c14f16f205cc185831508160f4c5e3440b82e6347c6838d0b00ea) (ReplayFast.packedGroup 6 0x5c0468065075a1b643c88b410d1214ca206c0290046242c07543ad818a341c0718d0f03720bf468b8d130246093c69180bf1a36008c014807508be11bc075890b1a4106e66898183829e10340dc4123849e348c0718d0f018a341c0e1801702160b0c15e8d171a220cec0918182849f038c68780bf1a3610c412780e31a1e031468382b51a2e0bf411283ac849f089405f8d1b01c6343c12784318ee2344a127c0c51a0e038c68783ad1a2a0bf468b80bf1a3611c40e18017011a01947e5878f049e164403a848e875b02fc1d68d1a849f02fc68d8471018a341c0e1808d002e042c17b82250d59038e01780e3049e053c2b48d12849f038c206802f049e06e2206c0bf08c6346a071c02f01c60afc560823881c7089468b85a701c602fc68d8d23075b11c40dcc0c51a0e02340e1810b002e1ab2071c0bf1a36348c23880c51a0e070c0468065002e042c17b83471a26053c47286d11a221bc45f240bf818a341c2c980c51a0e02fc2188d0f1a2a0bf468b840d18ba06e4071858b05ee019400b8031003a008c014807516f210e41d68d1307620e741cc82250d12196489c859f0b4a18bc69181271a12023436b43ad802e053c0dc80e30b16103462e824711ae34440628d07017e0bf468b82f7075a130404683a1151113060a783ad05aa0034644872c88730ad415d8d131a22053c12388d6886316b4071440d887600c400e8b62867b035c20741b981c6119c2d28d2281c700c420b80c51a0e005c085845f08f611d46908d1d039602441128fb3044a0314683806508be11ec69081cb002e11d468e80910f2e1aec01884bd0826347c21884391a321f2c62e40bf817e11ec69080c51a0e117c0e582250216005c23a8d1d01221ab205fc031081e130479786c10b66317405f8d0f01c6344c0a787cb114e3462071c02f067a0acc20640bf8b6631742608f2f0d821bac7c58419002e038c0dc8d13017e0cf22d9c4c10dda1de421a84391a16347c3868d13067a2df45bf41b9886606e22d7c5af00f5038e12380e30b5f001c11644c1818a341c2608593837a342a260c0c51a0e042c0a4433d818a341c03280170062130415982b50562343c68b8d110392023c19e82251f79131638988ce898303146838017021600c4011802900ea2de40758bbd01da317468581bd02921ab4797808d00061b046848079024a049c20c8f2c881b119c69185b304750d1e159802f18450cf6388900b119d093e17b823c82471bdc3a287210de61c440f882fd049e08b4165904e818b00c419e8d2302461c7c062833d1a460adc68982c11a1e0d1c1618d17029e005c68a816118ba1c9403f86bf1a150d1e123895a82470cf4691812302422de42ce433d868e031408f8d09011a048c090801716f20cf468982b3081a13042628f2b1a351316687806708e2089436844c1881a031419e8d130566343c033811f1a120d1c0468017108a1b442d18c5d01ee342a206c11f1a12031419e8d13056a345c1588d1106760d1c08586f103050cf619e8d0f005e04840918b791a2a0c4c11e85ab15d50cf606280d5003a0cf4123877118ba1f3468d433d88ce019c0a78347018a047c684808d0246048400b80311f961cbc7c5833d1a2e34cc685433d81d20aec68881f103e60cf468d4347823e211a19ecb7906790316091812100622de420680c51a360cf6795841684a734742c588dc818b00a40118075081a03ac07682531a2e03146878067023e3424046801702160cf4691877108e2344c68581bb1a2a033484086e902ad0cf6014840d004601d407582531a2e048c0908b790b3a0cf468885f90242048c2ce8031005e1a5c317826304ba15c41a382dd0bca160414c433d8062047c0908123081a00a4011807501d62de40628d0f0b3a16bc07682531a2e019c684808d002e042c12584c10d3634840e380cd0db21ba43c68767067a114468e44c180ea1ffc227c3111a290cf60e38b7716f60f146a5844f067a172c2e281870d121314299440d84a6345c0628d0f00ce047c684808d0242005c0858b7716f6035c22f8225081a344437a8d1b0e2e348c23f84791a4234740e3835b078a03347de86d90dd21d643b38d4b0e3a213c227833d0b1e164c26047178ee2344c68a908107623cd417046f58e2e03146878225081a34440f8845f01ae094c68b8067023e34240468017021611ec23a847d1a42347469181c70b921b6437a876706721fc455b8c5d048e34548408d128e2f047c09187171a3611ec23a851c8e2f03146878225081a34440f8845f00ce047c684808d002e042c5bb8b7b0e2e348c23f84791a4234740e3835b078a03347de86d91f4e1ba43ac87670b1e164c6a5884f089e0cf4260c4c10b8a3c5238bc1f108be047c684801703e6164438b88d70ebe071c38e8d21078a1cd623b8d1c881b094c68b840d1a2a0c44391440d881a11dc017818b04c51c7622f871c881b047c684808d002e117c0628d0f00ce0334374840d1a463ef43ac810b005e347413183391a96348423d8d1b0b220f1438ec73508111036085802f08fe34842068d4a84a7047c68481c50242094c374836b021600bc38e8be51a2116be2d78d2108de1c7e6a38d1a8b5f351c68d918d08d23472129c253044a047c68481c5018a343c033808d0246048400b8b79019a118c2308d1b1a3a16bc46e4253844a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dda13cd00512dd07be68d8b7903de2164300832083df1804132820108be017c62e8b790bfe348c34382790506344468681ef11c20ce64748d210b921cd2190d08b1a2908ae211807c840317fc69182011a1e164468d858b0456440468e84531eee3462115c43304563462154c4331a32017c62e8bcd181108062c5915b1a2201d42ff8d2305520acc44b82011a36017c62e845f044a238469084771a3a0f142e4805f18ba25bc686803d056608ec0f58b8900c62de44a98b9f1a0e34542518b490a223422100c2b3054d073e100823a81cb0a8c7de405f81ca348c02f8d1b0876073c3e3405f80be344c58b85a31a0e342c1128a87001f118c0de8421097e0c840078ace81cb017c6898b17044a342c2d18d07037a019423380e51a3629c468f8565097e15aa190c4210641039621d833b1a2a0394687843b14ce017c68985a31a0e342c298889481cb10ec2d691230829017e6858bc101ca348c02f8d1481cb342c03a8b7d0672346c5c98d1c80bf342c5e080e51e363464685843b1a361b2c5c98d2100be3472072cf1b1a32168c683816d1a3e039425f84bd1a360cee2468d2081cb347c2138d0b0a9a119c11285a31a0e06f457b8559091a346c5c983c10cba347423b80e4867311e415b8bbc864306f425f865c863b118c20d8ff8862b346c687831d1a1a0c54691892515c6317218ec29f00d2089422f80d7002e01d43b88d2308f211fc68e8d2101220f141ad8bcd1f961e5c7de8f8b0d761d642038bd109760bdc68f85af2142317218ac29f08f2347423f8d2106b60244112845f1716317401e8bcd0da507f6691847f1a4201a4112845f03ea07f46868d11053a2f3436742a79802102a127c47b0373073c20b418d844a0afc15c82c11a2e344469181c9011e29ba09bcd15026e05446894137854e092c047831d01ee0bdc0378063002e01d4163818d049234546868bdd03ea117c09b831500f206e468c805d049d0c5622f806f002e00dc01f8d19049f1f944538d1d08d2346a09bc3a30d7604dc3a083391a6d06e620c841f08d6346c69085ad20c904de00b80750d761b043a08707209e04dc5db8d08831b0c7417b8d13029e005c03a8ac11a2e0e8c0dc818d1a2a0c4c18a830b1a0e2b1c5ce91588373345c68880951a1244fc19d883a831b0c7417b814f002e0ce41758d370e861d147e28fb7158e0c8468341839712055e68a815185ee0c4c18783150616341c4878d16824f091c0a78fc500fd048e68381c914c9038e68f84251f4a23f468b83131a0e12fc0e48ace818b0b042d38896817f0f2438c40b98616345200bc0bf1a36038c684801708de11a40918d20802f342c0938157044a02e40628d07002e042c0de8fb2824f02e40938d0f017e346c0628d07002e08940a88d230b222f8c68b82b517be344a0a8c0b9024e343c0628d07002e042c16182bd1a2e34440e482fd204d02e611280c51a0e164c0938d0f017e346c0c68d1701720ad41618d130ee2348a05cc151018a341c0938d0f0306345417b818d1a2e02fc68d84bf1a3e02e46908065002e01d47de86d91f8a1d1c0dc824f068e344c5e983b1179e348a1a3c2470819093e0938d0f01c634240628d0700ca005c01788d71f4e34440f6834f223a447c686914104ca0e847c18d128373089c201807f187106360628d07024e343c17e8183818a341c00b810b02a21ab2093c0b91a42049c15c8d110582348c04780170566344c0a780c51a0e019415f8d1703921b643b380e31a1202fc68d85130fda3472093c0e31a12049c018801d004600a40178b79047208ec2d08a7282a302e469080e31a120244091c5131a3902e601780b91a1e048c15f8c230172343c09180c51a0e072c05f8d1b098e038c6848017021608947e1808f17923442091cd17017e346c08580c51a0e048c33586ed0ebe1b9c05c8d0f0396131c0328017044a3f0c5d58c4a824702e468783471a26053c17b80c51a0e072c017823d17d208e205cc1831a2602fc68d818d1a4616440dc80c51a0e072c26380e31a12005c03a8123011e02e40a88d1117c60bdc68b8d1507620d3c1cc41b9817e346c0628d0702160ac415a8d111a2e0bf4262866a82470894091418d8306344c0628d07039602fc68d84c7002e042c15b82251f66055e0718d09005e023c0ab8d108307031468381cb017e346c26380170216053c685818d1a463ecc017808f1a22060c668418d817e1dc468d418381c6342405f8d1b018a341c0858339069e345c17e866b1fb234da0abc18d04c5048e0628d07002e072c05f8d1b098e042c7d940e3817e346c0628d07002e02341d68d13029e038c690846f1c25038e05f8d1b08c6093c69181831a2e1a6c1d68d13024601d40a780c51a0e070c0468065002e042c36886f101c60bdc0ab839e81c702340718d0f018a341c0e183ad1a26053c0dc858b017e346c00b810b1f8634547ca84bf048e347c206c16d18b9060e1d68d1301c6343c0628d0705fa060a1d6c24f1a46038c68780c51a0e070c04680bf1a36005c085822508c6345470986ad1a420bdc17e8bd31a2d06e61278d23018a341c0e1808d017e346c03280171a26053c1d686d90ebe06e423c847f1a3a34841e284c706b6101a0dcc0bf1a3603146838075049e348c68981230372038c68782fd1a2e103469084c70052008c075814f0386) (ReplayFast.packedGroup 6 0x343c14f805f18ba091c00b807502b20bdc03e86bb1f4208cc2c581b880fb025468d805f18ba028403d8d0f048e053c03e807f1a32106482a409d813a025468d80a100f6343c14f805f18ba091c0a780b91a3200fc21486d3013e024412940b9813a025468d80a100f6343c14f805f18ba091c0a78063079202e47de80911a3a03142c5809f01b7106479140c5812a346c0488d1d08ea405205cc0951a36031420780c5012a346c23a8d1d0122104c2c580b8818b017c62e80a100f6343c20c812680fb00fc214807c81730274050807b1a1e0a7c02f8c5d048e053c03184d0813b119469080a100f6343c14f814f00be3174123809d0246345c04a8d1b00e2119c2308d231a3a0264837409d802e01d40418158812b0ffc050807b1a1e0a7c02f8c5d048e053c03a8925062a108c2318d23012a344404b82bd01d601b46838593100202e204ac07b1a1e017c62e80a1048e0a7c231814f08461a9c2c589251a460ffc18a809d1a2e0b0c06285931a0e423404a8d09038e3484064c69b030d031603d8d0f011e118c02f8c5d0846028414f8247029e02e603180b8813b01ec68781f1011e118c02f8c5d0846028414f8247029e018c04e80b98f2e0c6a04ec05f18ba108c050807b1a1e0a7c123814f174e0724158407b8142053c02f8c5d00c602e414d82c105720afc6918d111a2e023c233809d1a36108c03d8d0d03ea1d44062858b0be217bc34585c91a4234748968a630dc23462062c05f18ba02840a780b905360b0469182b91a22027468d842300f6343416380c508ce023c68a80e30cda379c2e1409d818a02e407488a70b5a3464880809c818b02e41608d2301420ae4688808f057e345c14d80db029e017c62e841900f6343409b80c5031a346a062c41908ce053c02f8c5d0192162c47e80c503ea01bc02f8c5d002e00dc01f80351a320fac10d40c98192054209bc0a101720a6c15c8d11011e063468d81cd026d06362d682a9049e348209bcd1900be31740508d15029e02e415c8d11057e345c20c807b1a1a0ffc1e08445031a04dc47e418d80be3174031858b0f8205943ac818d1a0d01ee01e824900f61b0c3978bd8839b017c62e82491a1a07d48964137826e342a062cb990da502e6050805f18ba2de40628d1b08c602e42c585a70b56168469182a3019205441248d0d1a2a1d447d28c6f062617c468b830b1a0e1a2c31781c91a421abc2878d1c82a3053c02f8c5d045600dc004803f007a1f0468c8d0d0eba161c0fa872f205a0862064c46300be3174211814f0d761b143aa87790a5d02e60628d1b01420b1c02f8c5d00ea453c686803d049208ac361872f170a08ec0fe88968143344c05c80a11a1e0acc062c5ad054d028668980b900e201d40a880a108ce11846918d1d056e026407540a19a262e5c6898201018a3444152822500be317403180c9011e3ef438888cf05ee054405c8071002e01d40508d1d013203ac15a82831a2d02866898201018a3444152822500be317403180a1019305440628d1103e2345468980b900e2080403a80c90fce0ad41d880eb0bfe0b8404c8d2304ca34742e488e882a3031468882a500be317468a82251a2602e4100806308be11ec23a847d1a42347469180a1039a072c68340a18b92023c05040c580be31740628d15048a34341128d13017201c40318075203e0544405847b08ea11f41d88d191a4234746918d0b1a2e10a404882ad037e2f2a062c2251a2602e4038820100ea34540f7901f018a117c23d847508fa34346908d1d1a4607b40488cab055a3e2c14b8fa683df34541128d13017201c4100805f18ba018c03a8d11011e0a9438787111f1609e40f780eb08be11ec7e58d21052f07344818d0683df344404c884b03de347213ccd11011e089402f8c5d00c60adc15a8d231a2e1f9c53741ef8b4a348c2e4884c818b344c05c807100ea407c4058475188d02e605c8d1b00be317403a81ef1a3a031468880972036343c2ff8d2322760ab4190880b048a3432062cd1b0402017c62e81ef1a3a404c3ae8f8b052e031468782a5119e09e435782b185ee1c8c68340c59a36080402f8c5d03de347480987570eca02e403a80c50fda348a14bc1ef1a3a346c02f8c5d084602e403a82971a1e0acc44b80c5203616ec4648d22852f080402f8c5d20261d5c38d81f1054a1abc2ff8d230fce0d0c15a8ff485070bf45c1427988c6017c62e822500c634541d88d170fce0bf413bcbab0e22233a0f7c0b900ea026480d8d0f1a36017c62e85ff1a460ab419082451a1a07bc16d88d91e9d07be02f8c5d0bfe348c1568321048a34343008b7902a234444708d2103de1a1c1418f75231907be02f8c5d055a0c841228d0d02a2344447085051a4105461588d9c8173346c100805f18ba2de40f786810d0a054414b85ff1a4609dc68785831bf209e42d585bb0b6e0ce468e84771a422384688898b017218ba19cc05f18ba089480987590ee6114c68c83f30956307c68f427784ca117c02f8c5d055a0c841228d0d04ee344447081f106710c8602f8c5d044a0f1a14bc2db02a109e64728f7b052d054610085ff1a46017c62e8423044a216422f80630642343c13c8d0d1a2a0ec46858d1702a206fc4728d1116c23f145d5432180be3174211845f055a34541d88d0b1a2e06fc3578d1d08ee348469e868b202e)) (q (ReplayFast.packedGroup 6 0x1774792885a862b41142ba430d89f6049c2a98525145a170452b85bb0b7e29448b28a4a86132e344a942d18c76442a157c2af145a149409390d4855f0abc1f183e9143e16fc52542af94b222cc51c41df9b863772093c30914ae049c0ef8fe51459077e09384d50189049e29a853912a60c541848a57024e0c3416887db0e9e1f3c3c287d10f36180c163852b111222347a7901d141e26841d28fe1055e06fc29b8da914b237640ef85b71546292a0efca5714b218fc4a9852b110e222c5288b8d0bda292c2df80bd143e24ac0ef8fbd0dce28e47b384030922052426943158612295c093830d05a21f6c3a786030a56222444683df14b214f429d8f4f203a283c4d0895316320dac39b890914a227bc19b8b89044e3a8a186c30914ae14ac2f4851f0ab6135429b83df14b10c2e7a2845c8613170450f83090b7a292a184ca390b722944201855f0c9a216c3cc87a50b32254c113837b13dd049e34085e30bca292c4d085371472049c52b84f9143e156c2788a2d16421e043cf882112a5049e51c8a590bca26842f18a4b0baa0c240938a1f09de28b41f488b2824f135452c8a390c920f947ed812686131a042ad42d18aa228e204fc363013d03ce12180f28587175c2ef89b4857307040df82f0856f028c7868274856318cc31a8af085530a64147835f19a10a9e6e483d2852f157c77b42898c6a4382141c6451fed09e633a82e50f8909de26f855084a70dc4348424f887e0fca0d9c1d90d3611fc2a1852303660d940db85ff115506ce16181d90d36148c0d98189073508e62318308846f06f40f341b383662cd472b42358b4e22ea119c18f03a61452117c8171be508b604d8269107108961e9840e84330afc83c420194360fa450a41ff92ca07fc1f1896683ff0fa44b241fd84da09a472541f1a0061a820f7c36d06fa2b2a0e6c42b038f1aac7e38abc837323bc7c79022831b024440a41838f86183c2ba415787661eb466441518b9e1cfc19f414fa06e061c1a9414386c601d209bca6114d9049e3b5857c8247048c0938cad048a3892093c249048632a2091ce1f194e091c70d40e58bca215a071c60f1e21032e1b381b0818b14942ad40c186ba0eda05cc685076d0286312862d064d027e16d83b4812b1b342148cfe81070d941ae818e80fb136c8a2407b86ce01d62f28cb280bf07642a1403781fa039200bc3650771004607f908e801b015c3f2400b866e19b40b840098012002c687829f055a0a22005c0090196017c62e800b1a2e0a84689815700f9002e00480cb001500260048463175d002600680091a1e002e56080171a0e01ec07680d500be317411c823f0b5a342c68d814306110026004807b01da002c68980110742365c004807b01da017c62e807700ea000c01b40118012003400b8d070022164c01b4075802e164c68340378016344c00480171a0e01ec07680d700be317403187971f7a3dfc56a86bb0e22001c03f822f0832100c2c584151a35004600b8d0700f603b402f8c5d011e02340608d111a12120c38a400b8012003400b8d0700f603b402f8c5d1a1606f438a8d1505ee0ec4005808f011a2a4a005c0171a0e01ec68581bd01da035c02f8c5d00c61e5c7bf86bb007e01fc01b80111a31002600680171a0e01ec07680d700be31740318247048a344c6868d150762342c0de800b0f2e3ef435d87590f9601d468c8009000a1ab411387c1059e346a005c0171a0e342c0de808f011a2ac4005407580f603b406b805f18ba1f2c03c8d19085a00462118d1f216e346a006c0171a0e01ec07680d700be31740318d170392003468980751a1e0bf47c480111a1901d60068d1300ea345c03ec05f18ba3dec686803d00f6060c00b8d07039203b40318fd311ca07fc68885ab17563f145e3400d80ea017c62e800d0492091c04a8d0d03ea343a006c07b01da017c62e80171a0e345c0e4800d1d12343a006c07500be3174006803d1a1a07d403d80d50471003600b8d071a2e072402f8c5d00c601ec0768f7f00ea345c00b8d0700f603540478003001a344403e8d0d03ee025404186bb1f4202746378d0e813b0bf4116409580f6035402f8c5d048e08e4687408380f603b402f807718b901f603a80171a0e345c02f8c5d049201f468782fd106d01f6621807580ea343c02f807b0212017c0ab8c5c80eb0bdc00b8d071a2e072403d80ed01ae017c62e80631d123e241238d0d1a26004600587971f7a1ab435d8711000a00443e58079046a3464211858b202a346a005c07b002e341c076805f18ba023c0058d110292202c7978d190d821f2a01bc42d00fd005e03e801700ea056401b844f1a2d00de01b8d1b002e01d40ac808305ee0254687809d0b222e5a04ec07b01da017c62e82ab1f12343468581bf00c6387468c880b04ee344204ac01700ea1fac0ac4037974a005c03a815900f6035c02f8b79006e348c0bc8317061a2ea201bc03700fb01f4689403780be317468f842d002e01d40ac807b01da035c06880cf16f2342c0bc854d062e0c345dc919707a61aec11b8035006e01e203ec05f00f60b1c084407b812a346c04e807b08f62f34690407b812a346c02f8c5d014201ec6878247013a027c68381c91a2e01d403891351a220a7c0a7807d0d761b0c7d0872f0e1e0b443dc858b04ca34347ba8416813f025468d80a100f6) (ReplayFast.packedGroup 6 0x31a440845ed81be008c0c780d100d600646318812870304cc037806b16b60e0409145b3850e168e036806b0046006464f4551850e1542169c8f905a51546036806b004600642d942878b56037410a85f10b4605ac2a8813306ca0a1c0db4215803200942f682148be304cc1b2806f00d6006401285f10d0e42ac5fb8b67048a303a2f8c13306ca457a2eac06f00d617542f88c79048631ea2f8c245049236b22f6c13306c6006401290ab10851756037806b1b4a31dc1238da68ba336b463d82451b4d173627e83408b8b0ff40594551826600940d7904d11690f5629090f4874b118c20342778bce0f52099c2770b8a04cc2a88333111e174443d8e3109ea13ec43c8641024e21d213bc83110ee17142ea8879004a006409985510ba2086c199806f00d6223c43d827709be1f443ed879b0e9e2e3442a83a50bda27021d2c5e510de154406e8c8710f2051401280190ba2086c1d283ab06d6078434f88131e7217fc2e645ed80de01ac1248243199917562d58e308b8b171444145ab8b3e16aa2e8c5bf1c6117361b382908b97011c2ec8ff68b8b16ec71845518aa238c22d9c13f02e116ae27d85a2824f177409345a38b7e26e22a8d03f0265128626d86b50b4504ce09988751c6201b4035839d89ea05da099c133111e0e7443c8e3109f60d021cec877091613942a887d10efa2d5425042f18b322ba212bc1c103cd04ce037806d02660bc431191730b5626ba099c86f01c2037c2e085ab073a095c2dc813306ea4212099c13300de231c88a883c84af170412b45af8caa19ba2d5cc811e3d168e26d8e4e8b430924666459f8a4a37821a8c62f06a22c9a2ccc6430c8a227222ac2bb08a9164e29484b88b0743fc2e64579809a021a2b7c0cf010d15ae33f83bc84e31ca4138453184ce354219ec3c9086a0cf20fac04f0a62021c06a914f03ea40321a9c35f06a514c62df85308ad318bc2b2c499092e00d2117c817045e1164694453b89b613944bc453988ce121a299c04f043514c60279038823b0474450452f914205d42c4442f87ce157c3c0879f0ec21eac2bc842f048a166210fc3330cae087a0e2c6710cea2b0a0e1c1c5038606f40e48e00838b14bc0dd81c51b9d14be56f8dc6813b072417e880d013913e604b8c8c869b07441a68aa489e3108c45744ef98fa257a269c95704162692268c47f0c05131629181b68983023c14e8fbc8947272c4e985db168512461b3892c891f18cc54c448d94ba2a7a241c6a10f2a14ac4ec44759cde3b141218e9e88d70cdc0b942e3954a3d340c74285850a0b8a22fc17b21d5115631386210c5a15ba227c121184110e6119851a886313d42078f2308f60eb209cc139027a00d21a1c1bb0685107e2ee8b2a839b00fc0e6409d85560272007c0ff001d105e07f856484e3176c138440d88c61f72205c10715290fae0778a8e835f0b6c0d743c789f635021dac4bb10d50ece0c98808834b19840d2437b8bca0dea1d6c52121b50ea60358aa6873f17748ca439b8bc60ea20bec1c502f9069631f81a486f70d8c22a43738bae270a1adc35d1e950d5610b821b03ee32121a3c0591ec10d0e0788cd2864f01940e48fca8643015c1e583f685e318944784095812a10843664095812a109c2168cf6812b025477c42bf857e08fa098c55f09b604c213cd0451c9d049e1f484e519bd011e18a8a57024e290c51c84df008e296429682f0808f0c5452b8a390c86049c52184df008e09e450787930a560c8450088c304f2283c1b5836d201d0c860938a4304f2283c18a8a57008e28e426f86430f2614ac33187d10efa1bec8b1818b13de325c475892b06d61a8431283550a2a05ec29090bf10e228b2178c31514ae011c0938a431e86437a023c327064228b40238a4b05e20c5452b831d87d20c72193c0470bba292a190c04714960bc418a8a571472190c1908a1f0cc61f443cd863110b6177430787b6864309e4507812714860784190892a808f049c5218279141e011c51681e1125614a409d908309ea43c2023c3270bc609e4507812714860784495831514ae18c424d80470a56148c2e88e671b860d9c7a287b6864f0bc43e883270b6e2942193c3151eda295a18ecfb50cd10c5609390e286131944201855f044e166213cc127148609e452585bf210509e613c82f1864e28e213cc633024e290c1a18a57147209e452c852d05e23f8c4d042798686295c18e886d14a23db43e8879b0abe21744f78a390c8618cc13c8309134109e618a88b504f20e1c500431d94720d0c52b8889111a0d1c2ee831c868f370c2a0853f06ba0e1c6da43438b7229441a183350b82277450f8da9062d0d0e2dc8a511b86170418b8a1e862b122c18a433f8a5a375219dc5f317cd0bc6178833986d622d218ec1271362290a178c2f114b10c560a18a2c84530cd470441e38a7e4252098c3151c9d011e5168a390916190c0938a4309ca221c4458a0f0cc62ba43e887cf03c2078c0ee877d0e621e1465e8e4f099e133430b8047078204c423186db0eaa1b8c3528797063a1f7c11482e706e50c9e0938a4309be137452b85c1143d0c8624982f886370d947af430d8abe3322157c6391069049e093855909aa049c157886d14a20c3450f84fd09e6295c51c8a2d159a462a157c31b055e295a18dcda9061a287c2de85b91496294418bc6330abe))) (q (q (ReplayFast.packedGroup 6 0x3a6a2d0cfd322660ee216ac2d519c6330c1238e6485ab3a4c2d08e5081f30fcc04a4077853e03e412382d51ff601da152c2a5055a0aac76142258b5208922c1c5831d791c7e01d80390011112674184491d2107a607b81e88b93335c67e85c919f11c764bf8403131113e627c8e0e8e3741948a182048e33082c06f46138f4a1dea27cc8491181063e31a87c90f3e0f9c2ba86131b1d05166578cb680c313e432d851f04e214dc030821508f211440a28031031d1c5e24983850796146a37ac0470dea176431891890fa2460c33246f58dea011a0c1c6650fa21f4c3cd8182850719d4141471591b60a6226dc4db02651c4e2b185eb19911c462f2880e8e1f34fc1a08d2f01d51c363138cd1089e1a7a37bc6f709ce138451246f7942e136c50a445f93b2117c0cd46e18dc2289426f8a268deb176437a438589263d441c246f58c8a41d2375cb891176180a36bc2470dad1ba64a2820b132514e61978cda824f13940934455820214e2071c60701c508e607b8238889f0d2c22a43198632113a079c29f01e51b9633990cc830718cc0c141578c9e055a305c0631efd0636034818c81c719dc071422d858e08b22fec0fd176100460e08010880b124c20243918bfa114407391090c150e061c9839107011b6e0bb86db18411b86272891c8db705e408b81768daf0a7c45c46a78c8a1904541465d8d4e13943b4432986c6179432e81ae84f709ec19446d38a820eb20cbcc9515ce065c6fd450d8cea19cc4ae42018d360802161c2c30a1a2b82368c4f5155d1b3e32e8290871b0e340c346cd8bfa43e2365c611093d1afe33a867313591ad63218641146d05f60be8ebe8d5f351c833869c864b196c19783248bab190c512405580aa01640db4395872a17dc484453b8a761752353cb1b09be2c4a345c5d9008d19ae8c6818a8cbb401c14a44f98cb60e5c27c46518a3e1a1a311d15b229e0a4218ac6750629028605081ce8c170e1423b85fd8926148408cc4390232146a2fcc0d3231d17c631d84930c5d17b681a83248bab25ac26f896c8b9b0e540754593800227322bbc9370f6d15c642e847f17cd0ade2f082b6891b0e247af43ab8ce23dc21b6c6710ce62d1218ac67315690b462ee867883df01bc51140e181c229a407081ef15190386246836d14ba29da037c06f0ae23dbc070413d8c6637f2070c06f027a0b4418a85931436038450c891f140a18cc03581e10cf21d3c1d589470596265218ac57100de13dc06242d18ae201bc09e85e500f60d7c16882bb14362814319835f0bca01ac48f8a190a121f241b58f550bd217fc2bb8314827b01bc2b8821f027916ce2a08e0503a20e1209ec06f0ae2194c31d84f7155e43e4483813d07ed16ae1c3835d0cb621745f38d351145168e31d8b0c8b33196c42e832f03c615041698cda8ae315c4510459380f606722b8c5710577177415d457180d601f450b4569849a2aca2b2c7990f5e2aca2a8ca9d15920db453a453d8a7a115c2298d6e8a7b3b7c22c8d7089f314f435042b187ba164a131c90707ed080629e83b905be0b4c20f882280df01bc50a407d8c863fda037c07d00de286c158806b0bba1f0c3ce877f040216e4131420184023a3a267c48b1fd9006600c84f8899b00642b444a1803215921a3c019068d04e600c8138801b0064006445d80321b921c6c0190719113600c87e8883f00644fb42ef80320bba1d0c01922710e7600c91348703006489e434180324072178c01920dd0b4e00c8f4e81d700640754035803200d215dc5d9160101f603e853709fa1562144c7a719910a1e3d887a680fb288450d82b100d617743e1877f00fa285a138c53722c5051629b88bd21fa146205ace17016901be158806f14362bb41f485dd00d61f0c6c7877f0c1611740a2426395fa454c57c406f9436177429b886d00dd08568518518828b2bfc8a98afa824f0fa409386090c1620942264133883e4372098c389063504b61318cd105761a7a070c5df0bae26ea06fcebd04e21e8a06ec363077901c63208ff680df288450a8a1d0402286c0988a1680db2bd41f48b0280d719cc02340618a6e1a72013cef7208a451200cc13300320cd400c85cd028a378c337402389160a2200cc8311c6216ac00c852105a6008c099832f111e41ec2cc8663004b1f448768046804700641a084f50a46168a00cc06d00d600641ce80190b56009c01284f50b7616fc44f85710266051419784f501ba18ec038806b0046009403082f50c5e12a4222406186ba17f200cc5ab10f20a1c00c85b30266051406e821500de0cbc169841901be21dc44788750cd21f3c3c287310fae1eac3e8877d0c861e4c0ed80fb00c2122c2509111099a200c434803f0782355c09684630d763f1470e86a5044e159c173830314de332206fc133074220a440c881d0c8619a424582f10fa21f3c3be87852222133c01d8b2480df04cc037806b0a561a841d8854b02450346710854b1ce1006610a85ab0aa20a1c09985b3065e05ac0a280dd070203fc00c867b0d0617b41d8909b0d3d0066037806b0be2175400c868716ba2d94057c24316bd006609980e101be03440358023003200941b1808306ba02ba2f8c13300e201bc036806b21160ec45b48b5316be2d5c5b681c905560bf40868463100a1ab22f6c68302660ee42ea83870bd902be057825b18c2) (ReplayFast.packedGroup 6 0x6ca1ecc7030de22d1a1ebc95518fa268a129c66704a50906120809e82a30df40a8432b85d60d4a191c63314350a2e6328c6b0486319a13ec6b30cd5090645a83368317209c502417d81ee01fa05ec5bf0bc602f42c48f1b0c0502f678e860280631cdc34480990bc618e4120803300620f2c1ec83d70b7e162405e85bd08ee282428985050a8214dc72f90a51cce0a2c1a0827d03160e548a7832b02fa059c0b683d515da0c1424886690fa21df448f8923231624820bec2f70646058c0ad87f10d922bb476d8db902fa3862195c7cd1211062e17a862f0d2a180a05ec5e30b1211e410885bf04820f5c01891610d46062c66885ff1cbe02f414986d5190a034c19540bd8b7a22d419b86f5031616fc87d80bd09f2154205ec5e30b1216dc47e85bf21f61c9405e8947143a205c11389e2902f018c7468ea71d0e023c14e848d1c510906120845088f33dd45048241a31a11e435140bda1f633bc03480330bc616242db8cf3017a458435185f70316090466885ff198e1c9466a8cdd053e023c2468cb0817b33cc87d8cef00d2178c2de85890b7e16dc05e881718da41c486890070e4a09fc5a08cd519623394047848c902f11646764815960a2c242f58b0681e707b407982431ad91ba63748a0a843308d410c42b1827601ec2b98937008e19cc0c182b11bb9097e0ce825e8e2f1c5c4a34813831236343108f34902303540698398901b16948a146af8b7a01ba237c6e30eaa131c2378aab05f50f4e1e986ae84333d5410c8204901735ec73e826d1da1200615f88bb1ea91fde32b866e8d3b41948a1869c8fd3104c77247e7882a450c4d442b785960ada3e3c791083632723d6c4d91df91e561f18aee8ec314b43b045cf803e02da143c2870b9d1dfe2b186e48ec3192464d87f71e4115ee249863b22f215ea39ec6330e991c5e10589948e1b01bc56546fb8a5a192488b86b88143195c31b80a1064518463389136894b21fc2524609891613648b445758c1215d213dc48b04f5182630886090f4119965228dbb145d181e32d86068c8b0fa4322448f891e011a304c7831fb90d8612c83608c0f0e3c62f45d580a20fe2138c40f08f6217a0f7c0331ed101f62ef87ac80c31a2c0f787ff00c228d451f806b1361018637a82710d1601f4030427183de1ffc33a827106d90186345880703de1ffc0308b3084e307bc3ff827113f912961f484a488bf028c41941ef83de177437a85d5071e011c3398ff70e6e1ad20f7c0710ffe18242ee8807125e284c0c183dd07ca07bc40586070cca14842498aaf07aa1f443ec873d09aa04ac37d879508be291a2eac0471b8617542ee848f1bba0f7426a8aae8bab17742478ff707d21752304c5dd100e20340c1c631030618243038dfc8d4f19d43a14127948e049c518464587ca2bca2f0c55f0f8d172e29187608b57080c386450d8a421c5a1c2c521070908061238200867f192419f44f18a3e156a246c0ff17dd0ca616d8328864b0e24192433b8b563282100c46309e101c6038880104020a0e1c488b48403200403886610ffe080414185dd01c6461433287d11fee18c433a89fb0286049c3f4428381c627f44f586750c8a172a100c5c706c643242f9820120d2170a071c387116901c640087ff05061bd419d8937091a038c286807112a1038e49b833b1b86038c038899e81c7082c071428390021ffc141833b126e1dfc3f3448d86ba1232141c7ff10021a9c3ff899d13d627f42f082828d4f0e1c39b89370d4e1f9a158c4d50561203e5b88c2f0492300a406c3e91461200640087ff149e17746d4880b9e163fda071c0e30c623c9475e804690133f343e8867115451fbe3f78d3c900b372448046cb89ce0f8c36547ff8b6e1ffa401c3f107da129c32d863905de15fc31748018d16201a279c4f30fe104e609c83d48d9718c436587d10cc6181c59446cb8efa1b2a3ffc68b00d61ad47fb47cf8e121f3c66047b597ce0e242ff87b48fe31b3487c8aaf07960e42297cc750a5d1fb66ef88cd0a2d1fae6d5856c89a313442a1475782d21d5a3f4d15713f11f9e0358ff68fcb39bc67582491d8909ee2958f6681c304dc070840304f51f7e0358ddc8d971b2c3db47dd8b7e02f23edc09305aa1e2441747cd8bfe1f322e6c3970b991f3e3848ccb048633823e6c109083d15962b28ebc8e1f179438747cb8f6e1ccc56d47c78c9e089c56e8b8c8f87455409647b984860c0a3d6c20b0e850a262b08ad305111c7638e89148f3b14ec4c1897f09ae25d238ec98d1282257c4b4871d049a028c6b2474f823211448c680e72212145a036c74f00d91e4e3198fe68f23333c65280088f1b19d43398abe843b3c4c10e869e845700f411547818f4a1f823bfc6430c822cb22cbc55f0b2d1dee64886cc8eef326c2f58ad30fe51dc63198d588ed7136449c476993563cea3b3d0ef084e1084775476587a63ca48cb47619036128428b475d81d242623abc861036d04de09b8a7e899b00840198099099904de09b837d14c22a423a8c3e514f11d3e1f283e316391d1653d8a6b06e20dd452f47438c6642ca3a0c8d111be23ec26b88ec8e7f178c2c447358b0e170a392c73508521c9239acced08463baa063c0c7227636f2396cc77048631e22b6c5e30ada1622392c41b19dd16a62d48cc48e473abc20d8eaa8e43008420945a98846)) (q (ReplayFast.packedGroup 6 0x10c45574117801a3a6405fc5130fe102960068e991c4e1cec3f84043801a3a6440c80431c2206440068e990006389c039877d198a355c01f84590d762ccc6ad86ef0117041474583a31d2e0c640bf81151bb5010e0068e990006389c039862b0c4e18b407680d5181e010466280631aae11647e28d5b020a02ac74583510a263a1474e84610981010600688191d3100360018e2700e61df4076800d198a041c08180511d16356c04580431d3e322c21f8e9b00d2118c08b814f02d236bc0d68041017e029436383e10f2e3a5c15181b31d45053e713800d198a01440818d5b00863a7c08b843f020e3a2c001877d01da034c06a814f06320d346ed8e111f72088a0a7ce8b1c4e3a5c1dd8932822f06440ca81991c2236bc2568df08087003466281031ab6389c021873b1041010e0068cc50206356c08b81210085045e713800300e615340068cc50206356c0838e8b1ae6045c090c45707963a72039c1bf037a3a5c18c8dda8087040c6ad80030c4e18b40678c0f008601047268daf02360ea2006c073024205dc71381211bb606f40398063000603b46458e9b08c6060408280571d1607e47e284c11d0a080c0a78091011a3a7470881250019053e00180731c4e322c74d8181020a3a2c03181211bb606f423180ed00ae07e47e284c11d0a053c2278e9683f301cc001822b03f244aa0a7c0731c4e322c74d8181020a3a2c23181211bb606f4031877d074617f435d8701045607a421e85870a8a01bc2fc412180e6018c71380030efa03b406983190242056474b82ed029e36bc0bc803b191601e474d86bb08c60604082800d1d163a7404885fc829f000c069812102b20bb417583191d2e389c0af88ff1d3e3a740488461029e06443668174829f06fc47786890e0a3a2c0a781051ab5045e00180d5019e099413682691c9a3a140fc805d0742096a05fc0030c56189c31680d5181e099413483511d09000e2668e9906ae3a7c19e8cc5044a356c713854d020a3a2c03180bf0efa03b406980cf181e0b3c74d84630b3a3a8c1518455001e37fc3b78ddb000600ec01e85fd0f2e234c6d78e4d1d2e06ec08b831f1c220f3428883468b3b0b3c74d8463044a356c1ab8e9f067a331471381051d1602fc3be80d70b3a2af400186891d2e1a6c278805e8d13018c2fe86888b3b0b3c74d846306ae3a7c19e8cc51c4e1b143bc881e859f133474c80d7059d13361ab8e9f067a33141128d5b1c4e15340828e8b017e1df41df8d570d8a1de422a84531d463a741e885a520cd089611280be867b040c6ad836f099a0cf474d44cd8206356c71383571d3e02fc22b8e9d0a2638440ca81bb099a0ecc0bf8daf022a1132266c6f90ef2105a22dc4bf089b056c6ed436f88b23a621abc0bf03ba356c112c4571d3a11644668e988303356c662877d029e04243798705058e0fac0c086ba83cb0d0c22b8e110a263a720c0c08b08c601a40768c0d08ae116c74e85131c2206540dd81e503021e5c1b78d0483bb089474d80bf0efa03b40818105198a0efc74c81dd045601e401d8daf087a1c920eec0bf044a3a6c1df8e9908c61df407686bb0d861b143978779090e151471381051d16040c23180690efa03b406b80d3019e10f41f08e97099a3a8c22681dd1d3a0c842c387ff0b7a0d5a0eec2a30eaa01a456290bb0b16077455d87870e1a161c57244cd8d3617e21f0c36b074617f41dd88b0877f040c6628e9b0efa03b401f80790d763f1471381051d16118c03480ed181e114c74e85131c2202340dd85fd006e130474b8ea30b3a3a12112c0bf01ae303c21b822520c902fe05f8ea10a96389a05fc0bf1ab60a7641080d708b2361474c414f8efa3f141f540bf817e3a6c750814f1d423a740488e27020a3a2c034877d053a193c742429d820a040c06a829d045609fc863422b998a2b941158e4c853b1b143bc829c829f11943be80ed029e121a14ec77d08ca03b4243414f9c4e040c662877d01da1dcc3ac8011020a3a2c0818cc501ae303c15082a3053a3a5c7518e8508a2323c4568033077e13341408cd10f821a5c2c5814e817f3a8440d80bf1d3a0f4439b8d5b020a0f8239bcea1103602fc74e83d10e6e331408383e19d160a8c1f08ea28e6f11943be80ed210e1df41f540bf88ca1df440e87731f8a02fc7458105020e1cdc6ad40bf85463a8c05f882a903b1df422b8d5b020a2d64745481b9d42119440d8d5b02060414745881d198a389c3be80ed0023018c3b9876f1f8a00440018078903b1df45ac481b9c4e022c750881b00222074410c4571d3920760318cc5010a3c8a40dc77d01da1aec22c84571d323a747918435151e33123bec0d708321df474f842708423a6482a8e9a8efb1df406b881b216e3a6240dc429198a2066081881788b2356a3f8c4531d391df62d48e9b08363a64081877d1ab51f360b18dda8b3b113c287859d12151df606b84571b0a3a72111c05108ae3a741e5822307ea12b46d7422387ee088c2c38e4c8e7706542898e108e6f0fac6624725895a13b2102c653040a41e434f46898ede207a335c73b139d199e10384a08c9f0a7424645518ce245da07cc0f900dd14de3278647151513b62c383f2802b12ec00a44718cb61bd20f9c03b1bfd005620e83b50eb61e2c276400788e2164455481f3002a001c6b384088a0b023c83e4479907e) (ReplayFast.packedGroup 6 0xf342c6803503d61a9408881130c32185a01bc09300223a7423480690122000c3cb829b006e03ac745847f1d4614148a58e84811b023403f40a5887a01fe74c804b80221fc2020c0111d3a322c4154011800a36bc713801100fe356a008c041198a21841498011000a144c29180ca808302940088e27000a36bc28986dd1c21004671380ff00963a6475081c10a9601040f381910526331421480108083012c74c80410e0a3f146ab8cc5017e036474d40bf80963a643828fc51aae33143ac8ea1002a1032052c04b1d32106420d8f231d35022e14983fd10c1014e20d846305f6131c376875f20d9012e0028daf009603bc6ad404b808210f402b8003016242741e583f504ee0c82020c00501e2356c072804b0082014c74c8435017d014e07a80f11ab603940258003016101060788d5b01ca012c00180b1022a3a8474f8e9b097603940028daf014a3844087819100a63a64045804081cb04540728ea0822b0454010918c822b233474c80f11ab6000c05880f58322389c0028daf1d3e0294708810f037606e2052c0a51d3e151c07a8e27038203fc0f3870b0ef2022c69e40f581e2356c0728191052503c60028daf01df01fc71340e7800a36bc03fc19900fd039674f80051b5e331401d820e81b714941f940bf87962312045c42101b63a6a03fc36f104202fc06d808b1d3e389c2a6807f198a10d479140bf81163a7c74d8e2708ae3a7407a854d082e1dd438381e70686070470880a58a263a82045c36f01160236001843f11a9022e0028daf198a022c1f586bb0d8a115c37787791d3a023475085131c220ecc713408d9a7a389a045c5a901b6208202dc0fd2055014e1da8f8d2045010e6ed810d05f5005625d84c70f9a3a7a009c45707ea015c6ad4005802a3a6c0028e9f0086000c231842100a61dcc3b78fc520ee356c1f58cc502b6376c71384bf037a004a029c0151d36001474f84171c4d01062208a16802b00546ad845700810056001804320ed001600280151d3212b400a8e990086000c85a8a9b0242356a002c4fb0009005600a8043981e00140218d5b0006014c2e24043800a06442a284591d32010c6628e2700b601fe07783eb00fe1b04750870704ad016e293855b10be322c2d440439c4e001422c8e99008605a474f81910a8a156402d8e9b0842118c22681bd046e12fc009870080b710d4830404381e2389a020d0fb1d3900363708664800b016c74f808b00863a6402d8e9f001a10647138005086a056c74d8ddb097e118c0de80130ede105a009c7550dc6101c009814a800b389c0208ea1001a1064662800501ca01fc6ad4005998a389c0208ea1001a106403f80051ab501fe1f586c10e0e0792002c191198a016c74f800d0832068c70881bb11de1c143818fc50de22af4002817e8083016c74f800d00fe06440208ddb02b6331471384190fde1aaa020c07f0322016c74f800d0832072c25e8041198a0234371814b1c4e00140e3404180fe06440218e99001a106421a8e9b0082389a03fc07f1c4d023620c80fb08ca151c810407f80b6010c74c800d00fe376c20c8177086a3a6c2378b9480ff016c74f8547001a10640ad8cc5002334f40e080ff0ee61dd40088fc50e0e0fac03f8b6103d2356c1648e4d1f623a2a021c05b1d3e010c7508e27014a376c0ad8cc5011a0732052c0ff014a384408a808d1ad5029600a81a3102d010e71383dd00b63a7c0068043181e15340528ddb03ae056c66284451aae11ec360854320d61c1c2298f1f017e3a743a08e1107a2237428783431e56356c02982ee814b029400a40e5800641da052c1bd00b63a7c0c888ef08b2356c0d183d91c21016e006805b086e3a6a046c1910029016e006843d00b500de001803705423a8c1788e9680b7057c6ed8e2702d2331423180ff000630346088e99007e355c1e08e1d0d761af47e286e308b2356c02d8e11034641da02dc2390986132c0de806301fe023408a8fa30d520b9c2b387c50ea61ccc5378302808303fc2a5846f0e0208da00ac0030081003600a8003001a41dc40b8e98802b00540068e99102e000c0d481a3035603948214015802a010c28040159d3e010c576800d1d32000c78f80150af2114c74e84771356150a00acea10cc23a7c0068e990006389c2a480150b723a6c20984150cde00840738657010e3cea006c00300b6029474d81171d3e046c75084bb0019046e08b80431d3e2bb40528e9b0842285c22d87f70ed1045e02185010b7a0fca006ca17084a0032052c04300b6414a021c043014a045c74d811b1e460eb208dd061155d045e0218e9f08420294713854d143102960218aaf0832010c74f849b000612a42208433198a3a6c0528d5b05f241da052c3eb0d821c1c05284bb1d42389c2a681e4814b0fac360878b09d6022e2a68e26808712b474c80030276010683b8816801b021c6624003853a356c0818cc5020a3a2c0068ea11c4e1df40208e85000609fc572885302f90106031808f0c9d000e14e8d5b0206331403181051d1600347508e270382152c23280030c56189c31680ed01aa303c101825b06a20d2c7088e97011a0e8c588400d80061df47138073001a3a640208cc51aae00fc35d86ef022e384402184591666022c6ad4043814a356c71381171c22064c6d780030236003474c83bf0086114c74e83d102aa)))) (q (q (q (ReplayFast.packedGroup 6 0x29f4046897e824f067412f826101aa42ba051c671056d024649680a31345023e023808f024e43143d987d30375023e048808f038e1f443d881d9110a011c2b185d90ba507662db887c839b16dc59e41c7824e06ee01b866883730bfc2839162832f18cc168419589fa0052093c8910b7a024404790ad008d01be32184da8077202401d8195125e0ac401d81270bbe19840069192807700ec2ef87de807705240ca84df124605242b984e900de177c370803b114906560c8806082f3179422e415f9fe60a62090c361033901f62af807c81832e8c34340b98c6e194c1e9409f9cfa106c73d40738b0a0652020c0411469005619a8014803b0a640278354802b00542de801d146a252c19889e71e3e28f403989990242011a039c36305b6179402385eb051100762e0801d128e065c242815e803b007433885c10b7a00542d78331032e057c2968073042e06ec04f855f0182137405c8227132231cc2ef8742818301f44ca40b99d66394483288e70e2d027e4f58a1b044e100c26e8eaf20ca3aca039c52d06c60b6c2f280470ec21ddc50d401d8b8216f400a85af1e3e0cc451189f3149e100c11385e1013e269200ac5af003a00544828a2a803b16bc00e85bd149100762d7801d066227b478f8a550bba18cc0af86fb067e0d744ff401d8b5e28da00ac5af146e00542d78f1f066227b452a819702be44341b5837d018227fa00ac0150b5e007451580730b8216f450e8a490c12011a039c5af002a28da00ec12b00e500560958073017206e42d78f1f066200540e38976802b00541db801502560cc400e8178802b06e405c83310b5e06ec001822706ba0d8c4ac893f002a25ca0e3c227000606ee15f8b89077502e60dd81b91e3e28f405c815f12ae122c2e085bd1446293c18486131fb902e60dd812b1e3e06e42d78331138e24bc0bc8173224202e44ab41bb8376065e28f88988173089c44c80b905260afc0cb41bb837617042de8a17146a0f9c51a86710bba1dc200ec3bd020e00720ddc15f09ae122c09581510a5a1fe40a08172837319bc095863d0b5e0cc42e085bd13ce27b44a189e313d6100c03989e5091613641f3842f093d01ce2de866f0c4a170425a890d09661a141988073076d04ee17883b8806f04ec01b81b38d26018201bc13b0dee00dc819413b8dc206cc09d80608367135487c41ab883e03ac34f82b50c0506a62e8872d0492091c6d241a3890a24c20cac5e5042d064e8c3845080b706fc02d41838c8621920c0c5c10d5d05fe04b87da82fb147c3f6417786ce1c3a0aacb3f1501027e04f82bf0005052602381551432057c52285d902921b2c5134149804a29040a4815f148a0ac4030415f804a16e45204155804a16ec52041518bd6011a08dc36b06550096012815f02a227a4023856302aa28fc42d87990f4a046c4a641558b7a00920a8c0250b7a011c2b18025147e05445138ef70f421e0c0aa815f8b8228620aaca27164228ca0a8c21f0049053e1cb8340804b2914318802521cd05262db8a3e82432e34887871282370c2451941118e7a1f42087c569008d012e4ef85bd0ffe16dc52985bf120a012c08d8a20809716f42db87ff14a6043c09086390a3e044402590a51d72043c02385d91696296c0898a111976280a025ceb9021e2d2c494804714b6012c51d41118b7a16dc3ff8a530c72178c28f814710e6043c023811306ee0442090c5bd0ffe2d2c2db8a530b7e2c1c57a88150ac6176431a87810b29047e5838403166d046e2018a3a822f1a8418c862e822b236c29e4113808e17ac52d41118ac617641438594821f191c3268b3880ff245403f87ce81eb0c14213879081e3294c4bf840312d103be639894281cf134c52740e587ae2fda06cc99b03c21ba2065cd9516e103260c48523214a197c31081e30a9e2cec1c040bf8bd21592052c1e1118619a41b584830fb10236113800280ff24ec2018934803b1704043801d009a01ce6108172802b158c2f5801480971e04790404388663dda020c94b0416266201dc3dd030500de2938060802b176c12682e502a1004e3208536802311fc0644005869e0e0a001ce27000a36bc00180370382039c07f854b1ab6012c74c90b50322079c38286e700223a6c00a80428023039c6ad804b1d32000c85a805701660d9c01d80111d3a0f2400983f70a520aba00ace9b002a16a42108072802b004474e83c51f8a1d6407f80051b5e0e9400a8739198900ee0088e9d105601fc74d841901ce356c01b854b038200146d78003086a3314020803a80ff10640738d5b006e07040088e9d00060f140258e99087a3a7c25d83a50eb61c1c02088ee802b005401b407382c63a7a01dc03b157a3f1c6b0403780223a7423080368083064485a4037806e3a7c0028daf0a9a01040f98cc48083004474e882b0882039c03940379d420104052803701ce01cc2d440799a6617f4395407391b6356a01bc0051b5e3a840468cc5007603dc03c86bb0dde1b8c7e2807f00223a740208e9b08d201a404880e71ab6015c0398ddb021a06f40a48797006e074c0ec8e111d2e0de482540739d4201fc0738d5b00ae024c0528a1700823a6c0088e9d08d20f140028daf011a331401d80f700f21aec3aa84090c9a3f1403484d50122000c6078c0d1822075c01b81bb00e606fc7088e97023e4484178831f1d46) (ReplayFast.packedGroup 6 0x18208dcbb50b362e6a051c16911b61b2203ec20b014501ae0c085b9143a06042de804700d617640c385eb00fa191c1918339075501ae023806b128e1e9c08d81870e26278a035c1810b7a286c319806b0e99046e0c3864700fa06042de8a1b0646157c0d380470bae1b940c583ab0496046a0d3c151030d062e0c583aa830f061c511407d830216f40358a1b128e01f44ca41878d5e06060c080251435060651081bb0fa215cc318806b05761eda0bfc1f31d5d0446513810b163a12140c0410b80d6044401281bb0fa2042c31881870216277c05b81a7029213940bf41a780e2277c05b8a27140e00dc0524187a1da24f20bfc0710292249c0528a0a82171bd4012810a82eb139c0f44171862a1eda085c10b02e20e5405b817503c605da088c111037505d60b883670e2203242f283951f3e05d40008d8c82eb17941b38b1508b903261b380c882e318c44ef81bb0fa20674011857700771afc01d8314828f24dc0ef413989f6111205bc9df08e204e43298a2f0ca628ec0a4865914a602dc0a38a4c829f294c0a3c55f004d04e6329800c824b18b45528dc91ea1048e41c81e70a6235a208fc8db1e3a321208cc3b10db5045e34587b6819b203430140bd9212053c30140258b6e16f43ff8a53009600942de87ff016f16fc47a40b192aa089c4f840938d9e334400f80b102bd023e46d837a810716fc72f85e70c720d8c343808305b6023c64281cd0651023e704832f116a43242f38e5f0286012c2de80b70b6e0dec04988db0c5212642c48c21011d02de86485c70426084425085b70127020c45a8f6b0bce0b6c008851d1e7a061a041c083012616f41204093870e18e472f81430716171c2df81470b6e0b6c02585e70c0616f434b80110a02024c0d78c85042608442c088db094205d408b817081270e0c7cf87ea811b01ec01840838506008a03fc7d10375016e19b822a805b06fc150805b0e0e0332011c5bd011a196c01185810b7e16dc2c3807f0126087434e80828047012c1ca80310b7e2bb42db802d00fe02dc2cc865b021600b40258395006216fc57685b700fe02dc2f1811901ae008a05bc02b22de08ec192896102fd01fe2df807f003615ba03fc5e30216046406b865b0b3201fa016c5bf0cb618e4316862b005a02f463880b70bea17fc0678539004501fe504807e805b16fc32d85b70d3a00b42c380930c560874041402d8bc6042c02580310b7e2bb4316862b0c7216dc32d8395039e00b408c80d70ffe008c6c182df05a900b6018801b005a45bc1cd4119872a03ac22e857110b1042e1cb80f18a82458205bc6d511aa1cfa049c65b0c720cec13e8dd7071e24242fa807e811b012c01885bf0a0101fe2db80310bc6012c2df85bd0d3a1404576807f03561504350839703aa1bd419b8def14a626cc112407f806216fc02585bd0a0216dc34e80d5004616042c390c700fe020e04180951441020e01885bf009616f457686390dea1ad404182eb22c60e3c3178511227d020e6e1830a80ff2bb4430807f0d6a01ac185407f95da14045108efd145d008e06980d5006216fc02585bd15da14042db82cd0ffe08ec12e89291b06008c4308bbd0f1227244ed89c5137a19cc3ca402392522bb428082d51d8e17fc19b806b0d3e0c4452281710256121457a8023142d00c62df80830af6178c2db80310fce246c03f82b10ada45c409c407f8062246c2f185b70fce16f404683f107da1ffc049807f016e2a5c3ea40b78b6e178c3f387350ffe012c5108a531346052451d840309ba202a049ca530e6a00ac04b80290126033c465885110ce23b411687bb08061c24634407f8956399c04186390afe129c31784ad0b7a16dc3ff83ed07e200c448d85e30fce200c1d088a906d20cdc2db804b0a360eb40d391210d1a01fc23c80bc811b020c01885e30bfe246c4b089cd0d3e0ad429084931966146c1a48369117e0e646418803096d020e2f18659006216fc3f3865b0dea194c312804b1236148428d83ad22421a64375807f866e294c046800302aa01fc0788403044e29d203fcded11e6121453a403189260adc08c857f07de16dc2de87350ffe3ddc2f185a307e202dc1f6804b0c721484659838510e6049401883ad00fe1a5405e40318bc645b41d7803080ff45c42cc852114a610e41d686d3005e042c34a853f03b21a640418261038e03ac03f80ed0e3a294c0d487cf0246047c0cc828b0e3e076c6a682490891076e5298155054a35e411081db031904961f683850a4217c40f181251b0a08ca15bc5e30b46046431c84af10e60fb425784a90e9d04662f185a30c72148424983d510e604643598390856312541ed406f933a265c037899883d313a4513418f89c607a40c741758c7214ba047c175137d01e6047807884a3023c12842af811e0c9a14ec08f0c150a6e0478a6e8513023c2464287811e3e7213bc08f155909ae047890284b7023c3564257811e1b62066c08f019908e60478fbc846f023c7c0405f88fe1a6c02f422d8e9208ea115c08d14a508962c582bf0119088e00a866d077507460e881d31c09083e33684f8840712140a441f991b600720f9c66d000507a61f3860f0cee15d20f3c839045a09ac73041e582be14ca041c65b0cb208f40f2802f0105079632d865917120ee20ecc53f0a820b4a0e3c233005e08f413082c4811b)) (q (ReplayFast.packedGroup 6 0x2fdc031846306260c3c5da8bfb039213047e283fb15b1033631c86370c760f5c0858b1f01cd02ee0378419000202ec61486d7182502ee037841901761b5c2298c16816b01bc0008433086e16ec33d86030c7218dc31d80b5025223740f78049019a35043ce40cd9892114c629406f80de03345b6806b1bd6106c5b5406f80de0336000867b019901be035842900d618e431d83f301c9009e013806f01fe10640808119178a2f0c21e8bbf1aae1b143bc8d3d1765046608080ff0832046421e8165186a30f45f088531aad046608080fb01fe10640378c3b18ae11940ae8bed175a121c80487388203009c0378b57041a2dc207fc06f000219ec301867d0c6e18ec40680ff068a2dc207fc06b0cfa18dc31d83451b3d0396622842316d502ee00080af88a630b2020c5a50b85009e03780010cf6180c2f480410412009c05786370c722cbc33e861f166e160c2238514815f18e451a863b015e18fc37e8133161d02be2ee863b02160c745894027800219ec3018639008207bc05a821704ca40f403785e90c6e18ec0578b731862313c60d8247040203942c780bb004e25d2072c6390c76042c32186630fa21e6c58f8977052e261a057c0650396131c05740b588fa0a32057c00118562db460a80af08ca0a7c1238236808301bc000867b0c0617a431c867f0c6e18ec02080b50092169c8ad8129052203941eb810b01ce0f7c2638c2b04922db2072cc05098e2ffa05ac1410c6e18ec05a80bb01ca053c4ba40e5800219ec30185e9028202d405d863b0216069433187d70f5603944b889770abe0f7c263859481cb18ec0858141016a069426d80bb8c72253a05ac0010cf6180c2f486390be616ec2d3806b129e18dc31d80b512ea18244c640b58c36188431d86f5065a0dac3df89770306263a020c0010cf6180c31c86370c7601042f985bb0b4e01ac024897b12fe25ac4be898107ce18fc43140418c6e01bc31c863b008225ec4bf896b021606940994041800218dc31c85c300ca01bc33d86030cfe01248ad8129052202d421e804116ba30145fa8bf317fe2ff407d81cb08ca13043ac840c808318e402040b58002203a057c00101f604045b2406f8cfa13542a98d9480bb151c0a44049809201745ae824717e1017612480ae809300045b28bf5048a302a01ec67d0c3e275201cc03d16d601245ae400780ba18e431d8d7e800317fc00386390c6e170c0378039000e01ac31c861d0c3618dc31d8001042e02d42da83ff1e4602ec5ba8b5d16be2dbc23683d700ce0ab40f6810b136e039c5b88b670c7e05940b5876316ae2d6c5a983c30092043407f81bd050d02ee31c8217000e18dc08388e311b6021c010840f02a6216403883d6816b001c00082b30b5a02d4083840b05c201c419780e4816b18e4037800700d618ec5b6841b1a8501be00380390c7218dc31d8001042e02d41f9815300de0f5a01cc63904ca085c01c403d807e00f45fe403980720994003806b0cfa18e433f86370c7602ec78d88db170e01b421380610eae2e4205dc265007202ec00386390c6e17fc2e1861d0c362d3c5ae83d7023216d415980711fd504660038f231a9204165b780cb88a62daa05dc00700d618e431d80b5085237da05ac0070c7218dc2ff85c3020a001c03586390c3a186c33f863b084610a421680b51c2a16d4264805705660fe47f58033186e0ec418d85a0816b041400386370c7619ec6a48c49016602d4280802104e100e601c8265000e19f431c86370c76156c5768b4d180609bc6ee83d6807318e4132809b0c7602ec072803917ed02ee00386370c7619f431c867f02d606dc1f9806107ae01b45fe403984de042c40380e6800f00e4038800700720cbc00080e4800f001c06585bb047d001e01c80bb0cfa18e48198119086e000410b85ff0832046c5b38003186e30fc5fb8245000d046e01c80bb0cfa40cc08c800108320ec40b280710c72085c31b83d702362fc45fd82fd1769046600085ff0c3605a408c869f1b2a060205dc0390002062c31c80390002085c2ff867d2066110c21d861b0c6e0ec40b081470d3e02ec0738d9507ae0ae45f5418b80e203920b4c32f1c75051e01c83b102c2110c0b38d9501ef2f0c5f58c19188231345d682fd01fe0aac231825081970b6401cc67d206600e41598637083218e400085ff042e062c1708feb01da041c0658d9507ae05a40a340cb97b62fdc5ae8b81180e0c4c187806307d62ed45fd8fc5037a0a6a01cc637083218e431d81a70196042c07b80010bfe062c1708feb07ae301c17b810717b62d745c08467023600e4601854d1bfd03de31c8001042d032e00081a70c6e10641638639042e062c1708107078e17e42ff80cb06d603dc6ca86e908020f5a07bcb5d00c62f6c5f88c05180e0ab414440cb8c760bdc31c82170c6e186c31081fb0196003407b41a7883219f431c861b0c420ad4000821703160bdc0fd85ed2066032c6ca80f6823718e431b821707ae03945ae8bdb02d6059408d41878c4219fc31b8c33187a269c0d340f797d630646208c0301ee0aac0c340e58c7218dc10b80e4834f1bd4118418b8b2618dc19b86390c76085c5fb83d70dd203bc085891701ce0dd4619418783da091484885b0830318e410b8c3b180630645b88c5901f6119c1d880ef048a039c01e82ad053a0dfc6204169833a) (ReplayFast.packedGroup 6 0x2b940aa8509023103762f2835f00a5020e041852b0b9502fe02385e5004a00dc05f8602810717942dd81710eee04ca020c3670ffa05e2009c0130bca0d8c02940138026023c0a1808305b617941f985010081023e1b180830bca00ec04740418c06010406040138026011a00ec1030039004e86482db01ba22d41b58083006e17a42dd81710ac20cbc0098b411b3605340a381570235004e2dd88b505b603741978083006e17a41b185e502e22b4c3d385c7071a17d400980b10b2d05ee0a480252126011c33980370bae1f243cf856102f6060e42d806a82f7011c0129093006e175c03d86730cf21bfc27a90f9155e04ac286817b0336049a0c0c153029e04cc0a4814d0c9214b4244417f804a03ca01bc037149903de01b80f6816300dc058417d806e13ba02dc03700b5024601b809082ab00dc0aa4113806e044a0bac037148905c601b8a5282d700dc1eb4169806e3712036c03700d9059601b878c82bf00dc0e2415d806e128a0adc0371695054e01b8a3a829f00dc508414d806e280a0a3c03713e1050601b8a2e827700dc4e24139806e2c8a099c03714b504a601b89a2824f00dc496411b806e255208cc03712c5045e01b8974821700dc49c40f3806e373203fc35f0372003a038c03700960fa45264061883639aa016c0fd005900ee46d8f1d03c900de3ff803703761f4401d836d0c62045a01bc037029206cc0854037804a042c03080370dea01c401d807b00fe282a052c5cd01e203aa03fc03b0cb60294493406180fe01842a2819d03761f4401d8631126e05c203fc0230de900ee01d806106ce03ca01dc573126e01fc01d8631023206143db403b80fe277c08c857300761cf208cc55d00c1039620c80e5044e19141f18110820b1064329840309ba1a740bf4101852a00140d640ff89b201aa07dc48500d503de24880f38bca0122073c3e300d503961f1875081b70f9403540cd997e099c66b409f813e10842138e78819724443d6891281830254222806a81771c8c21084271d5102d6075839d1eb102be06d855a811b02343ee40018002201204cc00104c5022e00082a6810b00040454077800217ea037c001039d019e00087c280c700043b2405380021942024c0011b1900fe00083fc807b0004171403980020ea2013c001211500661f3806a801f000485240098c6617740cb8f17027a3c9c35b86150f71001e3a3878f04ae09ac033830080030394003800f001205840b680010876110469c802700722f0c6248c57021a014a000c007001e19ec33f80190c72085c02790ab02ce00040af8161020645740fa80090c361884178832d0091006600480070886009c00c803d112604ac004800f000e000431c867f0c6e19ec601843b0882313462483d705320a440818161057a2fac5e181bd021a014c62b82f101ee169c311403d801e009c01cc00702da00e2013c009078e3652004c007000219fc33d80270e2a0022013cd91000d002600388db000e003c0b3816d00d6006433e867f0c6e18ec0db8027001200f45ed8b81180606643b58d92807b006431c863707ad00260008b9b174209b400440278c6e268a00cc03d0032009c095803f0092003c003808502c211fc30d862105e20cb416080eb03a633640304049800e0214007816102da000433f863708d6067c09d403f80d600fc0078007000218e431b816d185e170c46d8d910b16169c5c88c0301e6306201fc4e11b25009e00780070cfa18ec013806b02da059c5d6855b02e9009e01f800f004e2eb400c852b0c76042c2f4867d163e156c32e403f8886001a01cc1671759009e0b3800680330064007802702da001a013cbed0291006600780070cfa05b42aa400f8032009c0038441186a110c61d843b186e0004613867d0cfe18dc31d867b17c215ac2a68a27093a03040ad8bbb0f3a003c25f82c915a1009e013880d186d009e0358deb083630d200cc0070cfa35042218019186e169483285568033001c6a0844300d618e431d841b049e30d2008c42700d5001e003867d0c3e146c000806f002219ec30180270d36026423f85410bee03ac03180b50c36188433f863702120ee40a6844503f6380c19b8c35184e30cc0ee8be1007e0e8c03b4011800219ec301806f004e00441e3805e8023004401380010cf6018c295861b0c4219fc31b84d10772075c1968337030d004603780b5000e187c0be8138800f009c289802703a6000433d80070c06006408480af00de001c0088063009200e400080bb04ca19ec30182bd078e097409385ce8093001c01381d31fde009c000867b0c06042400c40118c7218ec6c0806300920f74003824b00de16ec01380010c7619ec30185e908fe00440859036815f001c031824b00de16ec01380010c7218ec33d810507ba180c2f4847f206e042c0088d810091004631c8637131a0dcc4c2400781ca17a40088b6f015e001c06540af804e14ac000867f0cf62d7414880cc8023004407285e9000e000433f867b0522018c024806f087a009c295867d0c6e18ec2ad80cd12aa14ec601401180de02d403185bb004e03940088445015e2104031861b0c4218dc123895503f61bd2057c001015e30a2072c0010cf6180a031c0b500de1064013852b000218e433f863b0cf6180c2dd903d0bd22b5c375915b0522007c01980cd16ba2fd45ff80fb17e6))) (q (q (ReplayFast.packedGroup 6 0x15a406f8e5504e60b1c187809b03fa1c6c2c880aa8053003c3da85bd1416003c00a87b50b7a0b0c48485e9004e1ba488987990f5e27d40878992804f01d450640158eda002a007c00b13be0674000400b804e00a4035800f00020054005807513be05c42e18337006202dc416823f00b61a742808aed1541009e01c802900d6009c007807513be16f4400814913d629241138105146900e6014806b07ca123a014c00f0016005403a85bf0b82057410b8171006e05ac19b855f17f21d0a013c0ad00d6170408d401d823616f44a74015801e0004005838706b600546cd85ff0c02009c28386a2802b003c4ee8000801f002c03a8023003a00a42ff800f0712088c2e1400f801e00a403b801d0016008c03a83690b86458c175838f003a002c01183950cb601d400a866d0c0e030c288806e8053011c4ef80750016008c00e8909071e2f9c0358029126e0dac01d8673007a1ba436f803901b218141d3899d13fa19ac3a5403d842e01ac32d821f06660fcc34e80611cd100ee33989df0016008c4848be7126e0dac31990bd0073266c37485090dbd00a60b8803702ca0c5a00ec00b00460072007c00b0046003c00ec5c10037011c0148036801f1a040058023072a196c03a806b0d3a006c2e1800f17ce14841f9801d0c06041c107401d85c2180a007c5ff0016196c342801b00ea008c2e1866d150a087434e806b13be087c1f9820f02c6003c1cb869b003a142c01e401d842e1ac4051812312321b7c068401b80ea002c01180158cb63d8c2e1400f872a01d433680a0801701d400586270cb6194c000804102e2004c1a98f030105002e00d8001105a0054007835f004a179401c81e301c600ec34f86a10bfe150428380eb1a5a007408482f30152056409f800b02dd00ee00d8001001e00e40f1882d002a0d7c01285e500ea0e4c02080eb0682170400e806b0e360fcc049403980360164000401b804a01d40238673003605c401b85d70b8600e436881690ee100e61ee87708037170410f802507e60ccc78f80750d3a01ac01c801b019e021c10740398b82087c01283f306663c7c03a869d00d600e4149820e8073078c2e0804d00ea1a7401d80d30072170410f802507e60ccc78f806b00fe0e542f28075041e02f40b180a10d360854228803303de0aa2026c3331e3e087c03a85c10d3a009434287110b8201ac2f283f3007207e410740459c6e19b4721403b8cb6078c1ca80a480730b7432d81e30b9a03c41a0402b8b822c2a014c16b21790056012835f0e21000605885c10162000401c85bd00ea01ac38d802b042e005406985b303a215041f980f90a32027c46d8087009a148c02f40158162194c0158015043219bc03a80010e3600e42de803b1eaa0114033802901f2018c20f406795721dea031c21700d6236c040816101321d9c04f80bb01de0bf41174045816200ac01d8f55007216f410b8015043201d438d80450932125c2498207005203e401a8081083d00ee0588653005600540f880390b7a085c10c807500021c6c035804503c6022440881ab0d021a0c01d84930a22199c1f980f9013e236c02681b500bf03d436f403b8a3600f420280f911b6021c02684c4805702c427b80b10b7a01d400083f30e3601ac3368115041d00063298001032500a605885bd07e6194c03a802b003600a406782f500c601ac04380928073017c058865300ea02542e0803b0071017e05886530b7a01d403d84930a4216cc01e88b70a2e04942f8403b8116324a01cc0b10b7a0fcc03585e5008a194c02f915d03de2d44033819301261b5401d811f0072023c06983670a22428a04ac5e50162432430182d70409023e05885bd16a207bc8ae83f313be01ac03a88010bca194c36a803b011e00e406983671022047447b87c7045e14f40b6876701760bf40d1406780d6019c058405f816216f41f9806b008a017c033c8db0125017e0d780b1051e0b5c2ff8204808b02c432981e30b7a01d44ef809700ce381c10e85ab025a126424b84930bca02e400f81eb03ee095402f8e050a82140c28789d70a2202d41a08177208603b409f828107f61704035809303861f1c11780c70a7a04340b687670196027c05d80e5048601141558ecd031a3b2a049c20f0129017e058865300ce277c10e812d04aa08a4102805f223e20442f284970326146434285230bfe024a058c0250161020e19b8082816301d40b8803721261774058816b0026046c0a3814d029e19d43e540b1806e177403a81710abe1a9c0a640ad93be080a055ce591aaa09a473140758b72277c0ba85bb01f50106020805986be01d2020c047004a19cc079801306be1794020805905220b1c0554059808203741b580130412011c01280f30ce601641af85e51025016601b8eb9073e0162055ceb90155016602c8a26808300940798013004a424c02082c7008e19cc055c36b1e2e053a041c0b1000501060238673008201ac012803701e615841f2813c80b3281c284810a8083009412c835f0bca02fc020827f043601640804041817e09641a7835f0bca0a6405580410bca0d7c14c80ad004a00dc041804680830e4c02040bf8b76456c0b88025212600dc04b824b01ba0d7c00985e50226003c1c98603017e107c104801d0231044e02385d702261dfa08cc047006e175c849867306d60e3c19b81270006) (ReplayFast.packedGroup 6 0xbc02c80111dba009c00b402f804a008c1f9402d802a006a015c01500fa0094006803f00e20084762802b101a08d47728463003601a402f8ee10f760144002807b043638e476d847500f10086006801b020e238c0438ee10042017c3f4402b801a009430185e500e639bc07d899a805314ac8a6401b8052006c02180571dc900a601480110072339a014cee1009233aa013c0591dba11ec02e8ee2803701640298cea8017002c67480411db9002e01e804d19cd00160f5803301aa035c0768029020e040c0008025002a1044022807b047e002c0b381610036175404184f1000a00ac013401b8052002c0b38521003612e2005c025007e18940058521161612c2005c029002a035c01780d3008a05640b9800100f600cc20880250baa002c0178029003e13c409f807500f60482015c54d0291009e0138d871a5637d40428de8804f01940138e931b66357c0168eae804f06fc15582fd004e370402d8250804f0bf415581bf00be118c04482af04ee09442768f8b0062226c0138db6800b00ac0028e351b46374c71684630542072408682fd04b500ae0088059005638fc7198dd11c56027427682431c4500ae07f802b144d002e0058082811336fc77c8ecf1c8235dc042c069005b118c0cc802c8107020c777805f1dd9020e00880591dd501d60b3807c808b01c403b803e8053009406b8033002a104401480af018100a6069801501ae00042a18033082200a4022854b0291011603a803900a60012014c0291a02016468140298072014c77f4005808a001200dc0290009002e00d800a80eb01d4002408180361d7203fc01b0dd101f678f800480f7006c4e8407786660012038c657000901be32a800480db006c503406780362832031c01b1289018600d8a0a80ab006c509404b80362782023c66d000900fe3378004807713fc002403789fa0012011c00d120a01aa00ec6470c9228da00dc0050b8200140ca806a802f00142dc8414802b16e4002400d8b820016002804b00d616fc002c0f300460014249801505f2001400a859f00c200dc31986710cf21bfc0028015001a049c0a48091034204ac27a90f8801f1774007400d801a053a00ac03701b601b2006c00d000a050c00d400d8b6e0032007c0db0ee100360128005028600040b8815d02b600140a1803a800b00040998671000a3ae40bf87e302821e0c0a9814922a6122c01b85bf007d001602381410002012c037800d000a054c24584a5006d0036000814f001e003400b8001002900360a48eb902fe049c0f0800c801f053c00e8eb9000205fc0998063029a0dc40338001001e04cc0258f9b0a560152031c001001e04a4033804b006e005c09387c90e4e018a00ec14f0002007400b801582be3ae40bf814d026600541b8812922ea046a00eceb902fe008c0388149000204cc09381290ce21edc0f0801c80e301c40118eb90276042c03d8a27022e000409c804b006e3ae403b407b82fe000409c86710f6e1d2c0f08fe1022d01de09d8a0700fa042a03ac14500b232d2036c48f006d015e01c8ce880ab05fc09486b90c1a01d4023403f828205fc5768012801b04cc0a48153001a184200bc0230ab9001600284fb09e1004e0738d8e800b241400281950a8a012c009803702d604a410b85df002e0fcc0368e7b0afa1e8c39481270282024409782751aa609cc02d8dff11b6092c066401789aa012c0ca8013120a04a40b5803700da177c2be814104f2054a002c527009600fc1b2812b06b206c442f8077077a005c042844b120a01ec00f802100ae01540538005231a0bc47a98047206601b4138816b0b92014c73c407b86ca04ac29381b103120d940958359007e217c03b83bd002e02cc000832f1ef901de29383650362074c225853505a501d601b85610bae424c3c98d4502f901be007816a80d703ec0a440678ce2277c099406388be046a030c001026500763a5801c80bf106c035405b890201aa02cc42100d5014e211806a809b10940354049885201aa020c42b00d500f620e806a807310b40354031880601aa015c4dd00d500a62de802a804f090c6be40238002003e00780158266053400a9093006e19c40bf80470ac21f243cf8023007e13cc77b81408047005484981330ce2004c0bf87b70fe6053c1b881490d22054a00ac00f0096005475c817f0026060200ac04b002605240a68133029e023409381e1002900767f0811a802b094c0a9400f8026009401b80472126175c33987c90f3e053c2f2835f00a605ec7848140801701ac09b80e10e8a04d414240018052000401185bd126d000600580150002032400740158046002c018801d004616f44ef8015043e044200ac039003a008c00a821f132d0056013801505961c640234039803a008c10f8948802b00740118029002a087c4fc401d8046002c00e80318bca0d9c183401d8046170403589df004e16f400a814909c6063c31a807513fa00744ce8a490cea1f848ba878506d6381413d8a34804700c40008039004605740b28031000200e4011807502e200ee01b855f02d61d0a01cc00b032203da018c00b032203dc00a4027804e053c00589df002606740988000804f009c014c5e500160d9c02440278b8216f4005807513be003c1ca80150f6a009c01486e9042e097c1618a0b22261e643d187af0e5227d44c98047049a)) (q (ReplayFast.packedGroup 4 0x3c1ba868f0c961fd43d4830d14560064004400f93da19c4007400b80020154012800b002a019a005c02300c2018c0368151000a012c18687a70f360a5a003c48b01fe004a001c01502a229240a8895100221774319864b02a219c400b837511021f842a886b9079e3c1c39882a301fa11cc0e08239000e000c37385ef001642f41218f4106020ba40a5401782a2019a008c151002a27b2005c7bd1c5e00a40a44003808e000a002c0770007000c002803b00d5001601b8003802a0094006801b004e002c0028011002e00bc001807d01de01fc1ba80c503fe0fcc76b8ee10102016420a8edc802f0034013800d0016006c0028011005e000c00e802501de01fc1ba80291eae37643f9899d133e1e6c2af8182800b1b548b78f750ff6013c0028034802339bc02c80111cd63ddc734400b801a005401680170042041c47180590022002a00bc025003e01f400b8026803f1b5402780050435005e2f286030ab211fc46d9037051d000e0068017000600fc0378020802f0054001801100b2006c08388e30017021c3908edc8007000c037803e800701f452a807d12ae000c01580e901aa01f44ab8025001a005c01f8071047a23f4585801f010e002c3f2402b805608fc017c071007d00ae03e89570007000c113807d007e01c44f940278056) (q (ReplayFast.packedGroup 1 0x252c07f84ce800700340118003004a00045148a4f0ce228d434580068007008c0008003001a28c400c848e8007001401185730006002c338800d002a) (ReplayFast.packedGroup 0 0x460004012800d000625244a789570ce2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30674 : (runProg 6 (evenMask 217) (s30674,get4 s30674 0) p30674).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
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
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h40 h46 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30674 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3903 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,Z6378,Z1770,Z1770⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7298 u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4293 u26 26) u90 90),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1110,Z5492,Z1110,Z1110⟩,⟨(R u40 (R u38 Z2031 38) 40),Z6740,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u126 Z3207 126),Z7563,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4688,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1362 u28 28),(R Z5694 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2289 u107 107),Z6866,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3469,Z7839,Z3469,Z3469⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z5164 u84 84) u107 107),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1574,Z6046,Z1574,Z1574⟩,⟨(R u116 Z2590 116),Z7033,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R (R Z5361 u26 26) u90 90),Z921,Z921⟩,⟨(R u40 Z1823 40),Z6466,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 Z2953 121),(R (R Z7401 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u38 Z266 38),Z4342,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R u7 Z1137 7),(R Z5547 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2159 u46 46),Z6767,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7594 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4942 u26 26) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1387,(R Z5784 u117 117),Z1387,Z1387⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6898,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3524⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R (R Z5204 u26 26) u90 90) u117 117),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1606,Z6126,Z1606,Z1606⟩,⟨(R u116 Z2643 116),(R Z7075 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4151 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z5398 u26 26) u90 90),Z969,Z969⟩,⟨(R u116 Z1860 116),Z6586,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3020 57),(R Z7464 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4486,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1174 71),(R Z5583 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,Z6799,Z2200,Z2200⟩,⟨Z3355,Z7656,Z3355,Z3355⟩⟩,⟨⟨Z493,(R Z5071 u84 84),Z493,Z493⟩,⟨(R Z1470 u30 30),Z5855,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u109 Z2443 109),(R Z6934 u80 80),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3606⟩,⟨⟨(R u7 Z714 7),Z5271,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),Z6206,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7154,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3830⟩⟩,⟨⟨⟨Z88,Z4226,Z88,Z88⟩,⟨(R Z1074 u117 117),(R Z5422 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6715,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z3071,(R Z7512 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4594 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),(R Z5639 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,Z6832,Z2250,Z2250⟩,⟨Z3417,(R Z7744 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5118 u84 84) u107 107),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u126 Z1536 126),Z5979,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2512 57),(R Z6972 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3656⟩,⟨⟨Z774,(R (R Z5314 u26 26) u90 90),Z774,Z774⟩,⟨(R u38 Z1718 38),(R (R Z6310 u28 28) u80 80),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z7224,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3935,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R (R Z5345 u26 26) u90 90),Z864,Z864⟩,⟨Z1788,Z6402,Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z7308,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z194,(R (R (R Z4298 u26 26) u90 90) u117 117),Z194,Z194⟩,⟨Z1118,Z5502,Z1118,Z1118⟩,⟨Z2083,Z6747,Z2083,Z2083⟩,⟨Z3211,Z7572,Z3211,Z3211⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4716 u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1366 u28 28),Z5707,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u109 Z2326 109),Z6885,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3473⟩,⟨⟨(R u109 Z635 109),(R Z5185 u84 84),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1586,Z6073,Z1586,Z1586⟩,⟨Z2611,Z7055,Z2611,Z2611⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z932,(R (R Z5376 u26 26) u90 90),Z932,Z932⟩,⟨(R u40 Z1831 40),Z6502,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2961 121),(R Z7414 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z285,Z4366,Z285,Z285⟩,⟨(R u7 Z1145 7),(R Z5557 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z6780 u80 80),Z2171,Z2171⟩,⟨Z3319,Z7605,Z3319,Z3319⟩⟩,⟨⟨Z436,(R (R Z4947 u26 26) u90 90),Z436,Z436⟩,⟨Z1391,(R Z5800 u107 107),Z1391,Z1391⟩,⟨(R u126 Z2393 126),Z6911,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3534⟩,⟨⟨Z695,Z5228,Z695,Z695⟩,⟨(R (R Z1630 u30 30) u64 64),Z6142,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z7088,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4170 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R (R Z5403 u26 26) u90 90),Z982,Z982⟩,⟨(R u38 Z1874 38),Z6614,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u57 Z3030 57),(R Z7485 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4500 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1187,Z5596,Z1187,Z1187⟩,⟨Z2208,Z6810,Z2208,Z2208⟩,⟨Z3373,Z7701,Z3373,Z3373⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1476,Z5868,Z1476,Z1476⟩,⟨Z2461,(R Z6939 u80 80),Z2461,Z2461⟩,Z3614⟩,⟨⟨(R u7 Z722 7),(R Z5283 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z6234 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z7179,Z2735,Z2735⟩,Z3839⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4254 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z5431,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z6719,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7523 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4608 u107 107) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),(R Z5649 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2259,(R Z6841 u28 28),Z2259,Z2259⟩,⟨Z3427,(R Z7763 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z587 76),(R Z5136 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1547 u90 90),Z5994,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u57 Z2524 57),(R Z6982 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3674⟩,⟨⟨(R Z783 u12 12),(R (R Z5320 u26 26) u90 90),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u38 Z1729 38),(R Z6326 u80 80),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2825,Z7244,Z2825,Z2825⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z897,(R (R Z5350 u26 26) u90 90),Z897,Z897⟩,⟨Z1814,(R Z6411 u28 28),Z1814,Z1814⟩,⟨(R u57 Z2943 57),(R Z7322 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4307 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1124,(R Z5512 u107 107),Z1124,Z1124⟩,⟨(R u57 Z2099 57),Z6751,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3234 u64 64),Z7582,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4911 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1373,(R Z5759 u107 107),Z1373,Z1373⟩,⟨(R u109 Z2334 109),Z6889,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3501⟩,⟨⟨Z652,(R (R Z5193 u26 26) u90 90),Z652,Z652⟩,⟨Z1594,Z6086,Z1594,Z1594⟩,⟨Z2632,Z7060,Z2632,Z2632⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R (R Z5381 u26 26) u90 90),Z941,Z941⟩,⟨Z1846,Z6522,Z1846,Z1846⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7427 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),Z4423,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1158 71),Z5570,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,(R Z6784 u80 80),Z2183,Z2183⟩,⟨Z3328,Z7615,Z3328,Z3328⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4959,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1427,(R Z5806 u107 107),Z1427,Z1427⟩,⟨(R Z2423 u45 45),Z6920,(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3572⟩,⟨⟨(R Z701 u80 80),Z5241,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1637,Z6170,Z1637,Z1637⟩,⟨Z2656,Z7100,Z2656,Z2656⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4184 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1046,Z1046⟩,⟨(R (R Z1920 u102 102) u117 117),Z6650,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z3034 57),Z7497,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4556 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u56 56),(R Z5618 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2213,Z6817,Z2213,Z2213⟩,⟨Z3384,Z7714,Z3384,Z3384⟩⟩,⟨⟨Z519,(R (R (R Z5083 u26 26) u84 84) u90 90),Z519,Z519⟩,⟨Z1490,Z5957,Z1490,Z1490⟩,⟨Z2481,(R Z6949 u28 28),Z2481,Z2481⟩,Z3620⟩,⟨⟨(R u71 Z745 71),(R Z5299 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z6246,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2743,(R Z7195 u80 80),Z2743,Z2743⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4266 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1098 u30 30),Z5438,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1996 7),Z6724,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7528 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4650,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z5666,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,Z6852,Z2280,Z2280⟩,⟨Z3443,Z7783,Z3443,Z3443⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5152 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1557,Z6014,Z1557,Z1557⟩,⟨(R Z2556 u117 117),(R Z6995 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3690⟩,⟨⟨(R u1 Z823 1),(R (R Z5325 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1758,Z6350,Z1758,Z1758⟩,⟨(R Z2850 u56 56),Z7265,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4082,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R Z5356 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1818,Z6434,Z1818,Z1818⟩,⟨(R u57 Z2948 57),(R Z7358 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4322,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1128,Z5520,Z1128,Z1128⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6757,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3256,(R Z7589 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z418 65),Z4930,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,Z5772,Z1379,Z1379⟩,⟨(R (R u109 Z2345 109) u125 125),Z6893,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3517⟩,⟨⟨Z663,(R (R (R Z5199 u26 26) u90 90) u107 107),Z663,Z663⟩,⟨Z1600,(R Z6110 u80 80),Z1600,Z1600⟩,⟨(R Z2637 u52 52),(R Z7070 u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4132 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1853,(R Z6546 u28 28),Z1853,Z1853⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7449 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4462,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),(R Z5577 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,Z6794,Z2188,Z2188⟩,⟨Z3341,Z7636,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z470 76),Z5019,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1447,(R Z5816 u107 107),Z1447,Z1447⟩,⟨(R u109 Z2431 109),Z6924,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3589⟩,⟨⟨Z705,(R Z5249 u107 107),Z705,Z705⟩,⟨(R (R Z1656 u80 80) u128 128),Z6186,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7133 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4196,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1054,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1054,Z1054⟩,⟨(R u40 (R u38 Z1937 38) 40),Z6698,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u121 Z3055 121),Z7505,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4570,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1217 120),(R Z5624 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2244,Z6822,Z2244,Z2244⟩,⟨Z3390,(R Z7734 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z545 u107 107),(R Z5105 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1498 u125 125),Z5966,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6959,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3645⟩,⟨⟨(R u71 Z751 71),Z5306,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z6278,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z7205 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z3863⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4286 u26 26) u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1104,Z5467,Z1104,Z1104⟩,⟨(R u71 Z2019 71),Z6735,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7539,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1353,(R Z5675 u107 107),Z1353,Z1353⟩,⟨Z2285,Z6857,Z2285,Z2285⟩,⟨Z3449,Z7799,Z3449,Z3449⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5158 u84 84) u107 107),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1564,Z6030,Z1564,Z1564⟩,⟨(R Z2584 u52 52),Z7016,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3696⟩,⟨⟨(R u65 Z845 65),(R (R Z5330 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z6363 u28 28),Z1762,Z1762⟩,⟨(R Z2877 u117 117),Z7287,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3911 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z5338 u26 26) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z6386,Z1773,Z1773⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7299 u80 80),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4294 u26 26) u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1113,Z5494,Z1113,Z1113⟩,⟨(R u40 Z2035 40),Z6741,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 Z3208 126),Z7567,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4692,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1363 u28 28),Z5696,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u109 Z2322 109),Z6878,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3470⟩,⟨⟨(R Z625 u45 45),(R Z5176 u84 84),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1579,Z6050,Z1579,Z1579⟩,⟨(R u116 Z2598 116),Z7039,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,(R (R Z5362 u26 26) u90 90),Z922,Z922⟩,⟨(R u40 Z1825 40),Z6478,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2955 121),(R Z7404 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u38 Z267 38),Z4348,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1139 7),Z5549,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2160,Z6771,Z2160,Z2160⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7596 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1388,Z5788,Z1388,Z1388⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6900,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3525⟩,⟨⟨Z683,(R (R Z5206 u26 26) u90 90),Z683,Z683⟩,⟨Z1614,(R Z6130 u28 28),Z1614,Z1614⟩,⟨(R u116 Z2644 116),(R Z7078 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4154 u84 84) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R (R (R Z5399 u26 26) u90 90) u117 117),Z971,Z971⟩,⟨(R u116 Z1864 116),Z6598,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z3021 57),(R Z7470 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4488,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),Z5586,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,Z6802,Z2204,Z2204⟩,⟨Z3357,Z7659,Z3357,Z3357⟩⟩,⟨⟨Z506,(R (R (R Z5073 u26 26) u84 84) u90 90),Z506,Z506⟩,⟨(R Z1471 u30 30),(R Z5858 u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2452 u107 107),(R (R Z6936 u28 28) u80 80),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3609⟩,⟨⟨(R u7 Z716 7),(R Z5273 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1666 1),Z6218,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7157,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4228,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u117 117),Z5425,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6716 u80 80),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7515,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4596 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5642,Z1235,Z1235⟩,⟨Z2253,Z6835,Z2253,Z2253⟩,⟨Z3422,(R Z7745 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z581 76),(R Z5125 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u126 Z1541 126),Z5982,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),Z6974,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3658⟩,⟨⟨Z778,(R (R Z5315 u26 26) u90 90),Z778,Z778⟩,⟨(R u38 Z1723 38),(R Z6314 u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7228 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3939 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R (R Z5346 u26 26) u90 90),Z877,Z877⟩,⟨Z1790,Z6406,Z1790,Z1790⟩,⟨(R u57 Z2940 57),Z7309,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4299 u26 26) u90 90) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1119,Z5508,Z1119,Z1119⟩,⟨(R u57 Z2086 57),Z6748,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3231,(R Z7578 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z387,(R Z4720 u117 117),Z387,Z387⟩,⟨Z1369,(R Z5754 u107 107),Z1369,Z1369⟩,⟨(R u109 Z2328 109),(R Z6886 u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3475⟩,⟨⟨(R u109 Z641 109),(R Z5186 u84 84),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1588,Z6074,Z1588,Z1588⟩,⟨Z2613,Z7056,Z2613,Z2613⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R (R Z5377 u26 26) u90 90),Z935,Z935⟩,⟨Z1833,Z6506,Z1833,Z1833⟩,⟨(R u121 Z2962 121),(R Z7416 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,Z4368,Z287,Z287⟩,⟨(R u7 Z1146 7),(R Z5558 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2173,(R Z6781 u80 80),Z2173,Z2173⟩,⟨Z3321,Z7608,Z3321,Z3321⟩⟩,⟨⟨Z440,(R (R (R Z4948 u26 26) u90 90) u117 117),Z440,Z440⟩,⟨Z1392,(R Z5801 u107 107),Z1392,Z1392⟩,⟨Z2401,Z6913,Z2401,Z2401⟩,Z3545⟩,⟨⟨Z696,Z5230,Z696,Z696⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6146,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2648 116),Z7091,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4172 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1023,Z1023⟩,⟨(R u38 Z1877 38),Z6626,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u57 Z3031 57),Z7489,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4508,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1193,Z5597,Z1193,Z1193⟩,⟨Z2209,Z6811,Z2209,Z2209⟩,⟨Z3375,Z7705,Z3375,Z3375⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1484,(R Z5871 u117 117),Z1484,Z1484⟩,⟨(R u40 Z2463 40),(R Z6942 u80 80),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3615⟩,⟨⟨(R u7 Z723 7),Z5292,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),Z6238,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2738,Z7181,Z2738,Z2738⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4258 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z5433,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z6720,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u116 Z3106 116),(R Z7524 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4614 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1274 121),Z5652,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2264 u12 12),(R Z6844 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3428,Z7769,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5148 u84 84) u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1553,Z5998,Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6985,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3675⟩,⟨⟨Z811,(R (R Z5321 u26 26) u90 90),Z811,Z811⟩,⟨Z1741,(R Z6334 u80 80),Z1741,Z1741⟩,⟨Z2836,(R Z7248 u28 28),Z2836,Z2836⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4058 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R (R Z5351 u26 26) u90 90),Z909,Z909⟩,⟨(R Z1815 u107 107),Z6418,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2945 57),Z7332,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4308 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1125,Z5515,Z1125,Z1125⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6752,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R Z3235 u64 64),Z7584,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4912 u84 84) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1375,(R Z5760 u107 107),Z1375,Z1375⟩,⟨(R u109 Z2336 109),Z6890,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3503⟩,⟨⟨Z653,(R (R Z5195 u26 26) u90 90),Z653,Z653⟩,⟨Z1595,Z6090,Z1595,Z1595⟩,⟨Z2633,Z7061,Z2633,Z2633⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R (R (R Z5383 u26 26) u90 90) u107 107),Z942,Z942⟩,⟨(R u116 Z1847 116),(R Z6534 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7437 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4434 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1161 71),Z5571,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,(R Z6785 u80 80),Z2185,Z2185⟩,⟨Z3333,Z7627,Z3333,Z3333⟩⟩,⟨⟨(R Z462 u12 12),Z4979,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5809 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2427 u45 45),Z6921,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3574⟩,⟨⟨(R Z702 u80 80),Z5242,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1643,(R Z6174 u80 80),Z1643,Z1643⟩,⟨Z2658,Z7103,Z2658,Z2658⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4186 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,(R (R Z5410 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u40 (R u38 Z1925 38) 40),Z6658,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u121 Z3045 121),Z7501,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4562,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1206 u56 56),(R Z5620 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2214,Z6818,Z2214,Z2214⟩,⟨Z3385,Z7727,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z520 76),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1495 u125 125),Z5958,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6951,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3627⟩,⟨⟨(R u71 Z746 71),Z5301,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z6254 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2744,(R Z7198 u80 80),Z2744,Z2744⟩,Z3860⟩⟩,⟨⟨⟨Z141,(R (R Z4268 u26 26) u90 90),Z141,Z141⟩,⟨(R Z1101 u30 30),Z5441,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1997 7),Z6731,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7530 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),Z4654,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5667,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2281 76),Z6853,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3445,Z7791,Z3445,Z3445⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5153 u84 84) u117 117),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1558,Z6018,Z1558,Z1558⟩,⟨Z2560,Z7002,Z2560,Z2560⟩,Z3691⟩,⟨⟨(R u1 Z827 1),(R (R Z5326 u26 26) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1759 u102 102),Z6354,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u120 Z2856 120),Z7266,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4084,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5357 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 Z1819 40),Z6438,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2949 121),(R Z7398 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z247,Z4332,Z247,Z247⟩,⟨Z1129,(R Z5528 u117 117),Z1129,Z1129⟩,⟨Z2136,Z6760,Z2136,Z2136⟩,⟨Z3257,(R Z7590 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4937 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,Z5773,Z1381,Z1381⟩,⟨(R (R u109 Z2346 109) u125 125),Z6894,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3519⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5201 u26 26) u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1603,Z6114,Z1603,Z1603⟩,⟨(R Z2638 u52 52),(R (R Z7072 u28 28) u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4136 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1854 116),(R Z6554 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7454 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4466,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5579,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z6795,Z2194,Z2194⟩,⟨Z3351,Z7639,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z479 76),(R Z5027 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,(R Z5839 u117 117),Z1461,Z1461⟩,⟨Z2435,Z6925,Z2435,Z2435⟩,Z3591⟩,⟨⟨(R u7 Z707 7),(R Z5254 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6194 u28 28),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7145,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4200,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,(R (R Z5417 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u40 (R u38 Z1940 38) 40),Z6706,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u121 Z3057 121),Z7506,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4576 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1223 120),Z5633,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2245,(R Z6829 u28 28),Z2245,Z2245⟩,⟨Z3412,(R Z7737 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5106 u84 84) u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1499 u125 125),(R Z5970 u80 80),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6961 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3647⟩,⟨⟨Z762,(R Z5308 u117 117),Z762,Z762⟩,⟨Z1706,(R Z6294 u80 80),Z1706,Z1706⟩,⟨(R u62 Z2781 62),(R Z7217 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3864⟩⟩,⟨⟨⟨Z164,(R (R Z4290 u26 26) u90 90),Z164,Z164⟩,⟨Z1105,Z5472,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6737,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),Z7542,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4668,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1355,(R Z5678 u107 107),Z1355,Z1355⟩,⟨(R u76 Z2286 76),Z6859,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3452,Z7802,Z3452,Z3452⟩⟩,⟨⟨Z599,(R (R Z5159 u84 84) u107 107),Z599,Z599⟩,⟨Z1565,Z6031,Z1565,Z1565⟩,⟨Z2585,Z7018,Z2585,Z2585⟩,Z3707⟩,⟨⟨(R u65 Z847 65),(R (R Z5333 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1763 u102 102),Z6366,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7294 u80 80),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3915,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R Z5340 u26 26) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1779,Z6390,Z1779,Z1779⟩,⟨(R u57 Z2937 57),(R Z7300 u80 80),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4295 u26 26) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1114,Z5497,Z1114,Z1114⟩,⟨(R u40 (R u38 Z2041 38) 40),Z6744,(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R u126 Z3209 126),(R Z7568 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4702,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1364 u28 28),Z5700,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u109 Z2323 109),Z6880,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3471⟩,⟨⟨(R u109 Z629 109),(R Z5181 u84 84),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1580,(R Z6062 u28 28),Z1580,Z1580⟩,⟨(R u116 Z2599 116),Z7046,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z924,(R (R (R Z5373 u26 26) u90 90) u107 107),Z924,Z924⟩,⟨Z1827,Z6490,Z1827,Z1827⟩,⟨(R u121 Z2956 121),(R Z7412 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z268,(R Z4356 u117 117),Z268,Z268⟩,⟨(R u7 Z1141 7),Z5550,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2161 u46 46),Z6772,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3317,Z7601,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4945 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1389,(R Z5796 u107 107),Z1389,Z1389⟩,⟨(R u126 Z2386 126),Z6909,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3528⟩,⟨⟨Z684,(R (R Z5207 u26 26) u90 90),Z684,Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6134,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),Z7082,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4162 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R (R Z5401 u26 26) u90 90),Z973,Z973⟩,⟨(R Z1866 u104 104),Z6602,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3022 57),(R Z7471 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4490,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1177,Z5593,Z1177,Z1177⟩,⟨Z2206,(R Z6808 u28 28),Z2206,Z2206⟩,⟨Z3359,(R Z7693 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z509,(R (R (R Z5075 u26 26) u84 84) u90 90),Z509,Z509⟩,⟨(R Z1472 u30 30),(R Z5859 u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,(R Z6937 u80 80),Z2454,Z2454⟩,Z3611⟩,⟨⟨(R u7 Z719 7),Z5275,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1672 1),Z6222,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2729,Z7169,Z2729,Z2729⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4240 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5426,Z1076,Z1076⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6717,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7518,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4598 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z5645,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,Z6838,Z2254,Z2254⟩,⟨Z3424,(R Z7750 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z582 76),(R Z5128 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u126 Z1542 126),Z5986,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2521 57),Z6975,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3663⟩,⟨⟨(R Z779 u12 12),(R (R Z5317 u26 26) u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u38 Z1724 38),(R Z6318 u80 80),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7231,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3947,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u26 26),(R (R Z5347 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1791,(R Z6409 u28 28),Z1791,Z1791⟩,⟨(R u57 Z2941 57),(R Z7310 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,Z5509,Z1121,Z1121⟩,⟨(R u57 Z2091 57),(R Z6749 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3232 u64 64),Z7579,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4730,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R Z5755 u107 107),Z1370,Z1370⟩,⟨(R u109 Z2330 109),Z6887,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3489⟩,⟨⟨(R u109 Z644 109),(R (R Z5188 u84 84) u117 117),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1589,Z6075,Z1589,Z1589⟩,⟨Z2625,(R Z7058 u28 28),Z2625,Z2625⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4120,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R (R (R Z5378 u26 26) u90 90) u117 117),Z938,Z938⟩,⟨(R u40 Z1836 40),Z6510,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u121 Z2963 121),(R Z7419 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,Z4400,Z290,Z290⟩,⟨(R u7 Z1148 7),Z5567,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R Z6782 u80 80),Z2177,Z2177⟩,⟨Z3324,Z7609,Z3324,Z3324⟩⟩,⟨⟨Z447,(R (R Z4950 u26 26) u90 90),Z447,Z447⟩,⟨Z1393,(R Z5802 u107 107),Z1393,Z1393⟩,⟨Z2407,Z6918,Z2407,Z2407⟩,Z3547⟩,⟨⟨(R Z699 u80 80),(R Z5231 u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1633,Z6154,Z1633,Z1633⟩,⟨(R u116 Z2649 116),Z7096,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3792⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4176 u84 84) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R (R Z5406 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1883,Z6638,Z1883,Z1883⟩,⟨(R u57 Z3032 57),(R Z7491 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4510,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1194,(R Z5613 u117 117),Z1194,Z1194⟩,⟨Z2210,Z6814,Z2210,Z2210⟩,⟨Z3376,Z7706,Z3376,Z3376⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1485,Z5939,Z1485,Z1485⟩,⟨(R u40 Z2472 40),Z6946,(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3616⟩,⟨⟨(R u7 Z725 7),(R Z5294 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z6242,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2740,(R Z7189 u80 80),Z2740,Z2740⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4260 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z5434 u107 107),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6722,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u116 Z3117 116),(R Z7525 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z334,(R Z4616 u107 107),Z334,Z334⟩,⟨(R u121 Z1276 121),(R Z5663 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u12 12),Z6848,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3430,Z7772,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z592 76),(R Z5150 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1554,Z6002,Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z6988,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3677⟩,⟨⟨(R u1 Z814 1),(R (R Z5322 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1746,(R Z6338 u80 80),Z1746,Z1746⟩,⟨Z2842,(R Z7250 u28 28),Z2842,Z2842⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4060 u26 26) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5353 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),Z6422,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2946 57),(R Z7333 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4310 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1126,Z5516,Z1126,Z1126⟩,⟨(R u121 Z2117 121),Z6753,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3254,Z7587,Z3254,Z3254⟩⟩,⟨⟨(R u1 Z398 1),(R Z4919 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,Z5768,Z1376,Z1376⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z6891 u28 28),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3505⟩,⟨⟨Z654,(R (R Z5196 u26 26) u90 90),Z654,Z654⟩,⟨Z1597,Z6098,Z1597,Z1597⟩,⟨(R Z2634 u52 52),Z7064,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4130 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R (R (R Z5384 u26 26) u90 90) u107 107),Z943,Z943⟩,⟨Z1848,(R Z6538 u28 28),Z1848,Z1848⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7440 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z297 u102 102),Z4450,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5573 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,(R Z6786 u80 80),Z2186,Z2186⟩,⟨Z3337,Z7629,Z3337,Z3337⟩⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z5000,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u76 Z1439 76),(R Z5810 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u109 Z2429 109),(R Z6922 u28 28),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3575⟩,⟨⟨Z703,(R Z5243 u117 117),Z703,Z703⟩,⟨(R Z1654 u128 128),Z6178,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2665,Z7121,Z2665,Z2665⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4190 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1050,(R (R Z5411 u26 26) u90 90),Z1050,Z1050⟩,⟨(R u40 (R u38 Z1927 38) 40),Z6670,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u121 Z3046 121),(R Z7502 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4564,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1207 u56 56),(R (R Z5621 u107 107) u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2242,Z6820,Z2242,Z2242⟩,⟨Z3386,Z7729,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1496 u125 125),Z5959,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6952,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3642⟩,⟨⟨(R u71 Z748 71),Z5302,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z6258,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2772,(R Z7199 u80 80),Z2772,Z2772⟩,Z3861⟩⟩,⟨⟨⟨Z160,(R (R Z4274 u26 26) u90 90),Z160,Z160⟩,⟨(R Z1102 u30 30),Z5452,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2016 71),(R Z6733 u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7532,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4658 u117 117),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1282 u90 90),Z5670,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2283 76),Z6855,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3446,Z7793,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z596 76),(R Z5155 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1560,Z6026,Z1560,Z1560⟩,⟨(R Z2581 u52 52),Z7009,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3692⟩,⟨⟨(R u65 Z840 65),(R (R Z5327 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u102 102),Z6358,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 Z2859 120),Z7274,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4086 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5358 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1820,Z6446,Z1820,Z1820⟩,⟨(R u121 Z2951 121),(R Z7399 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z261,(R Z4334 u107 107),Z261,Z261⟩,⟨(R u7 Z1132 7),Z5530,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2151,Z6761,Z2151,Z2151⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7591 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4939 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z5777,Z1384,Z1384⟩,⟨(R (R u109 Z2347 109) u125 125),Z6895,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3521⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5202 u26 26) u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1604,Z6118,Z1604,Z1604⟩,⟨(R u116 Z2640 116),(R Z7073 u80 80),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4142 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5389 u26 26) u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 Z1858 116),(R Z6558 u28 28),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z3018,(R Z7457 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z305 7),(R Z4478 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z5580,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z6796 u28 28),Z2196,Z2196⟩,⟨Z3352,(R Z7646 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z481 76),(R Z5043 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1464,Z5841,Z1464,Z1464⟩,⟨Z2437,Z6928,Z2437,Z2437⟩,Z3593⟩,⟨⟨(R u7 Z710 7),Z5256,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6198,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7146,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4208,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),Z5419,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6713,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u121 Z3059 121),Z7508,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4582,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1224 120),(R Z5634 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2247,Z6830,Z2247,Z2247⟩,⟨Z3413,(R Z7741 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5111 u84 84) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u126 Z1530 126),Z5974,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2507,Z6964,Z2507,Z2507⟩,Z3649⟩,⟨⟨Z768,(R Z5309 u117 117),Z768,Z768⟩,⟨Z1712,(R Z6298 u80 80),Z1712,Z1712⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7220,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3866⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4291 u26 26) u90 90),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1107,(R Z5479 u107 107),Z1107,Z1107⟩,⟨(R u71 Z2022 71),(R Z6738 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),Z7548,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4676,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,Z5688,Z1358,Z1358⟩,⟨(R u76 Z2287 76),Z6862,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3456,Z7804,Z3456,Z3456⟩⟩,⟨⟨Z620,(R (R (R Z5161 u84 84) u107 107) u117 117),Z620,Z620⟩,⟨Z1566,Z6034,Z1566,Z1566⟩,⟨(R Z2586 u52 52),Z7026,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3708⟩,⟨⟨(R u65 Z849 65),(R (R Z5334 u26 26) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u102 102),Z6370,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 Z2908 120),(R Z7295 u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3918,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R (R Z5342 u26 26) u90 90),Z859,Z859⟩,⟨Z1787,Z6398,Z1787,Z1787⟩,⟨(R u57 Z2938 57),(R Z7303 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4297 u26 26) u90 90) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1116,Z5498,Z1116,Z1116⟩,⟨(R (R u40 Z2055 40) u56 56),Z6745,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),Z7569,(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4706,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1365 u28 28),(R Z5703 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u109 Z2325 109),Z6884,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3472⟩,⟨⟨(R u109 Z632 109),(R Z5182 u84 84),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1583,Z6070,Z1583,Z1583⟩,⟨(R u116 Z2602 116),Z7049,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4108 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,(R (R Z5375 u26 26) u90 90),Z926,Z926⟩,⟨(R u40 Z1829 40),(R Z6494 u28 28),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u121 Z2957 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z284,Z4362,Z284,Z284⟩,⟨(R u7 Z1143 7),(R (R Z5555 u107 107) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2164,(R Z6779 u80 80),Z2164,Z2164⟩,⟨Z3318,Z7602,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4946 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1390,(R (R Z5798 u107 107) u117 117),Z1390,Z1390⟩,⟨(R u126 Z2390 126),Z6910,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3531⟩,⟨⟨Z686,(R Z5226 u107 107),Z686,Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6138,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),Z7084,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4168 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R (R Z5402 u26 26) u90 90),Z976,Z976⟩,⟨Z1871,Z6606,Z1871,Z1871⟩,⟨(R u57 Z3029 57),(R Z7483 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4494,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5594 u117 117),Z1182,Z1182⟩,⟨Z2207,Z6809,Z2207,Z2207⟩,⟨Z3372,Z7698,Z3372,Z3372⟩⟩,⟨⟨Z512,(R (R (R Z5076 u26 26) u84 84) u90 90),Z512,Z512⟩,⟨Z1475,Z5862,Z1475,Z1475⟩,⟨(R u40 Z2459 40),(R Z6938 u80 80),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3613⟩,⟨⟨(R u7 Z720 7),(R Z5279 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1680,Z6230,Z1680,Z1680⟩,⟨Z2731,(R Z7173 u80 80),Z2731,Z2731⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4248,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5429,Z1077,Z1077⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6718,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7522 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4602 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),Z5646,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2256,(R Z6840 u28 28),Z2256,Z2256⟩,⟨Z3425,(R Z7751 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z586 76),(R Z5132 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u126 Z1546 126),(R Z5990 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2522 57),Z6978,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3670⟩,⟨⟨(R Z780 u12 12),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1726,(R Z6322 u80 80),Z1726,Z1726⟩,⟨(R u126 Z2816 126),Z7241,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4052 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R (R (R Z5348 u26 26) u90 90) u117 117),Z887,Z887⟩,⟨(R Z1813 u107 107),(R Z6410 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2942 57),Z7320,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4306 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1123,Z5511,Z1123,Z1123⟩,⟨(R u57 Z2097 57),Z6750,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3233 u64 64),Z7581,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R (R Z5757 u107 107) u117 117),Z1372,Z1372⟩,⟨(R u109 Z2332 109),Z6888,(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3498⟩,⟨⟨Z646,(R (R Z5189 u84 84) u117 117),Z646,Z646⟩,⟨Z1592,Z6078,Z1592,Z1592⟩,⟨Z2629,Z7059,Z2629,Z2629⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4124 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z5380 u26 26) u90 90),Z940,Z940⟩,⟨(R Z1842 u52 52),Z6518,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7424 u28 28) u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z294,Z4404,Z294,Z294⟩,⟨(R u7 Z1149 7),(R Z5568 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,(R (R Z6783 u28 28) u80 80),Z2180,Z2180⟩,⟨Z3326,Z7614,Z3326,Z3326⟩⟩,⟨⟨Z458,(R (R Z4951 u26 26) u90 90),Z458,Z458⟩,⟨(R u76 Z1426 76),(R Z5805 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2408,Z6919,Z2408,Z2408⟩,Z3550⟩,⟨⟨(R Z700 u80 80),Z5234,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1634,Z6166,Z1634,Z1634⟩,⟨Z2651,(R Z7097 u28 28),Z2651,Z2651⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4182 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R Z5407 u26 26) u90 90),Z1044,Z1044⟩,⟨(R Z1897 u45 45),Z6642,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3033 57),Z7494,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4554 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1203,Z5616,Z1203,Z1203⟩,⟨Z2212,Z6815,Z2212,Z2212⟩,⟨Z3382,Z7708,Z3382,Z3382⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1487,Z5954,Z1487,Z1487⟩,⟨(R (R Z2477 u46 46) u64 64),Z6947,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3619⟩,⟨⟨(R u71 Z742 71),Z5296,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),Z6245,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2741,(R Z7193 u80 80),Z2741,Z2741⟩,Z3858⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4262 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1095,Z5437,Z1095,Z1095⟩,⟨(R u7 Z1995 7),Z6723,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3120 u128 128),(R Z7527 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4618 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5665,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,Z6849,Z2279,Z2279⟩,⟨Z3441,Z7778,Z3441,Z3441⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5151 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1555,Z6006,Z1555,Z1555⟩,⟨(R u121 Z2548 121),(R Z6993 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3689⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R Z6346 u80 80),Z1752,Z1752⟩,⟨(R Z2848 u56 56),(R Z7253 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4064,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),Z6426,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2947 57),Z7337,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4316,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1127,Z5519,Z1127,Z1127⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6756,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3255,(R Z7588 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4921 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,(R Z5770 u117 117),Z1377,Z1377⟩,⟨(R (R u109 Z2344 109) u125 125),Z6892,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3506⟩,⟨⟨Z657,(R (R Z5198 u26 26) u90 90),Z657,Z657⟩,⟨Z1598,Z6102,Z1598,Z1598⟩,⟨(R Z2635 u52 52),(R Z7069 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨Z35,(R Z4131 u84 84),Z35,Z35⟩,⟨Z958,(R (R (R Z5385 u26 26) u90 90) u107 107),Z958,Z958⟩,⟨(R u116 Z1852 116),(R Z6542 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4454 u117 117),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1165 71),Z5576,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,(R Z6789 u80 80),Z2187,Z2187⟩,⟨Z3339,(R Z7633 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u76 Z467 76),(R Z5017 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5812 u107 107) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u109 Z2430 109),Z6923,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3579⟩,⟨⟨(R Z704 u80 80),Z5248,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6182,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7124,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4192 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1051,Z1051⟩,⟨(R u40 (R u38 Z1928 38) 40),Z6690,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u121 Z3048 121),Z7503,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4566,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),(R Z5623 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2243,Z6821,Z2243,Z2243⟩,⟨Z3388,(R Z7733 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z531,(R (R (R Z5087 u26 26) u84 84) u90 90),Z531,Z531⟩,⟨(R Z1497 u125 125),Z5962,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6955,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3644⟩,⟨⟨(R u71 Z749 71),Z5305,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z6262,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2777 62),Z7203,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3862⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1103,Z5453,Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z6734,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3181 62),Z7535,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4660 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R Z5673 u107 107),Z1341,Z1341⟩,⟨(R u76 Z2284 76),Z6856,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3447,Z7797,Z3447,Z3447⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5156 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1562,Z6029,Z1562,Z1562⟩,⟨(R Z2582 u52 52),Z7012,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3694⟩,⟨⟨(R u65 Z843 65),(R (R Z5328 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u102 102),(R Z6362 u28 28),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2860 120),Z7275,(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,(R (R (R Z5359 u26 26) u90 90) u117 117),Z919,Z919⟩,⟨Z1822,(R Z6454 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2952 121),(R Z7400 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4336 u107 107),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u7 Z1135 7),Z5531,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2157 u46 46),(R Z6764 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7593 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4940 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,Z5778,Z1386,Z1386⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6897,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3522⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5203 u26 26) u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1605,Z6122,Z1605,Z1605⟩,⟨(R u116 Z2642 116),(R Z7074 u80 80),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4150 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R (R Z5397 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1859,(R Z6566 u28 28),Z1859,Z1859⟩,⟨(R u57 Z3019 57),(R Z7461 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4480 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),(R Z5582 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z6798,Z2198,Z2198⟩,⟨Z3353,(R Z7648 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z491 u90 90),(R Z5063 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1469 u30 30),Z5845,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 Z2441 109),(R Z6933 u80 80),(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3594⟩,⟨⟨(R u7 Z713 7),(R Z5268 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z6202,Z1659,Z1659⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7148,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3825⟩⟩,⟨⟨⟨Z87,Z4216,Z87,Z87⟩,⟨(R Z1073 u117 117),Z5421,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1977,Z6714,Z1977,Z1977⟩,⟨(R Z3069 u107 107),Z7511,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u71 Z327 71),Z4584,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1228 120),Z5636,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2248,Z6831,Z2248,Z2248⟩,⟨Z3415,(R Z7742 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z576 76),(R Z5113 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u126 Z1535 126),Z5978,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u57 Z2509 57),Z6967,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3651⟩,⟨⟨Z772,Z5312,Z772,Z772⟩,⟨(R u38 Z1713 38),(R Z6302 u80 80),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u62 Z2790 62),Z7223,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3868⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4292 u26 26) u90 90),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1108,(R Z5480 u107 107),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z6739,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3206 126),Z7561,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4680 u117 117),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1361,Z5691,Z1361,Z1361⟩,⟨(R u76 Z2288 76),Z6865,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3458,Z7827,Z3458,Z3458⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z5163 u84 84) u107 107),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1572,(R Z6042 u80 80),Z1572,Z1572⟩,⟨(R u116 Z2589 116),Z7031,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3710⟩,⟨⟨(R u65 Z851 65),(R (R Z5335 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6374,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2911 116) 120),(R (R Z7297 u28 28) u80 80),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3899⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30674 ok30674)
