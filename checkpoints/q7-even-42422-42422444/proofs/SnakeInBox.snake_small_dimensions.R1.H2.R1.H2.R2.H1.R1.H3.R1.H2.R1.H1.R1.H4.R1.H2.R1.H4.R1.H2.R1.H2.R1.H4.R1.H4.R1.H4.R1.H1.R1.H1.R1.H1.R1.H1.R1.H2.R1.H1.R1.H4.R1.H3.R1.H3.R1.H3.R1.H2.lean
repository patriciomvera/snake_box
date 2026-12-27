import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s17446 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 1117012562409193562) (lf 1106053) (lf 1106053)) (lf 1107989974287171734) (lf 131407277777095) (lf 85767678558219)) (node (node (lf 10805715085) (lf 999881590044344332) (lf 10805715085) (lf 10805715085)) (lf 5033730115) (lf 1657385143260479568) (lf 136348502523990)) (node (node (lf 10805829783) (lf 747687708163620900) (lf 10805829783) (lf 10805829783)) (lf 8707854109071898132620) (lf 14093884496544902529086) (lf 1144008871808499756)) (node (node (lf 11068532859376786292772) (lf 999907981276201030) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 121510733439131) (lf 3375437) (lf 13422592084))) (node (node (node (lf 11074183301) (lf 16442982548) (lf 11074183301) (lf 11074183301)) (lf 855787295844221098) (lf 860261) (lf 1035922479140667403)) (node (node (lf 85771907383428) (lf 6125057699778824273932) (lf 85771907383428) (lf 85771907383428)) (lf 109964384813188) (lf 2007219) (lf 136347495727115)) (node (node (lf 864779649745649808) (lf 7674638252865355120666) (lf 864779649745649808) (lf 864779649745649808)) (lf 16040714439) (lf 17248821441) (lf 1008916280176803898)) (node (lf 4228259887) (lf 1826911) (lf 3318163) (lf 126457259802724))) (node (node (node (lf 1155085) (lf 134701986791472) (lf 1155085) (lf 1155085)) (lf 12953575611) (lf 130857723248842) (lf 105558888153099)) (node (node (lf 6862900449933387776138) (lf 909828289194442764) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 128107132035269) (lf 17114800375) (lf 8043699236229295472668)) (node (node (lf 15235113123) (lf 101166479573034) (lf 15235113123) (lf 15235113123)) (lf 1008921229322158224) (lf 3522845) (lf 109964048367680)) (node (lf 4362477613) (lf 1144037465621381278) (lf 3482023) (lf 136347495612500))) (node (node (node (lf 385035) (lf 101166881923120) (lf 385035) (lf 385035)) (lf 21475369022) (lf 8523735143) (lf 1144026463994478603)) (node (node (lf 103914386186381) (lf 91270203736102) (lf 103914386186381) (lf 103914386186381)) (lf 14698504387) (lf 1007675) (lf 8486367059599694495788)) (node (node (lf 860199) (lf 8560289139485441769508) (lf 860199) (lf 860199)) (lf 8120967255) (lf 3440955) (lf 8486484164185122619456)) (node (lf 20669939748) (lf 1859779) (lf 3473789) (lf 1035947767908483158)))) (node (node (node (node (lf 1597573) (lf 1035951066443448416) (lf 1597573) (lf 1597573)) (lf 34638576115739) (lf 135805189808295) (lf 1116978478555529244)) (node (node (lf 14027071633) (lf 6493947545257412608012) (lf 14027071633) (lf 14027071633)) (lf 14161584323) (lf 974947) (lf 119853479051275)) (node (node (lf 12819095707) (lf 101166882144304) (lf 12819095707) (lf 12819095707)) (lf 5436465227) (lf 140204310388927) (lf 9150566939844758159404)) (node (node (lf 97318390292621) (lf 1071967774337515594) (lf 97318390292621) (lf 97318390292621)) (lf 122610245001371) (lf 3490125) (lf 119860189937750))) (node (node (node (lf 1237127) (lf 134701584121898) (lf 1237127) (lf 1237127)) (lf 855786745484361882) (lf 136355080093896) (lf 864793387331960843)) (node (node (lf 10470203524) (lf 7453232280287582666764) (lf 10470203524) (lf 10470203524)) (lf 1468229558850871362) (lf 1859795) (lf 1144050653250650123)) (node (node (lf 1008911880453062800) (lf 1044936278955327514) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 6510223437) (lf 3383707) (lf 918836585276473402)) (node (lf 11879702695) (lf 69825364451415) (lf 3424613) (lf 1144026463994544204))) (node (node (node (lf 95118293082253) (lf 1103509462390210586) (lf 95118293082253) (lf 95118293082253)) (lf 17114341567) (lf 130857051963562) (lf 105559827677195)) (node (node (lf 1286173) (lf 7453376395475658784780) (lf 1286173) (lf 1286173)) (lf 127557309112518) (lf 2089207) (lf 8486484144393913319452)) (node (node (lf 827429) (lf 114361558630480) (lf 827429) (lf 827429)) (lf 6107603027) (lf 3391789) (lf 8265060184905422045248)) (node (lf 864788446912544912) (lf 123710025212113) (lf 3375481) (lf 1144034160575987796))) (node (node (node (lf 1302673) (lf 1103509465611436106) (lf 1302673) (lf 1302673)) (lf 106115691389105) (lf 16040911023) (lf 123154362794068)) (node (node (lf 121506840682637) (lf 747687708029403172) (lf 121506840682637) (lf 121506840682637)) (lf 59928820162635) (lf 2105565) (lf 109962706190380)) (node (node (lf 1400875) (lf 891813892698193962) (lf 1400875) (lf 1400875)) (lf 794709) (lf 3309887) (lf 1144019866924908608)) (node (lf 12819308723) (lf 13134550210374361710628) (lf 3383707) (lf 1117015860944044118)))) (node (node (node (node (lf 1335435) (lf 9372063005305799114848) (lf 1335435) (lf 1335435)) (lf 11585104751532957909018) (lf 1908841) (lf 864785690750451723)) (node (node (lf 10403094675) (lf 7453178237092054122508) (lf 10403094675) (lf 10403094675)) (lf 15235342531) (lf 1007667) (lf 1144034160575987723)) (node (node (lf 14966841503) (lf 6272640667264605274138) (lf 14966841503) (lf 14966841503)) (lf 14027448523) (lf 1153061708849987774) (lf 1116987273641754668)) (node (node (lf 97318390243469) (lf 8560172060188781084734) (lf 97318390243469) (lf 97318390243469)) (lf 999920078253801626) (lf 3342673) (lf 136352864600150))) (node (node (node (lf 106507) (lf 134702926299198) (lf 106507) (lf 106507)) (lf 12953559213) (lf 16040960227) (lf 102260353220619)) (node (node (lf 87421711769747) (lf 7010528436916257636364) (lf 87421711769747) (lf 87421711769747)) (lf 927851487757353094) (lf 2040053) (lf 837755299309240348)) (node (node (lf 11208532131) (lf 8560226083593100328986) (lf 11208532131) (lf 11208532131)) (lf 123709085573321) (lf 3244303) (lf 1008908577555529786)) (node (lf 12819226795) (lf 140202833862875) (lf 3408231) (lf 981896875664425036))) (node (node (node (lf 112711552835717) (lf 1103478676735262756) (lf 112711552835717) (lf 112711552835717)) (lf 12819325087) (lf 892973) (lf 112155823800331)) (node (node (lf 156132597514252) (lf 8781559983183671934988) (lf 156132597514252) (lf 156132597514252)) (lf 99739700883462732043010058) (lf 141303956185273) (lf 1144000075715608604)) (node (node (lf 11074289796) (lf 8560036937906308562980) (lf 11074289796) (lf 11074289796)) (lf 119860928987282) (lf 3522861) (lf 105559827841088)) (node (lf 105564995944592) (lf 1153045214564942032) (lf 3473785) (lf 1144037459110920276))) (node (node (node (lf 1433739) (lf 738671712144752652) (lf 1433739) (lf 1433739)) (lf 106115557105825) (lf 140203773452463) (lf 126450682986507)) (node (node (lf 8117288054694580748428) (lf 101166211039270) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12249124497688531386380) (lf 2007229) (lf 918828888695078956)) (node (node (lf 102815948431523) (lf 891813893100847152) (lf 102815948431523) (lf 102815948431523)) (lf 52232909840411) (lf 3473729) (lf 981896882375311436)) (node (lf 12819308695) (lf 61029942616135) (lf 3539327) (lf 139646433263702)))) (node (node (node (node (lf 7158066364012550996100) (lf 134701583917098) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 105016045559963) (lf 8121032807) (lf 981879282806915083)) (node (node (lf 12013723795) (lf 8781343810401557757964) (lf 12013723795) (lf 12013723795)) (lf 112713432342723) (lf 13651140118577370775602) (lf 1117015860944044043)) (node (node (lf 106113677893777) (lf 7453250302382673575962) (lf 106113677893777) (lf 106113677893777)) (lf 13893198023) (lf 17249067233) (lf 864793388674187322)) (node (node (lf 8707709976289488486540) (lf 8560289157077627813956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14832853149) (lf 3440987) (lf 1117012567778066522))) (node (node (node (lf 1155211) (lf 134705744871528) (lf 1155211) (lf 1155211)) (lf 1564735) (lf 16040878283) (lf 1116994970222805003)) (node (node (lf 120407060603027) (lf 8560054939110678544396) (lf 120407060603027) (lf 120407060603027)) (lf 1035941177349128326) (lf 8121147479) (lf 109961632448540)) (node (node (lf 11476983971) (lf 999889287967916068) (lf 11476983971) (lf 11476983971)) (lf 123709085524113) (lf 3391773) (lf 9371927876426256826426)) (node (lf 16040583343) (lf 1144037465621479630) (lf 3375473) (lf 9150621000632472748108))) (node (node (node (lf 7527046280383705464964) (lf 1103478676869480486) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 17114325151) (lf 1941709) (lf 112156897542155)) (node (node (lf 103914654638235) (lf 91269532647462) (lf 103914654638235) (lf 103914654638235)) (lf 13893214411) (lf 1121531563521933496) (lf 864785692092792876)) (node (node (lf 1035923583015338118) (lf 891813892295540772) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 7986667591) (lf 3473717) (lf 981890277923536960)) (node (lf 1466531) (lf 1859683) (lf 3375485) (lf 1117019159478976596))) (node (node (node (lf 1433759) (lf 909808497985142796) (lf 1433759) (lf 1433759)) (lf 9445602264933595545776) (lf 7449944113) (lf 123154362794070)) (node (node (lf 8117414157133615890572) (lf 1071953478270435376) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 130305886871749) (lf 1153055660864929980) (lf 1008900880974118956)) (node (node (lf 12550758563) (lf 1071957878195994672) (lf 12550758563) (lf 12550758563)) (lf 12765696388194831515674) (lf 3211591) (lf 1117004871196672076)) (node (lf 855785096216887446) (lf 65428391780423) (lf 864776894657298443) (lf 1008926170010091610))))) (node (node (node (node (node (lf 1138821) (lf 1144034160576069722) (lf 1138821) (lf 1138821)) (lf 1107989973884518550) (lf 131407277777063) (lf 981870486713761803)) (node (node (lf 11879456909) (lf 1071939184082403340) (lf 11879456909) (lf 11879456909)) (lf 5033746499) (lf 1657385143260479536) (lf 136347495612427)) (node (node (lf 12819112095) (lf 792723704437407780) (lf 12819112095) (lf 12819112095)) (lf 8707854107422429315212) (lf 14093884496544902398014) (lf 94564711579692)) (node (node (lf 11068532859376786292748) (lf 1044943977549987910) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 121510733373595) (lf 3391821) (lf 126457259802708))) (node (node (node (lf 13221666949) (lf 10738630779) (lf 13221666949) (lf 13221666949)) (lf 855787295844221082) (lf 8121032805) (lf 1116987274648551468)) (node (node (lf 10470203538) (lf 8560027917512914272268) (lf 10470203538) (lf 10470203538)) (lf 112163408068740) (lf 2023651) (lf 139646433263627)) (node (node (lf 1008894837821505680) (lf 891813891624452122) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 16040845519) (lf 3318163) (lf 109963645845562)) (node (lf 3154468903) (lf 53332690034775) (lf 3514795) (lf 136352864600164))) (node (node (node (lf 1207006484530044938) (lf 16443179158) (lf 1207006484530044938) (lf 1207006484530044938)) (lf 106115691405487) (lf 130857723248810) (lf 981890277923356683)) (node (node (lf 8043492070650799079562) (lf 936849886958714892) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1044949476249747652) (lf 16712130791) (lf 981870486714220572)) (node (node (lf 1351717) (lf 101166882226224) (lf 1351717) (lf 1351717)) (lf 1008921229187940496) (lf 3309863) (lf 109964048384064)) (node (lf 532529) (lf 1144036915530023070) (lf 3359091) (lf 139646433149012))) (node (node (node (lf 1216014783430770698) (lf 122058139721822) (lf 1216014783430770698) (lf 1216014783430770698)) (lf 175926223028272) (lf 13503584176538181550126) (lf 9060401236)) (node (node (lf 121506572230797) (lf 96767761874992) (lf 121506572230797) (lf 121506572230797)) (lf 8043708269824413548682) (lf 25502367852) (lf 9150449846254446313516)) (node (node (lf 401445) (lf 828759099599880230) (lf 401445) (lf 401445)) (lf 794711) (lf 3473723) (lf 9150566950839874437184)) (node (lf 2523186) (lf 1859747) (lf 3506557) (lf 1117012562409111638)))) (node (node (node (node (lf 1204359) (lf 1117015860944076896) (lf 1204359) (lf 1204359)) (lf 34638576050203) (lf 9076870068535266394310) (lf 1116978477548142603)) (node (node (lf 14027202705) (lf 828747003226963980) (lf 14027202705) (lf 14027202705)) (lf 15235326147) (lf 974931) (lf 119856096378970)) (node (node (lf 14966579355) (lf 114361558548560) (lf 14966579355) (lf 14966579355)) (lf 6376005711) (lf 140203773386943) (lf 1008900881242652716)) (node (node (lf 103915460059301) (lf 1044949475108126800) (lf 103915460059301) (lf 103915460059301)) (lf 120410684874907) (lf 3539277) (lf 123158724870230))) (node (node (node (lf 1368199) (lf 134701986775088) (lf 1368199) (lf 1368199)) (lf 12953559227) (lf 16644907238) (lf 109963645501451)) (node (node (lf 86871553228934) (lf 8560036924712169029644) (lf 86871553228934) (lf 86871553228934)) (lf 113812943986883) (lf 1859763) (lf 774704904525938716)) (node (node (lf 2886000675) (lf 7674701303260138422298) (lf 2886000675) (lf 2886000675)) (lf 1513262256791076940) (lf 3326221) (lf 1008908577555513402)) (node (lf 12819243183) (lf 69825364451407) (lf 3457381) (lf 1008918473160179788))) (node (node (node (lf 112710479126669) (lf 134701181567012) (lf 112710479126669) (lf 112710479126669)) (lf 140200686117039) (lf 1941613) (lf 1035933474257109003)) (node (node (lf 156132597514252) (lf 8560181039900245147660) (lf 156132597514252) (lf 156132597514252)) (lf 127557309112516) (lf 2023655) (lf 9150566931048665137180)) (node (node (lf 6778363941) (lf 122058140024926) (lf 6778363941) (lf 6778363941)) (lf 6107619411) (lf 3440941) (lf 105558888316992)) (node (lf 105564995961004) (lf 141302345490641) (lf 3408249) (lf 123152013983828))) (node (node (node (lf 1433745) (lf 1103509466953613406) (lf 1433745) (lf 1433745)) (lf 106115691389089) (lf 17114718415) (lf 123151745449995)) (node (node (lf 103914386137229) (lf 792723704303190052) (lf 103914386137229) (lf 103914386137229)) (lf 44535388921869) (lf 2105533) (lf 981894681473007660)) (node (node (lf 10994466657705893576714) (lf 8560172049193664806954) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 991317) (lf 3350935) (lf 9371981922920320254016)) (node (lf 12416606375) (lf 13134568224772871192612) (lf 3408255) (lf 1144037459110920278)))) (node (node (node (node (lf 1335443) (lf 1117019159478976612) (lf 1335443) (lf 1335443)) (lf 11585104751532957843482) (lf 7047274597) (lf 918828887084204043)) (node (node (lf 12013707411) (lf 7674539165976971395084) (lf 12013707411) (lf 12013707411)) (lf 14161633475) (lf 811091) (lf 123152013983755)) (node (node (lf 106113677910173) (lf 7453232287984164061210) (lf 106113677910173) (lf 106113677910173)) (lf 14027448519) (lf 1153061708313116862) (lf 1144008871808630828)) (node (node (lf 6936768500368374268044) (lf 8560181070686570725444) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 990912328639266970) (lf 3490133) (lf 139651399532630))) (node (node (node (lf 221195) (lf 134703731605578) (lf 221195) (lf 221195)) (lf 12953559197) (lf 16040960203) (lf 981886979388424203)) (node (node (lf 102815008792731) (lf 7305676342096147333132) (lf 102815008792731) (lf 102815008792731)) (lf 8486430125394151096454) (lf 2023543) (lf 9150422815860589019164)) (node (node (lf 11476967587) (lf 8781587012478017601562) (lf 11476967587) (lf 11476967587)) (lf 123709085556937) (lf 3293455) (lf 102261292974138)) (node (lf 16040452267) (lf 140202833862863) (lf 3424615) (lf 1008918473428697164))) (node (node (node (lf 112711552966797) (lf 792723702625468452) (lf 112711552966797) (lf 112711552966797)) (lf 17114325179) (lf 7315693645) (lf 112155958018059)) (node (node (lf 19059154956) (lf 8781695091172493295628) (lf 19059154956) (lf 19059154956)) (lf 12175202411205714526218) (lf 1153058410315284712) (lf 837764094328520748)) (node (node (lf 11544076420) (lf 828759099465662500) (lf 11544076420) (lf 11544076420)) (lf 186922681647172) (lf 3375413) (lf 1035933474257272896)) (node (lf 1466419) (lf 1153045214564941984) (lf 3539321) (lf 126450683117652))) (node (node (node (lf 1695883) (lf 747678911399510028) (lf 1695883) (lf 1695883)) (lf 106115288670369) (lf 1144045712428351662) (lf 136348502523988)) (node (node (lf 8117414157133615939732) (lf 101166882127920) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12249124496039062568972) (lf 1941725) (lf 9150503889449974857772)) (node (node (lf 11611234467) (lf 909828291610361904) (lf 11611234467) (lf 11611234467)) (lf 12765696389844703002698) (lf 3506497) (lf 1008918480139583564)) (node (lf 12416508055) (lf 61029942616103) (lf 126452897726475) (lf 1117019159478976598)))) (node (node (node (node (lf 10000375941) (lf 1103475376589717516) (lf 10000375941) (lf 10000375941)) (lf 105015911276699) (lf 860263) (lf 1008900880973791243)) (node (node (lf 14161207443) (lf 765699906978791436) (lf 14161207443) (lf 14161207443)) (lf 112713432342661) (lf 2023669) (lf 1144037459110920203)) (node (node (lf 123705863938193) (lf 7674611231267590848538) (lf 123705863938193) (lf 123705863938193)) (lf 14966972619) (lf 17249067201) (lf 918844287629230138)) (node (node (lf 8707709974640019669132) (lf 8781695121958818873412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 15101305037) (lf 3473755) (lf 123158724903008))) (node (node (node (lf 1269899) (lf 127553281941608) (lf 1269899) (lf 1269899)) (lf 69823350956091) (lf 16040878251) (lf 1144016568389681163)) (node (node (lf 120409073885339) (lf 8781415867995595816972) (lf 120409073885339) (lf 120409073885339)) (lf 114912455614661) (lf 8523800679) (lf 109961632464924)) (node (node (lf 12013854883) (lf 1044925284241702948) (lf 12013854883) (lf 12013854883)) (lf 1008921229322191048) (lf 3440925) (lf 1008908577824047162)) (node (lf 1450033) (lf 1008928926708908190) (lf 3408241) (lf 9371981929517390020684))) (node (node (node (lf 7527046286980976582794) (lf 1103509463195516966) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 9371810785588751483038) (lf 1941677) (lf 112159514984524)) (node (node (lf 121506840682651) (lf 12349259924) (lf 121506840682651) (lf 121506840682651)) (lf 13758980291) (lf 1153058410180968632) (lf 864785692227010604)) (node (node (lf 3288653861) (lf 999900283352629284) (lf 3288653861) (lf 3288653861)) (lf 6510272597) (lf 3522869) (lf 105559827857472)) (node (lf 1466515) (lf 6913040483) (lf 3391869) (lf 1144040757645852756))) (node (node (node (lf 1695903) (lf 765694409420652556) (lf 1695903) (lf 1695903)) (lf 9445602264933595545760) (lf 7449747505) (lf 123151745466379)) (node (node (lf 6375596059) (lf 114361558532176) (lf 6375596059) (lf 6375596059)) (lf 8707854109071898132676) (lf 2089087) (lf 94564711563308)) (node (node (lf 6862972516324592599178) (lf 891817192172601406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 104576584825607806998102042) (lf 3227975) (lf 13422477396)) (node (lf 1107989974287270054) (lf 61029808136231) (lf 918820090991050763) (lf 8486511200076538052698))))) (node (node (node (node (node (lf 1204357) (lf 9371981937213971415130) (lf 1204357) (lf 1204357)) (lf 16711688377) (lf 127008828350631) (lf 1008892084880637963)) (node (node (lf 14026940557) (lf 6125012663782550487052) (lf 14026940557) (lf 14026940557)) (lf 13356277955) (lf 1657384043480219696) (lf 139646433148939)) (node (node (lf 14966595743) (lf 792724803949035558) (lf 14966595743) (lf 14966595743)) (lf 8707854109071898083468) (lf 141304358887647) (lf 1116987273641639980)) (node (node (lf 11068532857727317475340) (lf 1071965575314260038) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 122610245066955) (lf 3440973) (lf 136352864600148))) (node (node (node (lf 13221798021) (lf 134701181468708) (lf 13221798021) (lf 13221798021)) (lf 855787295844155546) (lf 991337) (lf 1116987273641295883)) (node (node (lf 10000416900) (lf 6272640659568023879692) (lf 10000416900) (lf 10000416900)) (lf 112163609419908) (lf 2023635) (lf 1117019159478976523)) (node (node (lf 1008911880453079196) (lf 909828290133966874) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 8781650092566125297862) (lf 3449251) (lf 1035937877941076026)) (node (lf 7449468971) (lf 69825498701915) (lf 3375461) (lf 1117019164847833190))) (node (node (node (lf 86321394720901) (lf 765696607303057434) (lf 86321394720901) (lf 86321394720901)) (lf 106115691405471) (lf 130857723052202) (lf 981890281211904064)) (node (node (lf 8043618172539944263818) (lf 1071957875780075532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 114362699792580) (lf 2040055) (lf 85768618557468)) (node (node (lf 368677) (lf 108864000491590) (lf 368677) (lf 368677)) (lf 1728595) (lf 3195179) (lf 981894682815184960)) (node (lf 106114751783085) (lf 1843297) (lf 3424627) (lf 119853479051348))) (node (node (node (lf 1187979) (lf 1103509464806129726) (lf 1187979) (lf 1187979)) (lf 175926223028272) (lf 17114718439) (lf 5772050443)) (node (node (lf 103914654638229) (lf 127554087452776) (lf 103914654638229) (lf 103914654638229)) (lf 1679437) (lf 2105589) (lf 9371810775139363586092)) (node (node (lf 860197) (lf 8560081975002093977638) (lf 860197) (lf 860197)) (lf 991319) (lf 3506491) (lf 1008911876358930496)) (node (lf 20669939748) (lf 13134568226422340206660) (lf 3539325) (lf 123152013983830)))) (node (node (node (node (lf 1335431) (lf 1144037459110953056) (lf 1335431) (lf 1335431)) (lf 32439015923739) (lf 9076870068535266394278) (lf 1144000075715018763)) (node (node (lf 936845490254913676) (lf 7010456379322219577356) (lf 936845490254913676) (lf 936845490254913676)) (lf 13624729795) (lf 974899) (lf 1035947767908483083)) (node (node (lf 12819095703) (lf 765699907918315546) (lf 12819095703) (lf 12819095703)) (lf 7449747535) (lf 1153061708850118878) (lf 9150593961442522431532)) (node (node (lf 95119232770189) (lf 1044957171689521246) (lf 95119232770189) (lf 95119232770189)) (lf 999920078253867210) (lf 3178833) (lf 13422592086))) (node (node (node (lf 1630343) (lf 96766956363824) (lf 1630343) (lf 1630343)) (lf 12685107373) (lf 15638249672) (lf 918836583665713163)) (node (node (lf 1269787) (lf 8781397853597086302220) (lf 1269787) (lf 1269787)) (lf 127007083520195) (lf 1728691) (lf 900822190524940316)) (node (node (lf 6644097059) (lf 8560172040397571784730) (lf 6644097059) (lf 6644097059)) (lf 114912858317001) (lf 3162383) (lf 102261292957754)) (node (lf 16040468655) (lf 69825364418639) (lf 3506533) (lf 112156897624140))) (node (node (node (lf 95118293049477) (lf 16443179168) (lf 95118293049477) (lf 95118293049477)) (lf 140200686117023) (lf 893029) (lf 1116998268757737483)) (node (node (lf 19059154970) (lf 8781541968785162420236) (lf 19059154970) (lf 19059154970)) (lf 1663051) (lf 2039929) (lf 1008892085149630492)) (node (node (lf 94569074278532) (lf 6494001601647080685604) (lf 94569074278532) (lf 94569074278532)) (lf 14698569923) (lf 3457325) (lf 981890277923520576)) (node (lf 97318457409680) (lf 123710025113761) (lf 3424633) (lf 1035951066443415636))) (node (node (node (lf 1695889) (lf 82473305341964) (lf 1695889) (lf 1695889)) (lf 106115691323553) (lf 17114718383) (lf 123154631229524)) (node (node (lf 121506572181645) (lf 1044925283436396580) (lf 121506572181645) (lf 121506572181645)) (lf 44535388872717) (lf 2007277) (lf 109962706321452)) (node (node (lf 102816082665643) (lf 7674755355251759988778) (lf 102816082665643) (lf 102816082665643)) (lf 991329) (lf 3408193) (lf 112163608494156)) (node (lf 12416606359) (lf 13134568226422339960868) (lf 3441023) (lf 126450683117654)))) (node (node (node (node (lf 1597587) (lf 1144040757645852772) (lf 1597587) (lf 1597587)) (lf 11585104749883086422042) (lf 66527500755045) (lf 94563637493771)) (node (node (lf 14161191059) (lf 8191048000041778364428) (lf 14161191059) (lf 14161191059)) (lf 15235375299) (lf 811059) (lf 1035951066443415563)) (node (node (lf 123705863954589) (lf 6494019610548032061466) (lf 123705863954589) (lf 123705863954589)) (lf 14966989007) (lf 1148553160883421374) (lf 9150620983040286703660)) (node (node (lf 8707709976289488486564) (lf 8560199085085080240196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101305051) (lf 3359067) (lf 119860190019674))) (node (node (node (lf 352267) (lf 134704134258768) (lf 352267) (lf 352267)) (lf 12684992669) (lf 16040960171) (lf 102261292744715)) (node (node (lf 120407194837147) (lf 7453250294686092181516) (lf 120407194837147) (lf 120407194837147)) (lf 1035937878814244998) (lf 8523817079) (lf 8043645193033766928412)) (node (node (lf 12013838499) (lf 747687708834709540) (lf 12013838499) (lf 12013838499)) (lf 114912724066449) (lf 3326223) (lf 981886980059775034)) (node (lf 12819226791) (lf 140202833862815) (lf 3457383) (lf 1117004865827799116))) (node (node (node (lf 6346382602072256233604) (lf 134702523777060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 140200551866527) (lf 7315693613) (lf 981896874993221643)) (node (node (lf 88521223397525) (lf 10738647188) (lf 88521223397525) (lf 88521223397525)) (lf 12175256455500754599946) (lf 9445854497302812360888) (lf 8043618180232095678508)) (node (node (lf 1324114368627269666) (lf 7453277329477995986980) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 5839151175) (lf 3391797) (lf 1116998268757901376)) (node (lf 483379) (lf 9445746397716005126304) (lf 3187075) (lf 136347495727188))) (node (node (node (lf 1433735) (lf 765693309909024780) (lf 1433735) (lf 1433735)) (lf 141300197695649) (lf 7449976913) (lf 136347495596043)) (node (node (lf 8117414157133615939724) (lf 855780696156258352) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 114912724082885) (lf 1941693) (lf 9371864818334892130348)) (node (node (lf 12550774955) (lf 999900284157935664) (lf 12550774955) (lf 12550774955)) (lf 12765696389844703002650) (lf 3522881) (lf 112163608625228)) (node (lf 16577405079) (lf 57731273252903) (lf 774704900767711243) (lf 1144040757645852758)))) (node (node (node (node (lf 11074117765) (lf 909804098797781004) (lf 11074117765) (lf 11074117765)) (lf 105015911211163) (lf 8121032807) (lf 94567060504620)) (node (node (lf 12013756563) (lf 101165808320524) (lf 12013756563) (lf 12013756563)) (lf 112163609419970) (lf 2007267) (lf 126450683117579)) (node (node (lf 123708011454621) (lf 828759098794573850) (lf 123708011454621) (lf 123708011454621)) (lf 16040714443) (lf 17249018081) (lf 109963645714490)) (node (lf 8707709976289488437388) (lf 15101304989) (lf 3490139) (lf 1035951073020133472))) (node (node (node (lf 1400971) (lf 134706147524718) (lf 1400971) (lf 1400971)) (lf 69823350956063) (lf 16040681643) (lf 918839882200645643)) (node (node (lf 120409073901723) (lf 828759097855049740) (lf 120409073901723) (lf 120409073901723)) (lf 128106595147973) (lf 8523800663) (lf 109961632579612)) (node (node (lf 15235080355) (lf 792724804620124198) (lf 15235080355) (lf 15235080355)) (lf 941365585509941392) (lf 3473693) (lf 1035930175722520634)) (node (lf 4362477613) (lf 1144037465621479582) (lf 3441009) (lf 123151745466452))) (node (node (node (lf 7527046286980775231620) (lf 909820591472197674) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1581121) (lf 15906480301) (lf 1035940071326973963)) (node (node (lf 86322065875085) (lf 909811797056897050) (lf 86322065875085) (lf 86322065875085)) (lf 14698520779) (lf 1040507) (lf 8043645201829859950636)) (node (node (lf 319525) (lf 1044936279626416164) (lf 319525) (lf 319525)) (lf 8120885333) (lf 3359035) (lf 8265123235300205346880)) (node (lf 12550824099) (lf 1892579) (lf 3416479) (lf 1144050653250650196))) (node (node (node (lf 1695919) (lf 855766401968226316) (lf 1695919) (lf 1695919)) (lf 9445602264933595480224) (lf 7315529777) (lf 6711590923)) (node (node (lf 6375858207) (lf 127555698065512) (lf 6375858207) (lf 6375858207)) (lf 8117504253868195217548) (lf 69826438225983) (lf 1035922479140995116)) (node (node (lf 1417261) (lf 891820490707484740) (lf 1417261) (lf 1417261)) (lf 122610379350227) (lf 3293511) (lf 119860189937748)) (node (lf 1107989974287270038) (lf 108203214782563847118798886) (lf 85770967351324) (lf 9150593986731289870426))))) (node (node (node (node (node (lf 1335429) (lf 9372063002007264231514) (lf 1335429) (lf 1335429)) (lf 16644571321) (lf 131407143297191) (lf 1035913683047514123)) (node (node (lf 11879587985) (lf 6272586616372495335436) (lf 11879587985) (lf 11879587985)) (lf 13624713411) (lf 1007735) (lf 1008926169741606923)) (node (node (lf 10671579287) (lf 101166211055654) (lf 10671579287) (lf 10671579287)) (lf 1695823) (lf 141304358887615) (lf 981879283478380588)) (node (node (lf 11068532859376786243596) (lf 999910180299456586) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 122610245066907) (lf 3457357) (lf 139651399532628))) (node (node (node (lf 882795696851353733) (lf 134701315686438) (lf 882795696851353733) (lf 882795696851353733)) (lf 846779546229620890) (lf 136904835915977) (lf 1144008871808172043)) (node (node (lf 85771907383428) (lf 7305658327697637818380) (lf 85771907383428) (lf 85771907383428)) (lf 1468220762757849154) (lf 2023603) (lf 1144040757645852683)) (node (node (lf 1008911880453079184) (lf 936849887898239002) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 1712209) (lf 3482023) (lf 1117002671233892410)) (node (lf 11879702699) (lf 69825498701911) (lf 3391845) (lf 112156897607756))) (node (node (node (lf 112709673787525) (lf 909811795379175450) (lf 112709673787525) (lf 112709673787525)) (lf 140200686117051) (lf 129757540335786) (lf 1008911876090232843)) (node (node (lf 8043618172539877081226) (lf 7453340366678639755276) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 1044949476249747652) (lf 17114783975) (lf 981870487385358364)) (node (node (lf 6778363941) (lf 111063023747146) (lf 6778363941) (lf 6778363941)) (lf 5839167571) (lf 3375405) (lf 109964048498752)) (node (lf 106114751766673) (lf 6510338129) (lf 3252619) (lf 1117012562409111636))) (node (node (node (lf 1187975) (lf 1103509465208782916) (lf 1187975) (lf 1187975)) (lf 21475369008) (lf 16040911055) (lf 119852807913483)) (node (node (lf 103914654638221) (lf 130852622336110) (lf 103914654638221) (lf 103914654638221)) (lf 44535388921925) (lf 2105581) (lf 918844286689706028)) (node (node (lf 860209) (lf 1044936279760633894) (lf 860209) (lf 860209)) (lf 8120967253) (lf 3522875) (lf 1035933474257403968)) (node (lf 2523172) (lf 13134568226422340206628) (lf 3359103) (lf 1035951066443415638)))) (node (node (node (node (lf 1204363) (lf 9371981940512506298464) (lf 1204363) (lf 1204363)) (lf 11585104751532957909034) (lf 9076870067985174806694) (lf 837764092583575563)) (node (node (lf 10134659219) (lf 7305604284502109274124) (lf 10134659219) (lf 10134659219)) (lf 14161600707) (lf 1007715) (lf 1117012562409111563)) (node (node (lf 14966579351) (lf 7453223280784909303834) (lf 14966579351) (lf 14966579351)) (lf 5302214727) (lf 1153061708850118846) (lf 1035922479141126188)) (node (node (lf 130303739125901) (lf 1071978769453793374) (lf 130303739125901) (lf 130303739125901)) (lf 999920078253867162) (lf 3211601) (lf 126457259802710))) (node (node (node (lf 1138699) (lf 16443179156) (lf 1138699) (lf 1138699)) (lf 12685107357) (lf 16644907208) (lf 102260219002891)) (node (node (lf 50031738724379) (lf 828755799320117260) (lf 50031738724379) (lf 50031738724379)) (lf 127007486189767) (lf 1108019663920054450) (lf 8043618171436002656284)) (node (node (lf 3422904355) (lf 7674755346455666966554) (lf 3422904355) (lf 3422904355)) (lf 123709085573325) (lf 3211535) (lf 1035930175722389562)) (node (lf 11745452199) (lf 123710025195727) (lf 3539301) (lf 1144026463994560588))) (node (node (node (lf 112710479093893) (lf 1103473179177041956) (lf 112710479093893) (lf 112710479093893)) (lf 12819325103) (lf 893005) (lf 1144019866924613643)) (node (node (lf 156132597514252) (lf 8560199054298754662412) (lf 156132597514252) (lf 156132597514252)) (lf 50033081294923) (lf 206716307161192) (lf 1116978477548732444)) (node (node (lf 11544076450) (lf 828753601907441700) (lf 11544076450) (lf 11544076450)) (lf 14698569875) (lf 3506477) (lf 1008911876090396736)) (node (lf 105564995960976) (lf 123709890896033) (lf 3449251) (lf 1117015860944044116))) (node (node (node (lf 1302667) (lf 87970863480844) (lf 1302667) (lf 1302667)) (lf 106115557171361) (lf 140203773452495) (lf 6711574539)) (node (node (lf 6936696433977169445004) (lf 792724803814817830) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12249124497688531386436) (lf 2007261) (lf 1035937877001551916)) (node (node (lf 11745468587) (lf 882806693846089776) (lf 11745468587) (lf 11745468587)) (lf 1794139) (lf 3440961) (lf 112163608510540)) (node (lf 12819308711) (lf 1892455) (lf 3473791) (lf 136347495727190)))) (node (node (node (node (lf 1597603) (lf 1144050653250650212) (lf 1597603) (lf 1597603)) (lf 105016045559979) (lf 7047274597) (lf 94563771711499)) (node (node (lf 10403111059) (lf 8559982881516640485388) (lf 10403111059) (lf 10403111059)) (lf 55531042086981) (lf 679987) (lf 1117015861950873696)) (node (node (lf 123708011454623) (lf 828755800259641370) (lf 123708011454623) (lf 123708011454623)) (lf 16040730831) (lf 17249067257) (lf 9372062976718496792620)) (node (node (lf 8707655931444491223180) (lf 8560226106682844512324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14832853197) (lf 3391835) (lf 1035947774485250138))) (node (node (node (lf 614411) (lf 134705073782878) (lf 614411) (lf 614411)) (lf 864795044787617948) (lf 15906463915) (lf 1035930175722176523)) (node (node (lf 102814874558611) (lf 8191120057635816423436) (lf 102814874558611) (lf 102814874558611)) (lf 1035941177416278150) (lf 8121147495) (lf 918844285615964188)) (node (node (lf 15235063971) (lf 792723705108496420) (lf 15235063971) (lf 15235063971)) (lf 123709085556881) (lf 3375389) (lf 9150566947541339553850)) (node (lf 16040452263) (lf 140202699612319) (lf 3309935) (lf 1144026463994675276))) (node (node (node (lf 7526974222789667537028) (lf 1103509463061299236) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 17114325167) (lf 7315497005) (lf 1008918473160097803)) (node (node (lf 88521223397517) (lf 90170021019684) (lf 88521223397517) (lf 88521223397517)) (lf 120410416455883) (lf 1153058410315284664) (lf 837764095402262572)) (node (node (lf 11745419427) (lf 8560081973902582349860) (lf 11745419427) (lf 11745419427)) (lf 6376054855) (lf 3424565) (lf 1144019866924777536)) (node (lf 1532083) (lf 1153045214430625952) (lf 3219847) (lf 139646433263700))) (node (node (node (lf 1695879) (lf 101165003014156) (lf 1695879) (lf 1695879)) (lf 141300197630113) (lf 7449976881) (lf 139646433132555)) (node (node (lf 8117414155484147122316) (lf 936845489449074736) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 114912724082829) (lf 1810621) (lf 94563772039212)) (node (node (lf 12550791339) (lf 1044936280431722544) (lf 12550791339) (lf 12550791339)) (lf 12765696389844702937114) (lf 3547567) (lf 1035940077903855692)) (node (lf 12819259559) (lf 56631493189671) (lf 837755296490422283) (lf 1144050653250650198)))) (node (node (node (node (lf 13221601413) (lf 16442900628) (lf 13221601413) (lf 13221601413)) (lf 102816351084699) (lf 8121032805) (lf 94564711235595)) (node (node (lf 14161240211) (lf 909815095054909452) (lf 14161240211) (lf 14161240211)) (lf 918844288368394372) (lf 2007251) (lf 136348502524004)) (node (node (lf 123708011454609) (lf 7453277323980437848090) (lf 123708011454609) (lf 123708011454609)) (lf 14966972615) (lf 17249018049) (lf 109963645730874)) (node (lf 3288719399) (lf 14832738461) (lf 3539291) (lf 1117015866312949856))) (node (node (node (lf 1663115) (lf 134701181485092) (lf 1663115) (lf 1663115)) (lf 11732417495893935505438) (lf 15235375275) (lf 105558753935371)) (node (node (lf 120409073868947) (lf 891813890684928012) (lf 120409073868947) (lf 120409073868947)) (lf 128107132035271) (lf 7986798679) (lf 1035937875927810076)) (node (node (lf 12013887651) (lf 101166211137574) (lf 12013887651) (lf 12013887651)) (lf 1008921229322190992) (lf 3490077) (lf 1144016568390025274)) (node (lf 401453) (lf 9371954918371161129118) (lf 3457393) (lf 6711590996))) (node (node (node (lf 253963) (lf 134702523875376) (lf 253963) (lf 253963)) (lf 175926223028272) (lf 1957999) (lf 1117004865827602443)) (node (node (lf 103914386186389) (lf 90170692108324) (lf 103914386186389) (lf 103914386186389)) (lf 14698537163) (lf 1007707) (lf 864785693166534700)) (node (node (lf 401447) (lf 1071957877390688292) (lf 401447) (lf 401447)) (lf 712789) (lf 3391803) (lf 981890278594658368)) (node (lf 12550824083) (lf 15504007331) (lf 3441021) (lf 119853479051350))) (node (node (node (lf 7600842271574581133446) (lf 909809597496770572) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 9445602263833815416992) (lf 7047094321) (lf 126450683002891)) (node (node (lf 10805829787) (lf 1071971070456479824) (lf 10805829787) (lf 10805829787)) (lf 8707800064226900869260) (lf 14093884496544902529118) (lf 1116987273641623596)) (node (node (lf 11068262641749675245580) (lf 909835988728627270) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 122610379350171) (lf 3195211) (lf 123158724870228)) (node (lf 1107986675349635222) (lf 131407277777123) (lf 85767544340491) (lf 1035947767908565082))))))
set_option maxRecDepth 524288 in
private def p17446 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcc01a822f042618da540ca81150a181a540ca750a7a15042c38a810d1a137c2714a85806600dc1cc839f0ce21a3432e8a6f14ee2a0e2c3859a950329dc1cb865c94ff075410a4a7d889629ec53b84590cb929de01b803114ed29ee34e858b0aa2112c018803508b6188453cc147030929de19482f094eb00cc01880ce94e700cc018822f14e3033c3034a6f86920de2536c039010201fa535c005029927861cf89e1046601fc01c80f494d30e5c1c94a67803e015a532c02102a1298e1ee844091a30e7407c48c991a20fec46440c1820e025c0604a61870e268252fc09101fe0354060404385da010a062c0c1018a027c1c64a5d81160732520c3e3148128ae1b783ba85230c541e0428f9456048213bc291051e12ba138c27704e213e252dc08b039d296622c844694af11ac2864a5584b608bc5284a5384da06ac5094a5183ae089a122c24500fd293e0d581111469273608889cc949b11cc525c3dd088d292614582a0939f0c8c4e74a47863e0ae24e6c1b91399291618f82b694430c7c15849cf8a1626924e1c0130149083e0ea820e919f23241fa88ce9383100415c49a5837211ca142c2850571267e006814c832f116c0ca4193832e13d40c945e9889a160a2f2c1b90a0e096a2f1c45909f1177622d81988a5b15d4130428b85160a2425740fb81f614b22edc517138114a629484fe8bab16242f04201811e02aa0fcc1f9094e08022e7c0091385171e26e85c68b8b13744d245c18962273a2dbc02102990dee26f837a86ef137c1bb437389be0dca021c03100850b4e01b82d285a300dc16845b58652267a16ac03705a913fe26e84fe841f1384107437989be0de21bac4df06e90856270821484271384109421189c20842280c4dd0a0116ce2e785c48b53173c2d945a38b9e16a22c1c5dd0bb515de2ee85828a9317742a445398bba14e2296c5d50a5915d62bb85748acf15dc2b3455b8aee156a2a8c5770aa115062bb85408b3b168c2ce45938b46164a2c4c5a30b1114fe2d1853e8b5717042da45878b82161a2c8c5c10b5512662f484988ad715ac2c845a18b4216da271c5e509c517862f184e28bb7176c27145df8bc2138a2e1c5df09c512662e18498938b137c510450389ba140a2dcc03d0b71136e25884da936312c44e242e3807e0b8a02ec03900b9016601c805882b300ac0ac417b807a05ea269c03d13610ace25884d2805b00b415940578072015a02ac03900a9016e01c805a815700a405544d58962135226cc4b109b1135e25884d6934300ec4d040c38076030a060c03b01810ade01682b69487146427c4a4187c200622a6c55901e317042a640ef81e213dc07742b9805a0ae24ecc9d9078115a62d08568947f066c51ec083039d28ee00a82a2947300ec0858a34946f01a403683c2946b022c18a807e8baf01fc00780aa8aff175c2bf4a33807a069c03f4a31810600ac0d4807e945f01b403e81cc8a6b01b40e740638a6a018a516c06900f20732104c209136514b62968062945701e40e74a29805202ac08681fa944f00a408780aa944b00740c681330299072604181c8944709a41014a2186960e8c1ba4a1f8746203250ec1090356096a50ac0791429286e04880f8943306f41334a178bd6157e2ee855e942b01a40e74a13810e073a295c5910ad614aa508c0210149283e2e6856e941b133c505c4e30b9617742ed4a09896a133a503c5eb0b2f17742cb4a058386097a2e6c5cf0b9914ce2998062940707540f14503897a0e9c2814a0183aa07822a2c415135d14be18b807e82d705ac031852f0a8915762f4855c9367126427189b30b85171e29485028b4b268c2d245238932148c2d245318a62018a2bdc5c70af5150e01f831100fd14be2eb852e818b00ec06245238bd2170a0a9c5230a85053e0a7800702a5031e01d8097018d16fe24185278a4e16fa15ac02d050a0ad22f3c5010a53179c29485d98bb2138a4ffc03b018d269625a89a493fb01ec12d49f193e2157209dc13b027a12ba4f0c233073e27824fdc5cb0aab17742aa49f98376097a4fbc07d078127d626284b10a3e081426b49f3838626ea2abc4dd0a0514962ab82610a4a15ba4f8c5e90aa527be0f189d389c6274c2ab45c58b8a12622cac5950bd214da4f6c4c10a1d27ae2ce85a30ac927a62f4859493cf04741eb453b8a7627962e7855693c70e7c025811b01e9278608c804b01e9277e11984f88b7306c40bd434389ba13fc24085e70bd216e219dc33b00da0d0a1e5c28d07951ee6209841f0f71136e28e84da93bb08b411349db846213e24ecc06d00f6048a158c02d056101de03980770031275e1f689d589c616a44e9c5cf0bbd04d609a8137095d274626083b8939f00b426984c305712736191807e939702541a849c987360c024e3c1050775271626184d893870054053412987360c12092c12900d204924e0c4b10982135a4dfc08704e6073a4dec1ad08e50f2e01f831905c50ef61e583c909f10aee189802d05760a1415943b9877a01ec1dc49bb89c6097c2ed85dd0ad926e61cf823509f126de1cf84f8936b0dcc2718595136717a42ec49b1827205ea4d7c4cf07ce172c2d3c5dd0b4d26b60c089ab89c615342e085e09353025404f80f2934f0cc419c807e934b133c28085c9134717a42f349a1813e030a4cfc44f05dd26760e084510301) (ReplayFast.packedGroup 6 0xd9c1ae8678968f0e7c07c4b45894a12b410140e781ce13e25a1c44d09c5267e000899e9683156c0f34b3f899e2cf64fd81e287db079c57083ec967713041594b3988ca143a59bc0bb03ae088a0aac48d03c5054e0a98154966b15540f34b33896a13fa598c2dd08812cbe22e805306091a7e311814b0d3d2cb62aa81e09657052450044d5898a081426a4b298ada2c9e0e18266964b1a9c591cae103c12c860af88ea963f00ac0148900963b26041fd898e9637118427f4b1984be2c5e2ba85f0893308d424c4b1580ea019c0e74b13828a052430e4b11873213e2587c15f02ba254a586c15f12e12c2e000800d02a12c260eb822d04452c1e190802c960b13242874387870e27fa02cc05500b226de11789b696070a542574b0180ce0194143802300312bfe01182a295fb047c19b83d491a308d407a88d1012227fa2f9c22b0be5175e01485d695f700ac0ac801100fd16562ca80ce95f308ac27c4af7898e14324edc52113b52bd6262842d0565079624a81e495e70e741ea4ad38992092456944858b761212578c2dd060516b62c485ac8b6b17542da4aef846a117402981989477001451d418788aa051c0de818680bb007c02e4a4b807e00f45254aed84f206ec24145bd8b4616f2575c4c309ab147c26a49b387b626ca574c33307ad003e01c800f000600ec05280f695cf0e7c1804add872a2b72572c55514052b8e01c803d1592064a570c5910ab12b66119803900762b62152c2a509c5274e4e98a0095bf172c2aa8a0095bb00fc01d83b107212b6e21284ce95b30e7408e80f495af10841f34ad58072003c001803b014a03ba569c51b0a212b462ef852709012b3e01c8003007a00440a8819a8b7f16fc2ef4acd8bbe16441f24acb833201c403281ce9593000c00881508cb7113c226865a958f13842c149ef83aa27ba562c5a70b06123c1f34ac3835e04e40ac41a983522af2560c01f00b12afe09f8141095d2af6098815895770f0455bc069067d2ac6045833e954712ec2804a8d810e2a16081807e94fb021c527c10500fd0ade19082b6940f069c0e646a7889a0862352c1c113751a7624185270ba11a5650383748d1b00f40d8807e8cff11642214671813a27fa325c025003118de28c850c8c430c645584607847205a411041d1810601620e5c1d100d6072a2b7c9e50add17ce12081d7044112661cf805301f109fe13f8a4f07ad08661ed83e681530f6c24c40a3815200140514215843214fc01882150c0e00cc068421984321a9c26e8a7c842b0854310844b04321a9c26e85e0842b08542f9868c8c431a7433f86a5089a086435386210d2a0e7428e84b109ba13e42ef80f11519188634e80370066086435382150d1a2a644f484dd089a176210ac69d089a19fc3528399042a12c433884f90a3e192c10c86a709ba00cc01a86210c6e29ee11d865d89c6159c10946218cfe1a941cc8215096219c427c869d089a147c32582190d4e137401880350bbe18840788a848c4302ec33f86a507320854258867109f2147434a865d006600c401a8abb0ac705d44434215806600d411a822f0c4218dc0ea82150ac603c42288a8c8cbb0e6433f86a5096208643538033006a19c427c851f0cba192c07b80bb0c6e281611d82130abe15b4502467194f6112c01b803108b219c434e465d873219fc35282190d4e00cc01a851d0a3e1a543258abd0c42014c32e844f14ee16042ae8ab701762a8a55ec67f0d4a147c32582190d4e13744d5c031006a11440e089ab03052aee1cc80dd156f08640198037006a2adc16e845907260e4448c84a9088206cc55cc32308e52ade10c86a709ba00dc018865d156b113c19485d505e12ace042833e95630a3401642a58a82034214ec29d00120a92557c5df0a4e1212556c08500b12aae2c985e0955313742c146718cba19c4553c29705e52a961d4837a954718dc550c23b04252a7e018803514e119fe338835d0cfd15862b089e514052a760ba89dc9537047413d4a95872e2a5254cc3a506ed2a5e24b8214951306c412d4a738652113c17845f38b3a2a2210cc2190a321a5433f835b0ce1086653986950be61a341ca82188be7137c2f9859d14fb29f42f04a93845a13e2548c11b022a01fa546c031006a08cc11a864b150b1884538c1c1030517ce5398695151a2a24346821987622a4c32e821907220e3424f84a5095214442868109037229cc34a85f3005e00dc018803508d601fc5388435116a021453683d494e308e4227844709f2085c31b84e114e10866549865d089e19c4539869507622a5c288850d0472117c219843d04321a9425884f914e200cc01a84e115222112538c03300621784271853f0ace2a145384219889e08642dd84250902206619383d0843308e401980350abe160c1098819108a18dc10c84f8952f130433f835d0d492a4e539869507622a4c54ac2dd07192a4e16e8a730d2a0ec42f9802f0722129428881090a1a06e424f845908d613e403f8219066e031408d83d49523086431b4a89806600dc5444a8d806600dc1ca8a890d1929ce53e8a729517157429b4a8182ea110a53ec44d0d3929ce53e8a81151a18dc5458031006a29cc116853d0c4203c40a28184951b1384019803515192a3e2708a8d8bb207542ae8214951713e4258867106ce1a92544ca6f0ce12a1e0ba8220950b)) (q (ReplayFast.packedGroup 6 0x1e7a5ebc31b063a144a5eac22f1796088c08180f297a7088c112803d03b9271e19189c697a30d943c541dd83ba077c00c4bcf945e09f25e6c24704f52f2e07980f70102049a5e4c303010a0d025e3c4e70a1d2f161108bc3887612ba5e0c51b048e14425dfc11904f92ef62308342963308e458c8500974309040eb8ba0977705140f04bb98d3a28225dbc0bb176b075c1298222971f075c1298220965b160c2b682668a27145c5c744a78456144c28d84a6935f26bc2e5849516592c8e2468b229767006c02a4bb188a617825d7cae104312dee1d28b7a87bf0f7c2574bad87520e943f44bab896e12e43fa4ba9895608825d3c1d7049e08825d2c4b103ae2e8e26284ae974302ac101422983ae08a22d0c5a10af92e7e1d487e495570a5c55544a7848e129a5cec3a709fd15161ed84b70a8927e611c89f896db2db43e54b9b95c2079a5ccc57514312e5e1ae878a972b01e40904b938ade079a5c8c04101a52e3e260850c8b5b0bcc2d683ea882b12dc20a4b0385262c0a5a0cb4109c52e3624f84f8971708ac0eb824104452e2618883d084c715042ba822d13ba08840568239019e098c02081bb03312e1e0a48218882b10542674b8584a61324288452d8a5a17c2528c0c314a1129e25385109707075c1288220970312d425d881296ff0c441a04b7d8986103a5bdc3a70fbd2de628b8a9e96ef06c4084825a96eb005400480a4866b0cd403f4b718962147427c4b6d86c21efa5b5c4e113dd27ee50189fb14112da6263840e8b9b17342f64b6783fa2d9608380970185144e12385129577137455d41558b06170c2e589e502aa133a5b1c3db082611345664aab95560d4a58dc4bb16352d86351848311ff056c1fe447d93ca079a23bc47d08ee23fa5a6cb350b951f9e1d487e6969315bc1334a0f84ce283c2674b3b80120542597c0ff04f9144e28d851294ff01e409349f194fe27c45004b25881e103421382b0897f0ccc1e840a9897e02a2578c025060920f619a883785360c122e6c5cd141120c641b883109fa20f256bc46115452aee2c185cb14112a960d381ce8a2710f42894a9f89821442546c36706b61e4253bca170a0129862098b2491a30e7446849ed804a0a8a18ac3151575279e2268ad692ab116c5a44879872e2bc243ac1ab151921761a58aa48b0b0e642c242d186120b42423c10b169921161cf8b2e903b06b44df46a7820202aa351c4130d4d19ae28d8b60870f042c1c3461b8a2e2cea2eac10b14c1162e28b89ec89a706bc269458581760e422a8c033006a29fa1bbc32305e306cc03f418582ba057c4aa418396c6112c01b8031006a116c17884df03061864344866702960a5c0c2855105e5060e0c182f1108a138426e845b06ee2d8c17284f509ce00dc01880350712175442e881d0cd6016c2c280810106087413e45518aa2162a2eacb63089602ec423858514ee186a178c44b0baa060c1bb8b6309e6139c2258037006229dc178861b064e279c335c44b09ce13cc5b1818306ee00c401b8a770c360bc4193845b05ca028c1eb811f10e90dde5b1844b006e00c443c845b06ee138c2ef85510b0e2a7c1798b710cd50dde2258b6310f20ddc22d8b6b0c3600dc01884dd09be2da41798b650d460a5c33b4b6587622d9c5b24b698b16161c2a88b6d153e2da25b5ca770b1615042a88a75153e17d21bbc45b10f22d8c225803700620ddc54f866b16d6177c2c382f316e30a5c30a4b6b8896137c27088450c3202ec5b5437787422d8c2258033006e00c42a3854f0aa203c44f4858909c62dcc1bb8a7705e6137430d8845108e1a245b3c2970ccd211e1d880bb0c7521160198037006a211c21b884490f30e845b1844b006600dc22d8b750a8e153c07889e90b120ddc53b86430c360ec432784dd0bbd060e43c81828b0b162c2c3855116e1060e5b184f309ce112c01b80310306161440c82f08b0b116c273844b006e00d42c2858b0b0e17342a88b750bbe2db454f8b670a1a10cc21a885c96eb00c401a861112db29e4324418388b62d8c17284e7089600c401a861b065229dc2c2858b0b0e17342a88b6d12da060c2864b6f89ba137c348496d886a00dc0188035086611ac4b68ab31169060e5b38183030a07040a5864890f32d8c22588790c3629dc2c585870aa22dba5b6c5df09ba2db25b8c45b16e12dce27085de96e3112c2ef84e116d52dbe27a84e70896177c26e84e108b62dac5b682470a26144421a84a7894e08825b6c031006a189c53c86a296d700c401a863514f2183a43ccb6309e6139c1e883d30112047417280a308b621d602d8037006200d443a843710f119ae22d861e8c372d8c2258037006200d422d861b0d26052c0c2854f0b120bcc14b866a96d30ec430c4b678966131c26082150c4a10642674b6596ca1a4a5b1cb6308b219625b2c3b10d112d8e5b2845b16c52d9622580350062052c0c2854b13ca15440f0849109c52d8e22c861295af052456b4b6184922c125afc417028e115410c4b5d802600140a84b5b8646044428583be96b314642884b57884a1e8a5aac413083e1e925a9c7a308321e825a8c5bd09050e1e04f838685a30a0417382d0969f027c1c589fe969b0c6c1c483be969711641f082db08812d260ba8194803f007c02a467986be0d8c1b287ce8cd3114c1f246638cf219a41b086628cf3) (ReplayFast.packedGroup 6 0x298a436c13b02b114be22d819c8813022c2974405880a102425745098a122f0a0fac1db013607d2297c1ad0a5d0406080886d015621cc5ae8870820321b4080886e85030c2414082d28133026461e487382ba21dc0f988728c970a2c3254217842e08d42dc4c63846a012407c46f588aa114c37a4b6d86d62db24b3c22d12cd2bb65768c6299430c14013839f0145029e00d80a6984f0c8415c49dd958606a40cd496793ba04241104951984e259a0b3c16712a1322e11d8c8a993f178429f80cc993b0d445d24c4b8456312a4dcc45d13712b8e22886a483c707540f14a4d839e2b8a4a6ca4d0889059e0b0816702ca2532642c03d0076075c4ee4225807a00ec11582249907131c1ee8c84969b108c0a48b4d14110f7e26383de987f108c6414c03846a300a280c23b0a0230fa64dc31d134932660a481450e15325e0c8814e980707146014c95889a1222505ca0b0829322622a8c88992704741e945238a460f92566c44d07b62b32648c0870339323e20987d8991b116c1ee8442979b052456f4bc595a609343354a7d848e2ff45bc858b0456146c53e421f843e17545e24a7d94fa2f32645c4e1137532260a58488881f12bc0fb840e990f117c5684c8588ca102a641c14909113206232866a98ff117c335424d86460932623c4650a25161616e858492cb042c6234957898e1194206495192a2057c0ae895692a325440b1896483bb005c008800d000e08bc0ee4c7d8262299263dc1490dad0d0e209846109760d0a62bc03d0366315a63cc35f0fb130de2528c3698ef0f4404483d298eb1094210841b102531ce00980a098e32afc0bd40c5821208740624c6f957e16e2187c283061e0aa2636c451089a1bb2635c0350066221a634c23508b630ba633c51d07ad31965e5810101e5310e04b8c4297130c6414682b88a5b14b456b4b23835a14d44de4a6985ba29a24d7c3af17120e32244c9af09122c8a4d7c9af099d0abe157840a98c71bfc1b4870c95db0db41b586f88433118410c85a50b4e08e42dd8aec98c30b841c645a595ae16943514ab3804a2eb217bc2f71565317e28e82b284e311644db40e9824604841cd827081cf03a40734c5d81ba030a0d7c03d035e01fa62dc17b02821102340c14914c119ce1ee86968b6b113c2da46638cc619cc3404b17962e30fa5fcc39917f1306605d8b61845e088a253c4a707192a1e4ea86688bdf08b454345a987b611342f585ed0bde169c2d4852716c1303e34b817517512a0621281bf08a22ee234bc45b150119ce331867306b61a5a25fc39b097d2f3628d8bcc96930e6c6074a9f873230624aac22d12a921e622c88788e73145c54f438f87320e3a353c4dd0e71023e04786a685ff057459042fd85fe13cc17e41c79692280a0e2c1c7038a01fa54fc4c10a1a06e454f4c59876a0f5262bc0890a5d14ee29d8a0294fb09e4126c1ad14f9092e126824b00fd2f361158bcc83c7078c61f4c55807200fc181452583aa08ec2924c538222096a628ca890206042407a4a7f80d629fa627c0f901ea02445084bd3803202dc5e941f583ea12ba626c10b01dd1ce626f84e10e71312e01d803d044d312627580f8975b00fc5d643bf877e211c623c1110445084611d821085230a441c8438f81720e3a622c1a7035a110a621c1070155310608489fe94d7004c5354bad850e0062149c29305c528a651481fe8ffb2eb43f183a70ff9149629281e0836b06d40ac402d863e00b261fc23b04c12c3e2658a17095d258e0a289f0929f258c587894e97a30db45e84c3d813612ba50bc1d9142d258e0b18962942f076c00c4557836e0562109c23b0aae285c1094c3b821a096a4b3c97702be259a61cc05315cd30de25681fa94ef08ec53b821297e70da45f94963961e258a61ac023014930ce08781f8986313146154c2f873a2dc2049c093012a12ba616c06d00f6049a615c1db03f530a6081825a984f059c0b08962984b0e641c64adf95be2822468ca9100fe0124468438f869e0e3a59acb350b752eae2678a09175516fe0e185be8b9b1734599424582ea17ca121c2430489308e22d839d13b5308611a8049038e06623a1c35f0e85307e0d6850e983b0c7c16447918f0a0d7c3c84c1b8efa0d743c44c1981760e4a38ac14b0e29305e1e883d707662a4260ac1470de52bce1d08af297c72f8c2ec4501962e14022c7c57f0b1d304e261851d1823109c1594c0f8a3a2ba212ac22f04aa02cc1114c0d852e1dc2197c337065e01fa591cb2307cd302e05d822286c30d841b386f69813132c5d04c0781762e2a602c5490ad9300e5df807e97d316bc2d385750b76097c5f484828d2b12f41a583a90d2a155a600c517153e2ff41dd4bff809e2d1a570cae113cd15be0e184210905078e2b781e297fb145c2c58323153d270e00389c297f70c6c1dd4335865a0cd25fcc0bb17a92fde1948aae97eb09dc15c4bf386c61dea3c5c35f0f152ede1178bb68ae3149c2b84bf18822186a5f7c45f0742144a5f6c4c70a1d2fae044812700f60cfa5f4c45f0472162a546c451083211845464b999732138a5f3c1bf09052f960e085be97c727a41ba4be183de08825efc1c109052f76009801706a12f6e03683c097b317442d583fc972f12440f04a8d837e2ee20c0c1bf030107760ee82208f3f1e7c546836d0cf21f023cfc77f172e))) (q (q (ReplayFast.packedGroup 6 0x2a14311463788ca19ca311c3b10c6d18761cb85e28ae328642b88b9a8c13137c2fec78906be1df2253cbc1094a0e54253426b88ca2bda134c71f06ba1c7210cc35d0e3d0536216861a8133137c4da40758002116c5d781751946111425589670811019e0438aa480af0264055402b87ba116c22484d316f9000600089f5162900a62098218801b107c644400b85ce0dca000c66300ae00ac014800d0002053403a8067039a002c0528b13163d00ae1ce860906d617f2014cb150c3a00ac0148b0b08b6276c250849b040609ac13489348c3b2c54290861d0d3e08c431188d788b613e2311c39d0c451a7e03a80670056000400681cd029a253a30ec02b0052128424d81fe80af187434f8b0b0002002c06480a10052235c0008b150016032405080670056236c481805708ba276c0ae88269207000400580c90142236c22d8b15046200ac01489db033a128424d8a2291b72c5411880c900ce00ac00084f30736015c0ce827302ba238234fc0c90c470004014800b0142236a30ec99f0c3a01d403381cd0052188c34f89028c3b01d403381cd0c3a05140148903837e240a30ec7bd0c392c7e0158b2111d123be477815d11d52c5603a8b151616284c677815f02c62c7a58ac00d162a29946764b15962a00ac49a4cef805600a4482c90302ba241259bc22f166d33b601488d499d7131462f4ce98856059a673c23500a611740ce4bed8a322fb2543c45307b62a1a672c95907f6257a5ecc3db17b12da61ee846516d10f961ed841307c9338e0eb8a9c99c3110422381b318e1337e2268cdd815e2a3a5abc42116ad224601880371121336e2578cd9870a0c6c14943c387860eea66bc4af069b0d3c1a6801887870f0c28c850e820b0f5c08283d097bf2f7c5b94a858a322d641e98a8507a12b3626f8acc99ab328c18e869699a700740a84cd188a62a3a667c45b07c605cc2214baf845a05d42ee4377807a0dda07dc03301f50d06034807b06812e7e5cf880c902308ac11047dd8fba0da440848b3806a00c4459401f8602007c17d46f38de61ed422b87108de7115422986f28d9f1c9c3d281491656105c5d746b3846a08b435984e103ca1b3a666c44f0bb1206626483b116b10bbe1d0881905dd332e16e886e999311b42214cc7884233024d9c44d136527ae4f58a98998b311452d4caf88ca298a47cc31d05c523de01c819288ef06e412d447588ee23dc23a88f899271134227872898ef1f0459f4c6b889a3302066c0af01992f7e2348a62824331dc09083d2979b02040904915847613742ec85c70aba12341084911922a057c488453b847614b2066c53b019926be21f84ae867b26bc19e4bbf8ffa201a5cdc45117bd2cc61ee8b9a950b02245424a4f83b6293a592c233177d0d0e22683428847108c5e649af872a26ba140c2e705012bf62908c92946300e4518495787ba255a17bc31105ed06be01581ae907b0e6c41e44bf8a3a12fa13dc51904f5035606a8b30820f00c463540c7820e031a1dfc31b077d16b622985ac94f3130c592479188aa29e2382c7050f212ba61cd8ae88f170da43c5483d8a422bf2023c04710790bc6220844706420bc21c4c389195d330e22e89b695a3118456842798a3609e2142c2cb050a0b22575c42715d5276608289d8953711842d48b1a84ff14841ce823304fe2a6a65fc39b14852f8e0578be28d3b1a742674cbd88c21712649c39d19252fce22e8a928b8711442e14a85862e2a125cec257160906062288180867b31dc19e83d096a306fc5a84b9b88ca298c224845b09a52dce22384410ef706cc239470586ca0dac3bd46ff97e61e2c3bf416b806a05aa37ec02305411bde04381268dd32e6c351436182922e6c4f3427984f21442132ccbd06c209941ad870313ea072c382426586c232f420886e9084e1bec37e844d07b61bdc38086ff08be162c11c89e70b5e16442ba8b7304ca1b4c12386d88dff0f6c22684830b76169c4f346f7897611842d48b9d0ded0d861b086fe8e0b05240f2814f10a51bfe38286fe83cb052422685df0b8616444f281e513cd32f665e8cbf06ce1c161ad8704998305246584cbf86b6070c4fa86da997b070c36c89f506c21bfa658c5df09c616442ad8cb08a0708ec2814ca199420b8a074c08701d109ee26383b308de143213cc51b04f609e4126850e856309dc1584c73800e31ca5cac06b1729016e040805a9977148457c4cb986220b8a55bc07b156d03ce07a801b01e532de04880c29663024407f80c2927b1ff4408493788b22cc249ac93502c6057449e4935926e057c49a4cb5843a0e1a5a8c42108a211845a88b5e9967116c0ba822d033532c60f283e6949f2e2c2f98241012e2b0c1014669852e19a23e0c4b90fbe1ef62268c3e8e1b1c3419486f28cf319e43e0836b06da1ef23f4c03f0636293a3e0c6790fd219e41b487c08ff7113c22687b08fc31f841d387fa995f042c5fd4cad821627fa655c4a5095a07f2654c55708852a6e29082331535329e62181fc8a9b05fc2a681e0994b04441e04ca388b605d42234c5d85ba2962624c4e909ce0bec181808500a930e622e8c38987b12ac25181fa8453310c1144a8583722a125e9c09118b92f0e119827c96ab13a46244b5396aa2d4a503c473063a111a439c039045e21ca43bc0830312281a439c04f17a521c616c886f88b2) (ReplayFast.packedGroup 6 0x10a60008c02881f000458743f980022f121f3c00118ad071600081c484970004125424d800209321efc0011759090e0008242865f000419743d98002285a1a4c00111a10cd60008334868f0004519430f80021a32177c00110e90b3e0008a6c852b000454842698002278210cc0011399085e0008a388413000451a407f800201fa0fbc001134d00660008018815311540fb402d81521d0c104802d089a186c2168217047211942c54217867a27ca105c22d041508363318696841705d45c74209829a141a0fbc14b168103360008519182d00ae054802b019a0ec43c540cd8e3e033209fc25f02d206ec57740cd8f3e00ac057c3950992188a016c35f0f1900ae01589f5005900ae01580a9829a1e02015c02d17e200b401580a9019a04fc3ca87450dd6052c226833d17ca177c22f8459015d04fe1a4813f18da0cf4271855b1655069622c8cae827f31b419e87470dda06945f285d9059a117c2ae858b047204fc10740cd867a03343ca844d13dd03362588517137203340a6c44d067a331a066c0cd0d7904fe0b48459088902a619e81e50e4500b601680a90f0102be0788591089a26741f3816907b2110a054c7bd0f09026622e8053033500b60168c1b0f3100b6283844d16ae0d240158507005a116419e84c909c6159c05480af0f4a0f74657846508860b340b480990742145411c820e815f0cf40aa40a987de1b3c19e8a0a805b09a4393402b805602a40a684c10962311c1ee8387021619c4257402b805a127c25284a9095a02a428b80af027e311c2328caf166200ac13b831f14f104fe0a680a9815210bc641895707962cc2054c33d16a608245a9844f015219a2057c4a50526336452b40a9842e0a5c19e8b630f4a0d743c7402d805a13cc05480af07ba32bc1e5813e815f0534054c02d09de13a427980a9098e0f742328caf0a1e0f2c20740a9867a2d4c1048b53005a113c334842916a60a7419e8507052e24b40fb8297043202bc1a380a883ef2d8c3cb40a98d7e0e7419d879d0652265a016c02d079602a428b8bd705c60a5409f8af4834b2f945f78098827f12c426084af08ca2df40fb858a8153168401683cb015210bc64140a9805a0cf42848b53089e0cf43908349089e0b3419e8217052e16d41a3879d0a32178404c858905dd00b605481a5029a02a40d2833d027e2d4c01687790dce1ddc22886ee805b069414e833d005a14220d2c3dd08ca1122016c44f067a2d4c21482170e4213ec19e8349052e25ac356892d132a0b3c10c820b041a2644285844913360f641f081a50a4600b44c983f908c60c3a10cc2190e4d04fe19e845b195e11145a9813f04131de43ba8777096e1134506413f867a1424227842916a60a7419e813f0e420a5c4b586ad125a142c4c8820b0cb904fe5a9833d0f461bbc3d040a982d204fc3b982090962145c260858b16f22afc236843508760e840bd84f9095e08d40e980a90ee21c6c3ba8cdf0d6d02a619e8509089e0f7c054871d06920a5c1a3833d17c61c921a3c33d16c502a619e86bb0d721afc666834701510f7e1ef86bc841308242d0c7790eda0d743b74209827e08242d08773898e11945e38cae8b43113c19e8b53042e1684390c7850f061bbe25b8a0c8b430a5c37744638b42118a377c33d16c6275c0a586ee8cbb2b3439242178a0e1e02104c16904121974104845b195e0cf4284816912cd082622d8caf08522d4c19e82170ee21de438d876d0eea1adc3bb8349089a08d425b83db0e42212410488648e43290c1b38772842f116c657833d042e14263ca877d0f2e30345b1421788b632bc390844f08522d4c14e8509042d1c8635982351205142622d8caf067a1424334c7850f0612dc19e8a0c8a13116c14b88670d5a13e4282844107b227543344217889e10a45a9833d0f021e8c35e8235042e139424d886910ce143c1738c86842f290c1b3879a827f05a411c8217027e12c42608c6f08b632bc284865d8ee21c6c66f87748a13113c32e87950a121df232ec44f07be1c74284c297067a17645b1855d041e1c921efc44f19ba1c8a09fc217036208e40b4833d0cba267c0bd813f07be14244cc43df87be13b46574509836205ec1f1813f16a610a4284844109da1c82284c50b0a122124434837110d5267e11c865d067a116c657896713331e543be8797052e2d8a4b3c44f12ce1c7666e871c92cf113c19e83491556141a32ec33d0ee21c6c3ba80af089a197210bc1b1042e13b422d8721899231c2356c999132a0dc449645078f1a0d743d1421783620a7410b817b18b604fc28584650a1212c43904217847205a419e81730a0e12c428b84f9042e1ab435b820f0aba3332283c29d0a0e1274220850b08ca1c865a9842910d22124435886706e21e54606877c8a0f05cc11c816912ce14642838a63067a1c843b887790e361db43bb87750692075425b89b28e430cf422785d90aba083c38e872106ce1c9a4b3c4f9042e1acc481c6b906ba1aea3c9c1751752328a3c3c43f044d0cf626e833d0f260d7c3c348db988a07223c4c789043a29a23c4c45905ba317422283dd139d031654a858509520312304c32307810cf6304833d0dfd1c7e28b84c10566311c21640c5872e0b7462e80c507211a7e000834d18c2006219ec3950a320ec431184a5152a0cf2331c0011481188e00083b115ba)) (q (ReplayFast.packedGroup 6 0x20da282c46910e1126622c89c9088229640258000860b24b4220409980a608d422c839f0f1e0264673849901ea05bc0b98a5b0122073c5738b0106090ab6156822f0f0612a430442ad88b20e7c11782ad171a1e0a156c0bb0a0900ee1cc838f00750a36156828c8eef11a43bb478385ba2a7a3bbc4590cfe11040bb89028c130e7c16e89370b0a12b43044743802e2cea121cc2104851cfe0a7806e8d7f22ac1fd88ca87db050c1f6416d82da01fa34fc45f0ce5031616e8ca30f0612a4062465b89ba17a20aac1550f7a1e6a0aac44f084a0552245cae50b95121e26e873e881f075c1f643f98a321c6c26481910a1a2c141d986be87db17bc4fc895487d70f74207415582aa121c2488b3e86ef146462c4029889a00a210fc21f1715091e2708b62807700ec34f40c58f120312037c3ed19020fb4335806f035a1ab42128247046613341bb845b07d60fe408982cf007a066a1f5cad5132a19e21bbc3ed00de19ac0d681cd01162b4c266842b07d600aa037c3ed0cd611941f68425048e092428d8b250cd62f0c08984cd085601bc0c842478f7a0fb41238b6d15a60e84356866b0492146c38d881906ee196c3fe8a0d091612e43e087330eee1b1232dc65b13290dde64285f30e860002123c2470de230fa123cb6d07da091c378824910321ff40aa424787da091c1bb872988ca2fb2380c35d0e650fb621287bd06d61c0412283ec8e0313746358a090b96155455d844f14061ca237ac96507810fb64cf89b30dea0fb43d4835d0f5d0fb60a4842519121c0414b83ec934f12344d385ba9367267c1b549a78aaa2eea4cfc4250de22aea42dc85702ba216a1c8c1b904f900ee01d803f072111c60eb8471044526761e08ca51865266e03e89fc933317cc5c58ac316ca07e24cbcc2b144e07e24cac521049219ac356871b0e86064213cc249099209e24c9c2c107a1264627b819c858f2b0c5f04071858e00aa037c06f00ca01c40398afb02cd1c3e226870e92d7198c0328a4c8b2701940388a4c830b0614489432f865e164c167865c92cf096435f49578e46296a371c1c30dc5240e16c807e88d72e24235469d88a21a72235cc2708890646236846b00fd007600e81908f67113c3d946e3837e1b8a282c2dd072e29a41c884a90a0a24da439c297150d1a760df869c898f0ccc65c426b898e116c1ee826b19b632ba3ecc44d1205164e19789c88927139c6248c5510e50fae60e828486a717842ef85930b220fac24983db06a61f623f0c4c903fa289c2884103820614423dbc7e104451bd637a87b6927b12e425b87ec87fb0f6c1fe492d86462dca3c9c79305f51cc61ae83670e61240e228870a91a3116465f47b78f6e115c389480789ba137c403440d87ba19fc269840c91230b64192487585820f5a03bc3e300ed21ce581801887bf0f7c4e4486b96fe0c0a03bc66300ee00f43d247e980d601b423940778cc610ec218807100ed14a626e85288edb1db43f447c989ba137c3e4428d851a0aac5b9486988b229640bd844090cf0ccc22c812890cb113c22687b49093147426b480589be138439b47fd89be138439a47f7943e200a03bc3e10f4a01dc23947f58636111239fc4e10e7d1bc6228844f089a1bc23b6c76d100a0e8c3fa47e98eda203a3f3c7fd127a2efc1d187f68fc3310c0fc429f804a0a7a3d6ca07088505ee0d9817a8f4b110c222803f0cc51e8e035807902451e86044833e8f3b04145e647998f321d423cdc7ad06ba1e9a3ccc35d0eb51e5e01e803915951e5601e803903351e4e5c482c48db706fc36d478f99ce019c04c478b82be250a3c2c84507be30e23bac4bb0ee90f9622683e48f0708b43c9477d8512272a38dc5190e351de601988908eef13845f145a9884216a23bac42115351dce27089d28ee30f5c33c41d189ce13ac0ca419183220742375cb7b0dd50436087810d0a2112b605e8771072212b44b24771817a0e4a3b7cc4d07751db63f083a50fcd0dae1b587d68e8f28dc1ea4745984e291c2864743838a047c118827c8e4f007401080f88e4b0e7429089de812b025461a472380d601f419f4721899a19e238ecac3195111de08484768e37132412c83b50a210d961b2870586d61efa377c39509f11bb6655886c8dd72e7c3fc46e798b61112367c06917b510161c684ef095d0bf615683510809014614d805105f91afe12b807e8d7b093c128807e8d77065466981988d730e9c38146b786ca0db43f546ad95a60c8c335469783ae09045b38b8a8d1b0a6417d45438a32150a0fbc3b503ed11c6621820288df11c4237807e8bcf13742f34669845a303a32ec39b07ad192e11a8053073e03d22e3c3a50b8d188e290811d178509fe08e8ad904fe2bf2234c46708d201fa2ecc199026a334a10fc24704561324569866b043e17ca2dac59506f1150e2a1850c8b43070c0e345238a22271c2874255845e075c129825518163002253c32f01990ec626085430a25069616e81a4813308d404c4225947e0652016cc4318c900ae382802d0056091c11282050a450dde1bb84c917162b4c52783b501850dde1d884a6819b0e74066400180020dda2c4c00119ad0d36000834c8a87000454242f180020bc2291c00114f909fe000827e84f3000413c451580021fa2284c00110e5141e000854288c70004325445580022aca204c0010811) (ReplayFast.packedGroup 6 0xee42e589610b4e1db43518498808b009c122814f00de11644fa801f0856036c0228cbb06da3262022c027084a08ac2f9817903ae007c3dc885a804f007c12289f5004e31d4215814f00b6215a013c0db13ea009c65d8678804f090400f822b0be605e40eb87b9004e1bac26484a51716036c0bb8c4b048a27d4273843708b21fdc0278095008a0e344ec8bcf078102560a7842b18ea1fdc04a838d075e01fc08f805b127502560a7842b18ea32dc02d88ec809f09044fa8c07041201160a7842b18ea068c1dc87e702922582013c2410456075c3db401f81b617cc0eb8c4b048a2e2c120822b017a011400f84ed09ca298c3fb814f08d201bc013827d164a051a013c87701160c0200fc24509960f740228425017a009c06d85f302f2075c6258b8b048208ac257809f029e01bc22c886f0bc632ec2388223080609d402780c300d2007c1a0809505360c0c5d988e4812b00641458492809f21bc22c809f0166013c234801900962dd45a3404f97fe013c04a8302808b27d46408027017a0f7426580db0be605a40eb82451716048c27384e50a4212bc02280950146037418181ae808b2e2c0eb83dd0996048c27284af0a4227d46408027048a090402286970baa09d40a787e700b624e2022cb8b03ae0f7426584e5095e027c05e84e714c6148406d85f302f2312c11589f5016611a408c80f9008a021400c827705160b143cf4123804e0f7426580db0be6075c1228b8b048208ac4fa87f7024610445ab821f095e2be404f843518120bf4205421f93ea091402d814f1716009c41280d51095048e1158241171609143fb80bd004e0f7426581d702462d9465b89a1040612bc2768a63080620e2091c241048a009c64080db0be605dc09182098c4604740e6808b0e8d048e1158241171609143fb80bd07ba075c625812308b221bc3bb8b25009610245734123990227d401385f302d209140d740bd804e036c2f9817703ae312c1228b8b048208ac4fa84370246073410484f90fee09f403f80d5029e141403780bc84132e2c0eb83dd09961394257809f1606009c1a841af900e1bcc576805b037e26b2091c5f3190210dc01383dd0996036c0bc81d7048a2e2c120822b00d201b409184e5095e2c0c14989a10a1204644e58b46824717cc21e8b8b048208ac4fa84f9029e06bc51b8122835f01b411580b7164a046443b808b01f22dd40528c351941048e0368069018632dc00a82e3107a20c42c240bd829e02f2013c3dd0996075c1228b8b13ea301c01382dd071612bc0a78155014602f6412805b82921c42013c4cb171602fc05e82091742075c62585f302f20d3460385d5093e036c0bb8245048208ac4fa80270a4219e2013c3dd014613e42f18435029e087c02d82c9035e048c013829d13260aba164c11f0cf1087e13e81cd01161dc2104cb8b017a132c0eb83dd180e036c2f9817718960914120822b13ea0e3425784ed09ca053c53184690146051c13e887704120c040aa8825106620d4080871105d630520a3c0a3010e20940b1882a81b72e2c0eb80db06fe0e041c1814709960f74202414789de091406d8c07043e0e5411584e90c3a27d42158c75029e028c0aa88ed1076051c38840db89d209041158b8b10d6036c13e824509e613bc3928a2f04e22ac44fa80b70fee075c3cf886d09960f74257829314c60b242018ba08593090411584e917161fdc6048407059121b65c584e9048208ac06d827d145e27d4142c42b050921ae11582411716091427487f70d2e2d9465b886b04e62352435c22b04822e2c12284e90fee030c27781d718962684002801507d617cc0bc87b914d627d467447f7945a2cba388c1450e211f7654580d08f1b11445f34783962e140a375c22b058f075c16384708d3b08e43c7433d867a07943c64607829214922a5c4510d3a269c5f3449595c6181c4d64181829206042a589e50b462eec24a89e68d6f070c0df86de81cb039411b458f845a05d452845858d6e1f7222ac4af026a027422a44ad8292051436f403f828a1bea01cc039007e0c0224cc7f70dd61fc21dec5f10a050c26117839908b20b743c18585095a127c25483bd09310b46184858f05a10c2618482e70655086e10d867090cb2f7409a47f78dd61fda424c90502c6057c48042ff85fe236241bc2770e89206616283d1063e2fd20c8cb790b160ed40c847b582de066a36dc1c30db514d603e853481ef03e43da80f6902f1bdc03c8a12902711842b8480b96060b8a3f0c1ab0b151f062628848856f291415b850c8f5f0c5c23945c5884a171213fc27f0cf1068e3d78816825704ac0d1816a80cf066c033819c836b06d42ab858a8f732b0c0da82208f6b03fc37b47af8f5e202a3cdc4b10f351ebe5c087b50fde21944098329074e2ef23cdc51713711c761c283ba85e30c64178471789ba137c401471582621c72111c1d7194e088a386c15917ba21b234bc99909961a5a13cc23104f11bb6435833a83f3131425886ed03f10d4e00981d90fc100b6100802c828f11341a987150826051c0a5870d0e2d0d4e2268cb106a6323c14b87b88f1f075c2f7470d89ba2b420a3c1470e190c1622c8a9505ba0c1237ec2d90dcd07760b9803a82e305c40ee42c185820c0a233cc8d088e119c149403d807a23da150c2a10dfa2ffa3c4c39f009e2bc2304c39f009e)))) (q (q (q (ReplayFast.packedGroup 6 0x4d422f84b314ed027634d816b05fa137453d404f805e039428b884709ce0134029814d009e145c17b84e7051a0a1c162404f813a0744027803b0a6a0b8a027c04900a608dc66780b505be013c4de409d81ae038c0268235096205cc21f801913520272072c0e309620d3206fc18309f1029e63480a681b319f431886530cca0a5c12340a78142060c07280a718260e7428e8c2f020a03641e980e701be042c46a80970155039e1ce851d07a608bc60980e701d62ab4002817f944e2352073c215006600c401a88870ef2134c21e888511320fec1f9888f057e225a06cc331005e0e74617851d096200cc0188035079a039c06c82950762225444387790362069c21e888d1112226427e86270382193a082cc2f045e08541ce851d096200cc018803518ce0f44082811b01ce036444387790002134c44c888507f62e2444740e5830614740538ae9096200c461789b701ce039408040a782fe029a118c031006a0d020bfc22f071a18aa05fc341180a2862050c9f50141029e0c18c2e814302843128031006a1a841bd854f0f2102860bf83770a4200c401a823108b619d41bd85650aa218e40ba83ab0dde028440d80bf014e20a21d5c60b006600dc018868f0b2a29ba1bdc17f0c16090e01980310a7e03420bfc377005e00cc01a817f06f6308c350849d089a090c54786388487335422d817504850dee31286a1006a06020bfc377075618e40bf8c23094217ba0bfc3ab0c720ddc31181bb023a14840198037006200d4312814502fe15342a3849703a627a44088c19034e1a3c52e8af306f50eae01a803313e2052435043a994de19d21c6c5610aa10ad610a8031006a0ad41d488a5114e10f41f888ac856b08541c68031006a22e421e82b4875300c41f983f5119a10f4459438d806e00c446788a8870719cc10a437786ee27d4341835b0ce90e06201855686ef27d434c436d83062c42197c4cd00b50be611a8399032e1c9c01d429b80fa1bf2145c08b0676117437642858bb20652137c017046f116c1f18173046d095e27981510f2908de22188f9088d087e2a58aec843700941624191905e13e20b2c19114410586145816502c222820dcc4b1098220da0c8c31f148e109c2e041038292087a07dcb5d142103a659a878c808f1fc4399823b0eb500e6264839b06660b9428c80af078a00e425080470a22143425f83d50436294c0f481b918ea10ac494897713162634386830b041e0cac0cf80fb0b19011e01c839b0666146432e80e9010207640ed845910ce011c1ef40e9807212ac1cd83330766040c05781a30a32197452c8b890a2a0b1417c8cc880730e6c199828502060db45a480e9073613d401c84a70236095c0c840e986da176c1428b4904de0e6c19984f50f260a6c25f83b30a3213c401c8103015e03a45ca870d065e0ddc2858253046e333c0a8836486ef162c101843900ad0db61cd83330a320a1463a842b11fa081c13783d6850b0db414241038a320ed40818376850b0ccc1cd851907a20ecc142436d896223421b2c8ef02c6057c4744361835a1f821a7c4c318210d3611a88d68687123456d430f88262d7c2de878c829b053418742618d3a0982005c34b07520d0c58d85eb0b4e165c00583e480cf139c0338b54868f116c3da430986120ab210dc10904350d062288a70851b0f84146407787ba01da19ec5c3028a11f219ac42514110c3e19e835f0f010c1635e878e84230d7c014416b889a1eca097c4df09c6159c48a821115420eac097816a860714d450a808b14b60d1c5d342fd8e760b261b0848f03c90ad635f88d2855f2e9412981d7168a026c0b7429d8386322a149c39b17e50a2e451815d115509f64bc816312bd09e60ae8ce484ef05240a28712814313c42508226812311a4339401b8036024406e80a0839b28bc0e6424b889a0d920a9c1530af909160af897880531f2c122877f049608145758028849709143a7824b04831084120427589ba0792125c1e509ba1f42120c44d038607945f4848f13cd00a63368245040a090437c827900521f2a122c7cb089a1f3c61f87ca848309043a7801f04561caa120c24104561cac122824b09ba1f44129858b08be15c2125c451198e1f2a122c4210f9509063e7842519121f2a115c451028a1dca022c44d0292331c2488a6080531f343e8844d08c2104c5a886f900521f3c2a28bb902b60112014c2310292147c3e682050051085e15e82b480b709041158217192a016a120c1490457072c35b82071286242404788f2843f05143814217884a016e371814f00b6072c1038952839b146c0e6824b183d077e3df83690fc9015600281df153a0152107c93f11e2023c48341dd89762c620b7c4c916f2289c101414780a621e40ee82dd08ba24dc6678445095212ac24e84a302de29a40a384630a5d082667381bb038d077605c834f14d106be57081e0832f116c11a819d032e01340ee41a3861e00041e14147873e30e410b838c813b02745d1413f847202b458441238176338a08fcb5b077e111206dc4e909ce08d40248c9118c5030e50185530aaa15742b6813f041d02f622e83350c121e1204acc790fe5013e5258468808b12dc5ec8414804f0dbc1dc401f804e1094115801f01b6091412089f50856053c0378459008a215c4ae85e31976146c1638425094a128c2598305099e) (ReplayFast.packedGroup 6 0x10dc0c2402382ce00b40b0402183ae08bc0178033006e00c41cc8c190176094412789251116089c16f82cf02f210fc07985888033008c00c800b006600d40108a05006600d44b186268043002c010860e805b069c0e44023801618443148033006a258a010c031006a02fa00cc01917ae00840118b790a261ce421e8259005e01fc0198035020e245c04181ef1221008e0108019001600cc01a8023020e24340408a7f0a29008e5eb84c1096210f42c581110e3a31ba010c0190982002c2588021087a144c2c58cb518dd008600c8023071213042588031006a2de42898109169e22bc0f48439095d006628b800b09620064010802d001600cc01b8035123206c401d81830dcd00ee01b8033006a2464005802d0b7204cc487814109a6244c00c843511b600ea016c00b003200cc01b80350b1600b448c84d302f610d421d89130266236c487803b82b6247a016c00b0032008e28b84b10043038407180de803313042588037006200d445a877900322de42c58387086a10ec6704019806200dc46081f110fd002e01680230016006401880370ef2031c43f4019804600b4258801900fa01ec5eb831d04b600ec0108671169e10fc5d14019804600b40058019006a00c408380c710f500ee005810700c2008c11a8513007628742ee403b8062002c01a88bb00c2144c45b8023005a017c4584019898a0184011802d087a144c2588019151200843388b4f135d00860308513004600b400580330062225444c805f111900660308023087a144c0058235006600c403a839f18a2006444a8899111a13f401d4019846a2d2c667800b005e03fc0588b470032008404c407580c2144c011802d001612c401882e31016005403a80c718820244440803100be220a048c03110f901d60308513004600b400580330062225444c805f111a07a4445405f89fa017c34d83a30d210186016800b006600c401a8061021604443bc8887087a162c1dc4061805a008c0058bfb00c1019e0f4858a80c32744258877913fe19c41c38013095e0eec018803700fa0c8c18f83dd01220852011c00b004600cc01880350166158a011c00b006600c401a856300c2002c01880350046087457786f71135008e0b88061004605dc57781ad0cd1008e05b800b00c208d4258827108b201d442287850f12008c0334075805e02dc05e8075073e0bd41458bae80eb1164017807515cd0186030800b00620402048c8c902b222a2030c02d001632cc1378a64805b048c016403b871a18ea016c02d001600ec05a80b908ba08d40178037006200d416e8879028e2b9c45a81b307ce10240b980bd033a1d0c150403b85ba1de2016c235096200b428b836c805b0e640058235006600c401a8091007600b407a888718a2223409a8779006600c419482df0f42224a01dc033006a0272016c45b01720e64005803b0d9e00b42548c25087e0182016c03b0d9e01b4258839908b602e40058235005e00c40168c2505c201840b9843d0032036452f802305f2022c06d84c314f212bc0f5889c81b7116c5c489dd01c90366170800b0732116c030843d00da12c41a682350062318c07b80db17d627b406c8b890e2a039615a82c50859036625884c314f212bc0f588c3118a11ec45e4061846a066c0cc8a1101ed00b611a800b016a0e641c5802d006e00c443f405f8c821a1411d8630807702e405a8399001608d409380f91422116c0ce8347039d002e11a84b10076145c1b6800b00a6017c019803501b2018432a8cd10c650186019803709be018453740d9806600d43288cd10c5d01862cf85670b3a15445d8862c80bf002c01980370c6a1a242a885650b3a29bc337404f8aa218a201dc05302fa017c03080330076013c00580e50c8e036432b40e5806600dc0188035020a1604539812f0c79013e34d804f0cc1002e0058ce28077002c0298399007603940298033006a048c04880e7031e246c495818d031206c46298196831f00cc01a83290cc218b455085670be2140c32940e780a6039c19481358cc208ec31640e7846a12c40198037006a24bc48d818f031210f45888921126611e449384d11261039617b8ab70521024601980350c7a18a42278a8e8077014c32b844f02461a6c26e8647006600d453d82fc8017039427385170016024405a80b90092013403b8441088e05cc000803a8123039428b805302fa00cc01b8031006a024407381050b0229cc31e8661025f18b432a89eb1541041601980350aba04143218691154218ca082c55d13d200cc01b803515320de454b863a81cf017c03080330c8e195c34d80d98d0e0bf4227812e8123002c072851709ce013405b80771945013e019803700621a443428a7315062712005c04f01ca145c423804d0962002c1c5803b098a04d2005c0e701ca145c0278053006e00c45b7809100162ad4330400b8066002c32486350d1219f411d869480170f2c0c682f709ce12c4005821509860f7423384550dfe109c161400b828612ec019803501b2002c1d3863d042618b2048c049009a00bc05980b70122083464d878e801700dc01883db0b5a0a5c332800b0ccd039e0728517009e063442384e700920134029817d0962017c030802f0066191c32b869b02d61a4c0738687025e0bf40598091042a002c33d40e78c8e00cc01a838f01760e2c01d87a505fa)) (q (ReplayFast.packedGroup 6 0x1a0404a4019882e2e1a005c00b0042172c56d8023003212340188035028a153200cc0190382008e00580210b962b6c25c8617001600842e58adb097200cc01a8023041618c401d867c8047002c01085cb004500860168021001600bc1058023866a008c56d402f8042157c0058adb09721544318402d805a00bc0a28614805f15dc2a48037005e013a016c0210aaa002c1a181e0804712e43424021804200dc2e985750aaa008c0a181e68047002c0aa80230032103c01640238032097416e80c50046014c673823518720d1c52d40378a9200640188059006e061c30a403780b2152400c8031030e184c01b80330b2e29bc30c855f0a7200c42a880d10c1e0c242fa40598a92013e00c8031006a0d0430f402185ca055400540198016008456d800b096e085425a84b900323204342403b829227c2017c0370062114c55340238abe14e401980310aa2008a016c5970abe00cc01b802f0aa200b2017c55f0aa218ba016ca6f0c65008e06885f680430064010844d187e002a010c5cb0abe154400f8634803300843088451006200d400c85cb0a9225b2010c0210016082c3c7864f0472171422f84610705008600c85cb0abe013a00cc00b084a133c25c86408017002c050863f0142002c1af86408017002c0198031005d002e00c800b014200c401a85f50bf200840a2854d092226aa010c00b014217e400c81bd0be900660198037005a14dc4f4855d004600640108551041618ca016c00b006600c406785ff06be1802011ca6f06f20d2c33240198042002c019803700620064348803b0c19006601680190046008401480610d0d0066011802116de006402c866500320186019803714de167c2a08a748033006422d851d004200cc01880610736195422782a480c3008400c84b115260e343194059806600dc1a580310b69008e010800b0c0601642ce802280b300cc01b885d0c01008e00580a10bf215942b98022805b008400580a1006600dc01685f90c1a180c54c859f0aea159c011c261004500b60108033006e00c40168691007716d41a58684805b0084050802d14ea14dc29f857304c20412016c021014200cc01b80310c86165454c4021805a00ec010869b0cee0d6c342402180b200b431d822d0042006201dc059015e00ec10582fc8077016401d81830032145c258822d15262ed41bf8b8480b300b400580590c1a02bc30285ff00160d6c300405994ea14dc2ae8550805b0284016805906c6190202cc033006a00b402c8a750a6e1574550853d0b0e150426e8037006229cc5a18659018a18d202cc02d09ba002c01b803100b2031455a85fa80b3002c01685f7004618042b383bc807718c41ad862e805b116c00c84b1001602840198031005a17e4323851d072a2a4c31487dd0aa100b622d84dd003200b411680c50076195c3498453006e00c42ef858705e60a5c014403b872a2dc2016c00b006600c401685f7005f032c29f8573164d00b601980351409008e00580a1006600d42fb8aa10bf100861ca818316e10066050864d0016182c0188035003218941a082430a9d006600c844d0d41006600c80370062008429e85370a82161c2ae84e30aa2137431c86a9018a02bc32f8a730d3100860058a750c150066347800b0c1600cc01880d1006600dc29b89e90751002e00580370066008c2a389e900320ea43474019804603c400580210c4a006405786a909ba11442ef40238016008431280a104621932010c0230246002c016865f006e00c434780210b36161c350845305e60a5c33a402d8046002c06486b30032028432680530d4200b434780210b32166c2d185271966050c22686a30ade1a7c10a402d80a600bc05d89e30c961de4083811505ae05b2011c00b01921acc00c80a10c9a00bc01b80310c7215442b2859d00421a3c05786a90476008c32f805305ba051c46384770ef1008e2a8855d09c23332010c00b006600dc1d4401980161a64010868f0046167c2b380190aa218e200cc00b0d32008434784df00321894011859d0bc2060c06486b3006200d40eb802d0d520e940ba878f0d42047c22988b700a6197a016c00b0032082c312402380662714341402180160064312838d024618e200cc00b00321a3c26f80a11356193200cc00b006600d400c89630c71006600580a10c9a0ab45db8b370cbe1aa411c845709ba1a92005c0a1014e008400c84b1098a075c016805900162c0c030400b807600c4080802d003201d40c1803b001608bc258803701c6035c27c89470062134451288d503e6008a03ac02d0032075c019803716c201d43bc892503de2894489815d121d01d602c84b10032075c2628b03004200b4030c43f193901660c1803b0032075c2628021001612c405b8033006e2f54274839f00b2202c46e4059816e00140368c2d00b203ba02fc4c5058d00ee0058019005a05e4010803b0b6e05dc01b803100be1de406a889e80bf00cc01b80dd0392247c0b1890e8077006401681d7098a00842588b03087e2e940498350805b00640eb8021045e00c401a82271706088401681f100762f4c43d403b803208bc0eb8221005a07c41138031006a21ec06b88d4805b075c1178227006200d445780d7006a2502010c0190176002c11784b1098a075c59b8021044e07bc0bc8bf90b6e12c401980370062008c2688b110396) (ReplayFast.packedGroup 6 0x34262825d00661c5c015844b0ff60e7c02981e30e6a02645d781750f1e2d741818535142a06ac0e78a55129a21143c482ef12d6318c3be84548057070c011870713760a7401740238122114401984dd004205142928735045e075c0a281bd09290036010800d006e164c011808300c6174c2ba85cb0aaa10943af81c304be08e43c787fd0e6a08ec5008033028600ac10487fb006900de006805a8047052403f8082801b008c0418037000200cc00f800d0189008e00f8049010600dc00080330042108c61182fd06ce008a01bc037003e1cd201bc083000200cc21289fb010500be34e873480430084030802e804300bc5a68020805f02ec01b875f017600dc05e86dd029a00bc0548c130ec2052c374403780b2113405e802f015202ec2628c5f029200dc2088267158a15b202cc021017a02a40a6802f078a33ac208805910261c1a05ec14d005e02a460980210176032c36386b50d92113425d8461017a1abc11d85e6817b02a4065802f029a008460986c90d8e104c28e84dd017a1b0443986c2819702ec017814d0a3a00841e280cf00b2032c3af853b089e1cd405e87b08197033c01084dd018e078c0658734819f1134017802109ba131462f8411198102a601084dd01761b2c3b181e30e6e2004054844d019727cc09f8c9e8153200401084dd01521c22017c0cb005e02ec1b18758805f00bc06580cf00421cd43c187de819f024435381e4819700bc05d875d05fa1fe43038020805f024401984dd005e0794363402f8092024401984dd0176075c01780cb0c8a1b743c7823904a22a742c789a10ebe001400a85e907d617ac56b876081970244017803309ba032c0f2870681970124642822d006613740eb878f153a05d422d823904a2098c528852d13422d0c002801507d61ffa017c033017613740f2875f09ba00ba063c0bb0ebd031621186d4817f007c265839b0a42109422c8a4b081a117c2e683a1107a11a408b83d2817b012414940bb803e02ec4fa808300c6172c000865b006502ee4fa8083084a1cd40ea8c768173106465e400b8ad6002a037c3211381012603780b9009221440af884f10aa07cc41f40b98092058c0ae885f10b201240f9884080df03ec037881f009220ac0f9815f104d01be024885f00de01c60af820e80df13bc27884e509da31f40c84049829a01bc03880490163021c147407180de01c4258820709de13c427284ed1086023c0c84071896209cc13f406f80e202c4425807100de052425880b78fde0d7c3ea406f816212c4426820700de13942588ae90cf102c627784f1192e313a038c0a310410126277849b094213c427284ed04e609b40c8808f03f900b61ce802c807f0124026878f03ae1af454e8cd5016e198a01dc1cb12a5006600e87d50a2e00ec01f801901621cb4038822b0df500fe00e89f50fa900ee00e87d5007e00ec05a403f84ba070c593857500e21bec01f814f0396114442984e280e3082c2d0872c809705245cb8cc0803b01c400087bd003a02d43e9841d096e070c507401d803a012c39880b38916018a049c5550125012e00084cd009501d62dc84d3168901c60aa80630b9613ec0d2802109be092c2c1404b8416016a015c20b0e3602bc03a83f8803b092c03180af0b9613ec2c184df0041003e1ce834c80071444191850e800300ac11980b90a361324356824915a619ac0008ad9023a188c00f871b01760714025873e800300ac11980bd000200440018257001d000605e802b15a60074089866b0232000435684cd049a11bc577842b00de0cfc038874313da0b2a00ec0bd005619ac56982490d5a132411980b90a362b545e180bb0852042c325806f16ba284400e80b2817b19ac21280bc80970e7c1198a2d039a09a40258a1b195902f622f84cd043d00ae01581550e42320404040718e862c1c14f8070817706b41c840b9815e1c82050c2c90fd9006600c87530e82304c05c8028803300643a8402d845e2dc200cc0190eae00b43aa800d0db2113403185cb04162b1c38c402d80321d5c016845f0b16094c05d402d80321d5c18780bb04161b6200cc3ef09f6028400c802c814312ec23085a9154500662308413089a028400c848081431184209844d0142120c00cc0190b75028618580fd09761184209844d034202842b4823f017a156405f83fd0b6200662d38018817f056c50040bd8976118420983db0b2216ac47f86a281771c640ea868081730d8c3a540b585921d42059c5110a461dba058c4cb04a62ce2031c7bd15b612e4382400b8016018a053c00b0a6102860058532813b06fc0e186e4812b0ecc0d1409383ca05245cb409189f6008201dc205049200ea041c7e306be1f1a040c0a30071008601087bd00c101fe20f8c9480eb01ac036834880c31f141ae87de804300cc0278021100201140f280950c6e2012010c0330042013c02d40218066013c01980610e1220040c081690be6008439b40618f7a1c1c2128c7f0a95013e027802304820d7c3ef40598ffe304c3fc404f8bfa0164027875880b30d7c011404f8492135410284270077145c260851106a606d44cb4037837e070c36e40358ff22fdc3d840338592200a018c48f092205240d7402f88a22e62016c7510eae1dd43a940238f8a0524210844d004612243e340238f8a27d43a682410f920792010c1d51902))) (q (q (ReplayFast.packedGroup 6 0x317c00040f380a62f2a078cb790001039e0298a5a81cb014c2f240e38b160002070c4db0001037e4d8800081bb0acc00040db89a2000206cc5170001035628e8000816b014c05a40d180a61d22067c053024903362138000818b014c0e540c389b2000205fc4d7000102f602986de8177014c3b440b980a61daa05bc743057102ce30d8000816333ac00040af80a602c2056c1e503bd00c602980308157014c0e180308153131400040a58002014c0ed8013098a05640ff8c3b1861027e2ed800081370c84239408f9292242c04788fa81331f04000403b80a6027401d4095812a02140a6800100a600140518c130f82026c04f8b49097e0ccc5ca89bf157211d404c409f8f5209d43d3409b889e026602980b5164e0b242b68aa9007902563df809380a602d4046c0931651022e25d84bd0141014e4fa8000804b2f2419d4021800227d43b2802105fa2dac11d816b01861f62010c76509ba00843ec8b990e1500860eb876509ba00842718b410aea0fb2010c76502d6014c010802502862e4a043c52d0b4a1d92042c363042101e600089f5024a07b446a40758a2a01ce03c89f680df0184180400185920002001ca2b0006009a035c371124501a635d813103a1019e25484ab0f0e0032021c2ed008614ac195406580f601b403982f080c70dbc1a8400d87260032030c2dd001901761c2800c80b70edc006405986fa003202bc3990019008664280208097116414d403f800a095201ec0190fad00e600085db101900d61638222803f01f45ef401d8e5a1cbc3698b5f0b5e156c025401585fa32643b94001800202da004c21d16ed000600e87bd0012007c2438425000224f41258a0c80131ef4004801506d5002603187bd001202cc3804015802a1e3c11c822d02ea018c2e985750f7a000422d85c508be333c35d81bb04be02e43b34015803a0054197842500022eac2e58555006a1ef40a2801f14061b5a01ac42500021ef456f8035151a007c36b4035803e1cf200ac42500022eac2e5855504ee079a005c1bf03861b82004c7bd0071000600081d3167a018a000c0090002133439f805a8003000400e845900120f74265803500c617244d185d10a4e10943de84cd00ae005401f845f007a002c599403f87ba19fc6658bdd06a2026c04f803f00e9002e02b83c5003a1ef400480630ba2149c212803d0b8a03f417280630ba2149c21287bd1502092c381848309020eb40d0800a80af00743de800900c617244d185d10a4e10941ee8057126e117c01e8b3315021ae43854057803a00241ee84cb006a0d1403185cb0b2e1ef4266800d17ba12641b98375059a02b4434803f9716016a000cbd10012018c2e88527099610943de84cd00b610bc000801f081a02fc22f803d8f1a1c4a004c72102aa00243de80630ba615d459387988073122c3964025975e27e43c7400b80160caa00ac33307360b6c346400f88f625d2004c45d073600fa002c5db0c36002438d84c100c2162c00782010156015c0f68005002a0ffc02c80390545003e00789f500c2072c5bc80090e360094034806500ce0e6c1e4805d0c36023401e884880cb01a4030858b0c3627d405784c1172a019420180ba80cb176c030858b103a0192034c0610b16176c30d80090e360094260839d00ce207408d803d0406076c61a82fe807b162c5fe84030079019e30d80090a3a21d40a64065804a2122030c00f13ea176c0f781f1004a072c42440098bb6186c260851d00ca002403082b68013019400789f50396176c01284c10a3a0d3c0dc874503b607ac0f68009014a0bfa032c00f13ea072c38d80250a3a00cc0a6834f06720cc401e806508da2e72032c14d06620ce438d85d71091018613d840100ce018201ec1b502ae2bea012c14f001f009400785db0c3602bc28e80650b16144c0f783c90e8600f45b4845b015210b40c584c70889019630d806508ca10b2032c025001e2b24032846d03ed01960328025062e27d4260851d16b20f4c27984f70f2e1c7c19c896680cb009400783cd079e2b241d84025804a003c30d8743007a01bc289403d8a3a0592012c033001e00940a880af09820312019c2c50299003e00780330116021c034806506c2130428e80cd0cba05341a7806b0e8a0b1451d8aff007901ae00a85cf007b02ac46a4033801e0d844fa81ce801f130401e800f032601240198543015e0ed404a403380660ce430d85db019e10b428e809903d21ca2019c03d00d6033400780330bb601240c984c10a3a0214561814d058a02f43a281ed16ea0bfa067c00f19ce117419b80330251003e00784f309ee0e740ca808501462b0c1b2408598260532007c51d001e00f428e89f5019e02141fc40cf8f3a0f5a019c71b13ea14740248121029a0d3c01980cf1476289a067c19315862122024c4f3132100c63ad803103ca1d6a007c049001d032e0248284818f01241a640c58092219205ec049103102ee024870c8153012446b4099809209aa048c0490bc5020e02481f480af012402b40818092338203fc0491985018602482b080b30124524404f80922a4a01fc04913b500de024813a806b0124257403398260202017c45b190a1e3c0ba830504321fd2015c397001b00ac063800d0057024413a80328047108404981c30909008601f8cb2801b003402780490042008c38382350d16) (ReplayFast.packedGroup 6 0x2a40124007801e0264062808f000e00240118975001e02a4061801f037e0992011c099013e01cc085401f801e053c05480bf09d6027c04c80151932075c37a895a8013003c0a780c5078e32644ac813112a5001e00780c5000e007c00480a9018604bc008c00f029e03144a7400983ae01f405480bf09d613a42738099013e00440ac81fb064a110408780270012019a00fc0990075001e03e80a9017e139c04c800f018a007c373804b059a001a00fc09f024e02a405f84e70186003c097831d186e30f4040400f8036137404f801f0152026410780bf018610440a680d10116008c03d8307022a003c22f831706420c8c047802f000e0134141805109fe25d42f585ed033e169c0298355008603940fd81d30b660fdc09681530551010e66a895507c6010a029c19f0506022c01880a1054e0fdc2bc857b0afe029c14082d305aa056c11e83e905d2171c3f2405186ae035c050402f815202fc04f814d01a2003c011831d062e01b403e84e709d62b3c274801f05f630e4180805105320f6451481ff014a025c02a400f815202fc01180c3029a034427484e7001e0e84017832d0f26085c448402f801e0e8401181150132007c107802f000e02ac166897900e20c92017c023029a0aac06880a9017e139c00f809f08d601940ba81271879003e0118115005e0c4c18f808f001e263a017c02300da027c029812700d200bc4c74069829a014c04f8023024e01b4034832d005e2242034c023022a01b404c801f041e01c4047802f001d014e05480bf004604542738099003e30f4220803b859a0b640034023815202fc273801f004600ec07381ab187a041201dc0a90186053401182bf003e083c586801f041e053406880a90186008c15f8053007601a41ab8087014101a60af897480a70534068809f01f2014a01dc099003e027c4ce4023804600ec029c0a9029a034405f84eb09ce007c04f89a50ef630dc065403b804600ec0a6801f199e253c021c21b02a100ee054814d01a2009605f84e7013e0092011c0a9029a034405f84e7013e008c012c28d0571008e04c809f015202fc08883c1029a034407c808f09ce13ac567801f041e006c0118b1d078e09e40ae874304360f640fd823900a5008e0a680d101320284011880906b61f4a011c2750035007e011801f02220454518401f803e02a405f84eb09ce01a200fc0a9003e030a011c0a9017e030c27384eb0046007e00f8ac28047066c0cc801f0351006e00d814d022a0444068809f01320f0401280b9102a203c22681e500460f1c4314025808a026404f80248037006c01cc0df003f03340a6401b803e104404f801b017220540e1844d10c2330200fc09f0036038440780a106b61f6a00dc043029a00ec01c820f0036253c04381b3003e02640358074803f00ec22d8b5d013e0c9c10d8077003e0b3404c803b000e01ae57787a30f15010e01c801b00fa02dc4a74039958602a405f84eb09ce01a401d401b813e006c0358abd013a09dc4a9402580721fc41ad803c8037253c00d809f0f5e026c0a6821b02a200ec099813708b61eb200dc94f12a2083c1228087004a053415f82bd0e86023c4b7830d057200ec0be831f063225d44b983c705a2010c1b888bd123a006c47940258152026405f84e709d211ec04782bf05760092043c20f010e091203ac09f011e042419d872301a21ebc01d806b041e01bc15f824500ea021e1fd8b0c80eb1eec40a80b9089e008a038c33b01a20424026800707f60b340388357014100ee04f814f04ee00ea038c14d01a2027c18a872312ea1ebc0388ac3021d001e04f80fd000e0c543918ab7130e141c044894a800f027c0a680d1009a03f409a800702361b3c043898900ea04aa08dc98f130e10cc21c843d140d001e04f814d01a2046c0038073131e261c219843d1936027c05481fb017e076427586bb0de2049404e83590a51001e04f800700e606dc4c7400781a22b0c0ac8007002602a405f80c309ce04bc3d24135811e027c07e847b023504ae04f894b128e01cc18d810b994a042c1e0411b92e625d43678075128503f6026814d01a2027c1ab80a1015621844b980d7011e0c443d0894281af00c41e387ab0fd6113c20d84610b7d02ae0268357015501ae5618abd0152074405f404d809a01ac04740d1819a037a035c11b128901364b8814d013e11fc23d8983130a033409787e9010e083c4c0830b078e03440df806b12fe01344a2406b887a326c4b4897b01fa04aa026c2cd05d60b9c45f897d14ce035c035805712fe0bac17388bf12fa2b0402680d7001a0a2415140d183860342098c3570249043e222844909ce128c05f410b821e042a097c09f15860e040db80a9027a281c27380be804b0c4c3108024810f01cc55c406f8152030a008c0130022001c3318179088500563ec8014805700ac037405380a6021a002c05304490006002800082530d84000400b80a6002a016c02d0001017e02f8000824f014c4cd412580a61b6a004c0530011048e1a78000808f014c023409d80a60272090c2af0001047e0b78000823b014c35b411b80a62faa08cc053102d045e0298a3c822b014c29a41138f360002088c0531429042e0fc80008213014c4ab403f807e0002083c053185104160298cc48203014c5ca40ff80a612b207cc053164503de634800081eb)) (q (ReplayFast.packedGroup 5 0x374208844f0b7d00361b48020800f002c00380450d9a02541ad86c4801702a40038003008a03dc00086d107de14b411c823b001a1ac2003c1c300020324051809507de003c06788e301f2239c23080108007000c0058003008a1aac05e811d018a028c00780cf11c5000e0008003008a1c4c0008003013a01140a2801b0175000e00b800708c20114296823b023a000c20884dd0036051463d8369002a00b422585be802f118402280bd01fe000c20880e8800f02d4230804507de005c37d872d037a077400340178a7602d2002c0050005004e0668002800f08bc00340038162005c001801309ba0d7c0f287e4802f000c05880288007004c1e284dd0005005664c87d91681004e00080130f8602a407a808480270004058801186be0da43f5400d845a00d2003c05f000d001606d8006800702140564001800600140008119001a044c00a801306ca050c00880930031004600b800106d20bf40b58772801b0054009814f06c900160018015002623546218011126a001c0f880f116ba289a001c007002a0004067800303e22352001c001019e005407180f1000610ec002817e8007001c0098003000a047c00a800100f1001600380130152076c04182028007038c00080cf002e005400980a9095212ac10180c10006047c5ae846d086210e400684f7000a031447188e102b6237a00bc0130152075c129812101c6080c21d8228802b028c01f801f029a036409180a3000202cc2088015002e008c3788b6b0039008e02b809101d6008a00bc01f09be005c5b58b41028a31ea00bc01f0002005427d844d002d008e22c8061058200aa00ec3690039007e051811301b2031c5ba814d01f603b402480a902462bfc11a834701ce1d14019401786d200f2009c007016607bc07183811386001c05480b303de038c1c0803701e2007c01f8387027a04e400b80130002018c02e805b00b2111c27a80f2803f001c0f781f30166038c1c08001019e31cc46a4003800e036405481f1021a000a008c001023204a408b80ee8007000406c8002801f028c00780c5015e208c59682670ada14e406980410aaa03540e381e7029a050c5748cb31925003e00780a3012a238c080801100372e4c1334011905a050c13385750ada138c29c8b910092238c00080d50896013c08388f506be1134023400f814602540a788eb06be040a005c17d001206f405180c5105a0cf2004c0b506be00c2001c00301e1001e0048039001e01bc208814f002204bc13e8039000e0c9c007801b09ba11840058aaf08a21c3a004c00f0189001e01c814d000e0024155800f029e02a405f84e7018a11ac561894e8013) (q (ReplayFast.packedGroup 1 0x400180b5011a1f4a001c00106be0282000c0090006011405480010016001c002803d06d22032002c00509ba12ec230800d0a021cb403f87a7000a) (ReplayFast.packedGroup 0 0x14d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17446 : (runProg 6 (evenMask 217) (s17446,get4 s17446 0) p17446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h20 h26 h28 h30 h44 h46 h56 h64 h68 h84 h90 h91 h106 h107 h114 h117 h120
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u11 := (R u44 (R u12 (R u4 Z555 4) 12) 44)
  have u10 := (R u44 (R u12 (R u4 Z561 4) 12) 44)
  have u16 := (R u44 (R u12 (R u4 Z564 4) 12) 44)
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s17446 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5826 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z1392 91),Z2645,(R Z4087 u107 107)⟩,⟨⟨(R u71 Z362 71),(R Z6914 u11 11),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u1 Z1666 1),(R (R u56 Z2899 56) u64 64),(R Z4614 u107 107)⟩,⟨⟨(R u71 Z736 71),(R Z7202 u11 11),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1974,(R Z3233 u64 64),(R Z5276 u106 106)⟩,⟨⟨(R Z1098 u30 30),(R Z7751 u28 28),(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2328,Z3671,(R (R (R Z5666 u36 36) u106 106) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6110 u10 10) u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1495 u125 125),(R u56 (R u20 Z2679 20) 56),Z4235⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6946,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,(R (R Z1762 u106 106) u114 114),(R u121 Z2953 121),(R Z4687 u114 114)⟩,⟨⟨(R Z805 u76 76),Z7348,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u71 Z2022 71),(R u126 Z3306 126),(R Z5525 u36 36)⟩,⟨(R u7 Z1137 7),Z2401,Z3756,(R (R Z5693 u36 36) u114 114)⟩⟩,⟨⟨⟨Z247,(R Z6190 u11 11),Z247,Z247⟩,(R u91 Z1580 91),(R (R u117 Z2766 117) u125 125),(R Z4435 u107 107)⟩,⟨⟨Z646,(R Z6995 u28 28),Z646,Z646⟩,Z1856,(R u121 Z3045 121),Z5004⟩,⟨⟨(R u65 Z856 65),(R (R Z7424 u16 16) u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2081 u120 120),Z3458,(R (R Z5588 u36 36) u106 106)⟩,⟨(R u56 Z1197 56),(R Z2452 u107 107),Z3830,(R (R Z5759 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z6495 u28 28),(R u7 Z309 7),(R u7 Z309 7)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u56 Z2830 56),Z4551⟩,⟨⟨Z686,(R (R Z7069 u10 10) u16 16),Z686,Z686⟩,(R u117 Z1914 117),(R u62 (R u57 Z3131 57) 62),Z5242⟩,⟨⟨(R u20 (R u4 Z980 4) 20),Z7564,(R u20 (R u4 Z980 4) 20),(R u20 (R u4 Z980 4) 20)⟩,(R u44 Z2248 44),Z3593,Z5627⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u121 (R u117 Z2550 117) 121),Z3877,(R Z5791 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5838 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1459,Z2659,Z4114⟩,⟨⟨(R u71 Z369 71),Z6921,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1694 65),(R u57 Z2939 57),(R Z4627 u114 114)⟩,⟨⟨(R u71 Z745 71),(R (R Z7238 u11 11) u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1981 7),Z3255,Z5290⟩,⟨⟨Z1105,(R Z7758 u28 28),Z1105,Z1105⟩,Z2336,Z3677,(R (R Z5672 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6122 u10 10),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1499 u125 125),(R (R Z2713 u114 114) u120 120),Z4371⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),Z6965,(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,(R (R Z1788 u3 3) u36 36),(R u121 Z2961 121),Z4731⟩,⟨⟨(R Z810 u76 76),(R Z7360 u28 28),(R Z810 u76 76),(R Z810 u76 76)⟩,(R u56 Z2044 56),Z3341,(R Z5536 u114 114)⟩,⟨(R u71 Z1161 71),Z2413,Z3778,(R Z5716 u106 106)⟩⟩,⟨⟨⟨Z287,Z6286,Z287,Z287⟩,(R u91 Z1586 91),(R (R u117 Z2771 117) u125 125),(R Z4447 u114 114)⟩,⟨⟨Z652,Z7016,Z652,Z652⟩,(R (R Z1869 u68 68) u108 108),(R u121 (R u91 Z3057 91) 121),Z5031⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R (R Z7448 u16 16) u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,(R u57 Z2089 57),Z3528,Z5601⟩,⟨(R Z1229 u84 84),Z2482,Z3858,(R Z5767 u106 106)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6666,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1637,(R u117 Z2864 117),(R Z4562 u106 106)⟩,⟨⟨Z693,(R Z7082 u10 10),Z693,Z693⟩,Z1927,(R u126 Z3202 126),(R (R Z5248 u36 36) u106 106)⟩,⟨⟨Z1023,(R Z7645 u28 28),Z1023,Z1023⟩,(R u44 (R u12 Z2255 12) 44),Z3611,(R Z5642 u114 114)⟩,⟨(R u91 Z1368 91),(R Z2584 u58 58),Z3881,(R Z5800 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5852,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1470 u30 30),Z2666,Z4203⟩,⟨⟨(R u65 Z418 65),Z6926,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1701 65),(R u57 Z2944 57),Z4647⟩,⟨⟨(R u71 Z751 71),Z7320,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2007 71),(R Z3260 u125 125),(R Z5301 u114 114)⟩,⟨⟨Z1114,Z7774,Z1114,Z1114⟩,(R Z2345 u125 125),Z3696,(R (R Z5678 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6134 u10 10),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u126 Z1541 126),(R u117 Z2746 117),(R Z4387 u107 107)⟩,⟨⟨Z626,Z6973,Z626,Z626⟩,(R Z1813 u107 107),(R u126 (R u121 Z2992 121) 126),(R Z4973 u114 114)⟩,⟨⟨(R u65 Z840 65),Z7390,(R u65 Z840 65),(R u65 Z840 65)⟩,Z2061,Z3385,(R Z5552 u107 107)⟩,⟨(R u71 Z1169 71),Z2430,Z3786,(R Z5726 u114 114)⟩⟩,⟨⟨⟨Z292,Z6358,Z292,Z292⟩,(R u91 Z1591 91),(R u62 (R u56 Z2787 56) 62),(R Z4515 u106 106)⟩,⟨⟨(R (R (R Z677 u10 10) u30 30) u46 46),Z7026,(R (R (R Z677 u10 10) u30 30) u46 46),(R (R (R Z677 u10 10) u30 30) u46 46)⟩,Z1893,Z3115,(R Z5046 u114 114)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z7499,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R (R Z2131 u106 106) u107 107),Z3534,(R (R Z5611 u106 106) u114 114)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z2501 u108 108),Z3862,(R Z5773 u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z6887 u10 10),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1646,Z2869,(R Z4571 u106 106)⟩,⟨⟨Z700,(R (R Z7097 u10 10) u28 28),Z700,Z700⟩,(R Z1948 u46 46),(R u126 Z3206 126),(R Z5262 u114 114)⟩,⟨⟨Z1054,(R Z7690 u28 28),Z1054,Z1054⟩,Z2310,Z3617,(R Z5655 u36 36)⟩,⟨(R u91 Z1373 91),Z2619,Z3886,(R (R Z5806 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5907,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1476,(R u56 Z2671 56),Z4223⟩,⟨⟨(R u65 Z427 65),Z6931,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1739,(R (R u57 Z2948 57) u58 58),Z4667⟩,⟨⟨Z798,Z7337,Z798,Z798⟩,(R u71 Z2016 71),(R u126 Z3293 126),(R Z5511 u106 106)⟩,⟨⟨Z1126,Z7815,Z1126,Z1126⟩,(R u126 Z2384 126),Z3737,(R Z5685 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6162 u10 10),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1553,(R u117 Z2757 117),Z4415⟩,⟨⟨Z632,Z6980,Z632,Z632⟩,(R Z1817 u107 107),(R u57 Z3021 57),(R (R Z4992 u36 36) u106 106)⟩,⟨⟨(R u65 Z849 65),(R Z7408 u16 16),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2074,Z3452,Z5565⟩,⟨(R u71 Z1175 71),(R Z2448 u107 107),Z3826,Z5745⟩⟩,⟨⟨⟨Z296,Z6406,Z296,Z296⟩,(R u91 Z1598 91),(R u126 (R u117 Z2806 117) 126),(R Z4531 u114 114)⟩,⟨⟨Z681,(R (R Z7040 u10 10) u11 11),Z681,Z681⟩,(R u117 Z1900 117),(R Z3121 u108 108),(R Z5237 u106 106)⟩,⟨⟨(R Z966 u84 84),(R Z7524 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u44 Z2197 44),Z3568,(R Z5617 u107 107)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2507,Z3873,(R Z5781 u106 106)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6895 u10 10),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1654,(R u56 Z2885 56),(R Z4594 u107 107)⟩,⟨⟨Z704,(R Z7127 u10 10),Z704,Z704⟩,Z1956,(R u126 (R Z3210 u125 125) 126),(R Z5270 u106 106)⟩,⟨⟨(R u117 Z1067 117),(R Z7696 u28 28),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R Z2320 u46 46),Z3644,(R Z5661 u36 36)⟩,⟨(R u91 Z1388 91),Z2630,Z4071,(R Z5817 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5827 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u91 Z1393 91),Z2646,Z4091⟩,⟨⟨(R u71 Z363 71),(R Z6916 u11 11),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u1 Z1672 1),(R (R u56 Z2900 56) u64 64),(R Z4615 u107 107)⟩,⟨⟨(R u71 Z739 71),(R Z7204 u11 11),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1975,(R Z3234 u64 64),(R (R Z5279 u107 107) u114 114)⟩,⟨⟨(R Z1100 u30 30),(R Z7752 u28 28),(R Z1100 u30 30),(R Z1100 u30 30)⟩,Z2330,Z3672,(R (R Z5667 u36 36) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6111 u10 10) u16 16),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1496 u125 125),(R u20 Z2681 20),Z4246⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),Z6957,(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,(R (R Z1763 u106 106) u114 114),(R u121 Z2955 121),(R Z4691 u114 114)⟩,⟨⟨(R Z806 u76 76),(R Z7355 u28 28),(R Z806 u76 76),(R Z806 u76 76)⟩,(R u71 Z2023 71),Z3326,(R (R Z5526 u36 36) u114 114)⟩,⟨(R u7 Z1141 7),Z2402,Z3763,(R (R Z5696 u36 36) u114 114)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u8 8),(R (R Z6194 u11 11) u28 28),(R (R Z270 u2 2) u8 8),(R (R Z270 u2 2) u8 8)⟩,Z1581,(R (R u117 Z2767 117) u125 125),Z4439⟩,⟨⟨Z647,(R Z6996 u28 28),Z647,Z647⟩,(R Z1865 u108 108),(R u121 Z3046 121),(R Z5013 u106 106)⟩,⟨⟨Z864,(R (R Z7434 u16 16) u28 28),Z864,Z864⟩,(R Z2082 u120 120),Z3505,(R (R Z5589 u36 36) u107 107)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z2453 u107 107),Z3833,(R (R Z5760 u106 106) u107 107)⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u8 8),(R Z6559 u28 28),(R (R u7 (R Z317 u3 3) 7) u8 8),(R (R u7 (R Z317 u3 3) 7) u8 8)⟩,(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z2851 u53 53),(R (R Z4554 u106 106) u107 107)⟩,⟨⟨Z687,(R (R Z7071 u10 10) u16 16),Z687,Z687⟩,Z1919,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z5245⟩,⟨⟨(R u20 (R u4 Z982 4) 20),(R Z7578 u28 28),(R u20 (R u4 Z982 4) 20),(R u20 (R u4 Z982 4) 20)⟩,(R u44 (R u12 Z2249 12) 44),Z3594,Z5630⟩,⟨(R (R (R (R u26 (R Z1311 u10 10) 26) u28 28) u30 30) u58 58),(R u121 (R u117 Z2551 117) 121),Z3878,(R Z5794 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5841 u114 114),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1461,Z2660,Z4115⟩,⟨⟨(R u71 Z370 71),(R Z6922 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1695 65),(R u57 Z2940 57),(R Z4628 u114 114)⟩,⟨⟨(R u71 Z746 71),(R (R Z7252 u11 11) u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1986 7),Z3257,(R Z5292 u114 114)⟩,⟨⟨Z1107,(R Z7761 u28 28),Z1107,Z1107⟩,Z2339,Z3679,(R (R Z5673 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6126 u10 10),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u126 Z1530 126),(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z4375 u36 36)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6969,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1792,(R u121 Z2962 121),(R Z4931 u114 114)⟩,⟨⟨(R u1 Z823 1),Z7365,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z2052 u8 8) u36 36),Z3380,(R Z5544 u106 106)⟩,⟨(R u71 Z1163 71),Z2415,Z3780,(R Z5718 u107 107)⟩⟩,⟨⟨⟨Z288,(R Z6294 u16 16),Z288,Z288⟩,Z1588,Z2772,Z4451⟩,⟨⟨(R (R (R Z673 u10 10) u16 16) u30 30),Z7020,(R (R (R Z673 u10 10) u16 16) u30 30),(R (R (R Z673 u10 10) u16 16) u30 30)⟩,(R (R Z1870 u68 68) u108 108),(R u121 (R u91 Z3059 91) 121),Z5034⟩,⟨⟨(R u26 Z882 26),(R (R Z7450 u16 16) u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,(R u57 Z2095 57),Z3530,(R (R Z5608 u106 106) u107 107)⟩,⟨(R (R Z1230 u84 84) u120 120),Z2488,Z3859,(R (R Z5768 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6702,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1638,(R u117 Z2865 117),(R Z4563 u106 106)⟩,⟨⟨Z695,(R Z7084 u10 10),Z695,Z695⟩,Z1928,(R u126 Z3203 126),(R Z5250 u36 36)⟩,⟨⟨(R Z1046 u53 53),Z7665,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u44 (R u12 Z2258 12) 44),Z3613,Z5646⟩,⟨(R u91 Z1369 91),(R Z2585 u58 58),Z3882,(R Z5801 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5855 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1471 u30 30),(R u56 Z2667 56),Z4211⟩,⟨⟨(R u65 Z421 65),Z6927,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1703 65),(R u57 Z2945 57),(R Z4651 u114 114)⟩,⟨⟨Z787,Z7326,Z787,Z787⟩,(R u71 Z2010 71),(R Z3261 u125 125),(R Z5302 u114 114)⟩,⟨⟨Z1123,Z7801,Z1123,Z1123⟩,(R Z2346 u125 125),Z3713,(R (R Z5679 u36 36) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6146 u10 10),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u126 Z1542 126),(R u117 Z2748 117),Z4391⟩,⟨⟨Z628,Z6975,Z628,Z628⟩,Z1814,Z3018,Z4977⟩,⟨⟨(R u65 Z843 65),Z7391,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2067,Z3388,(R (R Z5553 u107 107) u114 114)⟩,⟨(R u71 Z1171 71),Z2435,Z3787,(R Z5732 u114 114)⟩⟩,⟨⟨⟨Z293,Z6359,Z293,Z293⟩,(R u91 Z1592 91),(R u62 Z2789 62),(R Z4519 u107 107)⟩,⟨⟨(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),Z7036,(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z678 u10 10) u16 16) u30 30) u46 46)⟩,(R Z1894 u53 53),(R Z3118 u108 108),(R Z5225 u106 106)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z7512 u28 28),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R (R (R Z2161 u10 10) u46 46) u58 58),Z3563,(R Z5612 u106 106)⟩,⟨Z1235,(R Z2503 u108 108),Z3864,(R (R Z5774 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z6888 u10 10),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1649,(R Z2876 u120 120),(R Z4582 u106 106)⟩,⟨⟨Z701,(R (R Z7118 u10 10) u28 28),Z701,Z701⟩,(R Z1949 u46 46),(R u126 Z3207 126),Z5266⟩,⟨⟨(R u117 Z1056 117),(R Z7691 u28 28),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2316 u46 46),Z3618,(R Z5656 u36 36)⟩,⟨(R u91 Z1375 91),Z2620,Z3955,(R Z5809 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z6054,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1485,(R u56 (R u20 Z2673 20) 56),Z4227⟩,⟨⟨(R u65 Z428 65),(R Z6934 u16 16),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1751,(R u121 Z2949 121),Z4671⟩,⟨⟨Z799,Z7338,Z799,Z799⟩,(R u71 Z2018 71),(R u126 Z3294 126),(R Z5521 u36 36)⟩,⟨⟨Z1127,Z7817,Z1127,Z1127⟩,(R u126 Z2388 126),Z3738,(R (R Z5687 u36 36) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z6163 u10 10),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1557,(R u117 Z2758 117),Z4419⟩,⟨⟨Z635,Z6981,Z635,Z635⟩,Z1845,(R u57 Z3029 57),(R (R Z4993 u36 36) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z7409 u16 16),(R u65 Z851 65),(R u65 Z851 65)⟩,(R Z2077 u120 120),Z3454,(R Z5566 u114 114)⟩,⟨Z1182,(R Z2449 u107 107),Z3827,Z5746⟩⟩,⟨⟨⟨Z297,Z6442,Z297,Z297⟩,Z1603,(R u126 (R u117 Z2807 117) 126),(R Z4532 u114 114)⟩,⟨⟨Z682,(R (R (R Z7043 u10 10) u11 11) u28 28),Z682,Z682⟩,(R u117 Z1903 117),(R Z3123 u108 108),(R Z5238 u107 107)⟩,⟨⟨(R u20 Z971 20),(R Z7528 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,(R u44 Z2243 44),Z3570,(R (R Z5619 u107 107) u114 114)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R u57 Z2509 57),Z3874,(R Z5782 u106 106)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6905 u11 11),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1655,(R u56 Z2888 56),(R Z4595 u107 107)⟩,⟨⟨(R u7 Z720 7),(R (R Z7132 u10 10) u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1971,Z3211,(R (R Z5271 u106 106) u114 114)⟩,⟨⟨Z1070,(R Z7734 u28 28),Z1070,Z1070⟩,Z2321,Z3645,(R (R (R Z5663 u36 36) u106 106) u107 107)⟩,⟨(R u91 Z1389 91),Z2632,Z4079,Z5818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5831,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u91 Z1427 91),Z2655,Z4095⟩,⟨⟨(R u71 Z364 71),Z6919,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u65 Z1689 65),(R (R u56 Z2904 56) u64 64),(R Z4619 u107 107)⟩,⟨⟨(R u71 Z740 71),(R Z7216 u11 11),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1976,Z3245,(R Z5283 u107 107)⟩,⟨⟨(R Z1101 u30 30),(R Z7753 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2332,Z3674,(R (R Z5670 u36 36) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6114 u10 10),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1497 u125 125),(R u56 (R u20 Z2684 20) 56),Z4247⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z6959,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,(R (R Z1764 u106 106) u114 114),(R u121 Z2956 121),Z4703⟩,⟨⟨(R Z807 u76 76),(R Z7356 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,Z2024,Z3333,(R Z5527 u36 36)⟩,⟨(R u7 Z1145 7),Z2404,Z3775,(R Z5700 u36 36)⟩⟩,⟨⟨⟨Z284,Z6247,Z284,Z284⟩,Z1582,(R (R u117 Z2769 117) u125 125),Z4440⟩,⟨⟨Z649,(R Z7000 u28 28),Z649,Z649⟩,(R (R Z1866 u68 68) u108 108),(R u121 (R u91 Z3048 91) 121),(R (R Z5023 u107 107) u114 114)⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R (R Z7446 u16 16) u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,Z2083,Z3519,(R Z5590 u36 36)⟩,⟨Z1210,Z2454,Z3837,(R (R Z5762 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 Z318 71),Z6594,(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u117 Z2862 117),(R (R Z4555 u106 106) u107 107)⟩,⟨⟨Z690,(R (R Z7080 u10 10) u16 16),Z690,Z690⟩,Z1924,(R u126 Z3200 126),Z5246⟩,⟨⟨(R u20 (R u4 Z986 4) 20),Z7586,(R u20 (R u4 Z986 4) 20),(R u20 (R u4 Z986 4) 20)⟩,(R u44 (R u12 Z2252 12) 44),Z3595,(R Z5632 u114 114)⟩,⟨(R (R (R u26 (R Z1312 u10 10) 26) u28 28) u58 58),(R Z2581 u58 58),Z3879,(R (R Z5796 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5842 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1464,Z2661,Z4119⟩,⟨⟨(R Z386 u68 68),Z6923,(R Z386 u68 68),(R Z386 u68 68)⟩,(R u65 Z1698 65),(R u57 Z2941 57),Z4631⟩,⟨⟨(R u71 Z748 71),(R Z7295 u16 16),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1987 7),(R Z3258 u125 125),Z5296⟩,⟨⟨Z1108,(R Z7766 u28 28),Z1108,Z1108⟩,(R Z2342 u125 125),Z3689,(R (R (R Z5674 u36 36) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6127 u10 10),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u126 Z1535 126),(R (R (R Z2715 u84 84) u114 114) u120 120),Z4379⟩,⟨⟨Z599,Z6970,Z599,Z599⟩,Z1794,(R u121 Z2963 121),(R Z4967 u36 36)⟩,⟨⟨(R u1 Z827 1),Z7375,(R u1 Z827 1),(R u1 Z827 1)⟩,Z2057,Z3382,(R (R Z5545 u106 106) u114 114)⟩,⟨(R u71 Z1165 71),Z2418,Z3782,(R (R Z5719 u107 107) u114 114)⟩⟩,⟨⟨⟨Z290,(R (R Z6310 u16 16) u28 28),Z290,Z290⟩,Z1589,(R u62 (R u56 Z2783 56) 62),Z4463⟩,⟨⟨(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),Z7021,(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46),(R (R (R (R Z675 u10 10) u16 16) u30 30) u46 46)⟩,Z1871,Z3071,(R Z5036 u114 114)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7490,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u121 Z2126 121),Z3531,(R Z5609 u106 106)⟩,⟨(R (R Z1231 u84 84) u120 120),Z2489,Z3860,(R Z5769 u106 106)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z6884 u10 10) u11 11),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1640,(R u117 Z2866 117),(R Z4564 u106 106)⟩,⟨⟨Z696,(R Z7093 u10 10),Z696,Z696⟩,Z1937,(R u126 Z3204 126),(R (R Z5252 u36 36) u114 114)⟩,⟨⟨Z1051,Z7673,Z1051,Z1051⟩,(R u44 (R u12 Z2261 12) 44),Z3615,(R (R Z5653 u36 36) u106 106)⟩,⟨(R u91 Z1370 91),(R Z2586 u58 58),Z3883,(R (R Z5802 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5856 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1472 u30 30),Z2668,(R Z4215 u106 106)⟩,⟨⟨(R u65 Z422 65),Z6929,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1704 65),(R u57 Z2946 57),Z4655⟩,⟨⟨Z788,Z7332,Z788,Z788⟩,(R u71 Z2012 71),(R Z3263 u125 125),Z5305⟩,⟨⟨Z1124,Z7806,Z1124,Z1124⟩,(R u126 Z2377 126),Z3733,(R (R Z5681 u36 36) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6150 u10 10),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u126 Z1546 126),(R u117 Z2749 117),(R Z4399 u114 114)⟩,⟨⟨Z629,Z6976,Z629,Z629⟩,(R Z1815 u107 107),(R u57 Z3019 57),Z4983⟩,⟨⟨(R u65 Z845 65),(R Z7398 u16 16),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2069,Z3390,(R Z5560 u114 114)⟩,⟨(R u71 Z1172 71),Z2437,Z3789,(R Z5741 u114 114)⟩⟩,⟨⟨⟨Z294,(R Z6362 u28 28),Z294,Z294⟩,Z1595,(R u62 Z2790 62),Z4523⟩,⟨⟨Z679,(R (R (R Z7038 u10 10) u11 11) u16 16),Z679,Z679⟩,(R Z1897 u53 53),Z3119,Z5227⟩,⟨⟨(R (R Z943 u3 3) u27 27),Z7516,(R (R Z943 u3 3) u27 27),(R (R Z943 u3 3) u27 27)⟩,(R u44 Z2191 44),Z3564,(R Z5615 u106 106)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2504,Z3866,(R (R Z5777 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z6889 u10 10),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1651,(R u56 Z2881 56),(R Z4583 u106 106)⟩,⟨⟨Z702,(R Z7119 u10 10),Z702,Z702⟩,Z1951,(R u126 Z3208 126),Z5267⟩,⟨⟨(R u117 Z1058 117),(R Z7694 u28 28),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2318 u46 46),Z3619,(R (R Z5657 u36 36) u114 114)⟩,⟨(R u91 Z1377 91),Z2623,Z4055,(R Z5810 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z6079,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1487,(R u20 Z2675 20),(R Z4230 u114 114)⟩,⟨⟨(R u65 Z430 65),(R (R Z6936 u16 16) u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1759 u106 106) u114 114),(R u121 Z2951 121),(R Z4675 u114 114)⟩,⟨⟨Z800,(R Z7343 u28 28),Z800,Z800⟩,(R u71 Z2019 71),(R u126 Z3302 126),(R (R Z5522 u36 36) u106 106)⟩,⟨Z1128,(R u126 Z2390 126),Z3739,(R Z5688 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6166 u10 10),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1563,(R u117 Z2761 117),Z4427⟩,⟨⟨Z641,(R Z6982 u28 28),Z641,Z641⟩,Z1847,(R u57 Z3030 57),(R (R Z4996 u36 36) u114 114)⟩,⟨⟨(R u65 Z853 65),(R Z7412 u16 16),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2079 u120 120),Z3455,(R Z5572 u114 114)⟩,⟨(R u20 Z1193 20),(R Z2450 u107 107),Z3828,(R (R Z5754 u106 106) u107 107)⟩⟩,⟨⟨⟨Z298,Z6471,Z298,Z298⟩,Z1606,(R u126 Z2818 126),Z4535⟩,⟨⟨Z683,(R Z7062 u10 10),Z683,Z683⟩,(R u117 Z1905 117),(R u62 (R u57 Z3125 57) 62),Z5239⟩,⟨⟨(R u20 (R u4 Z973 4) 20),(R Z7529 u28 28),(R u20 (R u4 Z973 4) 20),(R u20 (R u4 Z973 4) 20)⟩,(R u44 Z2245 44),Z3589,Z5625⟩,⟨(R u121 Z1279 121),(R u121 (R u117 Z2544 117) 121),Z3875,(R Z5788 u106 106)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6908 u11 11),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1656,(R u56 Z2894 56),(R (R Z4599 u107 107) u114 114)⟩,⟨⟨(R u7 Z725 7),(R (R Z7135 u10 10) u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1972,Z3231,(R Z5272 u106 106)⟩,⟨⟨Z1076,(R Z7741 u28 28),Z1076,Z1076⟩,Z2322,Z3649,(R (R Z5664 u36 36) u106 106)⟩,⟨(R u91 Z1390 91),Z2635,(R Z4082 u106 106),Z5821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5837,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2658,Z4103⟩,⟨⟨(R u71 Z368 71),Z6920,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u65 Z1692 65),(R u57 Z2938 57),Z4623⟩,⟨⟨(R u71 Z742 71),(R (R Z7217 u11 11) u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1977,Z3246,(R Z5286 u114 114)⟩,⟨⟨(R Z1102 u30 30),(R Z7756 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,Z2334,Z3675,(R (R Z5671 u36 36) u106 106)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z6118 u10 10),(R Z87 u68 68),(R Z87 u68 68)⟩,(R Z1498 u125 125),Z2700,Z4251⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6964,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R (R Z1787 u3 3) u36 36),(R u121 Z2957 121),Z4707⟩,⟨⟨(R Z809 u76 76),(R Z7357 u28 28),(R Z809 u76 76),(R Z809 u76 76)⟩,Z2030,Z3335,(R Z5530 u36 36)⟩,⟨(R u71 Z1158 71),Z2407,Z3776,(R (R Z5711 u106 106) u114 114)⟩⟩,⟨⟨⟨Z286,Z6271,Z286,Z286⟩,Z1583,(R (R u117 Z2770 117) u125 125),Z4443⟩,⟨⟨Z651,Z7003,Z651,Z651⟩,(R Z1867 u68 68),(R u121 Z3055 121),(R Z5030 u114 114)⟩,⟨⟨(R u20 Z877 20),(R (R Z7447 u16 16) u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u57 Z2086 57),Z3527,(R (R Z5592 u36 36) u114 114)⟩,⟨Z1222,(R u44 Z2459 44),Z3854,(R Z5766 u106 106)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z6622,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u117 Z2863 117),(R Z4559 u106 106)⟩,⟨⟨Z692,(R (R Z7081 u10 10) u16 16),Z692,Z692⟩,Z1925,(R u126 Z3201 126),(R Z5247 u36 36)⟩,⟨⟨(R u20 (R u4 Z989 4) 20),(R Z7595 u28 28),(R u20 (R u4 Z989 4) 20),(R u20 (R u4 Z989 4) 20)⟩,(R u44 Z2254 44),Z3596,(R Z5638 u114 114)⟩,⟨(R (R (R (R u26 (R Z1314 u10 10) 26) u28 28) u30 30) u58 58),(R Z2582 u58 58),Z3880,(R Z5797 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5846,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1469 u30 30),Z2665,Z4199⟩,⟨⟨(R u65 Z415 65),Z6925,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1700 65),(R u57 Z2942 57),Z4643⟩,⟨⟨(R u71 Z749 71),Z7314,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1990 7),(R Z3259 u125 125),(R Z5298 u114 114)⟩,⟨⟨Z1112,(R Z7767 u28 28),Z1112,Z1112⟩,(R Z2344 u125 125),Z3690,(R (R Z5675 u36 36) u107 107)⟩⟩,⟨⟨⟨Z194,(R (R Z6130 u10 10) u28 28),Z194,Z194⟩,(R u126 Z1536 126),(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z4383 u106 106)⟩,⟨⟨Z609,(R Z6972 u28 28),Z609,Z609⟩,Z1797,(R (R u121 Z2964 121) u125 125),Z4971⟩,⟨⟨(R u1 Z828 1),Z7383,(R u1 Z828 1),(R u1 Z828 1)⟩,Z2058,Z3384,(R Z5546 u106 106)⟩,⟨(R u71 Z1167 71),Z2429,Z3783,(R Z5724 u107 107)⟩⟩,⟨⟨⟨Z291,Z6350,Z291,Z291⟩,(R u91 Z1590 91),(R u62 (R u56 Z2786 56) 62),Z4467⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z7025,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,Z1873,(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5045 u114 114)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z7491 u28 28),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R u121 Z2128 121),Z3533,(R Z5610 u106 106)⟩,⟨(R (R Z1233 u84 84) u120 120),Z2495,Z3861,(R Z5772 u106 106)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z6886 u10 10) u16 16),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1644,Z2868,(R (R Z4567 u106 106) u114 114)⟩,⟨⟨Z699,(R Z7096 u10 10),Z699,Z699⟩,(R Z1945 u46 46),(R u126 Z3205 126),(R Z5253 u36 36)⟩,⟨⟨(R u117 Z1053 117),(R Z7689 u28 28),(R u117 Z1053 117),(R u117 Z1053 117)⟩,Z2295,Z3616,(R (R Z5654 u36 36) u107 107)⟩,⟨(R u91 Z1372 91),Z2613,Z3884,(R (R Z5805 u107 107) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5862 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1475,(R u20 Z2670 20),(R Z4219 u107 107)⟩,⟨⟨(R u65 Z424 65),Z6930,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1729,(R u57 Z2947 57),Z4666⟩,⟨⟨Z794,(R Z7333 u28 28),Z794,Z794⟩,(R u71 Z2013 71),(R u126 Z3291 126),Z5312⟩,⟨⟨Z1125,Z7810,Z1125,Z1125⟩,(R u126 Z2382 126),Z3735,(R Z5682 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6158 u10 10),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1547 u90 90),(R u117 Z2755 117),Z4403⟩,⟨⟨Z631,Z6979,Z631,Z631⟩,(R Z1816 u107 107),(R u57 Z3020 57),(R Z4991 u36 36)⟩,⟨⟨(R u65 Z847 65),(R Z7400 u16 16),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2071,Z3451,Z5564⟩,⟨(R u71 Z1174 71),Z2443,Z3824,(R Z5742 u114 114)⟩⟩,⟨⟨⟨Z295,Z6394,Z295,Z295⟩,(R u91 Z1597 91),(R u62 Z2792 62),Z4527⟩,⟨⟨Z680,(R (R Z7039 u10 10) u11 11),Z680,Z680⟩,Z1899,(R Z3120 u108 108),(R Z5229 u114 114)⟩,⟨⟨(R u91 Z954 91),Z7520,(R u91 Z954 91),(R u91 Z954 91)⟩,(R u44 Z2194 44),Z3566,(R Z5616 u106 106)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z2506 u108 108),Z3868,(R (R Z5778 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z6891 u10 10) u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1652,(R u56 Z2882 56),(R Z4587 u106 106)⟩,⟨⟨Z703,(R Z7123 u10 10),Z703,Z703⟩,Z1954,(R u126 Z3209 126),(R (R Z5268 u106 106) u107 107)⟩,⟨⟨(R u117 Z1064 117),(R Z7695 u28 28),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R Z2319 u46 46),Z3620,(R Z5658 u36 36)⟩,⟨(R u91 Z1378 91),Z2629,Z4067,(R Z5816 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z6102 u10 10) u11 11),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1490,(R u56 Z2677 56),(R Z4231 u114 114)⟩,⟨⟨(R u65 Z431 65),(R Z6940 u16 16),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1761 u114 114),(R u121 Z2952 121),(R Z4686 u114 114)⟩,⟨⟨Z804,Z7347,Z804,Z804⟩,(R u71 Z2021 71),(R u126 Z3303 126),(R (R Z5523 u36 36) u107 107)⟩,⟨(R u7 Z1135 7),(R u126 Z2394 126),Z3741,(R Z5691 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6178 u11 11),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1574 u27 27),(R u117 Z2764 117),(R Z4431 u106 106)⟩,⟨⟨Z644,(R Z6994 u28 28),Z644,Z644⟩,Z1850,(R u57 Z3032 57),(R Z4997 u36 36)⟩,⟨⟨(R u65 Z854 65),(R (R Z7413 u16 16) u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2080 u120 120),Z3456,(R Z5576 u114 114)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z2451,Z3829,(R (R (R Z5755 u106 106) u107 107) u114 114)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R Z6494 u28 28),(R u7 Z308 7),(R u7 Z308 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2825,Z4547⟩,⟨⟨Z684,(R (R Z7068 u10 10) u16 16),Z684,Z684⟩,(R u117 Z1911 117),(R u62 (R u57 Z3130 57) 62),(R Z5241 u114 114)⟩,⟨⟨(R u20 (R u4 Z976 4) 20),(R Z7530 u28 28),(R u20 (R u4 Z976 4) 20),(R u20 (R u4 Z976 4) 20)⟩,(R u44 (R u12 Z2246 12) 44),Z3591,(R Z5626 u114 114)⟩,⟨(R u121 Z1280 121),(R u121 Z2548 121),Z3876,(R (R Z5790 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u71 Z333 71),(R Z6911 u11 11),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1658,(R u56 Z2897 56),(R Z4603 u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z7166 u10 10),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1973,(R Z3232 u64 64),(R Z5275 u106 106)⟩,⟨⟨(R Z1097 u30 30),(R Z7748 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,Z2325,Z3663,(R (R Z5665 u36 36) u106 106)⟩,⟨(R u91 Z1391 91),Z2640,(R Z4083 u106 106),(R Z5823 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17446 ok17446)
