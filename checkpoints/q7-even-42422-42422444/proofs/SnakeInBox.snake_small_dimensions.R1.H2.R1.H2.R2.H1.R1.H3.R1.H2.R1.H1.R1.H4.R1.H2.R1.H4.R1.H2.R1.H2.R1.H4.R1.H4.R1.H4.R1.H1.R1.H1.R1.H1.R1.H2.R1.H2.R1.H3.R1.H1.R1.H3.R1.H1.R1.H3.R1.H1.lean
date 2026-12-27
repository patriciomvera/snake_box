import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s36439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100062672109579) (lf 127554757672982) (lf 90117)) (node (lf 162730942431240) (lf 1116987273641803820) (lf 162730942431240) (lf 162730942431240)) (node (lf 114912724082885) (lf 1117018066141511780) (lf 114912724082885) (lf 114912724082885)) (node (lf 1720444884563640414) (lf 1130525565414785092) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 112711552868493) (lf 14227947531) (lf 7010528450110397169700) (lf 112711552868493)) (node (lf 12886352016) (lf 954865387798216758) (lf 12886352016) (lf 12886352016)) (node (lf 1098995421161226388) (lf 138002265882632) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195179) (lf 84668301131784) (lf 3195179) (lf 3195179))) (node (node (lf 10256632912558071889926) (lf 1116976278525083672) (lf 8191246178216592326704) (lf 10256632912558071889926)) (node (lf 105565801365676) (lf 900822188511789114) (lf 105565801365676) (lf 105565801365676)) (node (lf 9003074083391570215076) (lf 138003608223766) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539301) (lf 7010429357724455305228) (lf 3539301) (lf 3539301))) (node (node (lf 106113677910169) (lf 1116976278525526040) (lf 106113677910169) (lf 106113677910169)) (node (lf 1459205866317692932) (lf 119860459274312) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 974947) (lf 1103492970520854566) (lf 974947) (lf 974947)) (node (lf 837764098019508268) (lf 7305604288900155785236) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1204359) (lf 102261695397899) (lf 6125039693076896153626) (lf 1204359)) (node (lf 26941055082509) (lf 102261695397940) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 125358956331108) (lf 7449747535) (lf 7449747535)) (node (lf 3326211) (lf 1130525565817438282) (lf 3326211) (lf 3326211))) (node (node (lf 1302667) (lf 14630764555) (lf 1044943976207532068) (lf 1302667)) (node (lf 1387137825643986964) (lf 918844287360761910) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066907) (lf 1130493675819008012) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424567) (lf 936838887815544840) (lf 3424567) (lf 3424567))) (node (node (lf 10330573015638421438472) (lf 1008908581313396760) (lf 111063023157322) (lf 10330573015638421438472)) (node (lf 105015911309471) (lf 123157785428026) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805726941383) (lf 1130525562596212762) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539313) (lf 6125012663782550487052) (lf 3539313) (lf 3539313))) (node (node (lf 3422904355) (lf 7084369473998944649260) (lf 3422904355) (lf 3422904355)) (node (lf 8412634141899923931268) (lf 1035947774485250120) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056403) (lf 1130517867088445482) (lf 2056403) (lf 2056403)) (node (lf 1116987274648551468) (lf 6493992585651732906004) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 4630618117) (lf 105562176995392) (lf 855768597501820954) (lf 4630618117)) (node (lf 103915728511117) (lf 109959619084340) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040845519) (lf 1035953267077333092) (lf 16040845519) (lf 16040845519)) (node (lf 3162383) (lf 693631310173929480) (lf 3162383) (lf 3162383))) (node (node (lf 5436219409) (lf 1117018059967332363) (lf 8781532975879558823974) (lf 5436219409)) (node (lf 1107989974287311026) (lf 116560447225910) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 123710025113761) (lf 1130491477332590612) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506497) (lf 891809487940616200) (lf 3506497) (lf 3506497))) (node (node (lf 2214813717) (lf 8486403077401597247512) (lf 936856480538820676) (lf 2214813717)) (node (lf 106115691323553) (lf 900825487046672448) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108541542600) (lf 1130525562998865952) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408255) (lf 720652912099065868) (lf 3408255) (lf 3408255))) (node (node (lf 6778363941) (lf 864785693569187884) (lf 6778363941) (lf 6778363941)) (node (lf 1646665) (lf 14228750442) (lf 1646665) (lf 1646665)) (node (lf 16712130791) (lf 134701986283568) (lf 16712130791) (lf 16712130791)) (node (lf 14630871092) (lf 909828289731313684) (lf 14630871092) (lf 14630871092)))) (node (node (node (lf 1630343) (lf 14631403659) (lf 792721501253402656) (lf 1630343)) (node (lf 7449468971) (lf 14630600756) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322158224) (lf 137999446966280) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3391773) (lf 882786895388639240) (lf 3391773) (lf 3391773))) (node (node (lf 12013756563) (lf 7084324427007554584600) (lf 855777393594843178) (lf 12013756563)) (node (lf 34638576050203) (lf 1035927978309894198) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007331) (lf 137999044263958) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 127556636950536) (lf 3178833) (lf 3178833))) (node (node (lf 2080595991) (lf 123159933288472) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 119859653197888) (lf 4765294659) (lf 4765294659)) (node (lf 7449927759) (lf 1103496268921569316) (lf 7449927759) (lf 7449927759)) (node (lf 116558434230296) (lf 693635708220522516) (lf 116558434230296) (lf 116558434230296))) (node (node (lf 3691372583) (lf 1117009267364134956) (lf 3691372583) (lf 3691372583)) (node (lf 1044949476249747652) (lf 1117019165116268646) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1121531563521933496) (lf 16443572408) (lf 1121531563521933496) (lf 1121531563521933496)) (node (lf 8456142859) (lf 720660604922314774) (lf 8456142859) (lf 8456142859))))) (node (node (node (node (lf 155659) (lf 100064618856502) (lf 96762929217558) (lf 155659)) (node (lf 90067113590792198824411146) (lf 112162400288820) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323589) (lf 126458065305702) (lf 130306155323589) (lf 130306155323589)) (node (lf 17249018081) (lf 1130514570432561222) (lf 17249018081) (lf 17249018081))) (node (node (lf 7527046280383705464964) (lf 14228185214) (lf 828759099465662500) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 9150422830154240180278) (lf 3959857203) (lf 3959857203)) (node (lf 135254830104774) (lf 16845045768) (lf 135254830104774) (lf 135254830104774)) (node (lf 3375405) (lf 792721498568917000) (lf 3375405) (lf 3375405))) (node (node (lf 18143619768341) (lf 7379517368183718068248) (lf 1044946176036126768) (lf 18143619768341)) (node (lf 69823350956087) (lf 123159530913850) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012121219142) (lf 1130491477735243802) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457383) (lf 7674512144379207122956) (lf 3457383) (lf 3457383))) (node (node (lf 123708011454617) (lf 837764092583641132) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907840311491) (lf 112163608674376) (lf 125907840311491) (lf 125907840311491)) (node (lf 679987) (lf 134701315194918) (lf 679987) (lf 679987)) (node (lf 116559776407596) (lf 6125039689778361270292) (lf 116559776407596) (lf 116559776407596)))) (node (node (node (lf 1335435) (lf 102263037575179) (lf 7305631313796454940698) (lf 1335435)) (node (lf 1351104630041640972) (lf 112163071459380) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 136354072559722) (lf 6375989319) (lf 6375989319)) (node (lf 3514795) (lf 134705745363024) (lf 3514795) (lf 3514795))) (node (node (lf 1695903) (lf 126458870685798) (lf 127554355396644) (lf 1695903)) (node (lf 34638307680279) (lf 8412616117599299239990) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126020317460381850) (lf 1103478675124649996) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473723) (lf 792724797103849480) (lf 3473723) (lf 3473723))) (node (node (lf 12349341849) (lf 837753102030815256) (lf 15570763864) (lf 12349341849)) (node (lf 105565935550622) (lf 9150611983537613340730) (lf 105565935550622) (lf 105565935550622)) (node (lf 9076870068535266394310) (lf 1130493677161185312) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375481) (lf 7231817308207136849932) (lf 3375481) (lf 3375481))) (node (node (lf 15235063971) (lf 8412535047308448284716) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 1026943873765376072) (lf 1630279) (lf 1630279)) (node (lf 1728691) (lf 1130534359763107882) (lf 1728691) (lf 1728691)) (node (lf 100064618266676) (lf 8781388850795878055956) (lf 100064618266676) (lf 100064618266676)))) (node (node (node (lf 11074117765) (lf 116561654906887) (lf 936833390794637338) (lf 11074117765)) (node (lf 6936768500368374268044) (lf 125358016593972) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416017) (lf 1117019159479009382) (lf 5436416017) (lf 5436416017)) (node (lf 3293455) (lf 765688905285599240) (lf 3293455) (lf 3293455))) (node (node (lf 11879587985) (lf 126450951569419) (lf 1044943976341749798) (lf 11879587985)) (node (lf 106115288719513) (lf 1026940574022533174) (lf 106115288719513) (lf 106115288719513)) (node (lf 1153045214564843680) (lf 1130496974890811412) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3195205) (lf 1071953475719790600) (lf 3195205) (lf 3195205))) (node (node (lf 221205) (lf 116561923997720) (lf 1071984267951456326) (lf 221205)) (node (lf 106115557105825) (lf 1035940077366984768) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630363545429098570) (lf 1130494776941264932) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 94567060045835) (lf 747674509863337996) (lf 94567060045835) (lf 94567060045835))) (node (node (lf 55528894341157) (lf 900814490588217388) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852103) (lf 125358956970084) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781943) (lf 138004279984176) (lf 16577781943) (lf 16577781943)) (node (lf 15033524276) (lf 855765298966937620) (lf 15033524276) (lf 15033524276)))) (node (node (node (lf 79791760533807327459983364) (lf 126457528238091) (lf 891800693055733792) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 126458870415412) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 137999849668616) (lf 1745107) (lf 1745107)) (node (lf 3244321) (lf 81369766199304) (lf 3244321) (lf 3244321))) (node (node (lf 3556941843) (lf 8412490000317058220056) (lf 999892582073565226) (lf 3556941843)) (node (lf 1414164371814563866) (lf 7379562422871689527354) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 195719848542244) (lf 137999849668630) (lf 195719848542244) (lf 195719848542244)) (node (lf 3277145) (lf 127557308121096) (lf 3277145) (lf 3277145))) (node (node (lf 6375596055) (lf 1117012564556840984) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 1035951072483262528) (lf 13356277955) (lf 13356277955)) (node (lf 61030076833871) (lf 134705745002532) (lf 61030076833871) (lf 61030076833871)) (node (lf 1026904286984699928) (lf 765693303332192276) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 127005875298467) (lf 1035947772606201900) (lf 127005875298467) (lf 127005875298467)) (node (lf 1486230763019452426) (lf 15034171604) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 2105595) (lf 1130512370872401982) (lf 2105595) (lf 2105595)) (node (lf 864791193073483830) (lf 792721498568917014) (lf 864791193073483830) (lf 864791193073483830))))) (node (node (node (node (lf 548883) (lf 116560715931706) (lf 104459510726678) (lf 548883)) (node (lf 94569476931722) (lf 1026920777309929524) (lf 94569476931722) (lf 94569476931722)) (node (lf 936861435992506508) (lf 125359359737956) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3162371) (lf 138001997561926) (lf 3162371) (lf 3162371))) (node (node (lf 647185) (lf 15034171531) (lf 7674638258362913259556) (lf 647185)) (node (lf 12550856883) (lf 954868686333149238) (lf 12550856883) (lf 12550856883)) (node (lf 16510599366) (lf 16846225416) (lf 16510599366) (lf 16510599366)) (node (lf 3522861) (lf 747687700647411720) (lf 3522861) (lf 3522861))) (node (node (lf 48930482233367) (lf 8412535036313332006936) (lf 127555160703024) (lf 48930482233367)) (node (lf 69823216672799) (lf 123159933567034) (lf 69823216672799) (lf 69823216672799)) (node (lf 128108608643271) (lf 1130500273828397082) (lf 128108608643271) (lf 128108608643271)) (node (lf 3457387) (lf 8781316788803793485836) (lf 3457387) (lf 3457387))) (node (node (lf 1008911880453079192) (lf 116559775694892) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 125908377215173) (lf 123159531028552) (lf 125908377215173) (lf 125908377215173)) (node (lf 2007267) (lf 1130534359494672422) (lf 2007267) (lf 2007267)) (node (lf 1026915279751708679) (lf 7010483405318030360596) (lf 1026915279751708679) (lf 1026915279751708679)))) (node (node (node (lf 1597603) (lf 116561117970443) (lf 6493992588950267789338) (lf 1597603)) (node (lf 97318390292621) (lf 1026926274868150324) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 125359358820452) (lf 14027448519) (lf 14027448519)) (node (lf 3227913) (lf 16443572312) (lf 3227913) (lf 3227913))) (node (node (lf 2214731789) (lf 136354475335800) (lf 792724799788285990) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 119860459126838) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1576329145188204574) (lf 1130511268005314572) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3277119) (lf 936839987327189000) (lf 3277119) (lf 3277119))) (node (node (lf 3959644179) (lf 981890282084106264) (lf 1044943977952362558) (lf 3959644179)) (node (lf 175926223028272) (lf 1116994970223198266) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266164902) (lf 1130500274231050272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473785) (lf 1044919785340747788) (lf 3473785) (lf 3473785))) (node (node (lf 12013887651) (lf 7379535393577343860780) (lf 12013887651) (lf 12013887651)) (node (lf 12027736546106405347334) (lf 123158725115976) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2007253) (lf 1130507971886301232) (lf 2007253) (lf 2007253)) (node (lf 105557411659787) (lf 7674593213570546450452) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 13221798021) (lf 123158725189704) (lf 6125057710773940551712) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 125358553464884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573321) (lf 134699569741832) (lf 123709085573321) (lf 123709085573321)) (node (lf 3211543) (lf 81365337014280) (lf 3211543) (lf 3211543))) (node (node (lf 1204243) (lf 126452293746699) (lf 999890383050309670) (lf 1204243)) (node (lf 105565532897432) (lf 119858982273078) (lf 105565532897432) (lf 105565532897432)) (node (lf 7181475939) (lf 1130511268542185492) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 15570763784) (lf 3227975) (lf 3227975))) (node (node (lf 270349) (lf 1117004867975446552) (lf 999913472794493008) (lf 270349)) (node (lf 141300197630113) (lf 1026937276158738496) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906676941) (lf 1130500274499485732) (lf 15906676941) (lf 15906676941)) (node (lf 819738704125280280) (lf 792710506137124876) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 94569074278532) (lf 119860459044908) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120437257) (lf 14631403646) (lf 44535120437257) (lf 44535120437257)) (node (lf 25233924214) (lf 138001461477438) (lf 25233924214) (lf 25233924214)) (node (lf 125353654517812) (lf 7674737328758622568468) (lf 125353654517812) (lf 125353654517812)))) (node (node (node (lf 352267) (lf 13691240459) (lf 6272640672762163413028) (lf 352267)) (node (lf 401453) (lf 1035953265466703924) (lf 401453) (lf 401453)) (node (lf 1794259) (lf 16845832200) (lf 1794259) (lf 1794259)) (node (lf 3227943) (lf 90162369576968) (lf 3227943) (lf 3227943))) (node (node (lf 83572884127876) (lf 864774695634239512) (lf 127555698294832) (lf 83572884127876)) (node (lf 9224227824150620029098) (lf 1008911882130030650) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 128108474425541) (lf 16845832214) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277151) (lf 666609712141336588) (lf 3277151) (lf 3277151))) (node (node (lf 14966595743) (lf 1117015863091724312) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 1958118) (lf 1103478676869480486) (lf 1958118) (lf 1958118)) (node (lf 83571944439832) (lf 81369766215700) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 126456052375686) (lf 1026943871886327852) (lf 126456052375686) (lf 126456052375686)) (node (lf 113813212455107) (lf 136354073313400) (lf 113813212455107) (lf 113813212455107)) (node (lf 2105581) (lf 138001460691006) (lf 2105581) (lf 2105581)) (node (lf 116560447463478) (lf 127554086502422) (lf 116560447463478) (lf 116560447463478))))) (node (node (node (node (lf 1204357) (lf 1026922976333217799) (lf 111056580591638) (lf 1204357)) (node (lf 1417261) (lf 900822184887795764) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 15034171518) (lf 1695823) (lf 1695823)) (node (lf 3227907) (lf 1103512763877933126) (lf 3227907) (lf 3227907))) (node (node (lf 1187979) (lf 14630871146) (lf 7453340379872779288612) (lf 1187979)) (node (lf 12550824083) (lf 8486367065097252634678) (lf 12550824083) (lf 12550824083)) (node (lf 189124053770264) (lf 1130484879725854732) (lf 189124053770264) (lf 189124053770264)) (node (lf 3473717) (lf 855774093314916360) (lf 3473717) (lf 3473717))) (node (node (lf 48929945329673) (lf 7379535382582227583000) (lf 107764488273988) (lf 48929945329673)) (node (lf 96114251522628260181950494) (lf 1117012566838542394) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 135805324288199) (lf 1130512368456482842) (lf 135805324288199) (lf 135805324288199)) (node (lf 3408241) (lf 765688905285681164) (lf 3408241) (lf 3408241))) (node (node (lf 2617548835) (lf 1035922479140732972) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1117009269243183176) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023651) (lf 1130507971483648042) (lf 2023651) (lf 2023651)) (node (lf 1035922479140667403) (lf 720657310145576980) (lf 1035922479140667403) (lf 1035922479140667403)))) (node (node (node (lf 1409359877) (lf 1026926277217255488) (lf 765696604954247194) (lf 1409359877)) (node (lf 103915460059277) (lf 112163608395828) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972619) (lf 1117019166458445926) (lf 14966972619) (lf 14966972619)) (node (lf 3195149) (lf 1130534363252768862) (lf 3195149) (lf 3195149))) (node (node (lf 3288473609) (lf 15033417739) (lf 127555698212902) (lf 3288473609)) (node (lf 105015777091751) (lf 119860995997750) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321375) (lf 1103512759985618956) (lf 15101321375) (lf 15101321375)) (node (lf 3375425) (lf 792726996127137800) (lf 3375425) (lf 3375425))) (node (node (lf 981871590588432522) (lf 864774698452910104) (lf 1071984267414585406) (lf 981871590588432522)) (node (lf 106115691421873) (lf 954873085050814528) (lf 106115691421873) (lf 106115691421873)) (node (lf 136904835915977) (lf 1130512368859136032) (lf 136904835915977) (lf 136904835915977)) (node (lf 3219847) (lf 7010483400919983849484) (lf 3219847) (lf 3219847))) (node (node (lf 6778298403) (lf 954868685662060588) (lf 6778298403) (lf 6778298403)) (node (lf 15503794375) (lf 14631469260) (lf 15503794375) (lf 15503794375)) (node (lf 8121147447) (lf 1103492971191943216) (lf 8121147447) (lf 8121147447)) (node (lf 13690634251) (lf 765693306419363860) (lf 13690634251) (lf 13690634251)))) (node (node (node (lf 188423) (lf 109960223342664) (lf 6494001599448057430048) (lf 188423)) (node (lf 4228259887) (lf 14228111412) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 16441851912) (lf 123709085524113) (lf 123709085524113)) (node (lf 3326231) (lf 747678904554258440) (lf 3326231) (lf 3326231))) (node (node (lf 82814444134824463330082835) (lf 9329164394) (lf 792726998811541546) (lf 82814444134824463330082835)) (node (lf 1116998273120780440) (lf 1026920777712959542) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15504023779) (lf 137998642118676) (lf 15504023779) (lf 15504023779)) (node (lf 3195211) (lf 936856480001851400) (lf 3195211) (lf 3195211))) (node (node (lf 2214846491) (lf 1035944472729141272) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 116561118478400) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449960551) (lf 1103489671851704356) (lf 7449960551) (lf 7449960551)) (node (lf 900803497418096664) (lf 909804096448970764) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 1026915284114751620) (lf 119860995915820) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147973) (lf 15034056830) (lf 128106595147973) (lf 128106595147973)) (node (lf 141303956185273) (lf 138002266783818) (lf 141303956185273) (lf 141303956185273)) (node (lf 136348502523956) (lf 999880487445659668) (lf 136348502523956) (lf 136348502523956)))) (node (node (node (lf 1400971) (lf 15034122379) (lf 7305658340891777351716) (lf 1400971)) (node (lf 106114751766673) (lf 136347495776308) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 138001863180296) (lf 14698569875) (lf 14698569875)) (node (lf 3424553) (lf 104457765568520) (lf 3424553) (lf 3424553))) (node (node (lf 116558434312324) (lf 123155503284248) (lf 7674728336952530599984) (lf 116558434312324)) (node (lf 9224227823600260169882) (lf 918844287629197370) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108474179749) (lf 138002265882646) (lf 128108474179749) (lf 128108474179749)) (node (lf 3375461) (lf 6124985642184786214924) (lf 3375461) (lf 3375461))) (node (node (lf 999903581619609754) (lf 9150611964845915668504) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15235375299) (lf 1116998268758081600) (lf 15235375299) (lf 15235375299)) (node (lf 7449747505) (lf 1103489671985922086) (lf 7449747505) (lf 7449747505)) (node (lf 819749699241558060) (lf 6493947549655459119124) (lf 819749699241558060) (lf 819749699241558060))) (node (node (lf 3288653833) (lf 9150611975841031946284) (lf 3288653833) (lf 3288653833)) (node (lf 927853687049044106) (lf 15034122346) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1941693) (lf 1130534361105285182) (lf 1941693) (lf 1941693)) (node (lf 123157517230134) (lf 792724797103849494) (lf 123157517230134) (lf 123157517230134)))))) (node (node (node (node (node (lf 155653) (lf 100064887128118) (lf 101166881308694) (lf 155653)) (node (lf 1400875) (lf 1116987274044571692) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 125358553677924) (lf 114912724082829) (lf 114912724082829)) (node (lf 1720444884563640382) (lf 134705745264708) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 112711552835717) (lf 14228217962) (lf 7305676355290286866468) (lf 112711552835717)) (node (lf 105564995944592) (lf 981886985562439734) (lf 105564995944592) (lf 105564995944592)) (node (lf 134154714382484) (lf 134704133701640) (lf 134154714382484) (lf 134154714382484)) (node (lf 3244331) (lf 127553683800072) (lf 3244331) (lf 3244331))) (node (node (lf 10256632915856673923078) (lf 83571339853848) (lf 1044943977012838448) (lf 10256632915856673923078)) (node (lf 1564735) (lf 119860459159610) (lf 1564735) (lf 1564735)) (node (lf 9003074085041038983332) (lf 16443572246) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359079) (lf 7231790286609372577804) (lf 3359079) (lf 3359079))) (node (node (lf 123705863954585) (lf 83571340296216) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940559313576148996) (lf 123158994157640) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 974899) (lf 1130514568285077542) (lf 974899) (lf 974899)) (node (lf 864785690750451723) (lf 7453178241490100633620) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 1335431) (lf 102263910383674) (lf 6272613645666841002010) (lf 1335431)) (node (lf 11068262641749675245580) (lf 1116994970222805044) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 126458467795046) (lf 5302214727) (lf 5302214727)) (node (lf 3350935) (lf 138004280197194) (lf 3350935) (lf 3350935))) (node (node (lf 1695883) (lf 14630871166) (lf 909817290588504100) (lf 1695883)) (node (lf 1387137825643986964) (lf 954873084379725878) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 1103473177566429196) (lf 122610245001371) (lf 122610245001371)) (node (lf 3359035) (lf 90165859352584) (lf 3359035) (lf 3359035))) (node (node (lf 101715631349909) (lf 8412553050711841521688) (lf 114361558040656) (lf 101715631349909)) (node (lf 864796144299327646) (lf 1117015865373425722) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 135805726941351) (lf 138004279803930) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359091) (lf 6272586616372495335436) (lf 3359091) (lf 3359091))) (node (node (lf 11208532131) (lf 7379517379178834346028) (lf 11208532131) (lf 11208532131)) (node (lf 8412670170696942895236) (lf 119860190068808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056371) (lf 138000118513706) (lf 2056371) (lf 2056371)) (node (lf 1116987273641295883) (lf 828752501322055700) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 2483200005) (lf 105561572507659) (lf 8191210137324945391642) (lf 2483200005)) (node (lf 130304007577741) (lf 14228750388) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092566125297862) (lf 1117018059967381604) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3211535) (lf 720652908340805640) (lf 3211535) (lf 3211535))) (node (node (lf 10805715085) (lf 1117018061242564708) (lf 7674737338654227218470) (lf 10805715085)) (node (lf 1107986675685277862) (lf 1117009268035223606) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 140752589668560) (lf 1103472078591655956) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522881) (lf 936845484885409800) (lf 3522881) (lf 3522881))) (node (node (lf 2214813709) (lf 900803495471939608) (lf 936857580050448454) (lf 2214813709)) (node (lf 141300197744817) (lf 116561924325440) (lf 141300197744817) (lf 141300197744817)) (node (lf 136355080093896) (lf 134705744969760) (lf 136355080093896) (lf 136355080093896)) (node (lf 3441023) (lf 6493992581253686394892) (lf 3441023) (lf 3441023))) (node (node (lf 3557072901) (lf 9150449846254446313516) (lf 3557072901) (lf 3557072901)) (node (lf 44535120453701) (lf 136353670594680) (lf 44535120453701) (lf 44535120453701)) (node (lf 2040055) (lf 138000521166896) (lf 2040055) (lf 2040055)) (node (lf 15032811527) (lf 936849887495585812) (lf 15032811527) (lf 15032811527)))) (node (node (node (lf 1677795333) (lf 125358016593927) (lf 1044931881311010848) (lf 1677795333)) (node (lf 4228243495) (lf 136354072559668) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229187940496) (lf 134701180551176) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3490077) (lf 891794094777597960) (lf 3490077) (lf 3490077))) (node (node (lf 14161240211) (lf 7379472332187444281368) (lf 8781505956480817807402) (lf 14161240211)) (node (lf 32439015923739) (lf 1116992771199942710) (lf 32439015923739) (lf 32439015923739)) (node (lf 1035953273856082082) (lf 137999446966294) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3342673) (lf 111056580591624) (lf 3342673) (lf 3342673))) (node (node (lf 4228112411) (lf 1026940572009267224) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 1117012567241195584) (lf 5033730115) (lf 5033730115)) (node (lf 8523735119) (lf 1130517866685792292) (lf 8523735119) (lf 8523735119)) (node (lf 119856969113624) (lf 720657306387398676) (lf 119856969113624) (lf 119856969113624))) (node (node (lf 6912598055) (lf 116559776301100) (lf 6912598055) (lf 6912598055)) (node (lf 127556839325892) (lf 136353133035626) (lf 127556839325892) (lf 127556839325892)) (node (lf 1153058410180968632) (lf 16846225592) (lf 1153058410180968632) (lf 1153058410180968632)) (node (lf 837769595309211702) (lf 855768595756695574) (lf 837769595309211702) (lf 837769595309211702))))) (node (node (node (node (lf 286731) (lf 100064014286859) (lf 127555160375318) (lf 286731)) (node (lf 90068884478223274941366282) (lf 116560446799924) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 136353669906538) (lf 114912724033677) (lf 114912724033677)) (node (lf 17249018049) (lf 1103496271203270726) (lf 17249018049) (lf 17249018049))) (node (node (lf 918828891648401546) (lf 14228111371) (lf 7010555471708161441828) (lf 918828891648401546)) (node (lf 3557187619) (lf 837769594705231926) (lf 3557187619) (lf 3557187619)) (node (lf 14899888326) (lf 134705073340424) (lf 14899888326) (lf 14899888326)) (node (lf 3391789) (lf 101165807435784) (lf 3391789) (lf 3391789))) (node (node (lf 13745439023113) (lf 918834389742698520) (lf 936845485422542896) (lf 13745439023113)) (node (lf 69823216705591) (lf 116560715661370) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400242012121219110) (lf 1130493676758532122) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359083) (lf 666609716570521612) (lf 3359083) (lf 3359083))) (node (node (lf 123708011454609) (lf 864785690750517292) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182403) (lf 1117004871196672072) (lf 125908377182403) (lf 125908377182403)) (node (lf 1666396739890462770) (lf 137999850078246) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 119858311290924) (lf 6272613642368306118676) (lf 119858311290924) (lf 119858311290924)))) (node (node (node (lf 1597579) (lf 900825487650652224) (lf 7453205266386399789082) (lf 1597579)) (node (lf 1351106279510409228) (lf 116561117970484) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731143) (lf 14630764650) (lf 7449731143) (lf 7449731143)) (node (lf 3383707) (lf 1103512764549021776) (lf 3383707) (lf 3383707))) (node (node (lf 927828394321723526) (lf 126458870415371) (lf 1071984265669754916) (lf 927828394321723526)) (node (lf 34638307581975) (lf 900819988146356278) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 1130500272888872972) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 101166210138120) (lf 3522875) (lf 3522875))) (node (node (lf 101165808427156) (lf 7379562404179991855128) (lf 130857454469230) (lf 101165808427156)) (node (lf 105015844192414) (lf 1026922978078392378) (lf 105015844192414) (lf 105015844192414)) (node (lf 9076870068535266394278) (lf 1130494776672829472) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408249) (lf 7305604284502109274124) (lf 3408249) (lf 3408249))) (node (node (lf 11476983971) (lf 819749697295401004) (lf 11476983971) (lf 11476983971)) (node (lf 12027628456416746422278) (lf 1035951073020133448) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 9224480056518695862450) (lf 134702523875376) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 100059182432267) (lf 6494001592850987663380) (lf 100059182432267) (lf 100059182432267)))) (node (node (node (lf 13221601413) (lf 116561655423048) (lf 999883785980543002) (lf 13221601413)) (node (lf 8707709976289488486564) (lf 13691240500) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1513254010252492816) (lf 126452293779558) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3326223) (lf 792710503452475400) (lf 3326223) (lf 3326223))) (node (node (lf 14027071633) (lf 1117019160485757030) (lf 909818390100131878) (lf 14027071633)) (node (lf 136902151184567) (lf 1035947773277290550) (lf 136902151184567) (lf 136902151184567)) (node (lf 140752589553824) (lf 1103478675661520916) (lf 140752589553824) (lf 140752589553824)) (node (lf 3227973) (lf 108863999754248) (lf 3227973) (lf 3227973))) (node (node (lf 221197) (lf 119860458881048) (lf 936859779073704010) (lf 221197)) (node (lf 106115288670369) (lf 112163071803456) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545429098538) (lf 1103475378200330276) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 774702707851493400) (lf 1044926382410612748) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 55528894275589) (lf 9150485875051465343020) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535120453641) (lf 126458468597862) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023607) (lf 1103512762401538096) (lf 2023607) (lf 2023607)) (node (lf 125351036878855) (lf 7305793440084505690132) (lf 125351036878855) (lf 125351036878855)))) (node (node (node (lf 1138699) (lf 13691076619) (lf 909815091565248544) (lf 1138699)) (node (lf 4362477615) (lf 15033253940) (lf 4362477615) (lf 4362477615)) (node (lf 14698586323) (lf 138000118136840) (lf 14698586323) (lf 14698586323)) (node (lf 3277089) (lf 999880487445102600) (lf 3277089) (lf 3277089))) (node (node (lf 3556974613) (lf 9150359763266782461976) (lf 1071950177185234986) (lf 3556974613)) (node (lf 1414162721943142426) (lf 918839889582620730) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1603336999258325028) (lf 138000118136854) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293529) (lf 122052099637256) (lf 3293529) (lf 3293529))) (node (node (lf 6375858207) (lf 119856969007128) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 123158188081216) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324303) (lf 1103512761596231716) (lf 69826438324303) (lf 69826438324303)) (node (lf 1035911486239457304) (lf 792714901499068436) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 100066766635142) (lf 119858311020588) (lf 100066766635142) (lf 100066766635142)) (node (lf 12175328513094792527882) (lf 125358957035620) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2056429) (lf 1130514569895690302) (lf 2056429) (lf 2056429)) (node (lf 864791188308672523) (lf 101165807435798) (lf 864791188308672523) (lf 864791188308672523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119859250782266) (lf 999903577189629974) (lf 77978150488493595035746308)) (node (lf 102266125508746) (lf 100062672109620) (lf 102266125508746) (lf 102266125508746)) (node (lf 1062963875027697804) (lf 126458871365734) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3187075) (lf 1130525565549002822) (lf 3187075) (lf 3187075))) (node (node (lf 647199) (lf 125358956437604) (lf 792723700276658212) (lf 647199)) (node (lf 12282388643) (lf 981890284097372214) (lf 12282388643) (lf 12282388643)) (node (lf 135254830104774) (lf 134706147213320) (lf 135254830104774) (lf 135254830104774)) (node (lf 3375413) (lf 765702099425329160) (lf 3375413) (lf 3375413))) (node (node (lf 48929945346057) (lf 819738702179123224) (lf 104465953390654) (lf 48929945346057)) (node (lf 96111964126363120197550110) (lf 1026940574290968634) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 128108608643239) (lf 138001058578458) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539307) (lf 693631310174011404) (lf 3539307) (lf 3539307))) (node (node (lf 1008911880453079184) (lf 119858310578220) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111478853765) (lf 1026937276695609416) (lf 117111478853765) (lf 117111478853765)) (node (lf 2007251) (lf 1103478677137915946) (lf 2007251) (lf 2007251)) (node (lf 1026915282100977708) (lf 7231844334202947633172) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 7158066364012550996100) (lf 116561118584896) (lf 738675007189975066) (lf 7158066364012550996100)) (node (lf 130304007577771) (lf 1035933474257109044) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 1117018066946818148) (lf 14966989007) (lf 14966989007)) (node (lf 3260681) (lf 134706147213400) (lf 3260681) (lf 3260681))) (node (node (lf 3288473613) (lf 136354475212811) (lf 1044931881713664038) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 123158994010166) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101321435) (lf 1130512367516958732) (lf 15101321435) (lf 15101321435)) (node (lf 3309887) (lf 91265370996744) (lf 3309887) (lf 3309887))) (node (node (lf 10404224882845061103626) (lf 1008911879848329240) (lf 909831584239665214) (lf 10404224882845061103626)) (node (lf 175926223028256) (lf 102263037968442) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870067985174806694) (lf 138001058627616) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506553) (lf 6051252709085342334988) (lf 3506553) (lf 3506553))) (node (node (lf 15235113123) (lf 837764095804915756) (lf 15235113123) (lf 15235113123)) (node (lf 12027736546106338197510) (lf 1035937872572366920) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023543) (lf 1103489672657010736) (lf 2023543) (lf 2023543)) (node (lf 109960223064116) (lf 747678907909849108) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 882795696851353733) (lf 123158725222472) (lf 6493992592248802672672) (lf 882795696851353733)) (node (lf 8707709976289488437388) (lf 126458065109044) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 123709085556937) (lf 137998104625160) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227927) (lf 693635708220506120) (lf 3227927) (lf 3227927))) (node (node (lf 1543675923) (lf 136347495776267) (lf 127554489614374) (lf 1543675923)) (node (lf 136352328261814) (lf 1026943872557416502) (lf 136352328261814) (lf 136352328261814)) (node (lf 6778806339) (lf 1130512368053829652) (lf 6778806339) (lf 6778806339)) (node (lf 3260743) (lf 104459510726664) (lf 3260743) (lf 3260743))) (node (node (lf 172045) (lf 119860995751960) (lf 127557308186704) (lf 172045)) (node (lf 7121298999747529801888) (lf 1035944475413495872) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15906676909) (lf 134702523777060) (lf 15906676909) (lf 15906676909)) (node (lf 837753102634795032) (lf 1044931879968833548) (lf 837753102634795032) (lf 837753102634795032))) (node (node (lf 125355869642914) (lf 123158993928236) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166948361) (lf 125359359623268) (lf 48933166948361) (lf 48933166948361)) (node (lf 206716307161176) (lf 134703329247300) (lf 206716307161176) (lf 206716307161176)) (node (lf 126452897726516) (lf 891794095985967124) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 614411) (lf 14631469063) (lf 6494001601647080685604) (lf 614411)) (node (lf 4362477613) (lf 1117018059967332404) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 134702925594632) (lf 1728707) (lf 1728707)) (node (lf 3260711) (lf 91262015422472) (lf 3260711) (lf 3260711))) (node (node (lf 116558434312338) (lf 112160387006488) (lf 1071957878195994672) (lf 116558434312338)) (node (lf 9224227824150620029082) (lf 864793390150582330) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 125909316706469) (lf 138001460477974) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 5682263784414951669772) (lf 3318163) (lf 3318163))) (node (node (lf 12819095707) (lf 123155503890456) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 1026926275271098432) (lf 14161600707) (lf 14161600707)) (node (lf 1958094) (lf 1130500274633703462) (lf 1958094) (lf 1958094)) (node (lf 94561490010119) (lf 6051225691885624573972) (lf 94561490010119) (lf 94561490010119))) (node (node (lf 1035927981061849222) (lf 1117015864433901612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 14631469182) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105533) (lf 1130525565012131902) (lf 2105533) (lf 2105533)) (node (lf 116560447496246) (lf 765702099425329174) (lf 116560447496246) (lf 116560447496246))))) (node (node (node (node (lf 1335429) (lf 1026922978950807610) (lf 15569977366) (lf 1335429)) (node (lf 26941055131685) (lf 116560715268148) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1035953273251348580) (lf 5436465227) (lf 5436465227)) (node (lf 3252619) (lf 1130534361642156102) (lf 3252619) (lf 3252619))) (node (node (lf 1187975) (lf 136354072559627) (lf 855774095059959844) (lf 1187975)) (node (lf 837769598262853778) (lf 864791191127326774) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1549304248486395928) (lf 137998104707084) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3506485) (lf 882795691481792520) (lf 3506485) (lf 3506485))) (node (node (lf 48930482233353) (lf 918836588765986840) (lf 108863999901766) (lf 48930482233353)) (node (lf 106115691405495) (lf 119859250708538) (lf 106115691405495) (lf 106115691405495)) (node (lf 128108608413863) (lf 1130514567479771162) (lf 128108608413863) (lf 128108608413863)) (node (lf 3441009) (lf 792710503452557324) (lf 3441009) (lf 3441009))) (node (node (lf 2885984291) (lf 1116987273641361452) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 116561655349320) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023635) (lf 1130511270018580522) (lf 2023635) (lf 2023635)) (node (lf 94565113888779) (lf 8781370836397368541204) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 2483101701) (lf 1035933476472012864) (lf 792718202718519322) (lf 2483101701)) (node (lf 103915728511141) (lf 116561654906932) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714443) (lf 136354475212906) (lf 16040714443) (lf 16040714443)) (node (lf 3244301) (lf 134706148212846) (lf 3244301) (lf 3244301))) (node (node (lf 5435957257) (lf 1035953265466703883) (lf 7305793449980110340134) (lf 5435957257)) (node (lf 135802102669479) (lf 123159530881078) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070927) (lf 1130534357749841932) (lf 14967070927) (lf 14967070927)) (node (lf 3408193) (lf 93464394285064) (lf 3408193) (lf 3408193))) (node (node (lf 981886983952621706) (lf 9150449835259330035736) (lf 7674737355146901635140) (lf 981886983952621706)) (node (lf 106115691389105) (lf 981894682815037504) (lf 106115691389105) (lf 106115691389105)) (node (lf 136904835899593) (lf 1130514567882424352) (lf 136904835899593) (lf 136904835899593)) (node (lf 3416479) (lf 7231844329804901122060) (lf 3416479) (lf 3416479))) (node (node (lf 55528894275619) (lf 981890283426283564) (lf 55528894275619) (lf 55528894275619)) (node (lf 15503777987) (lf 15034122444) (lf 15503777987) (lf 15503777987)) (node (lf 8523800679) (lf 1130514568956166192) (lf 8523800679) (lf 8523800679)) (node (lf 13691346996) (lf 828759098391920660) (lf 13691346996) (lf 13691346996)))) (node (node (node (lf 319495) (lf 1117002667811340360) (lf 747685504979615776) (lf 319495)) (node (lf 7449485359) (lf 15034171444) (lf 7449485359) (lf 7449485359)) (node (lf 1008921229322191048) (lf 16844505096) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3490073) (lf 792714901499052040) (lf 3490073) (lf 3490073))) (node (node (lf 10403094675) (lf 136348502573176) (lf 1044931881982099498) (lf 10403094675)) (node (lf 136352328261784) (lf 9150611981338590085174) (lf 136352328261784) (lf 136352328261784)) (node (lf 15369789635) (lf 134705744871444) (lf 15369789635) (lf 15369789635)) (node (lf 3244363) (lf 107758045659144) (lf 3244363) (lf 3244363))) (node (node (lf 2214846487) (lf 116558433959960) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933327044768) (lf 123159933616192) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8523735147) (lf 1103490771363348516) (lf 8523735147) (lf 8523735147)) (node (lf 900803493189845003) (lf 999876089399148556) (lf 900803493189845003) (lf 900803493189845003))) (node (node (lf 125355869642884) (lf 123159530799148) (lf 125355869642884) (lf 125355869642884)) (node (lf 128107132035271) (lf 125358016643172) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153058410315284712) (lf 134704134553680) (lf 1153058410315284712) (lf 1153058410315284712)) (node (lf 136347495333899) (lf 127553281654804) (lf 136347495333899) (lf 136347495333899)))) (node (node (node (lf 1663115) (lf 125358553784420) (lf 7674593222366639472676) (lf 1663115)) (node (lf 105564995944592) (lf 8456585268) (lf 105564995944592) (lf 105564995944592)) (node (lf 117112149942421) (lf 134703462531080) (lf 117112149942421) (lf 117112149942421)) (node (lf 3457321) (lf 5905760264) (lf 3457321) (lf 3457321))) (node (node (lf 30238247673875) (lf 1026904284635496472) (lf 882802289893998640) (lf 30238247673875)) (node (lf 12953559227) (lf 954873084648161338) (lf 12953559227) (lf 12953559227)) (node (lf 130307497435301) (lf 134704133701654) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391845) (lf 6272559594774731063308) (lf 3391845) (lf 3391845))) (node (node (lf 1318945) (lf 1026904286380720152) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 105561572851776) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 24696963152) (lf 1130511269750145062) (lf 24696963152) (lf 24696963152)) (node (lf 819749693805658123) (lf 828747003763834900) (lf 819749693805658123) (lf 819749693805658123))) (node (node (lf 3288637449) (lf 1026915281496997932) (lf 3288637449) (lf 3288637449)) (node (lf 981897982156300426) (lf 136354475966584) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1153058959936815292) (lf 1103490773510832196) (lf 1153058959936815292) (lf 1153058959936815292)) (node (lf 123157517262902) (lf 91265370996758) (lf 123157517262902) (lf 123157517262902)))))) (node (node (node (node (node (lf 286725) (lf 1116992772206690358) (lf 882802288551657494) (lf 286725)) (node (lf 58827831877675) (lf 864791188308672564) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886871749) (lf 126458065141862) (lf 130305886871749) (lf 130305886871749)) (node (lf 1720444884563509310) (lf 1103512763743715396) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 774698310208405636) (lf 136353670029432) (lf 765702102512386084) (lf 774698310208405636)) (node (lf 1466419) (lf 1008908583326662710) (lf 1466419) (lf 1466419)) (node (lf 14967005383) (lf 138002668584968) (lf 14967005383) (lf 14967005383)) (node (lf 3260715) (lf 738678302235164680) (lf 3260715) (lf 3260715))) (node (node (lf 10256632915856606773254) (lf 6863008534118911098904) (lf 8781541988576371720240) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 123158994042938) (lf 35738356244535) (lf 35738356244535)) (node (lf 1892455) (lf 16846225430) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 7305577262904345001996) (lf 3408231) (lf 3408231))) (node (node (lf 123708011454623) (lf 1116976278928293912) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853827) (lf 1026932878649098312) (lf 117111478853827) (lf 117111478853827)) (node (lf 811091) (lf 1103496269055787046) (lf 811091) (lf 811091)) (node (lf 900814492534374444) (lf 693635712381304852) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 1597575) (lf 1116994970222805003) (lf 7010483408616565243930) (lf 1597575)) (node (lf 1351106279510458404) (lf 102263037575220) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 1117019166055792742) (lf 6375989323) (lf 6375989323)) (node (lf 3449251) (lf 1130534361910591562) (lf 3449251) (lf 3449251))) (node (node (lf 1302663) (lf 125359358771207) (lf 1044949473765752868) (lf 1302663)) (node (lf 169328347742228) (lf 981894682143948854) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331868874) (lf 1130494775330652172) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3391803) (lf 127554354970632) (lf 3391803) (lf 3391803))) (node (node (lf 10738671764) (lf 837753100688637976) (lf 127557308973136) (lf 10738671764)) (node (lf 105565935583414) (lf 123157785591866) (lf 105565935583414) (lf 105565935583414)) (node (lf 131407143297191) (lf 1130534358689366042) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391859) (lf 828747003226963980) (lf 3391859) (lf 3391859))) (node (node (lf 11476967587) (lf 954863188103839788) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 1117012567778066504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1859795) (lf 1130525563669954602) (lf 1859795) (lf 1859795)) (node (lf 1116987274916986924) (lf 7674584206371291693076) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 4630814725) (lf 112163608395783) (lf 891797394520850458) (lf 4630814725)) (node (lf 103915460010125) (lf 14631403572) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 125352782151780) (lf 1712209) (lf 1712209)) (node (lf 3244303) (lf 738667307118723080) (lf 3244303) (lf 3244303))) (node (node (lf 11879456909) (lf 125353386295396) (lf 891803991590617126) (lf 11879456909)) (node (lf 1107989974287311014) (lf 116560447389750) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 123709957996704) (lf 1103473178103300116) (lf 123709957996704) (lf 123709957996704)) (node (lf 3547567) (lf 96762929217544) (lf 3547567) (lf 3547567))) (node (node (lf 270363) (lf 9150485864056349065240) (lf 1044949476047454278) (lf 270363)) (node (lf 106115557171377) (lf 119860459208768) (lf 106115557171377) (lf 106115557171377)) (node (lf 136355080077512) (lf 1130534359092019232) (lf 136355080077512) (lf 136355080077512)) (node (lf 3473791) (lf 738667310608580620) (lf 3473791) (lf 3473791))) (node (node (lf 6778429477) (lf 864785694911365164) (lf 6778429477) (lf 6778429477)) (node (lf 48933166964805) (lf 14228750462) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712130743) (lf 1130525564072607792) (lf 16712130743) (lf 16712130743)) (node (lf 15033491508) (lf 101165002588180) (lf 15033491508) (lf 15033491508)))) (node (node (node (lf 4899086345) (lf 125358016880740) (lf 101165807894560) (lf 4899086345)) (node (lf 7449468967) (lf 14630764596) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 137999715434504) (lf 1728595) (lf 1728595)) (node (lf 3522845) (lf 909808493555515400) (lf 3522845) (lf 3522845))) (node (node (lf 945853788618653843) (lf 954857689203441688) (lf 909820589123387434) (lf 945853788618653843)) (node (lf 1414164371814629418) (lf 100064014712886) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1876069) (lf 134701180551190) (lf 1876069) (lf 1876069)) (node (lf 3342675) (lf 127556905418760) (lf 3342675) (lf 3342675))) (node (node (lf 6375596059) (lf 1035947771264024600) (lf 6375596059) (lf 6375596059)) (node (lf 5570601027) (lf 119859653361728) (lf 5570601027) (lf 5570601027)) (node (lf 8523735087) (lf 134701180977188) (lf 8523735087) (lf 8523735087)) (node (lf 123155503964184) (lf 738671705165316116) (lf 123155503964184) (lf 123155503964184))) (node (node (lf 6912663591) (lf 123159933452332) (lf 6912663591) (lf 6912663591)) (node (lf 127557309112518) (lf 13691240554) (lf 127557309112518) (lf 127557309112518)) (node (lf 2056411) (lf 138004682702958) (lf 2056411) (lf 2056411)) (node (lf 837769590141796363) (lf 84668301131798) (lf 837769590141796363) (lf 837769590141796363))))) (node (node (node (node (lf 548875) (lf 864793387331960843) (lf 1071953475719790614) (lf 548875)) (node (lf 90068884532267569981440010) (lf 119858981683252) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886822541) (lf 14228111466) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248821441) (lf 1130517868967493702) (lf 17248821441) (lf 17248821441))) (node (node (lf 918828891447050372) (lf 14228217982) (lf 7231916400593078714404) (lf 918828891447050372)) (node (lf 3557187603) (lf 7379562420672666271798) (lf 3557187603) (lf 3557187603)) (node (lf 16510599378) (lf 138003608223752) (lf 16510599378) (lf 16510599378)) (node (lf 3440941) (lf 87966836064264) (lf 3440941) (lf 3440941))) (node (node (lf 48929945346069) (lf 954863186761662488) (lf 1044949474571059248) (lf 48929945346069)) (node (lf 69823216705583) (lf 1117009268303659066) (lf 69823216705583) (lf 69823216705583)) (node (lf 13208400238163494748198) (lf 1130494776270176282) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391851) (lf 8191020978444014092300) (lf 3391851) (lf 3391851))) (node (node (lf 864779649745617040) (lf 900814488306352172) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747322053) (lf 112163608838216) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023669) (lf 1130525563401519142) (lf 2023669) (lf 2023669)) (node (lf 123156846141484) (lf 6493974571253223391252) (lf 123156846141484) (lf 123156846141484)))) (node (node (node (lf 1335443) (lf 112163071459339) (lf 720660608680460314) (lf 1335443)) (node (lf 97318390292645) (lf 119859652853812) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 136354072608888) (lf 7449862223) (lf 7449862223)) (node (lf 3178761) (lf 1130534362313244752) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 15033491562) (lf 828759099599880230) (lf 1187857)) (node (lf 65425170161687) (lf 900819989488533558) (lf 65425170161687) (lf 65425170161687)) (node (lf 192420910841886) (lf 138001058463756) (lf 192420910841886) (lf 192420910841886)) (node (lf 3162431) (lf 882796790993436680) (lf 3162431) (lf 3162431))) (node (node (lf 1269787) (lf 918839887300919320) (lf 882809986475393086) (lf 1269787)) (node (lf 1581121) (lf 1035930175990972474) (lf 1581121) (lf 1581121)) (node (lf 8781695141208057757862) (lf 1130496975696117792) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424633) (lf 7453178237092054122508) (lf 3424633) (lf 3424633))) (node (node (lf 12013854883) (lf 819749698637578284) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 123158724952136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040053) (lf 138001058758704) (lf 2040053) (lf 2040053)) (node (lf 102258474123275) (lf 7231871355800711905300) (lf 102258474123275) (lf 102258474123275)))) (node (node (node (lf 11074183301) (lf 116561654906891) (lf 127553684307994) (lf 11074183301)) (node (lf 8707655931444491223180) (lf 14631469108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858317001) (lf 1117019159881777254) (lf 114912858317001) (lf 114912858317001)) (node (lf 3490067) (lf 76971719622664) (lf 3490067) (lf 3490067))) (node (node (lf 14027202705) (lf 1117019159478976523) (lf 936839987864404006) (lf 14027202705)) (node (lf 136901614297241) (lf 119858982109238) (lf 136901614297241) (lf 136901614297241)) (node (lf 1859683) (lf 1130500273425743892) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 114361557975048) (lf 3162439) (lf 3162439))) (node (node (lf 2214764557) (lf 123158993764376) (lf 999910174259609674) (lf 2214764557)) (node (lf 141300197695665) (lf 119860996079680) (lf 141300197695665) (lf 141300197695665)) (node (lf 1630363545428901930) (lf 1130496975964553252) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 774702701744422923) (lf 765688908372852748) (lf 774702701744422923) (lf 774702701744422923))) (node (node (lf 125905692565667) (lf 900814491930394668) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 14631403626) (lf 48933166964745) (lf 48933166964745)) (node (lf 2039929) (lf 1130534360165761072) (lf 2039929) (lf 2039929)) (node (lf 125353386082356) (lf 7674728321559367811092) (lf 125353386082356) (lf 125353386082356)))) (node (node (node (lf 106507) (lf 136353133158520) (lf 127554086961184) (lf 106507)) (node (lf 401455) (lf 136354475212852) (lf 401455) (lf 401455)) (node (lf 14295916739) (lf 134701985955848) (lf 14295916739) (lf 14295916739)) (node (lf 3326241) (lf 1071938082556772360) (lf 3326241) (lf 3326241))) (node (node (lf 117108257235091) (lf 819738698689445912) (lf 855785096081817648) (lf 117108257235091)) (node (lf 103916399648923) (lf 954868686601584698) (lf 103916399648923) (lf 103916399648923)) (node (lf 1603336999258325028) (lf 134701985955862) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342681) (lf 15569977352) (lf 3342681) (lf 3342681))) (node (node (lf 10805829787) (lf 1026943870544150552) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 1117015865776078912) (lf 14161584323) (lf 14161584323)) (node (lf 69826438291535) (lf 1130534359360454692) (lf 69826438291535) (lf 69826438291535)) (node (lf 83571944275992) (lf 101165002047508) (lf 83571944275992) (lf 83571944275992))) (node (node (lf 126455045701766) (lf 1117012565899018284) (lf 126455045701766) (lf 126455045701766)) (node (lf 1486246156383641610) (lf 126458468663398) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 2056381) (lf 1103496270666399806) (lf 2056381) (lf 2056381)) (node (lf 900819990092513334) (lf 855771894291628054) (lf 900819990092513334) (lf 900819990092513334))))) (node (node (node (node (lf 1106053) (lf 119859250151435) (lf 127556100014102) (lf 1106053)) (node (lf 837764100167843978) (lf 100064014286900) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062962225558880396) (lf 15034171498) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3195139) (lf 134705745281094) (lf 3195139) (lf 3195139))) (node (node (lf 647215) (lf 126458468032614) (lf 1044931881579446308) (lf 647215)) (node (lf 12282388627) (lf 1008911881861595190) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 138004682096648) (lf 66526426767385) (lf 66526426767385)) (node (lf 3391797) (lf 792723697592205320) (lf 3391797) (lf 3391797))) (node (node (lf 18143619751945) (lf 819738703521300504) (lf 127556101013566) (lf 18143619751945)) (node (lf 96114251527134608856825886) (lf 1035947773545726010) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407277777095) (lf 1130507970409906202) (lf 131407277777095) (lf 131407277777095)) (node (lf 3285391) (lf 720652908340887564) (lf 3285391) (lf 3285391))) (node (node (lf 1008911880453030032) (lf 123156845461548) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125908377247941) (lf 1035944475950366792) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007219) (lf 1130500274902138922) (lf 2007219) (lf 2007219)) (node (lf 1026915279751708683) (lf 7305631310497920057364) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 1089541) (lf 119859652853771) (lf 1044925283838492698) (lf 1089541)) (node (lf 95119232770189) (lf 105560230330420) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 125359358984292) (lf 16040730831) (lf 16040730831)) (node (lf 3326217) (lf 138004682096728) (lf 3326217) (lf 3326217))) (node (node (lf 5435957261) (lf 136354475368568) (lf 8781442903887011250214) (lf 5435957261)) (node (lf 105015777091763) (lf 1026932877441138742) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025195727) (lf 1130514566540247052) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326271) (lf 127554489204744) (lf 3326271) (lf 3326271))) (node (node (lf 120409073868947) (lf 8412580072309605793816) (lf 936853182003937342) (lf 120409073868947)) (node (lf 175926222913568) (lf 1116994970625966138) (lf 175926222913568) (lf 175926222913568)) (node (lf 136904835916005) (lf 1130507970812559392) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539321) (lf 6125039685380314759180) (lf 3539321) (lf 3539321))) (node (node (lf 8338730055520019054755) (lf 837764097147093036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512067) (lf 1035937873914544200) (lf 13490512067) (lf 13490512067)) (node (lf 8523817079) (lf 1103490772168654896) (lf 8523817079) (lf 8523817079)) (node (lf 13690634247) (lf 8781397857995132813332) (lf 13690634247) (lf 13690634247)))) (node (node (node (lf 1105927) (lf 1026930675263766600) (lf 738678305724858400) (lf 1105927)) (node (lf 3288719403) (lf 14227947572) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 134700106678280) (lf 114912724066449) (lf 114912724066449)) (node (lf 3277079) (lf 720657306387382280) (lf 3277079) (lf 3277079))) (node (node (lf 1812111379) (lf 136348770959466) (lf 1071947978161979430) (lf 1812111379)) (node (lf 1116998273120780440) (lf 1117015865104990262) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6778806307) (lf 1130514567077117972) (lf 6778806307) (lf 6778806307)) (node (lf 3293511) (lf 127556100014088) (lf 3293511) (lf 3293511))) (node (node (lf 1279039888104259596) (lf 123159530635288) (lf 1071978764487606360) (lf 1279039888104259596)) (node (lf 9445602264933595545776) (lf 116561118314560) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15906480301) (lf 138001058660388) (lf 15906480301) (lf 15906480301)) (node (lf 837753102903230488) (lf 101164465717260) (lf 837753102903230488) (lf 837753102903230488))) (node (node (lf 1026915284114751620) (lf 1026932876770050092) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933703852041) (lf 15034056810) (lf 48933703852041) (lf 48933703852041)) (node (lf 25233924184) (lf 134703463465030) (lf 25233924184) (lf 25233924184)) (node (lf 126450682724363) (lf 8191246162823429537812) (lf 126450682724363) (lf 126450682724363)))) (node (node (node (lf 1155211) (lf 14631469191) (lf 828753601907441700) (lf 1155211)) (node (lf 532529) (lf 125352782102580) (lf 532529) (lf 532529)) (node (lf 1728659) (lf 138001460477960) (lf 1728659) (lf 1728659)) (node (lf 3309863) (lf 96760244649992) (lf 3309863) (lf 3309863))) (node (node (lf 954846693886673028) (lf 116558433517592) (lf 1044939578966261808) (lf 954846693886673028)) (node (lf 9224227824150619963546) (lf 9150449853951027707962) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 130307766132933) (lf 138001863180310) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342687) (lf 5903624713299868942348) (lf 3342687) (lf 3342687))) (node (node (lf 14966579355) (lf 8486529178191163850776) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 9150611986836148224064) (lf 15235342531) (lf 15235342531)) (node (lf 16040902862) (lf 138001058676774) (lf 16040902862) (lf 16040902862)) (node (lf 94567060111404) (lf 6125012668180596998164) (lf 94567060111404) (lf 94567060111404))) (node (node (lf 3288653861) (lf 123156846067756) (lf 3288653861) (lf 3288653861)) (node (lf 120410282221763) (lf 125359359688804) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007277) (lf 134705745215550) (lf 2007277) (lf 2007277)) (node (lf 119858982346806) (lf 792723697592205334) (lf 119858982346806) (lf 119858982346806))))) (node (node (node (node (lf 1597573) (lf 1035930175722176523) (lf 130849266401302) (lf 1597573)) (node (lf 26941055131661) (lf 119859250151476) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 125358956167268) (lf 5436465223) (lf 5436465223)) (node (lf 3260675) (lf 1130517869235929162) (lf 3260675) (lf 3260675))) (node (node (lf 1302673) (lf 136354072715384) (lf 7674737337554715590692) (lf 1302673)) (node (lf 169328347856932) (lf 9150449851752004452406) (lf 169328347856932) (lf 169328347856932)) (node (lf 1549304248486395928) (lf 1130488178260787212) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 3522869) (lf 891802890870751240) (lf 3522869) (lf 3522869))) (node (node (lf 10330573015638421454868) (lf 954865385784950808) (lf 999907981276201030) (lf 10330573015638421454868)) (node (lf 106115691405471) (lf 1026943872825851962) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143526599) (lf 1130517866014703642) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457393) (lf 76971719704588) (lf 3457393) (lf 3457393))) (node (node (lf 2886000675) (lf 94566456131628) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 123159933681736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2023603) (lf 1130512369530224682) (lf 2023603) (lf 2023603)) (node (lf 94567328989228) (lf 6125057704176870785044) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 4630585349) (lf 105560230330379) (lf 101165405241370) (lf 4630585349)) (node (lf 97318390243469) (lf 123158724673588) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 15033417834) (lf 14966972615) (lf 14966972615)) (node (lf 3260685) (lf 138004683096174) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 125351439925259) (lf 7674728331454972461094) (lf 3288604689)) (node (lf 855785096552530086) (lf 1026937275487649846) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1008928926708908190) (lf 137998641578004) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440961) (lf 101166881308680) (lf 3440961) (lf 3440961))) (node (node (lf 981886983751221386) (lf 864774699795087384) (lf 891820484265033796) (lf 981886983751221386)) (node (lf 106115691389089) (lf 1008916280579260480) (lf 106115691389089) (lf 106115691389089)) (node (lf 1117020816129425608) (lf 1130517866417356832) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3359103) (lf 7305631306099873546252) (lf 3359103) (lf 3359103))) (node (node (lf 3557138469) (lf 1008911881190506540) (lf 3557138469) (lf 3557138469)) (node (lf 15503843527) (lf 125358554316900) (lf 15503843527) (lf 15503843527)) (node (lf 8523800631) (lf 1103496269726875696) (lf 8523800631) (lf 8523800631)) (node (lf 14228185140) (lf 792714904183635988) (lf 14228185140) (lf 14228185140)))) (node (node (node (lf 581639) (lf 109960223506504) (lf 1044926383752790048) (lf 581639)) (node (lf 3154468903) (lf 125358956118068) (lf 3154468903) (lf 3154468903)) (node (lf 941365585509941392) (lf 137999044263944) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3195163) (lf 101165002031112) (lf 3195163) (lf 3195163))) (node (node (lf 12013707411) (lf 136348771008632) (lf 101166478983210) (lf 12013707411)) (node (lf 1531963) (lf 1026920779055136822) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 138004279754772) (lf 15369789603) (lf 15369789603)) (node (lf 3293515) (lf 936857579513495560) (lf 3293515) (lf 3293515))) (node (node (lf 4228128799) (lf 1117009266021957656) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 1026940574693621824) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7449960527) (lf 1130512369127571492) (lf 7449960527) (lf 7449960527)) (node (lf 900803497686532120) (lf 127552744783884) (lf 900803497686532120) (lf 900803497686532120))) (node (node (lf 1368103) (lf 1026937274816561196) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 1117018065604640868) (lf 128107132035269) (lf 128107132035269)) (node (lf 9445854497302812360888) (lf 138002669437008) (lf 9445854497302812360888) (lf 9445854497302812360888)) (node (lf 136348770959412) (lf 1071938082557329428) (lf 136348770959412) (lf 136348770959412)))) (node (node (node (lf 1155085) (lf 126458065379430) (lf 747687704002871332) (lf 1155085)) (node (lf 12886352044) (lf 7084387493895012302902) (lf 12886352044) (lf 12886352044)) (node (lf 134154714497220) (lf 138001997414408) (lf 134154714497220) (lf 134154714497220)) (node (lf 3522857) (lf 15569436680) (lf 3522857) (lf 3522857))) (node (node (lf 84022336846697872777953286) (lf 1035911484024455192) (lf 7674737344151785357360) (lf 84022336846697872777953286)) (node (lf 12685107373) (lf 981894682412384314) (lf 12685107373) (lf 12685107373)) (node (lf 9003074085041039229124) (lf 138002668584982) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3424613) (lf 6493920523659648335884) (lf 3424613) (lf 3424613))) (node (node (lf 4362346521) (lf 1035911484293300248) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 1116998269160849472) (lf 1613893) (lf 1613893)) (node (lf 24696963120) (lf 1103490771497566246) (lf 24696963120) (lf 24696963120)) (node (lf 819749699509993516) (lf 7010456383720266088468) (lf 819749699509993516) (lf 819749699509993516))) (node (node (lf 162730942447652) (lf 1035922479409578028) (lf 162730942447652) (lf 162730942447652)) (node (lf 981896882577490058) (lf 15034122366) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 69826975096895) (lf 1103496271069052996) (lf 69826975096895) (lf 69826975096895)) (node (lf 1026920779659116598) (lf 792726996127137814) (lf 1026920779659116598) (lf 1026920779659116598)))))) (node (node (node (node (node (lf 548869) (lf 1116992772475125814) (lf 891809487940616214) (lf 548869)) (node (lf 58827831894059) (lf 900819985864507444) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713566560397) (lf 1117019165653139558) (lf 112713566560397) (lf 112713566560397)) (node (lf 1720444884026638398) (lf 1130534361507938372) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 918813498284261508) (lf 136353669906443) (lf 1044928583044513828) (lf 918813498284261508)) (node (lf 3691421747) (lf 837769593363054646) (lf 3691421747) (lf 3691421747)) (node (lf 16577716423) (lf 16442392584) (lf 16577716423) (lf 16577716423)) (node (lf 3309867) (lf 747685501624123400) (lf 3309867) (lf 3309867))) (node (node (lf 1253401) (lf 7084369463003828371480) (lf 909823887658270768) (lf 1253401)) (node (lf 69823350956091) (lf 119860996030522) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808136231) (lf 138004682096662) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424615) (lf 7453151215494289850380) (lf 3424615) (lf 3424615))) (node (node (lf 123705863905425) (lf 819749693805723692) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289283) (lf 1035940077903855688) (lf 117111747289283) (lf 117111747289283)) (node (lf 811059) (lf 1130517866820010022) (lf 811059) (lf 811059)) (node (lf 112161729863724) (lf 6051252713483388846100) (lf 112161729863724) (lf 112161729863724)))) (node (node (node (lf 1204363) (lf 102263642112058) (lf 7231844337501482516506) (lf 1204363)) (node (lf 1351106279510458380) (lf 900825483422728244) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 126458467958886) (lf 7449731147) (lf 7449731147)) (node (lf 3482023) (lf 1130525566220091472) (lf 3482023) (lf 3482023))) (node (node (lf 1695879) (lf 125359359058020) (lf 999889283538681892) (lf 1695879)) (node (lf 1499191) (lf 1008916279908171830) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 1130496974353940492) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3440955) (lf 765703198936973320) (lf 3440955) (lf 3440955))) (node (node (lf 12349284500) (lf 9150422813661565763608) (lf 122058139484248) (lf 12349284500)) (node (lf 105565935583390) (lf 1026922976736215098) (lf 105565935583390) (lf 105565935583390)) (node (lf 135805189808295) (lf 1103472079396962336) (lf 135805189808295) (lf 135805189808295)) (node (lf 3252619) (lf 7010456379322219577356) (lf 3252619) (lf 3252619))) (node (node (lf 12013838499) (lf 981884785868062764) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172896167501956) (lf 119860190232648) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1859763) (lf 138004279935018) (lf 1859763) (lf 1859763)) (node (lf 94566456066059) (lf 738671708655091732) (lf 94566456066059) (lf 94566456066059)))) (node (node (node (lf 10000375941) (lf 112163608944712) (lf 909811793030365210) (lf 10000375941)) (node (lf 130303739076749) (lf 15034056756) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465225) (lf 1117018060370149476) (lf 5436465225) (lf 5436465225)) (node (lf 3260687) (lf 747674506507681800) (lf 3260687) (lf 3260687))) (node (node (lf 14026940557) (lf 125352782102539) (lf 8191246172719034187814) (lf 14026940557)) (node (lf 1107989974220161190) (lf 123159933534262) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 140752589668512) (lf 1130494775867523092) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178821) (lf 127555160375304) (lf 3178821) (lf 3178821))) (node (node (lf 1812111373) (lf 900803496814116888) (lf 127556637098054) (lf 1812111373)) (node (lf 106115557171361) (lf 1026932878112227392) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030076604459) (lf 1103473179177041956) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539327) (lf 1044925282898968588) (lf 3539327) (lf 3539327))) (node (node (lf 6778298373) (lf 918844286689673260) (lf 6778298373) (lf 6778298373)) (node (lf 40136939708425) (lf 15034171596) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023655) (lf 134705745100848) (lf 2023655) (lf 2023655)) (node (lf 15032811531) (lf 1071957876316946452) (lf 15032811531) (lf 15032811531)))) (node (node (node (lf 4899151881) (lf 126457528508518) (lf 855771896036704288) (lf 4899151881)) (node (lf 7449600047) (lf 125359358771252) (lf 7449600047) (lf 7449600047)) (node (lf 185823035670546) (lf 134701314785288) (lf 185823035670546) (lf 185823035670546)) (node (lf 3178785) (lf 936830091722391560) (lf 3178785) (lf 3178785))) (node (node (lf 1220629) (lf 981879286967664664) (lf 8781559999676346351658) (lf 1220629)) (node (lf 1414164371814629402) (lf 1116992771602710582) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 195719848542276) (lf 137999715434518) (lf 195719848542276) (lf 195719848542276)) (node (lf 3178841) (lf 114355115524104) (lf 3178841) (lf 3178841))) (node (node (lf 4228112407) (lf 119856968843288) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 1026943873228505152) (lf 5033746499) (lf 5033746499)) (node (lf 69826438324327) (lf 1130525563267301412) (lf 69826438324327) (lf 69826438324327)) (node (lf 123155503996952) (lf 747678904554274836) (lf 123155503996952) (lf 123155503996952))) (node (node (lf 88859811120685952352403462) (lf 1026940573351444524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 136353133084792) (lf 1663051) (lf 1663051)) (node (lf 2056379) (lf 1130511271360757822) (lf 2056379) (lf 2056379)) (node (lf 837769595577647158) (lf 999883785980035094) (lf 837769595577647158) (lf 837769595577647158))))) (node (node (node (node (lf 286739) (lf 900822189115768890) (lf 12348751894) (lf 286739)) (node (lf 102815948431523) (lf 123157516566580) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062963875027697860) (lf 136353669955704) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 141303889002688) (lf 134703462678598) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 253969) (lf 15034171403) (lf 7305703376888051138596) (lf 253969)) (node (lf 3959873587) (lf 918839889314185270) (lf 3959873587) (lf 3959873587)) (node (lf 16510501062) (lf 16443572232) (lf 16510501062) (lf 16510501062)) (node (lf 3457325) (lf 127554086502408) (lf 3457325) (lf 3457325))) (node (node (lf 18143619768329) (lf 981884784525885464) (lf 999895880608448560) (lf 18143619768329)) (node (lf 69823216672815) (lf 116560715825210) (lf 69823216672815) (lf 69823216672815)) (node (lf 13208400242012120989734) (lf 1130496975293464602) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3441003) (lf 1044916486805815308) (lf 3441003) (lf 3441003))) (node (node (lf 1008894837821472912) (lf 112161729183788) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125907840344261) (lf 119860996145224) (lf 125907840344261) (lf 125907840344261)) (node (lf 2056437) (lf 134705745018918) (lf 2056437) (lf 2056437)) (node (lf 123156845395979) (lf 828750302298767380) (lf 123156845395979) (lf 123156845395979)))) (node (node (node (lf 1597587) (lf 116561117970439) (lf 6272631660065350516762) (lf 1597587)) (node (lf 103915728511147) (lf 123158187737140) (lf 103915728511147) (lf 103915728511147)) (node (lf 14027448523) (lf 1035953273654001764) (lf 14027448523) (lf 14027448523)) (node (lf 3211529) (lf 138003608223832) (lf 3211529) (lf 3211529))) (node (node (lf 1140957193) (lf 15033253899) (lf 7305703377987562766374) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 116561924243510) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 192422991355934) (lf 1130507969470382092) (lf 192422991355934) (lf 192422991355934)) (node (lf 3244351) (lf 891803990382395400) (lf 3244351) (lf 3244351))) (node (node (lf 3959676955) (lf 954868684319883288) (lf 891817185730150462) (lf 3959676955)) (node (lf 35738356162593) (lf 1035930177333149754) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076843046387410583718) (lf 1103478676466827296) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3449251) (lf 693631314334793740) (lf 3449251) (lf 3449251))) (node (node (lf 15235080355) (lf 7084387488397454164012) (lf 15235080355) (lf 15235080355)) (node (lf 12027736542807803314182) (lf 1117015866312949832) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2007269) (lf 1103486374122078256) (lf 2007269) (lf 2007269)) (node (lf 102263909990452) (lf 7305658332095684329492) (lf 102263909990452) (lf 102263909990452)))) (node (node (node (lf 13221666949) (lf 119860190339144) (lf 1071941381092212762) (lf 13221666949)) (node (lf 8707709976289488486540) (lf 15034122292) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085573325) (lf 136347898544234) (lf 123709085573325) (lf 123709085573325)) (node (lf 3162391) (lf 127552744161288) (lf 3162391) (lf 3162391))) (node (node (lf 936845490254913676) (lf 126452897923174) (lf 1044949473899970598) (lf 936845490254913676)) (node (lf 136902151184537) (lf 1117012566570106934) (lf 136902151184537) (lf 136902151184537)) (node (lf 6913040483) (lf 1130507970007253012) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 12348751880) (lf 3211591) (lf 3211591))) (node (node (lf 270357) (lf 1035940074682630168) (lf 1071967769371279434) (lf 270357)) (node (lf 141300197695649) (lf 123159530963008) (lf 141300197695649) (lf 141300197695649)) (node (lf 1630361895557480490) (lf 1103478676735262756) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 83571943833624) (lf 1044928581433901068) (lf 83571943833624) (lf 83571943833624))) (node (node (lf 125905692565637) (lf 116561924161580) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852101) (lf 136354073247864) (lf 48933703852101) (lf 48933703852101)) (node (lf 206716307161176) (lf 134702926594110) (lf 206716307161176) (lf 206716307161176)) (node (lf 125351036878859) (lf 882786896731209748) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 221195) (lf 136353133035531) (lf 1071944679627096096) (lf 221195)) (node (lf 4362477613) (lf 15033417780) (lf 4362477613) (lf 4362477613)) (node (lf 14295916691) (lf 138000520839176) (lf 14295916691) (lf 14295916691)) (node (lf 3162407) (lf 87963077885960) (lf 3162407) (lf 3162407))) (node (node (lf 117108257235077) (lf 837753097467363352) (lf 101166881636400) (lf 117108257235077)) (node (lf 105015911211163) (lf 981890284365807674) (lf 105015911211163) (lf 105015911211163)) (node (lf 195719848296484) (lf 138000520839190) (lf 195719848296484) (lf 195719848296484)) (node (lf 3244383) (lf 130857453862920) (lf 3244383) (lf 3244383))) (node (node (lf 12819112095) (lf 1035951069798907928) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 123158188245056) (lf 15235326147) (lf 15235326147)) (node (lf 16040902862) (lf 1130496976098770982) (lf 16040902862) (lf 16040902862)) (node (lf 1116976279532273688) (lf 855765297221779476) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 1035927981061849222) (lf 119858311184428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12175328513094792527882) (lf 14631469162) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105589) (lf 1130517868430622782) (lf 2105589) (lf 2105589)) (node (lf 112162400952374) (lf 87966836064278) (lf 112162400952374) (lf 112162400952374))))) (node (node (node (node (lf 1138821) (lf 119859250815034) (lf 127556636950550) (lf 1138821)) (node (lf 102266058326154) (lf 864793387331960884) (lf 102266058326154) (lf 102266058326154)) (node (lf 1062963875027648652) (lf 136354476015736) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3219847) (lf 138004280164422) (lf 3219847) (lf 3219847))) (node (node (lf 81605370723245044590002182) (lf 14630600715) (lf 127555698196516) (lf 81605370723245044590002182)) (node (lf 12550824099) (lf 8412580088802280210486) (lf 12550824099) (lf 12550824099)) (node (lf 189121973256216) (lf 1103463281961631756) (lf 189121973256216) (lf 189121973256216)) (node (lf 3424565) (lf 101166075904008) (lf 3424565) (lf 3424565))) (node (node (lf 48930482233365) (lf 7084387477402337886232) (lf 891820490707484740) (lf 48930482233365)) (node (lf 96114251527134608588390430) (lf 119859250544698) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 131407277777063) (lf 1130511268944838682) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375473) (lf 738667307118805004) (lf 3375473) (lf 3375473))) (node (node (lf 1335331) (lf 1026915279751774252) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 116561655185480) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056439) (lf 138001058709546) (lf 2056439) (lf 2056439)) (node (lf 1035922481355735084) (lf 7453205263087864905748) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 872488965) (lf 1026926274868150279) (lf 747682206444732442) (lf 872488965)) (node (lf 130303739125925) (lf 105561572507700) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198023) (lf 126458870448230) (lf 13893198023) (lf 13893198023)) (node (lf 3178765) (lf 138004280361054) (lf 3178765) (lf 3178765))) (node (node (lf 2214731785) (lf 15033491582) (lf 101166210547750) (lf 2214731785)) (node (lf 101717107957927) (lf 112162400714806) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321423) (lf 1130517865075179532) (lf 15101321423) (lf 15101321423)) (node (lf 3350935) (lf 1071947978161569800) (lf 3350935) (lf 3350935))) (node (node (lf 837756402512576650) (lf 8486367048604578218008) (lf 999903577189843006) (lf 837756402512576650)) (node (lf 106115691421881) (lf 918844288031850560) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108608659657) (lf 1130511269347491872) (lf 128108608659657) (lf 128108608659657)) (node (lf 3187075) (lf 6272613637970259607564) (lf 3187075) (lf 3187075))) (node (node (lf 1351717) (lf 7379562415175108132908) (lf 1351717) (lf 1351717)) (node (lf 13893181639) (lf 109959619362888) (lf 13893181639) (lf 13893181639)) (node (lf 8121147495) (lf 1130512369932877872) (lf 8121147495) (lf 8121147495)) (node (lf 13691314228) (lf 6494019607249497178132) (lf 13691314228) (lf 13691314228)))) (node (node (node (lf 73735) (lf 1035937874518523976) (lf 1044925284241145888) (lf 73735)) (node (lf 3288719399) (lf 136353669906484) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 137998641561608) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293463) (lf 738671705165299720) (lf 3293463) (lf 3293463))) (node (node (lf 1812127763) (lf 8456585227) (lf 1071984265803972646) (lf 1812127763)) (node (lf 136351858475160) (lf 123157517156406) (lf 136351858475160) (lf 136351858475160)) (node (lf 7181492323) (lf 1130517865612050452) (lf 7181492323) (lf 7181492323)) (node (lf 3342663) (lf 891820483057057800) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 1026937273474383896) (lf 130857453863000) (lf 1302559)) (node (lf 9445602264933595545760) (lf 1117009268706312256) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1957999) (lf 1130507971080994852) (lf 1957999) (lf 1957999)) (node (lf 900803493189844999) (lf 855760900920426508) (lf 900803493189844999) (lf 900803493189844999))) (node (node (lf 125355399856260) (lf 112161729626156) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614661) (lf 136354475901048) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905775456441) (lf 138001998348358) (lf 136905775456441) (lf 136905775456441)) (node (lf 7113965579) (lf 936830092259754004) (lf 7113965579) (lf 7113965579)))) (node (node (node (lf 1269899) (lf 15034122375) (lf 7010510435711887654948) (lf 1269899)) (node (lf 401425) (lf 126452293746740) (lf 401425) (lf 401425)) (node (lf 14698569923) (lf 134703328296968) (lf 14698569923) (lf 14698569923)) (node (lf 3408169) (lf 12348211208) (lf 3408169) (lf 3408169))) (node (node (lf 116558232961156) (lf 119856968400920) (lf 7305793455477668479024) (lf 116558232961156)) (node (lf 9224218816401005428890) (lf 864793391492759610) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132901) (lf 138001997414422) (lf 130307766132901) (lf 130307766132901)) (node (lf 3514795) (lf 6051198665889813790732) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 1026904285038542872) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1035933474525855808) (lf 14161633475) (lf 14161633475)) (node (lf 16040902862) (lf 1130507971215212582) (lf 16040902862) (lf 16040902862)) (node (lf 94561490010123) (lf 6272586620770541846548) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 2617548809) (lf 8486529189186280128556) (lf 2617548809) (lf 2617548809)) (node (lf 8043708269824413548682) (lf 126458871316582) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007229) (lf 138004280098878) (lf 2007229) (lf 2007229)) (node (lf 119858982379574) (lf 90165859352598) (lf 119858982379574) (lf 119858982379574))))) (node (node (node (node (lf 1138823) (lf 102263641948218) (lf 6051252716781923729434) (lf 1138823)) (node (lf 24741897609229) (lf 123157785034804) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1117018066544164964) (lf 6376005711) (lf 6376005711)) (node (lf 3318163) (lf 138002265997386) (lf 3318163) (lf 3318163))) (node (node (lf 1695889) (lf 14630838398) (lf 891802892078989348) (lf 1695889)) (node (lf 169328347856916) (lf 864791192469504054) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245066955) (lf 1130491476795719692) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359031) (lf 909817289648668680) (lf 3359031) (lf 3359031))) (node (node (lf 10330573015638421454856) (lf 981886983549173784) (lf 127556637884486) (lf 10330573015638421454856)) (node (lf 106115691372703) (lf 1035951072080609338) (lf 106115691372703) (lf 106115691372703)) (node (lf 127008828350631) (lf 137999044771866) (lf 127008828350631) (lf 127008828350631)) (node (lf 3482023) (lf 6051225687487578062860) (lf 3482023) (lf 3482023))) (node (node (lf 3422871587) (lf 6863008545114027376684) (lf 3422871587) (lf 3422871587)) (node (lf 7822338331541218279556) (lf 1026940575230492744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2056419) (lf 1130514568553513002) (lf 2056419) (lf 2056419)) (node (lf 1116987273641295879) (lf 6272631656766815633428) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 2483134469) (lf 1116998269764829248) (lf 127555698114586) (lf 2483134469)) (node (lf 130304007577765) (lf 1026930672914726964) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714439) (lf 136354475262072) (lf 16040714439) (lf 16040714439)) (node (lf 3326221) (lf 666609712007053320) (lf 3326221) (lf 3326221))) (node (node (lf 5436088337) (lf 1117018060974129252) (lf 882796792335859750) (lf 5436088337)) (node (lf 9076653869361651925158) (lf 1035944474742407222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490641) (lf 1130488178797658132) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473729) (lf 882802288551657480) (lf 3473729) (lf 3473729))) (node (node (lf 8043618172539877081226) (lf 954873082366459928) (lf 1044943978355015748) (lf 8043618172539877081226)) (node (lf 141300197744825) (lf 900825485704495168) (lf 141300197744825) (lf 141300197744825)) (node (lf 136355080093924) (lf 137999447425056) (lf 136355080093924) (lf 136355080093924)) (node (lf 3383707) (lf 7453205258689818394636) (lf 3383707) (lf 3383707))) (node (node (lf 3020201989) (lf 8412580083304722071596) (lf 3020201989) (lf 3020201989)) (node (lf 8486430125394151096454) (lf 126458065944678) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986798647) (lf 1130517867491098672) (lf 7986798647) (lf 7986798647)) (node (lf 14228217908) (lf 855785094202769428) (lf 14228217908) (lf 14228217908)))) (node (node (node (lf 1368199) (lf 14631403531) (lf 765699903489130528) (lf 1368199)) (node (lf 4228243499) (lf 126458467762228) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 134700912082952) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3244315) (lf 855765297221763080) (lf 3244315) (lf 3244315))) (node (node (lf 14161191059) (lf 774702702281457688) (lf 127555698245674) (lf 14161191059)) (node (lf 34638576115755) (lf 1035927976967716918) (lf 34638576115755) (lf 34638576115755)) (node (lf 15504007363) (lf 1130534358286712852) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 108857557303304) (lf 3342667) (lf 3342667))) (node (node (lf 6375612447) (lf 116558434123800) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1035947773948379200) (lf 1597507) (lf 1597507)) (node (lf 8523735143) (lf 1130514568150859812) (lf 8523735143) (lf 8523735143)) (node (lf 116558434197528) (lf 1071933684510818316) (lf 116558434197528) (lf 116558434197528))) (node (node (lf 3691307043) (lf 116559776137260) (lf 3691307043) (lf 3691307043)) (node (lf 114362699792580) (lf 125358016807012) (lf 114362699792580) (lf 114362699792580)) (node (lf 1153058410315284664) (lf 138003608961118) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 9060728884) (lf 1071984264596013076) (lf 9060728884) (lf 9060728884)))) (node (node (node (lf 9887652990688889487364) (lf 126458065109003) (lf 1044926384021225508) (lf 9887652990688889487364)) (node (lf 11879678096) (lf 7379535399074901999670) (lf 11879678096) (lf 11879678096)) (node (lf 134154714497172) (lf 134703730999304) (lf 134154714497172) (lf 134154714497172)) (node (lf 3162411) (lf 720660604922314760) (lf 3162411) (lf 3162411))) (node (node (lf 10256524826167014998022) (lf 83569997676568) (lf 891809489148756016) (lf 10256524826167014998022)) (node (lf 12953559213) (lf 1008916280176607290) (lf 12953559213) (lf 12953559213)) (node (lf 9003074085041039229092) (lf 16845045782) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457381) (lf 828743704692031500) (lf 3457381) (lf 3457381))) (node (node (lf 10625612834976808763408) (lf 1035911485635477528) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55530236715075) (lf 116561924390984) (lf 55530236715075) (lf 55530236715075)) (node (lf 24696717360) (lf 1130512369261789222) (lf 24696717360) (lf 24696717360)) (node (lf 837764097751072812) (lf 7231817312605183361044) (lf 837764097751072812) (lf 837764097751072812))) (node (node (lf 162730271342600) (lf 1035922480751755308) (lf 162730271342600) (lf 162730271342600)) (node (lf 981897982089117834) (lf 125358553514084) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 69826438225983) (lf 134703328460868) (lf 69826438225983) (lf 69826438225983)) (node (lf 1035927978913873974) (lf 93464394285078) (lf 1035927978913873974) (lf 1035927978913873974)))))))
set_option maxRecDepth 524288 in
private def p36439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x378c6988d11028632aa6f1cde324b648b410d821d1941496e92d8d5e9bc7329c68781431a59070e02f81c30346497c31585ed0bd2179c6f1815702ee05cc0b7835d064a0a9c9355273a4de025a92ed25d012d49c63938652a4d701d48f7926b1b5949be32987270c8949ae0e3926399e231c402c825b017234cc6899263021e035c92ec64723e7469407e4de3a3e6070c0d1807523de017c31585e7065602ac1539225038e07b492e8d131b5a378c12d84190a3633c402c80d724d602e4936c0970c8a186c3298104a4d716842cb926724d310cc24952678af2321292eccf102c2344a0e3c06f00e2343a0e1c1c3038d4966688816119dd495e03a921aa4ab1cdc32741c78bce0cac15c92568387496403a91ef00be18ac0ab817702e605bc92e807104c2499c0f582b924a906fe0df81c70386265a933cd5119ce342c6948d67017a10b491d810f18c948ee02c923aa4cb025c910d2210c59498e6788ddf00b210b404b526180be497e15c81eaa4bb017c0f582b91b2d49662f685eb00ea47bc125801b24b20274042525b83f6086c640922d8bca48b292cc5ed0bd601d48f7824b0bce0cac15c91f30109495e6aa92559b5a07ec638522d8a8e27aa8f9c5ed0bd2179c04e80c323e547be2f392568c5717b42f585e70c5648b403a91ef2426495412592578356085a92ad213249e3792929c3d70741381e0cd80710816100c7038e25008a0d8c00952518a0a0eca927c5e70676493615c8324a42747bc6b68d9103ee32528f7d22d0c5608f46e691ef242636428f7c05f034647bc0f5524982c203f2309c6130c9e03fa337c7370cdd48b665d862b248e48fc6a2922d02e64922916c62b248e179c9168326a4971ce432e524982863492923c5ed0bd6179c1278253248b01e40d282168d9b1cdc3665243812e191430d86d10755490639c8642a47f05bc2f3923d86820c9a315c62b1bc948d604b92210ccd487690e814300ea32ea90ac5a30b2e017c16192148c57179c3158dcd06760c9c04e827aa40f179c0b7833d064d18ae9158da90c56086c6b6821d1976012403a8c95010a48d4903523b81ae48e604b8645246f186c32980fea46b0ae4919c1f91b2148c60b991f6a45f0124042521f8c9e1cdc316462ba45e379419d8dcd243e18ac2f381d31ada07d46c882b9065548be90f85e7064d487e2f2878b013a05cc0b7921ea45b0cec6f2522b8bce48a603c8212a337100c1fd467580f6466a30fc61f0ce9489e8dc84928e1b1d040edc73b0e19074e0e9801b03b548962f385e5244701dc09d52218e6e190290fcd251a8a48760a0814319be32ec90dc047010948662f28429084a485e70d91b91c4948562f380a50655484e0fc8c948c5718ac908c5e7241f0cac906c1772411482e9018d6ca41316848c152078bce0274195520580be480e0d181eaa3fb07e46e6471d8e8a15f4313c6270e3947ce1ae8326939716d48ee86028c5738f431591f323fa38d42f485970b1e47642ef82cd0a6a341c4e589b711c609d40888dcd231235124e5ce35139638b41e483cf1c36381c030836923e1272e71a85eb0b3e163c4e58e1b00c245e48f885012403007401881d093970f3464a462ba3e6280c18191fd0b42165c4e5857b0e2e18ac39e860723ff12ac24649cb939638d41ea8c94a3fb47ec8fe853b13c147f62f485e50b2e163c2ed89eca3f716842c7839108f947e6222840ea3ef179c2f291f580ee04fa8f9c30322d617944f7516b8b6a45aa8f8c5a10b2e0efc21e848ca3df0ae46f251ed8b42165c24751eb8b620e3423e51cba3961a8a8f4c5b10bbd06be0d681af0b55479e2d685390bb547968e991dda3ba1cf28f1c5b50c09478639591df8e761a52312c72d0c4a1af419851dd8c561ca42e951db81ce0a7a8ecc5c50b5a182c16585dea3af16d42e951d5835200ca8e9c5bd0c09474619982b1239f1ae434fc73f0d3d1a5e34b83330c4a1af28e6c73d23971cfc349465b850e0a7a314c6290cb5472631286a10561471e8e185aaa38b1cbc34b51c3805a00bc27146118aa20e5420744638702004c36387370c21116e22d809f08c547062d7847ca37f0064017839e834f069c0d291b2a37b46cc8ddc079034a08428dcc07b086e0dc41ff51b78a2216aa8dac0f1005a075a17bc5e705fa0bda8d9c5e705ed46c62e185e08d5b1cdc35651af85fe17ea8d6c09f0152063a8d5c3c91dc146a603085c7077d469e36991a58e2a19528d1c061086e46861df85198a2214642d5519f8146029c01941a9834e06a42d5448b8b8e122c0308437077d467603d8c8d233710e41ff5199824603c28cbc5c30bb5465622080aaa32716642d2848ca32317042f04195824603e20c8c195013a06428c7c9c305fa2bd22f1c5ad0bc54636260918b88661182599c5e716654626064918786960a028c2c7370dc1460e2cb848c892312442cd848aa30317a4265517f897e17ea8bec171031a063c30685faa2f7123424585c722f145d603d836b22e945e6218806107ae0da41df517782e2130421984bca2eb100421783f6a2e7174427491718e561bee39d86faa2df16842c984598aaa17ea228c45108b202aa8b6c5b50a66155c8b5c5d10c0645a639491678e7e1cf28b2c0e30271458e2dc85d2a2c311b42378032a2bf09cc2bf515d851e0c14172515b835607ca8acc1e503f9) (ReplayFast.packedGroup 6 0x124a599c02d02792cc62cb85a109112c9e04b922100d10aa697082a8855b0ab4509ca1319c6046c62d4a138226044463042ad99fe34fc0878c8885531a8c97592f3055233840738d13059e04ec1568ae514262b8c510c28925f20a7a156c13b0d460a3c18582ad14f6313c40fd297053d0aa609d86a319c20aa462e81131a3d0aa6489830b130504ee1548ce10552179c4118b330d46179409d80a902ea34042ff83578ae6341a154d30b0bd217b435192eb25e60c0c66c82a90bce208c543835706b22884155881f0b1e1684686920303d6342c965801b038a03145858b27010e0e5424043578bce062459042a999b2179c351882325d64bcc18185ed0bca17a41548b31059e344c972835685531a8c2f38a8705522ccc90692f98d3a1b1439a930ca41b039c2f3829f144133662f38a87124a1a8c155881f25d64bcc66c8d131a1a48341a58d1103d631740d1923183f6342a906cd090222347a66cc5a1260e48342f38925246233040888cd8a463179c41185e525f148362f3858f0b42039c91846a38d46483468a930b8bca179c411813b230716848c1530781b647dc8c1c175230548362f386a31442208c40f920d0bce163c2d0923188fe2c2a906c5ed0bd648c468992111a224c1c68581bd03ea483468691ef04954c1e91892111a22480c9858d0ca423179c19d83248d47484435152ff82ee1232351cdd1260e284c67992ff260e2a6c572828905ce1a8c39f86930e520a7c9868ae3059e244c0868df0a61b16d42e85237a46e1a0a985c1f918b94c2630d8d72a60f4c1c98191d30e821cec35292daa60f0a3c17386a30e7e1a4c2c785a114f60a7c073930188fe303297fd301051e4bfa982c5b90ba14c0e2cb85a123fd4c06509828925ff0b9c351873f0d724bf613a83308e5b1cbc39652fb8c92025a97cc16d02754bde144829ea5eb0a2417352ed87fe37aa975c32d0bce4bb49758b32a5e7179c9768af2a5e3343468a85a30b2e179c67082c705564bb454352ef8676344a976d2ed060a0c2c5bd52ed95ca0c1c54d52eb86122a1a974c28905394b9e6f584271bf14b960b680db027d4b8e0b69224a5c301dc96ec5e50bce4b7296fc0770bca179c01c8ccf25bb036c09e52db851e0c2c17352578186495a96cc4350ae51cf639f873d23c54b5e68785471a354b1e13492c7038648346ba81f918e14b1e90685a30b2e179c963832b05864b562b885970b42149424992d3888215ca963d20d04d2165c2d080a902ee05bc2bb92cf24ed4b1612a82571add4836963920d240e4b4c15c8ce91a5631a408792c4a5a74b1c134861b0bce4b46961832aa54b10a421292a4a59f149424952cd83f63522918c0db2461486e04e80a124354b2e96592cd1932050464e52cd829a050c65f52cb998234240a38c9ea593179c16782cd064948362f3920ca58f179c963920da41a0cac1648326a58f481c0fc8c6118b64b140888c88a58b179447352c3815215ca960c4190ae5472e14491caa52b4a54670815919c547ce8f9856ca55b03f406b80d3197d15b602d86470ce6025c2b681e68c2f09a430b49fd8416025c92086808cff1cdc33f46178c56186c0fc8617084e10ac95046178c56186c95681f9017a016c12d81c3258231ac03880970c86185c34092c304b609c40ce80710bca167c2cb820b0a8e320495091b90a0e14cc4fe52c3833a01c412d8219248e082c2a38c812336499a960c5e700f2084c923823525654afe2f28d9f23723672956c61b240e4ab295ec19d0a0e079a95dc7270ce14ae606b926ca56f33ac6648c6b256b042c07e52b383ea07e463252b18cd218c63938630a55b07e463052a18bca32048dc8c7c8c37070c93592a10c561794674861b02b605a46958d8d22ee15e46c3526b8bce01ac03780711a1a35bc0b9926aa54302e4634461b838633a495080590c564a9c12d85e7012e191430d8653255a34ac19e8325255f0a9c93652ada55a04446c552ada5424aae02c80fea553151c6c152a78bca109c21592a59b0646e46bf526d80b249b2950c0d101ae4a828e5c29d23960b9a951c73f0d454a869188d0ca53f02a4195529d8bca01ec8dc83fb1966100c706529b817a02e46305299853a4a5e8f085d0a52b056c0b08d088d2b1a5414e52938bce168c2cb816f240e0b0c19552919b06141c70446398e7218e2947c5e51a1a346c28391b91a314a368b386f8a517156461552858e721a024fed28513f94a2632087370c6d4a1e2f38b2f0ab62cb2942c55b13fd466e217919aa507109c2158e088c471b5c04b86230c954a063228096a4ff025c1d6864524fb1c9c368527b80b601746bf5279832e085a8cdc0750bca466a93bc5ed0bd2179c2d1859705860d74192527586ce0eca935d1f724c700b410b525f8bca109c2158de39b7646e46db479da372384a0e1c1c3248e48ac3158de30f3a365a92dc65301f937762f28421085a36848bb8da48f3b18ac0e18de30bda17a42f3807124b61e741ae8325064e0a9c0ab817702e6498a3ced25b0c56070c6f192470bce05bc19582a7195a33c402f925f02c2035c02c80b3043a0984038879d1bba02ac20c926c9bbb032c2bc8ddc8f3b01ec3ce85471bb1497e9128d12a4b718ac0e18de31b5948b603d842f0155378e923922b00be179c2f282b9240e0cac0f580a1015205cc01881a307fe)) (q (ReplayFast.packedGroup 6 0x2ccc6b752a58ad2482c0b98d7725c604b449281570152015c038825f012e191439386d1254a360c2a3932ea54b15a490580a90142015c2f291b907fe35fc1af836b07560f1c6bd520b8bca4a9266cc0a919b233d62168573243133661ab8cf50da61c5432a92dd19ea1b443938645264e05b40ab8057241634b405b8cd91b4e01cc65e809724a3099c6d4520b99ea1b443938645025a24940b681570152015c038825f012e02dc66c92038a8e4d526a6d3271c2e353267accf519b107ce05480a5014217946f591b907fe37a4018835f24a207ca66cc2a702ea02a405280a10bca165c2d081eb03e200c41ff8cd91c4533d699382a7025a2494052805719ea151c0f88da70a0a146c93a8d9c9c2f02949014cf5854e33d2682c2a7014a482a67ac0a500ae07c4282927519ea386c28d8e3c99eb149465e8e1686af15a4096892502da05d40b9815700ae33a46718cf31a024c9c05b934919d601c412f80970c8a1c9c3688357054e33d467c85471a0e32f46824cf58152029405080570bca46e41ff8cf700620d7c1b581f319ea14149a9c3c707594d3e28281ec86af05d4680934902e633cc2b48ce9264e33ac12f816d19c602dc0ab805700e2025c32387150d620d5c677832f062e34142ff8cbd1a0d0d5e0ba8d01269205cc679856919d24c9c675825f02da338c05b815700ae01c404b86470e2a1ac4054835702ae02742ff831726970cb41404cbd8152192628b85768ad302842f285e70ad219249a58cbd193519262b481f919dd15a60b686490ad202dc94d8d308ad319249a7812d124a05b40ba81570152015c0fc81f71a6249142b4871526a54d7e21692188c9302743248280a6bb17942f38ad1060e2a0a9abcd3b237234e29a9c65502ae328602b810f020519260b681f723064d3c0ba81570152028402b85e7065a4d4c131935726ba35346b39333042e32840cb857300da19246b685ff062d4d760ba93211b4a4c840ab80a9013a09fc2b9823d1b52329c21685ff00da025c18b864726b71c5435853599a5a4c846945183813a02dc0578d292306327a9abc263269e04b4492816d02ea055c05480570ad21c5432a86b1062e47846a085ff26ab15cc6a251e182ae028402b85e50bce043c8f05353a69e04b4492816d02ea05cc0ab80a90142015c2f285e71a6a355c05b810f264236642b487150caa47868f080fca69f04b4492816d02ea05cc0ab80a90142015c2f2934f055634d46f981f903ee07840f280b71b62355c9908d9900e215cc6fc842d0a8e025c6f5864523720ffc3938de906be1b441d9534f82e64d3c9a8c1f9268d4d3e9a58c9b014217942f38cbd997a04f29a6c32d043209ea65ec16d19c6036c0a68cbca69707dc9178ce6a6931794212842919f246e467b4b339666085a96ec17302da34d4087815700ae4b7466780d301fd4b7605092dca68f36c41558cee8ad309740ce80710c8e19cc04b81e70a0a15a42bb9346850702b405b80af1a1232741a5823d05054d1e90c8e38a68b49c432f52418026025c92086148d0f1bcc34352458bce35449228d94a68706743248313062e0b842ff85731a49192635786b30e4e1bcc338864903ce025c282842d0aea486299fd33f1a494c860d29320a6830ffc6af533f85c236a299ec3ff1b751b2e39386caa677069412753398d6e1b5a99bc0c5266635bc12f8d77266b0cec140533380ea179c1188212a6631064953932f8ae63642996d289012d4cae0248235034a07428c2c0970896461432052e3816e4b8c69553299b2a0b846d8524d8bce4932993c07923dd4c969838334a647050c9178caca643179c03c822d042924e60858938a63f0cec163531d85720d6298dc1a324c14c6609182daa62f18c431d531381ae03f2988c2e104114c3e0388208a6034c340fe867b0e611a5639d8694a5ff09bc19a52f1860e0cc2492c13b25c604ec49292e102494bbe14f92cf81ce0492956d2cf0aed4786068813c9a3f1d04352c73b0d4932fe9388668927304546714925855a17944b34195813a0a0209dc13b0bda17a44928d111a3e06546848c5d03f2344c68682b91a2a0d64670810f1271065662e89251a224ab465f858f0b4207ec0fc8d131a16348c686804d0346075c27c847d0329347e9568cbf1a3e048c6894d1f82764ab465f8925020e34441538ce1252a0164081864f0e6e18b462e81fb03f2342c6918d0d009a068c68f81d7262613e401e8d16924b317497892ef25e24ab409d85a30b2e179c67082c105920b2c1a58d09021e260c4928981144223fa151d1e1054518fe35b863e9273179c49c52f1a5e2165c2f385a125fe0c9a978cd15050217a42f380cd0192132c5908c3d060e2daa956c13b054e039c98081071a260b249878ce118ba347c02c8039262234549788167255a193c39b862d2626344498ac0c905014c4e05c8d2300d20f541e683d31a3a346468b851b22f14c4615c923f25c94c3e0a78d08a45f01d4062823d245d4c2e0c484caa60f1cb435e51cb860e472a980d307260124e64c18925060e24e2983c0e70b1e168423f86a2a60323fc670810d1a3d4b9668681f91a21488652a86a381d6256a154c3c71a2d04ee154813b0d464884185858f0b424c02910c2a90b1e168423f8ac0a41b12f421e848ea30708f413f4d3fa306489267fc6990cf71c7c33d4cd98a36) (q (ReplayFast.packedGroup 6 0x55c02b8b7b012e191c38a86b10bca0a9c18b855b16c1355609e81df264e071c0ab80571a2a37e45bd8d55012d2dee2ae856316f535560fd86451aae1c9c70b8cf30ca60a9c6a4c10f262535069418e1b08463892695c641012d339e19782e1135d2cce97082591b312cbe6e485151b6d2cb61708b109517179421284291bd646e46f44939927209941338d76927336441318df88f3b1e7471047eba6a6380232ac1a503ee359a309c1f7248912c699081f71a150a0e2ff84b0841b151c58b41dfa412077c09e85a30b2e179c0bb82c719e6338467481f903ee33bc673932119d60b849618d07041a07945458567150d08360ef8ce903f233bc961813d19c205dc67981f719ce4c8467582e1050601bc131817119c602dc0ab80570bce08343098655165d083668385e50b3e165c2f3820d165a1a0429987392372190c67c8427012d19560ef92c30ab6341a309c5e50b3e165c68385330a8e46e467c42838142179c0cb819d042e33aa0f0c5e5084e10ac9ab41df83be07843098b330b46165c18182c70556098c09e81570152015c0fc81f70caa34241ab8d131a22342c1a5932105061fac9a18d0e8cab07dc0fc82ab04c6055c05480570bce01bc32a8d3123064d640ce82e115160c4c35786b10e4e1c54338856d03ce24e46a2465583f205c498186551bbe0d2c6e24cc79b2e4c846aa4b3383c2077c6638d3503f237446d8834b166533d62a38d98998f077c0f09293013a07e469993351a6132b60b881771a692cce04e82811b611c9639d87250b15184e19681e103be4c0c3098655813a07e41408dc48c370864104461382e202740fc82811a610d5e69081711a1107860ef85a30b2e34ac94982c71aee0784135c5e50bce4d7418283091635078605481e1265d08d62f285e715262d941858aee83c3077c69581711b1a4a4c6bb813d1a1a17942f385ff03c235bc1708b1a83c3077c69581711b1a4a4c6bb85ff014217942f38217034a35245b28d75069607ec6b941df84d608d40ef81e106ae0a9c9088d7486af0784135823503be05dc6c6920b24d604f4686810f016e055c0548057262619540a18715194a191c99980971ade098499741e1846a09ac0ef817b015235cc93b85730c35077e0bb80b7027a055c05480a100ae17941ab8613166619a433587270e2a18643298647195a07e40f081df1a22371403780d7012e004c212835f267932b6087815700ae000c07f4b33821e02dc0ab817e8c270d5c15392110c2607dc6aa4613827a4c8c6894357827a07e41ab8d111a260cec599435782ae07e408780b700ae01bc989865502861c5459986470ce607dc1ab833b195a48bc6aa4235821e02dc09e815700ae184c11a81f9198e34546d893130c9e050c39b8cd9195e18b4034922f0076355a663c2350c2607dc0fc85a30b2e0b1c135813d015217942cf8cc7124a344468593211a1e15cc69292d70a8e46e494785330ab62b82663c157021e02dc13181f702f602a402b85ed0bca17a403793130caa194c38a87271666191c3578359012e0c4c2b982e10ad233062ae8acc846b184c09e826b021e055c02b8d0d1aee4c4c6608653194a05043938cc70d5e486c11a8d6f04be0b84189461382f604f42d18597058e09ac087815700ae184c6868d7700de035c6608ca50282331c90d8219046a35bc12f82e119ea48bc6a4819b246e082267ac13d1a1a35dc6b782e10bda17a42f3835925e62bdc961855b1b2108d69998235259a35ca660c13d02863432135c5e7065a09ac15383251982184e1558cd90c2600dc01d8caf1aae48bc9a84613827a345406b810f016e055c02b80690c2618b266cccf51bde33646f383d31be133d61ea8df099b304f468a809d014205040a18ccf195e011c205808699830cb42f3826b054e0c946bb8305061204f4686817b013a02842f485e70282050c6638ca5164a011c0438d8b0996102c2298d7b07a62c02135c32d021e02dc09e815700ae2ccc686806f2626195438a86472662025c1358d4903f635cc6ba9337198109ae09e8d0d04d635cc9178cc182863292599c13d013a07e459982811a212cce0ab81f9021e02dc02b806f2626195438a86470ce606540fb8356927314142bb45699b524c846b6435782ae02a4922819d04ba025c0f3925f0a0a15dc6e6413d814217942f381750ad204f45998d8c827b05d405493271a820d5c67a813c86af17942cb85a100e201cc9138d9e827b4c9c0b6817502e6055c02b813d1b3234b405b893906ae025a49cd3270152165c2d08267255a36a21abc35702da4c9c696810f23c104f61ab816d027a24e40878cc0827b480c66c835702e6055c05480a50142015c2f285e7027a00b401780d107fe03f432a87150c8e1b4c04b825f04c207b46f58df90a0a149493a8de8a40702bc90152e184be09546d851e199b20d5c0ab805723c21912660d2e11981480e096892502da02a405b80bb1a7a327c8cd92031a7547863938653020535069938cd906ae05b40ba817302ae015c6f98d411b4a02dc038825f25c6025c32287270ca64782971c1750152179496e8e212372384c21585731c714b760548423084e384c71c8e378a4a15da66cccd902ea0a9c2b48d8d264e369409689250152029405085e503d638dc0188cbd07fe38e4952c5471c4133662b480a10bca179c66c8b33a54a) (ReplayFast.packedGroup 6 0x2a2e6708a8a8c3734e40a0814319a632cc917921b0c363572653c13d03be4c9c0e3815700ae025c32287270ca60c540528d9d1a5a33ac0879313054e07c428d8da68fd702a42f2857326be384c96e8e008d8f179490b4315827a077c99381c702ae015c9618cad062a34946878ca704c2025a18ac6c72586077c99385e50bce0c5458b8c9b02ee36646fc87eb0a8e37aa545cd9904c237e23f5c13d03be4c9c0e38cad02ae015c36392c31bf2366413080970152029405085e507fe1fac1b58de6862b0ea42cb85a102620c545458177193532c66948cf095171b1c65692c303e604f40ef9327038e055c02b8d991bf234d413081410286025c6678caf0c8648bc90d87391aae086430a868119cd1b1e0ef92c3027a4c9c0e38cad02ae015c6708097194e2a2c3634ca7995a4b0c0ef813d0152029405085e51a6e0ffc3f5836b1a2d1b1e09e81df264e071c656815700ae4b0c67080970c861ce4340865d03e6027405280a10d8e4b2c65382e11a9a04cc00780d50412334410c804b0109329e696814119911b1e363813d03be4c9c0e38cad02ae015c9618ce1012e191c38a86b10c861ce4340865d03e60274050918305c2385c0998cb10022003c6538209043202146cd83cb196d460e363813d03be4c9c0e38cad02ae015c9618ce1012e190439b86e11b420f2c225461b8336186a694c057021e03fa658c1431a5a34a40cd821f0411329e0ef93272586338465681f3027a071c0ab809d014a013c0238ca71a9a32c270bc1df264e33840ab809d014a068c8c146c7827a077c99381c7195a055c02b92c319c2025c3638e171b3e0d9c32187390db232b409e81df264e071c1f44e17a5861b1c69b813d03be4c9c0e38cad02ae015c67080970c861ce434082e123c2082410c8e16a3c34b0c3638d3705c204f40ef9327038e32b40ab805719c2025c32387150d6207cc04e80a5032e4c9c670918383d60a9c9a583129c2f07cc6eec09d04fd366e09e81df264e071c656815700ae4b0c67080970c8e1c5435886450e4e1b440f9809d014a0eb42828d6783e209ec153832d0625353602b80970c8e1c5435886450e4e1b4432187390d020f1c1b083ad0a0a07b40f88197054e08249a683129a6f077c993813d1a23249496b8d2487df151c1f74d098286329a670c25f24a11b1e65692c3027a077c99381c702ae02a405280a100ae17941f383fb07fe10048cd86c71b52366c13387eb012d1b1e1af80310d8e33362558c9b87522cc23f5c6450e4e1b441af803100ae0f1c9a783ac8d8f04f40ef9327038e32b40ab805704be025c32287270da202943638171269e1faa363c13d03be4c9c0e38cad02ae015c12f80970c821cdc3638c9b1a6e00f41e38380993704f46668c9b02863382666c13d03be4c9c0e38cad02ae015c12f80970c8a1c9c32986410e6e18b4052810f199a345c01e83c700d1333698982a703d532b696183a9027a10ac214841d1a82349471c8e2d233605c465d81431a892bce9278dde83e7077c0f98af31b62070c65e8dc895e707cc0548af324be15cc6e64af383be4c9c0f98d95027a344417080a90bca179c5798db7237236ec71b820d1b992dee170801102652bce09e81df264e071c0f98d9504be055c02b80970c8a1c9c329813d03e634440ef932702ae015c2f685eb151634c4677810f01ae03f41538141028633346558e170496486a545c3a90b2e168418ac171092507ce054857303e50aa631183b083e72dec09e81df264e071c0ab805703862ccc0f982a903be4c9c0e18b3316f604f40e3815700ae17b42f485e7151632b404b83150c8a342469683590e4e0b8457b8af30da2151c9014cad884e460a18ac17116f6077c0e1932716660aa4545813d038e055c02b80970c8e1c5435883150bfe0d5c6d282e106260a9c70b81fb1acd0c5609e81df264e071c0e18b3302ae015c04b86470e2a1ac41548317054e0c5465681fb1a9932b609e81df05c2385c9184a8b827a077c99381c702ae015c6a2933f02e238e490c80970c8e1c54358831303f63412154c1df264e070c5998b7b027a071c0ab805715160aa46928d45267e05c46838e3901ae486404b86430e72197409942a980ae04f40ef8b7b03864c9c5998a8b038e055c05480a10bca32b46ee85472306025c32287270da2480c8f08d1b23720ffc68c835f06d60aa41d55203a30602a405080570bca17fc2b387eb02e234ec8dc83ff1a720d7c1b583ad078e34da3f5c0a90142015c2f28e2123720ffc709835f06d61faa8c1c5e503c210b48c151e185c2179c2f28b1a9bbb071c0ab8d2d1bba05c404b8da50c8e1c543788282995b071c0ab813b25d60a9c6568d2d1bba4ae46754cad85c232b28c1c42b02e21e72700d1b91c4132b62f285e7162d2a2e99381c702ae07ce6568d151bf236646f98a8b19e6025c06b86430e721b640f98d558a8e0fb20f9c1571516025c32287270da24abc0f94ce783be4c9c6cc813d038e02a405080570bca00ec0cd801304160d7c2a392ec96f709d40ef80a90ae6070c2f485ed02f60d641389327166604f42f585e71aaa2dec6928da919ce092c0d181df264e04f499f8d2502ae029402b81eb054e0c4c68386af021e035c6bdc72724b52dee0ef80a9014a02842f281fb16f607ac6a692f30062068c2a3934096f704f40ef9327038e)))) (q (q (ReplayFast.packedGroup 6 0x48bc20983a0a6cf17fc710535985060fa4710465583be015c9ac841900de058c49c809726ca357432387150de24d9c32a83d502c61064717c2831c5d4d9632187390cba058c037856916f64d929b3c16308324d8e6c682831b2119569b18654a6cb190c39c86d9083201bc1f486c68cab17948dc86470e2a1bc432187390db2179c32a856905c20edc57e465582c61064051806f0506195471083ef1b494d8e32187390cba190439b862d02c6027c037813d00ae001c00880690266041c0fb82e1198e15a49ae9361869606329aec4450bca17a42648c190ab630526aec5e50bce384c6bf8e1b0bfe2c6c1708d5ca6b3058c20c80a300de179c21d843f1c1235fc13180970c82190c39b87390c6e197436c83e9000e2dec659cd9d2666084c6599357843201fa948c16300de2dec6aecd9d03ee4c846ae41df80de015c20e83cb03be15cc49c93571be60594948535783be15cc49c83cb083a01bc02b81632523025c32287270da20aa2652cd6f26663292596c4450bd213242f285e7165a15a2154c3a907560ec41af836726824a4471241df87961074037805703be37cc6bb816526ae37e449c850705514d5e20e806f087637ac1b386d72406482236bc6cf0e721b641f4463f995e4ccc6cc41df883a01bc02b816303be24e404b86410e6e1b841e5841d0895077e21d816301460f2c20e806f00ae179c9aa809704be098c0ef8d6f06ce4ccc10983ab194a086436b863f24354d5602b86430c8a1ce4393865d0da20eac9a9c16300de00441b3813305c2077a9a8c66702fd4d3e09e85a30b2e179c9a6c32706560cec161534b8ae637e26f8ccf31be2035c0b0811324714d262f28def22ee34d29a3cd7703f236c29a1c3a923d94a5609692949c3f17948bb923f1bdd362e21583a900ae362c1af836726824a4470f83b0a683179499ec07b07fd485690a80aa9b1710ac02b83ab07660f342838d8aa66f15e46db533183f2361a997c5791b614c8e32287270da24c0e1e5805726054c2604b86450e4e1b441e5930386ce0eaa979c25b04ca35ca543c2ab0a8e2a1a976c433087a3832975c05f01554b8e2f28d3122ee36fa64fc5e525ba45dc6969333193d4b7665b93331b414b2e6d4933319754ae62b986c6a55f0f44225521d80f617941ff836b004a0fec2f58ca7243a02aa597d2b102fd03fe02b8d0701ae03fc0898e348adf15bc0fc8b2e9bbf058c0378ddea55b10f42208e1a9c3f0f3470f52a5813e09fa943d291250d4a4e21984411c59368e67580d701fe044c6d1528fa64e0d9c02b83ab079a368a941c05719d2035c07f81131b1533be02b93471b8633bc0898102a4ef17942f4843d097a02ac06680c90995496e133806f02c6496a2b4cda900f247bc6c881f70ad149ae12c82631ae5496e6b78ceb1bbf035c155926c95e72bcc6ef81f91b892bce6c68af30385377e09e85e71bbe0c9a928c21d243548de2ac8d369aeb4c246ba4ca780f61794653523186d648760628416994f10bc0668ca707fd37e63158df8a3fb47f46c8521b806e01fa6afc0b70172357c69d521988622cc290bc09f050137660fc8dd9067636ea908cdc503f23632904c41b00ae0d9c904520b80ae48261e583ac9bbf0cec6ef52038a0a15c232ac5e723de1952655c0b9015e32aa8f0cd9503f235ba8c1cdbb03f2360a703c5970b4210fc2494d5fa47e36ea18ac5e700f2085c01185ed0bd6179c03c8213042e02ac0d283149a6f015c1e583b099b300441d54ca7804a02aa3f5c21b258d195610b86551b190c56063825283e7179c03c82170062179421d83fe83bf179c6cf807923de085c6c181a502f307dc6af413d815204f40bc80af0176077c64e8d1d233615cc69b41df83be05c490441df82f202e405b81df1a6207cc9278d3283e705e405b80af193e02ec69e919b1a76077c9938d2d258635142a385e50bce34d41708b1682f3077c09e80a90bca0c540bc8d19237238dc69b4179862a04f40ef9327038e055c054805702f205bc0b88cc90fd6025c32186470e721c5432e86d90de2329c71b85e5194e46e466c81f31c2e035c09982e11a0b35546f541f39a0e07cc6fc4cd99b3236941418da8994f33dc6ce8de903e7035c170813282f34b0c0bc8177062a04f40ef9327038e055c05480570bca179c65381f30c3646e467392e701ae0b8458d8b17026615ac32f8d450d8e1c9c0a1810f083618643298cbb262638b45818e071a09186e70d8d391a8210840a1929c83e7329c96180a903be0c540bc8177199207cc09e9327038e055c04e80570bca025c32086430e6e1ce4316865d0d021b6468b861b2372385c06b813305c234d46f58cd9021e0fbc00380689c2f33cc67c8cb196f60fba30dcde905c2186a653d2c30152077c18a817902ee33249938cad194d05e60ef932702f24b0c0548315199218ac13081f3249e365a0bcd2c303be07cc18a87eb027a05e4927862b027a077c99381c702ae015c04b86430e721b642f28e17230646e4658801101ae0fbc67c4cb19a6604f40ef9327038e055c02b80970c8a1c9c3298cb0a3070c546eb4e1783be366e9938d969a9b17fc9524d179a8a37e490e82e1043204cc00782088c97192c04b4ce79a0e109c67c4cd1a64e367471b8cac9993332412f82611bd238dc6fc4cc9a64e36646ce8e3719c132b695f84271b51) (ReplayFast.packedGroup 6 0x228c2ff933e8507191c38a86f109560a0c59646b18ae6081e0bc9327027a179c103923f0656493c94a82a70d6232fc660862a999b33dc6a48d38998301bc02b8d9704c2025c32287270ca633c4989810f1a6532fe21f8dd695e732fc0bf46b1840e04f42f3832b054e48fc94a806f00ae0f2c333862b199a2bcc21c86b104c2025c32287270da2194c66043ef86ce0fba660c3ab00220d9c0828cf88d6305e49278d9a8ccf16842cb83a90882124a103c667040e058c135843d1bd1081e3338179264e081c545806f00ae179404b86430e721b643588a139b32227e6f48df923723412358c179264e081c545806f00ae025c32387150de2199c2f285e726ca0a0c35882e10daf2c5c2ad8b1a8d63369421e8d9c8ccf199c0b1816119e5199e0bc9327040e2a2c0378057012e333432187390db2199c6f984391bd60d9c1f4466782f24c9c1038a8b00de015c04b86470e2a1ac432287270da2190c39c86810cba333404f805f0cce0b840998011001e482c10485050432359a333d3271b4a10e4186c6450e4e1b44993928f1b3d081e0bc932700de015c220843b087e09ac1038de91b3a382412f82ad812e190c39c865d0db21b5a135c16302ca37ca103c06f00ae09ac04b8207055a097c6e842ad82f24c9c1038d9684d7081c21d83cb26aa3742103c43b0882027c0bc932700de015c103826b012e461c69a825f1a59081e2228179264e01bc02b85e902f6132413580970bca179c5888c19182a081c1868d9884d7480c32287270da2190c39c865d2412482c9a98dea82f304f42d185970bce4d340bc41df827a179c193833b247e34ca0bcc17903be37bc066813d0bca09ac2b98df9055a37a403091b90c9f37ac05585698bca01e467a8898855b37e47088d7684d705e40ef8def1aee17942cf8597086210d46f485331be237e20efc1790bca168c2cb816303be106415685730ad2186c8dc82c719ce09ac32792a705563302327c5e51c5a03fc71a91770c9e284c6a2873726a1186e2f284191c1a45dc30d4569827a0ea42158d41194e38b2156c5e525824d7c71c842b084e38046ab41df82c605e4037805703be15a42b98939012e191439386532506077c0bc856902c601bc02b85731272025c32087370cce17942d185971bbe33f48bb82c719c60ab4135817e8ad317942cf8597086610f4220929325da379c6c341df82f204f42f281df0ae615a46c68d871b2217fc066889f1a2f228c055456982c601bc02b817903be15cc49c80970c8e1c5437885e50bce345c1d491b90ad238bc1708b171a9a2c6a717c061027a38bc92bce271b4a03346594e2f82c60a0a2b4c16300de015c04b86430e721b6432e85690dae1b1a68bc93902f217942cf85970a66355c68b8df18a0e336268bc6430e721a0432e816300de38b42b480cd05c2067409982091a2e035410c8cdf0296495c65d41df82f217942f381df127237c46ae84311c4e361c71685ff16360b846d0932103ee358a6f8c16300de015c04b86470e2a1bc42cf8597075214cc9b1816300de015c04b86450e4e19c405185e50bce37c42838b15184e0b8418585ff1b4a49e40f34df1a43238b236bcb7b07d1077e0b1817900de015c21d8435087e38746c38e0d06ce098c04b86450e4e1b4490183b282f319540bc8d7703be01bc02b86d70ae624e46f84e118bca167c2cb83a91bcf141c2998cd9984e156c61146d780de10f422084391bd237e46f5850706ce1b5c9044cc78e721b620bcc1790cab106420e842108364ae20bcc16303be1114037813d00ae17942f48179097a15cc49c80970c86191439c87270cba1b64329865501fe4a0c03091b91bbe385c265925b019232ce03c80aa8cab15cc037816300ae025c32287270da20aa432087370dc238441ea844a87db01ec1fd42a980ae0f2c154417982c6077c0378057087a110421c8939012e191439386d102f235fc9818d8282f301bc0b18057012e190c39c86d90c821cdc31b8439087a028c2f3817907964ab470483ed07d2151c0038cb282f301bc0b18057012e190c39c86d90cba110421e843902f2382494883e882f301bc0b18057012e191439386d10c861ce432e817905c20d7e66c813282f301bc0b18057012e191439386d10ad2496c2839321241205e20efc44500de015c2f281df0caa379c6638df31aee37a40b291b91bd615cc49c80970c861ce436c835f07d1379e2f2841f08361e72663c1630caa077c03780570ae624e404b86470e2a1bc46ab93630bca46e4037816300ae025c32187390db2179c66383d51bce4a2c1708b1b26b238d26f3c06f02c6015c04b86470e2a1bc432187390cba004409982e11c5e15a2663c5e52372190c39c86d90cba190439b862d02c601bc02b85e7198e4d5c1708b1b0266000c03481071bce4d661f793669bcf04f45968de71bc94d5e2f291b92517191c38a86f10c861ce436c816300de4d642b44cc78c861ce432e86410e6e18b40b1806f027a015c003801100d204cc08381f705c2331c2b4935d1bcf03249b04d578bca167c2cb8e131c3614cc2ff928b184d19560ef806f00ae179405184190caa37cc6f48165237210fc6f589391bf2025c32086430e6e1ce431b86d907d2001c6ab8d551b31355e2f3933304264d5c657435f8bca46e46f585eb06be0d8c6f381f71bee355c1ec84f900a2)) (q (ReplayFast.packedGroup 6 0x179c1708b171636205c0998011001e03541048219043a086c36386130ace0eca309ccdf197635b402686128d8f179c2f28b1b162e156c716466782f209ac0378057040e03fc17193271666025c32287270ca6284a2bbc17904d601bc02b820701fe0b8c9938b33012e190c39c86810cba199c3638def086a15dc28b8df68d8f05e403785e50bce0b8440b8133001e03541048219043a086c96c8cd7196e358c2b9804d013e0212333d3271b4210d42bb85171b4d0d7e9548d9085c705e4135806f00ae0b8c49c80970c8a1c9c329835f2505184e063808486bf07e4103426b82c605649a4826a85c74b6410381792661081e0bc80ff027a17942f38dbf06be184c6e681c31ae619546db820708620c546ca8547162e30ac17181f71b9236b41ed8ba300ce259c9648a6118524be414e4655838635cc6e685ed0bca167c2cb85eb0bce0ea4283853318462c540fb92450406151c1028dbb13d2466c127461386be0c0c0bc80ff1b7e155c21a934a86bf03fc03780571b62058c3098dcd04ce025c32186450e721c9c32e86d90ca60d7c1038655264e32c46ca46559b62058c6778d7286bf03fc6d8816300de015c3098dcd04ce025c32287270da205e432a932706bd19566e68dbf19ea10cc6c5461381fe05e496c8dbe86bf36541af83cd1b8505e632a817885530b841558a82840f17946f1417981fe081c15481c3242615e40bc456f83f235d20bcc17901fe081c15481c324264cdc65a806f025a015c6b9856f24b2025a2b7c6430e721b6430985e5237236ec0378d5485530aa42bc82070cce4c9c545806f00ae0aa46668163012e190c39c86810cba04b42b74667855215e41039233055115be6d4933f0dad0aa607f820700de015c6d88dcd0d8e058c133807923de025c6b986450e4e194c677420782f204f42f3820706560aa42b982b9197d0ab621f8572840f05e407f806f00ae081c2b793270ae62ccc220843b087e09ac7048de9055a36722b7c1790553081c2b9843f03f235fa103c0ff1b6e10fc71b856f1ae505e607f85e50b3e165c1d4866702f2070c90985330af237c46b9417981fe199c0bc93270d8e33c43338179264e03fc103417981fe199c0bc806f00ae24e4154809702c64cbc6fc42a98c8a1c9c36882a899eb0ea42cb859f0a6617946d88d731b9a3714668c5ff0a0e309a333c1790ae50d7e037805701fe4b8404b86450e4e1b4432187390cba080c994835e82f303fc0bc93270cce070c3638cd119e3058c6664cd181fe05e499386670386081e3638a8b00de015c04b86430e72197434082070dae0b84666c5791bf11b5e0378133001e09c410446c78bca179c99486d71b99081e6ca85791b5105e61d480ff0bca167c2cb81790a661b1c0b181651bf215e46b98dc5040e141c21c8c230a8e460a363c0ff02f232d4037813d00ae179c04b86c70c8a1c9c3388ccd0656484c15392bd1ae9333607f8179196a1b1c101806f00ae025c1d485970b3e14cc6668cd103f236346bb8d9108720b84991928699a30ea42cb859f0a6617942f38d73265237342838b14999b03fc66481f91aee33046c84cc99b6233046e64cb592724bcc90946c781fe05e4103857923f905e607f844102f20594908417981fe1b1c1018179258a09746b94179827a179c0bc8327087632d46ec8d82996b01bc02b93088d8f179c05180ff00de478410b81a50d8e32d412b92cc996b03fc10346c78876015c04b86450e4e1b4410385710a0a07e49048d82840f184c6b94179887603fc9a383cb01fe01bc02b926b26aa025a07fc13d0bca05e402f932701fe106410386c719a215cc65a8df9084e0a0c06680ab114615ac44c4cb5a6be04f42f285e70d620b8430d881724ed1b1e10384190752108c1418ca70ae63502141d21d1c39081e20c841d0842106c3638e37243a382207fc20701fe058c94a923f1c3e09aa07fc20702f24c9c02f806f027a015c2f285e7268603fc91f832b054e33242b9862b199a098404b86450e4e194c14180cd194e02ac03a88990a8e34ec0a18cb4999b04f46d08d2d019a02ac03a8d08999301bc02b8b2d16f6098404b86450e4e194c141843119990a0e02b8d3d1a9233f207fd343040e05e4993805f00de04f402b85690ae6332404b86450e4e194c32780ff0506339a327cdef1bf20334653864e850717942f3828299cf17946d48d991b4217fc0668d168ad34bb42b48b2d16f6338c66086b099c737bc2188de8998317942f382e10bfe2c6a5bdc5691c5a10c470d4b2d9b4210c46ce4569886a10fc706430d812e331c321428385c22c6c40b85ff015603347164207840e058c0b09295247e33ca103c28302f204f42f3832b054e493c91f8303040e4c9c660934a8507081c0bc805f00de04f402b85e5061a332404b86450e4e194c141857301fe37e46f98de9237249dc2b48dea81ff4c9c02f813d0bca179c35880ff243a284c1708b17102e151c93b8e089427015c6d146b18bca179c7098da51c7246e4170820d1c410a0e0378057040e05e41868cc9012e190c39c86d9264e1794358828314250c361038179264e01bc09e8057079615cc54580970c861ce436c830d1b3237e41f7921d1bd50c3632287270da2190c39c865d02f201bc09e8057243a0eac5bd830c8507081c0bc932700be04b409e85e50bce0a0c06480ab102e) (q (ReplayFast.packedGroup 6 0x489410481e1088a01ec1fd83ff24624baa11ac1c701fe04f42f285e7268608d403d91b907fe3464017813e83c303fc68841c7838e07840bc932704120d7e09e9224841303fc492813d1a3a349465392d683c303fc0e3835f03c2028c0bc8925027a17942f3893919362dec221813f005a034406d8217165a151c10491b9194e3832104c209050610c470444439a3a10c468c435f814603fc492813d0bca179c21992930872347470e813f0a8e00b410b8da0846b05e409e922501fe24946928d0d09624b5a0e3c419014e028c0bc813d00ae17942f380bb038e08d40f08577264e33841af813f005a034406d81ed08860f9c8dc92bf19ee334c038810b012e07ac32282a71af5110e99380ff088a2494221851b1b4e38f42a38e228aef071c11a81e102f224e42bb4235814e028c07f8925027a4ab493b8439046a151c704457781761064051813d00ae17942f3835f027e00b406880db042e08241f391b9257e35fc67b8cd300e20aac085925c8413106407f892500ae082403880970c8a1c9c32985770a8e360c67c861b19a915de02b8d0719be186c6c842098832028c02b82091ade33ac03982ab012e49bc95b435f8176106405180ff124a015c2f285e71a3234948dc92d71a364c84999821300e6342c64e8219012e00ec944807e838f029c051817901fe249409e85e50bce071c09f802d01b6085c670835f03da141464d84390aee0f2c05d84190146015c0ef820919f23354038803902162c9a1afc5e70146179409e813f005a085c06d80d101fe24942d18597058e326c21c835f0aef059c6838cf90a8e33aa1afcce10176106407f892500ae184c2bb8071012e1914393865306be015c2838d0719be186e15592b48c270ea42cb859f0a6602ec20c80a300ae077c7128d83041233e466a819d00e20aac08591f315c115de6d485071add071e05d841901fe249402b8d2504ce15dc99381c725ae10e40f080970c8a1c9c36892368aef03fc69289251a1a184c96b84390aed184e07f84b08aef03fc6928d0d0a0e0ea42cb859f0a66099c05d841900ae078469085ff11a215be04b86450e4e1b4469b417982f215ca18ac41310c10a0e07f813d0176489468e426b8d9a18b2103c0ff027a17942f38d151b3201dc103423581fe04f42f285e71a32081c6ce420981fe04f42f285e71a36367c103d263027d07860b3816b1a01077e02b80730c46482207fc13d0bca03fc05680b7017202ec0f081df195634c46df80752336357c104862b0caa36dc21883151b2a151c03282071745082621a92072429077e0f080ff016e077a0f0c0ff017602e405b81e104d608249718cc91b89082603780ff012209ac0f082831bf202ec09e823500be193c67180b9015e08246538deb07de1b6c39386d106ce015c03283aa850709ac170813d01fe02e405780bb03c2082405682350bce179440b92eb086210cc598423584d604f407f80b9015e02ec0f08209046a32bc6fc919b1bd6151c141826b03c237e409e80ff017202bc05d8209195e466c6f585470bca01945d183db1bed0a0e6bb8df90bca167c2cb85331bd2141c611423584d6080c09e80ff017202bc05d81e1041202dc2f285e705c22c5c11a83a923720a0c66085470d6245dc69d4283846a09ac17082828ad71c84171c6c50d860cd2141c13d01fe02e405780bb03c208242f285e700ca2bf41ed8e3c846b179c2f2826b05c207842cf85970a662c540f085e50bce2c5c58d85671b22168c2cb81e5046909ae09e80ff017202bc05d81e1041202dc1358cab25c636c46e68d9500ea37148f785ff19ea36dc07f80b90bca01941038ba684d704f407f80b9015e02ec0f08209016e327c31f826b00be4c9c6d2921919cd09ae07f80af194a02dc05d8c9f03c24b2c09e80ad0bca09ac1418d5700c2495c2ff8d16850717942cf85970752141c2998895184e17fc92b426b827a03fc05c80af01760784104859f0b2e10c42998d5d0a0e179466c42098bca179c6df8def1c5a4b741708cc1162e389c2a38e1d08720a0a103c3db1b91078696c80ff017602bc05c80ad027a17942f38dbf1bde32dc96e82e100ea204c05581798882381a07fc0ff040e05e4104862b038609ac0fc92a682f3081c07f85ed0bca17a42f381e104124d7c13582e302f20b8458b8b1b0ad638e48bb83591a8a15a61978aee82f3081c104935f02f217949738df91be646e4215861a846b0b1c54141e1840e05e407f85ed0bca168c2cb85e904124d7c13582e30ad210ac2138cad00f247bc2b791770c360d640f091b9058e37ac19782348adf17943ce45699b5201e48f7923285c7081c9af81790bca38b4713842b084e186c8dc8e1c84d7497c6e64209a582081e07f8207041209ac0e1856e84d708240bc813d0bce0cac103826b04aa4b64153806f19fa035c0b0926c84d7081c0bc92d91b4201e48f793308413081c0bc80ff00de015c2f2826b05c64c9c59980970c861ce432e86810db215dc3338637113e15a4599826b00de17942f382e1102e04cc363800f01aa035c1048219043a086c94e8e170c2518de333857702f209ac0378057040e03fc17193271666025c32187390db2190439b86370dae37bc6fc83ef1bd6466c9288cae8daf199c2bb817904d601bc02b820701fe0b8c9938b33012e191439386d10c861ce4340865d0bca) (ReplayFast.packedGroup 6 0x11a48f54c8d86de0e8a644c4410ae932168a7842d229932063169255049931f614e91df0d760cc263cc1a903ad091e12382450bf50cfe19f85fa98eb00c41d042c582c2035c1624c71820e0632637c02303a1076627b81d898d70d841d6424d82c2035c9554249849a17e41244c6986d20f641d14c658dc2112a630c36907453176361833286df0dbc1b685aa8ce719cc8d2810496f7043c5bd4c5b8b960b1a162d27102090af615e859d0589315e06b81048d0b1a149ad8312850701b4141456d84ca15b2629c0612341077e21181de8917122c2464c2386e2468a39fc07126211cee05d92ae87df01cc1f7473984c6377a39bc42524e91cbe03091f08e4f16b48d84723809a46d2221c06108851c7e0ad8d288e2b1074905471180da486a385c04d03a11c261ea91aa8e0f17948ce406980ae01a203fc06d00fd082e038820a826701bc09943af80ba0eba1d6c05d07590fae03983ea875701741d543b380ba0eca1d8c05d0761079e02d81e6820b0164082410180b20402081c059020503f602c80fc87d301cc1f447038b5a465a37ec72f0e0d1a8639786a08cf31cbc33c46f78e5e1bf2345c73b0d15198639d86608c331c9c30c46c58e6e34aa361c6c50d851aae36286aa8d3b1b1434e46918d8a1a4233ec6c50cf91996362866481b31bdc06c46638dee198a37fc71f0e211bd638f87088ddb1c7c37f458b8e7e162a374c73f0e151ade39f870288cf1adc23346e58d6e1bd2371c6b70dd91b2635b86e28cd71c54374464d8e2a19aa30ac7390c29188639c86c88b171c8c2c544678dca119a06cc64d01b1004e31080128c3b187400946198c32004a30ac61500252e8e170816304be0c4a5bdc0d700b24922599c04d23312cc62e091e6965b170c8f44b278b5a4642545c0cb23190fde03d83f6811b01d4046408980ea022227fc5af09fd07ae02f81ea87f301ec1fc43fd80f60ff20f7c05f03dd07b602f81ec83e3017c0f8421780f2085a108c0790421085603c821485e7179c17945db8b5a176a23fc5b108fd129e2f284a68953179425444a58bca12921dfc061077d021e03a8086810b01d4042408b80ea022a27ec5af09f9140e2d785028a0316bc28044838b62120a23ec5b108f912062d884808bbb16b42ee45e18b5a17822efc5ad0bbd0be62f382f885eb179c17a42f18bce0bc2543c07722c904e603b8138826f01dc09b4a1387ce19521abc07906ad27a607f92a092cf017c8ad493981fe3232492c0ff1911227e07f8c84912b03fc63e481381fe31e23cec0ff18d11bce07f8c648de303fc63046df81fe316a36dc0ff18ad1b6607f8c528daf03fc64846d18aa217ea363c6990d1f1c7c34746b38aaa092a358c6b10286050478346b19e7e051c7cb46af8c1a0bfc22c468182c6016c15593128ce312f423884a88ccf1bcc359435b8ce21c9c357435386b617cc1a9465582f2179c90785a30b2e1954161465d8d6e1b7a32ac1790bce0cec0ca83268ca70944327c0c50501191e16482808c8b00bc1d2464380ee05d41ff43578bce085a103c0ff18e105e669f8178838f016402d8ce882f305e499381c71a2215c428b8d22838f12c4321820702f24c9c96a80ff18de179464a8357038d190e103864181920a0407f834b18e1083628b8570840f03fc63a85e90bda08341ac820702f118fe0d181d68c6f106c2138e2c840f4c9c103420d896208342bbc0ff190108360bc85770419184e1dc848e841b4c9c07f85e50bce32541068c6a8aef4b4c07f8c750c2615da30dc425084e38e2309c179166210fc71b417982f215a607f8c5c896303fc63a42a98552084a1abd177055303fc93341c781fe31ac6608c8c82f305e40e382130bce01e410b81a501fe4acc634421381fe31ba04bc0970c8e1c5437884ac8413191c04b420781fe17942f38c6b18de3184170856882f3165c2f385a102f202840ab82071a2a346c686807300b6098c9618d111a4a4c849998213084e342c64e8219007e0a0c05891ff06ad081e07f8c7501fe32040bc820902e20aa42d18597058e12c410342098b46165c16384b101fe17946348c5b192a323415582088aef03fc64a8c8d18c2330463593330286314a258d2c302f10aa699982a886bf03fc1558c5a855303fc629814318c108d607f8c94841b0b84106420781fe31ac170823482f303fc62e80ff18ea01bc0bc85e7040e01e410b802304260864999932102c60d7c22180ff05523202221c0cd086202aa154c0ff192a109c634805b05510d7e0bc8207266601e499085e70426086410b802300de058c6a0927b05520d7c1ffc0cd07f710cc055435f8b2e167c29980ff0bca31a464a8c7d19a23232154c0ff18d232146328c5304c600fc05a8283a65a01fa11ac0ff0bce31a462d8a87192908262ff8ad0840f03fc62e81c7827e168c2cb82c701fe17942f38c6918b60aa463a413f81fe31aa09ec0ff18c202fc64240ff827a489409f81c7027a179c19582b901fe344a0e3c35f038e4d3c09fc5e5027e46e48f641e1887615ca09fc179027e4c9c1af81e0827f04fc09e9225038f03fc972413f81fe249409e80570bca179c0bc81c71a2a33cc6fc8077027e4b7c01780db199e042c103807104c2151c6f591b907fe37a420c842f08720a0c6f78df3079605a45934207840e071e0bc813d0bca17ac0e38235264e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e401480770df607ac2e887310cf6189c7b481b71036093c134833b069607f46fb87bb05563d840a081471e293df614380eb053d206e2a988231c02206a7b4c07b00ea01e4124826906760d2c46c87bb10461ac42a3857c9e27389444cc7bf102d0d3e3b0889d069e22643f346138b8e184a44cc5b90f5e06f4401c28725311fee7c381431ded1f46185916a8f7701d403b8f131bed0d3e3b08f7710060d3c0c482d6869f0d1c1a7833d005207ac3fd88990432005c01481d100f23da43e885af0bf615443dd48039006226446c8e250f7e224244cc20511321efc4414e998e56477c97448039efa200c10c8017005207441a2833703d638943df87f71d321f023e8c1bd03821f423ddc1bd0f75200e46c820510053df630682191e6f028404c827f06560d62401c0a10656200c6fb48d980f2236479b8143028e3e2a79bc8d900ea01e477d81411e6d3dde050807b065605e274cc079037a3df47b482e120ee3a640fc908a9ed342047f982ab20e11d861678761004e005c793c0f11a911efe03d80771eed1d8616787611e4e1fca3b0c76101d61efa793c027059e005c078802903d6028404c807b10223da40c78cd11e4d3da6167876100ea01dc7b08f690222043c7344f699f1239547b182ab03f23e4419d8f8c9ec33d8477881431ec53c9e1678763014201e403b832b1e4e3da47b74f279e4e397c0898fc89ed33da41708f609efb01d403c80771e3e40bc10e90309eef11ac2544f3f802e00a40e84f139e7e0aac7b08fe1029a3c4a7aac28104912276710889c9e7f01d403b90211eea05347904f3999c6094246cc07500f201dc7919023029a3dda401c80306162362793c8a306161fda71ec24f01320a0271cc4d90b5538d600b8e2f8052075a700c4d109d137de03a80771bee3802716cfc9028e3d5a6fbcdf71f22051c79c4e27a3921d0a700ce0120493896013801701ed388e23084129c4301ec03b8e1f88e212a270ec03700d24c5c3884e1780f201dc81e90dd05c2444a709c5b9051e0c148e84e118b86177a706c09904fd38267aa814320c9381e2e1860b0bbd38067be814d1e4d37de0a081431e0137ce0a38f409be306ac0f64defa43e03f26f5c46908fa1234247843d195d06c60d881b30b5537a6038825525f5379e0d181ec995f0da46574de3816602f47214ddf817202ec8484dd982e60bbc09b4dd78b76180a6e8c0c902de02aa6e6c0c91b9305c40554dc58e7a1ca26e1c4ef1b7f45c42e8437588e6121c1ba85aa89db13442764c8d80a232326ddccfd0a9536de2be8db18c4e1cc2135c26b075536b678581131de136a62e182d10bbd369e03084909b4b032c0618f089b47013407a4da18a8e0faa6cfc0bb083636626cec01b00320a6a6cdc0d301ae3bca206c3690096103404485530749366602c92389b2f014427c81d69b2b01440194d9189be17242d54d8d813e15ca6c5c5010aa2154c04647d5886e1f526c3c15b24e6040a191c17305de0c8a6c1c54b1aff0c0c10182f09af7471435e4d73840a156c8714d3d86360a441784d3586164792688c4cf09d1341628588d18d6e1be2466c60b0bf503e606d813681e703e400c80f29193156c30148bb871a120a455c6090e0521fe29d870290d311f42d284fc903b11ac8f547999a7a23343cc860911551f561b883be8f331f5440e87988fab1f5469e88cd0b5a21fc2fd855510d121fe45d85a108fa21fa40ec8d100e601b40388271044e1a243748d348fab35cc073806d00e21f5440e86990d261a3c9518d050f3206f4114481da5ee0a9440e81bd1a2122ee1be886910fe0e5445d88c909a233e46bbc4e7074f1bdc387439d873a00741d34d758096101c1b5839e9ae7352443f4d6f8b0e139a6b6c46b09010ba618382e89acf01b40388d089ac711ac23f4d5f88d635761ca84809aaf0e442414d558c1a130a6a6c28706120ac26a4c46908fd351637486889a7b23442da85d11a7a1caa6a0c3950a0134f60ed88d100e601c469a4d3b8d4e471497b4d398b960b0269ac8c90a9b156c2a64d3386fa11f2698c5cb091934b626e80328da316bc3684d2b88d611f2690cd21053d34a61be84e69a47137426d80329a43160c2e94d1d88d6129268bc471094d3416037807105fa341268ac07300e21532689c2fd0bf5344617e87989a174c1c1994d0984e6089a683c39108f9341640e87d51a030a241754cf980e601c467c4cfd8e5a1c3a67cc4d10a9d33de03a80c3015533d600c81d099e717e42074cf18096021a677c3ed267a0dac20b4ceb809a075a674cceb02c233a2675cceb1fc605a48214ceb82ce058c0b58fe6994b032c6524ce982ca058c80943fb82e2032c1fd473780b21cdc8d3810499cf0964197831299c716bc0eb4ce184b20cbc97d86670625337e01e83c7075a09ae135806899b3335c87f83d321ed335e1e383cd21f512ee25d8471094933562aa841499a712845434cd188e212cc2524ccf81b633360b68136999302d4020807e8a43033413f451d8a3a14842d54cc189c616aa65fc0c903190dce1ba83730b550d4619d8cb086930d441a485fa997710c41df4cb788d211f2658c0cd050132be1ec83be995b0d142fd4caba39e0cc2340c68324e21a02653c34126293296260819286870d0c2fd4c9f86520a448d94c9d863a02aa64dc17707fd32560bb91949923) (ReplayFast.packedGroup 6 0x102c81484c1014a008400a80f10e9212cc09c47499bc6041c3a4806100be3abc0fa8e9c8e93017c73e8eb51d1e3b94741825702b601cc211923a8c7b130425f8e9f20061d24723863c9d3f01848f64e4780463e2c38547498e9245fc1a28ec68e933f2c109463d865a09a431e864d85fe094a31ed2491bc6018402a8023042a1d247238ea70c7a3a747388ea31d0a3a7c0ad9273084648d231ec05f007e01fc31e864d03ea3acc7438e7324e704440ad817e9d4f017c12b82551d4d391e02f8e4503ea391a924c023043208548a28e45043639228cfd2970cb540a63b283c12051451610e82211d2540a681490c3872a468490c853ca053008400a80f69fab009400a85b10b5e0e8a7e7c40908b91fae3f5813e9f97029c02f8025268219523fbc7f725ed3e961e085448ff321dc90188b124221f1445b85cb261a1fe479ec72b23be196a73fc06100be431492490c29cd745141ea91468ecb1d940308e631cd63f441ea8fd29cd701843b28e631faa0f048148fd307a63f2c03084c11f2a009400a8d4909660e7c939840b1f02050c78247658eca0f347ed8765078239ac8cf83c707963f3473f8f3d1f4939fe02f81f71f6139ae1e08765078e0f341e58fd91a9212cc7eb8025002a13047e78f99073e102c9398f0b02863e123b2ce6b0eca480c73483c9078a399c73f8e608ecb39ac3b292930782467c9485293a52604923b2ce6907920f147338e611cfe1d9424a88b09cff0f04012801509663524949839f1caa102c9398e7ea5271304948ce690792399a369c6d324fa4694940800925554a3e26c84fea51716942cc848ea39f473c75a52898a8a150c26c8500a50f026c2a2855304fd4a0e26784e6a4f713e467551a18b8e4842298d1df054914b629885990a59447e89483cd223d40a61e0919e9e7b13e48d04f2b9e5640a40a38f3c9e5705340a08f2aa4f316d430046238c460eca93bc30723c549d60b0923aa4e702940108138a4df029419b8328a4d71e843ec81c9117d499e34a872aa4c7071497447618ec2175292fce411caa39fe71f8e438286394a720ce411c86051c73f4e41829a0504720525b839213ba92cc3cb07a23f2a92bce63078639823c5c5c505961e2a44ec89d03ad31f61438c7ca4a3477c35d924f84ea0cd266fc36119bd41e6030805f1d5e41e40fd90aea493018402f83c907aa3aba922c061091d48e613a882a8fd309d43f4523783ea07dc76252339a2248c63c0829ca417029c05280612415489618182c6a43b07e408c8fa0a43739d40868e5aa433170c908521580be3acc7fd810f20b5484e02f92131ce604647b3521380be044c0868e58a4230184907c469091d1fc643e81e50fe1482e247847109791886658910e870318841c051c9a3921d42903c5730a61480e6d380a7014a018425e85c308e2123a8fece8b23e73b3c0888e76a3e347c48f98e5d021239da8f9ce8b23e347c408781151ed947c67c7810b1fd519ce33981e6a3df008400a80f49a27179c68951e98abe18028f2c30923a6478619891d18d861d1a8e7c1f51d8d47260f2876aa36b026c14051b185f60d628d7d0310ebd46ae0de81c50f25469e0fc81f72111468e030805f09b214ba8d0c0150046075a8cfc0a70136118279cc5f71e71467631986d307960eac003806899cf0574673519982c2058c8e851978522465617e82f2a3230d841e283aaa31b467c1df5187887e0efa411c5471045460e28d8de6a0c7418c0fc905ca2e30dac1fb44a1894247d28b2c1af03d5315e0b08c56a2b70cf41a382f0a1ef030c04250e384ba079a86ec3f3097542061cd804d0a0141de2618da708a134f617d8d3ca0e329440758956a0870624092503181d61ef2817c1c1037a1f32811c05f03da00a405550138e561bec27350038bce0bec2fd4fe78b6e173a7cbc4691f23172c2d54f8b8c1a46ba7b0c5c51e6f15042ed4f1589a2139a70bc471094a1f5424942a39c2e1bb427485810b0e0a8c2e84e178d321cc415085830ba135de0b78cb29ae71524386860090f3136443c48dd8b96122246ac55b09a235dc2a448b58066458423f80ed031922662ac84d70a91191600c864491230c24199488380960232408c2690af91fce37b871a8f17182c2ee47638ec61e2a3e0c39107c51e9680190ad055643b23c5c89910211d8e1a787c10c1a38443f987630146028403c87a5065623742b9878b11a91f063b187c1116921e629b84fc8f830d3c3e08878909f070427747c18c162cb23c4c02903d51d8e3f987890b72220c3b187bf0f8201ec03a8861082a0df41ca8d7311251d8e1a788830f7e224478a81890ec61efc79b8e17092a213c23491eb10c13cde050832a9e2b17e42f88f369ae707246e1488d83120d72441c7890142220c195888d0616223405180790ae635ca712c45309951eee8b386028f170c2c6b947618e56477c97b434f9eee0d3c3b087bb0f131e2c3c4481b853e1fde34e87350ba51e2e3df878a8f771eec3f9c7f30f7e1fda3ddc81b005207ac1a5833b1e2a3d842aa87bb1c4a3da63df88609ec30bfc03a801700f200a40eb82509e2b206c1a68f1385fe37de2d7889d8aa617ea3ddc8d91bee0b843dd481b85fe1f9e03a8079049e09242a98e348f031bb434c47618ec222743f385b90f021cac2e84781869e1e047898761113a1f9c17f85b900ea)) (q (ReplayFast.packedGroup 6 0x15f4976c1f50a154b9e2e18488a5cb17042944c058abe3012971d1c505494b86298872aa5bf00cc14c92dd88ea16aa96bc3031f954b5623a80e4a59b35ec19a52cb803a075a964c16d06b10a8e0e282a2919b16b446652c58ab230226e2cdc50ba54b061838b28a57f114c26149cb8ab6272a95ec69d053d3cf679e9162a57315342ad86ff0e8a180a95bcd0b22c54ad61cc92af839e1402956c72d26194a5e2de8309252d4aa62af8dd69b0f01646c347b388b21eca953c5b522e54a8667e854ca53b170c307484b88b2212a94cc1ab042d4a5e0f2909ca52b06940eb52738abe1f428cec5b50b722852323ce9f0c8d34d62de8d349e7317d479c463d8b7618f288cc0bb23391cde0b4873683bf02ec0ef41938192064a30ac05b0c2942860b281329f2f16c47cb473f84be1cfa1f7c42307dd349602891189a3705d48504d198612474a687c177065134360638086994b05c46524711815e1c42383c0ff0e0d07ce03785e500e6346c8dc8d1900e2343c9938d0d03e634942cf859724e512860ba84a0a52718247085291859e381a669c17519a53dde2f38f7687db0fb41fc846b06d61202680c06f00e23402939c5070a661e62937c1c9045149263cd85531179490607382a4a4771cb42e852358a6a176a8fec291057d1f5e0e284e88f731ee43eb855504e21dda3ebc7d70fc2156c8fe877700e601b403882270d121ba42a687e0a3fb154c3e787d719f2076c8eec7190af946f60e08d10a32300b400c81d683270d2c0c95187834607ba8a8ccfd0ba5451e04a83b0a27f15fc6d885d4a26316a41615123a43e01a21d7c361075d447e063808aa1c705dc25e4ecd833a438a735c04d01ed38b671690409be73b346f9902c976b39ac5da8559176d39ae2af855b17651c268d9822d237912fe25f8ee90e123bb225fc4bf1cd54476277911b8fe615f2250c0e30941446611684f9034a075288bc46b094d440e0ba80f8a20302d42108282a1ff16ac1b790fd89c200ca7eac5b51fa94326195832905f646ca863c515230d430e0d58210a15f145c0f850a18872128c25e509f8b8e14a284ec55f0c061d0c35086fd055e161c2854d05899e34442af8d04a0f34d140995029809602121c0c3cf008210741b0919107021b3a80bc06f01ae0584920418f831e3e2c0c650138b6e133c80985d09fab47743004fcf81ce3522770c6250ba93b2e0ad8eca9bd34c3c3438de89d9b05340a08f2e9d9702f46cc4e7f8b3616a41634e47814a026c0c64e0f81a64aaa637c169255521d600a8c6e88b321d422c461580e2067430a48b1a40622c243ac0e71c1e352443a4e0f80c2358c24884b310ed37ee27e8de38b4a120266cc5c70925335e26c84fc995b1cc42ea47f9895a1d9637286588c8f46d41a6c34d195918f62af85088c43157c1848dd688b311642558da6897f0f341e5915288b31d943fc863d097e18841e583cd19ae11648919189099511661e083c7079a191c25f80ff0042005422c8dfb0bf6378c723812901e1116632380a701364464658845908b9335e31e8621079a0f1c02f8cd9217e07e466b4cd98c7a18841e6805f19b2434c0fc91109bff40240fc8ffa99b31d9431e8621079a017c0118cd9216249ec0fb909299b31d9431e8621079a017c0118cd924f607ec83e4de389823b2c8934cd983f218f23a4c1c9054a1c2e3c084ee8c8f3f546ff46218eca1fe431e84bf00c2008c3108e6b1cfe191c1e983d5227649ec0fb909c8c8f0184766911a8c43018431091470c7a018431087f90eca383c02f90c5223612fc07f80230c8e07dc84f81f90e1633ac66c85531c8e17ea323c0610c421d9431e805f218a008c93d81f7213d18863fc87650c7a188426083c100c20f4c323911f222e04a48f790c3014e026c22e46478c7a0f4c3fc8765097e03fc1e080611bc644fc70a86471bf617ec3a48ee124de44c2770c061202e017c86482ab0fdd1d26030805f219207dc3a490a09bf7029c04d8fce8c8f018402f90c9004200540fc910301e2026c3234deb8b9637aa6f1c63d07a61fe425f80ff0782029c04d806108ba378c6fd8ee119b232c422cc34508b209fa770c06100be07e485d4de381360f04053845d0ff21d9431e84bf00463f5493d84091bc609a40fc90789bc703fc2fd806100be3b841a28de29dc3018402f91b51bc742bc0fb908e8c4312fc030911d1d96131a25fc0610c1a378c3108ee1097e32c48804ee180c246d487e83d521fd188630683cb079a188425f91b52215188631091509bc7017c6f183cb079a07e486884bf2199378e030805f03f2431c25f8e7e8c7b1fe43b28061004618f46f190291dbe39fc76e8ee1079e3b5c93d8e9d1d9a18348da81f51d8140a66f1802320523b9c77683c31db649ec7518ecd00be3acc30691b503ea3b12814cde300be008c1e483c51d623ba476c927b1d423b3430691b503ea3b0a7e5cdc526193b362658ecb82463a9e010801501e1378e0308ecb1d9e0f24766463d8ff2369c030805f097e130431e8ecb1d5604a48fe8e110ee21dbc2da930d0e521d7c8b391a10c02141c3b5463d8782029c04d845d0eca18f46f14e47868a32c26f1c021002a32dc07b463d8eca18f43a4c021002a008c675839501ed18f63b287f91b4e1004205840907823f54814863d01361d241408ec68e931d943fc8da70802) (q (ReplayFast.packedGroup 6 0x3b8c0fc9106a93b0dac01943fd87fa136c1b58500a937526c7cc8e69021e3dc2a4dd49b1cf604547f7549b8212042c74647eba4521faaa4cc5470415525e9a08178a1df0ddc1fb46978d2e0a7285bcecf21de07e485b549583da5202a49c43d077d35362de8d4c95cf2cd41828ae6a9230c1c199547f87ea103aa3cd3fb09513b2e06b8ecaa34f51fc7e450758b9251bc2d54af5a8f22bd2755c03900d13a5e7558e97234e41d2a47c1bd03f952360de92e8961b2d5c1838b0ca91705dc2485489813a0c9aa43c5cb25b951be1499486a15b017ca374eab9d5642b2a43c29500652bd657a830b15393aae0fd81f51d55521676890f103f242e2a41c5cb08ea0a542d554818b960b0a544d32f1512180aa3fd47f202124a61828928a8ff042c76950ada15a469c75e547d85360dbaa3dcaed06162a42a3cc30915130c1c544547781ba037c2d5547585120a1c5424e999d324c32a1bd437265d51ce13a91e4a8e30c1c954546f814a0c9c15e546d8a621c629f5c5d1261a4faa63ec30518f949e69569278a8d700540128061074a0f7aa34ca2b27722d621f8c41319de0fc433a53a788d24e9aa33c55b061245aaa32c7410df63c52a31c5c70a555186385829ca83f1cac37d941f1e29517e2a29128a8bb13442a4545b89563462a2cc3090661515e2ad8db723ad4c0e37d9302a8ab0704a23542fa85e08aa8f3d1d10c05115e2e0860923cd113e22b844f0155514e26b854aa8a30e1c23e53b7a76e13a287ec5c70b56137e26f90fca89f0e1c240538fa55a4f62918c4d1271d37162da8dc4995b32b427444ed86fa48c4276544d8ab6152aa25c271040132b63768cac9bd309546f451598e0219f48ac47bb8f761c5a9c1c3090ab64e0aa24c06704014ebe14893af23f9511e13a911b1c0151166c18c12a8872b1c1848c18a8830724a1f528d8ab618049468e00a87f07144ce539f996e4e7c6a4543d84ea15f2a1dc10b201150e668c9437a39a4ddaa1ac4d10a9550b60e2942ca86750bc7005431859a177aa17c6910e0150b69bb87811c0150ae0e49429a46238022b5c56b0afd509ea0d8330a84b1fcc2bf54239af60a7aa10c4d70b7e156422ac1e50a1511362268454a83f0df465b541d838a0a1c919520da41a1232a0dc6270d7d506613a89b6a3f30f9c8fc540f8afa1c64a078716a82f09c42be541588e616aaa09c55b27a150461f3837d081d503e0ed91671b0550362ad932ea817430ca04c2b905e1501e19482f2a80b09cc2be54038d6e1c5a4dec275137950062b890f2a7ff156c2de8600a7fb11c42d553fb88720fe29fbc4d927ed4fe61dc83e4a7ef0ee484f53f58ab615ea9f9c01b00620e7a71cc5af1c7136ee6dd85d0a7e316f430153ef84e24f429f6c271044942762de909ca7d716dc53b4e2380ea01ec04c80a31c451d6622c8758a7d34f841784ae18b6a16e42db8ae0a7cf135c2ac854aa7cb0bcc17a807927c14f8e03b807905e94f8614b82990065367e0398d9ea7bf13740da534da69a10529eec27306614f6e1b583f8a7b3156c93c4fd58ab612547ea53d78b5e179c14b84dd0b55360e26b85671b06375a8edc5350bc11626232858923b54f568f08602a7a706f414e53d19b6e4c329e7c55f0af54c862a89320a3b7476c24053cd835207429e5c55b0a92160430153c9837a4dda9e3c5510a0143fe2f38033052e43fa9e2c60b20054ee60e485b527714f0e23593c1872a11f29dfc36b07f94b9e23492e6a77b16d42dc8ae4a7770e5465b53b9a61a1a568b9872b0b0e1a529dbc58324614ed697085d4a7670c0c3125241a482358a9d4c5e727514ec62e484e10b554ebe86182f0a75b0e5c20b53ab842246ca9d4c2911f2d4e9e23e837d1b7d4e961b593a3809e0e829d0c0e70cb54e7e1be80e7270a13b29cec46b2737014402684808e1b159c9ba870d1bad4e662d685e7052217142d546258c4a17429cbc30918f936fe6df8f14a72b071463e539380a20e8a9c8c33502f613129c7c1c122e5327e09c8c9f05e94e3639580eb0a614e2e2e282cb057d4e2635b8728a70f133c2db91729a5b140c27f83991a594e163c082a4a707478499748dd88e2237271cc5cb1c71499e9339162a70335ec1524d7f9afe180a244c5c7077212229bfc17d11f14df62db85d0811b0124046537b8312131a9bcc1c926ef0a1c14e537589ae159c2a45373887602aa9b8c2fb05220c6c179536f88b21fb29b6c049010d4dae21784c2a6230c24988536988f204d42535367838a34429b2c42f07f14d8e2f382911b214d861b8843707f1317662e8746993f04e464f535d95720c245f95267850e499a9acc4d926af171c2d55355880210bc23e846d08d64cf29a9c42f08c14d4604f933c92db05f44b6534fa5c2174a9a6d33d085e105a9a5c0a906514d2617f88cca68f036c0784ccf999e131a9a2c45910b9216e22c885a905711644155343a512140a99fc2870541115622a80aaa66f16b430485faa66711cc0195325a64a174a998c6e90e2d4cbe2de83090c050de61bc933ca57f183495f532d8b8e14ca994c43b265106ce0d981a509fd4ca610b8031267945462db915111314c9e8f492ada55a1d0a991c47500654c861c78878a62f06dc280531381961182988c6970cb5335e29a8cd6a613076c981c7190af547a62dd91e8a5f313443eb52f39a22) (ReplayFast.packedGroup 6 0xd961b285ad0b6225721b2c5b111ea55242d785b112ad004e1b28467002555c670180512ac519b6371866caadf101c1d2555b87c60f94aad956d881633c2ab5c1671c1d55a605d94d6aacf17bcab2c1830972131a685c5b91a15558e2d785b118c155862c6859302e21232aafc901039225e2aaeca5701d62572922c58d0b264912aadc0c707c955661de8490aaaf172416342eb851208141755463a8c64cb41dc8544aaab071474c44558b7e11526ddc4d70ab236eaaa9ccff291d554635b8692a86750cc112485184d2214224fc1c11c010dde1bb849f2679553e2549103094955360e48694aa97083c17b4c75803631d2aa4c1c50d2919362a9864caa8f154c27f50fb87a243eaa43d487006550962208dcca39f509427750d982ea4362877c47121dd42ce83f91cf1d4941fe83f81f903ee425283fd07f03f642ca145c28b053d55162f685eb04961faaaa1c1f51d69441620e8421220955060d18ceaaa7f11a4a5d553d8b6254ee2f285faaa7311a469855378b6a36faa9acd492a67013c23e553186160a3c17245038aa2140a8e8c0db01be129a790c14d02823c82453c5bf03ca229a813d1d111213cee26180cb098d3ca6794814702823cea794cf29029a409a7c0cf811e0954be7c48ef8aa5b3c2c7c281431f3154ae7bf81431f253e067ca81431f013e267ba81431f1154a60de81c114e536c66d8857eaa4f549c50881bd1351549e0e281c1130d1e263c480aaaa4b07e47a55523807601a28f9d1f30236043c807552199ea03c2a76d4ed0236043c80454edaa4239d28a2d145023653b2a90c1111d89451675181111ce1420e03e908521063a541e6908ea10708748a283cd2105547e0f881ed057606baa8ec02d01e11c2e38582a0aa3700ac1d05519a8ee03c2a8bc1a919d5545602780f09fb70f347ed4fe382ba3f8aa89c1af2991544669f8568aa1f098c362550d806e01a2a85c09d015211729edc42f27b554261f384a4aa0f18342655505826e540e00c950285cf0a3c17354ef82ea04da084d4ef0212396a791c07100de3c8aa81c02f074151f6018802f28f92bce0ad8af301f9540630484caa9ff136429a84fea9fb06ac0f554fb88d212328f0d2a904ea47824b9cb6f02fa25ca9fdd2170ae94ede1b593faa6d7016402d82b2896b12d49b584a48d2b1a542c093b68d2b1a542e84d158b6e159c300478d8b5216742464353a2d64f44181878c863f458423e418183020c7c1a946858dea1d1232ec475091d0b7e2ad85b509ae4c348b5927927a21cac398816b04da09dc0ed86f51a2a2264284842500ba0d9c325865d07d1068616f81a10d0a4c3a428c4d10dda1bfc42884e8a943156ca50835904d24f42a7cd2a305cd4c269848548a44f19d491354f780a25272a7ac6090bb5389e2de8e2723a518761b180450c3948f60b7923ca9e706bc0f754f18a3632ba082c1690209100e063842f0806021c00e83f6a9df04540878f6aa5eb4bd435d54ed821e3fda919c1c5246521e61c8855310f153ae3198068a9d334ec17351cda39a4bdaa73cd1929cb4744a4854e38b8620fa97ac6a525e953868098768a5634ac403454df814a00848018136a5e7008400a80f7024936c66d885d0916f017c2d38599058522c6144858a9153477c14485890b15229e1478305055d21de37d81db1a222146a1a81b70406092a02ac055014e15ca3e2c0a70ae91e36134835480ab0154458452d899e1d043a187450df61bf431392f280ab14b445488b70b6e174439491670e62189c37a872b03b6477c22c885123d2157c954816b27de1e3402a87c525ee4ba407381b7038a21dc45383910aa622b66f1850080ab0154456855f0b6e226426b854b279e4f44212850b033a537a296c06100be22dc296932ca9bf03046f4452d8b6a1164428805f00c214b429b88a7099a45cc456855b27a207ec0fa8eb6a9bb0b1c2d4848ea9b70e4469554d98a4a07b2682c5bb1a09446620e9118a56b155495a4d418aa23502a58c553296150c62e286092861386e2f28e1b0c5646e40bc525d80b249728ccc159233133860ae8ce08da70164369521d83ee487291ac5c12469535e1e8803d00d109ae08791190796469438f8011000609aaa6ac06f24e94b3696692f6a9a709e405554d1809e0e7a685cd0b0ba1533e075881aa847508ca484fc59f8a3b3c085900ea99b085c12854cb9a7a0c6c1168358a9933a0481981f7206d531e18393d4a98b01d403d8414a98701dc03d84a8a983123ca49848ca90f51bca4354bf9a6216a469c40e58b36167407242c5858a197aa5ec4db071613f2429c3071431042608a81091ce91d9e3b3849510a552ee2e5848ea47f48fc0bc54b98b4e166416054b78956131a482c307120952d60bb8326a967172429751f588d611bc8fa54b189ba073427f41b38366085a573cae716f952be1489480a82b489431250d38b965052854d0a91dda07dc86954ada766316a112c205044952ae2598d16a457084c91586d8a9530a24a5154a7871611b424052dd8b8e4b72a52c07700f246caa4ec07b293943660bb82f2a10b421486c8f51043e424a842d085043608847a650859e8a0874842499f86120c1c4cf54a3860e0b9a3f5c21302f21fac3794f9188e23e42a50c30322d54b1e02884fca45748ac963821d027d527e0b991f499eb00b467a50cba196)))) (q (q (ReplayFast.packedGroup 6 0xc5c05b8071033a3b342b685050aea3c42af3cefb1dfa57961168520abc705bcae58ef4abc306c410b55df85563c02aeec0b91c7d56ee0ab81732b763bc2aedd5b91e01573628d81ecab77366c9554011802245066d68e3e997b0444785406588563c42008c1571c7e00446f381ed1be207c477b8cbd1df60a9c0fd8f1100e2098477e8ef11dfe019415c8cb122823c2477a95cd017605b46cd925c80233bc478785171e22146c782842b1c7e004471f809d03d6068c77b81fb1dfa0a04032ce3f1dfe07ec77e834b0676450477a40119e0a3c442828157054e040c32c933907620ecc032800d0022497413382612b763c0265eccbd1e1d548e32c9339076145067878e3f016e3c040ab80572bb60a9c90294fd03e23bdc77d851b0a2e3c14788842b258218c48a09522abb73c3c71f80b71e02326464b8cbd1e22099caed8f050a3607b46f88efb127a01c4786842d1b0d576e0ab826708561b4c6c380712bb3003477d83b30a0a37c2aebc22d04fd575615381eaab7756ec77d55d384b2099c77e8f11019a10d49754d378a0a34da339c16700b20aac005928124da4aec00781e6801700240058672aba30cbc97d8667054e339c5d18ef105ba3bcc087925d01a204daae7c5171e1d487e90f8ca0ab9b326464b841d083e3c1449e8f0cab97043c77855c982d23bc2ae3ceff26363bda9b2cef305ba04da960c07104be4a026cac36f1b2942be0fd8efc897715e477e41ad83f638fa0cbc1ab03460bf41288555035a0bdc12481e9006200b402f8139032e3c24066936509761e220cbc1ab05fa068c12885530aaa086477d850505ba065c20e90af1e22098496083c1078631d478150af83d242bc78755c586763bfa960d30f25821a0aae1c34b1dfd57061e48f0aab7f059c77855bd88560ec21bbc43906ed56eea7e95b985723bfa191c2a71df60c8c77955b783f238fa9edc40127b556d60ad8ef0ab6707ec77b52c1a4fa0ec28a0c3cd1e1541962bc8f109fd714dc2a992889dcf0f648634b9181f211fa4e2c9c51db60f2c8a049c587860f1c77349b597f62e4424a8954935f4b045ba499f933e26844d7830b1389267e4cf89ad060a26d249ec485090e06ba494c905125224f2482c90512293a2e8328e8b02263faa573caf515cd566e8b18adc9ec7044c08c811b1ec53c6e17e959a9e2f3c5c10f821b1e353c5e78b821d1fe956c647280eb132118fe2d7863eab5f1944942873eab5b056c08155ab80a20e9270ec0af1c3956a602380f6aadf012c2d785b12add569e02780f6aadf0dacab755a5832638c2ad1cdf11bce0942ad0c2db1a71567e6cc86d32b3b00441d550b9a12e42e40fb8ed0ab370bdc0b982f08307060c262552d8306131aa92cf532a4a393a482c905120d418e8318e8e950b0c1c1848a84a6af2b14587830516b140ae23493569f0701ec03c807705f216a42544f2d8aa2566a6f9cdf32a591ac603d807500ee1ac47c1902b029a3cb27c1c07b00ea01dc3588f82ab370e54a625027a04e3462accc391196d508e10f821d1f411a5e0a28696a03f0a24a114f7385021f9a3fdc7fb1ee53cce799901f028e3e1aacbc5af2b2b154c7c54e238aa2388c1c794c49f030a44a524f3580f201dc14882f69e57051c79a4e439c863952724cf2b1f01391672495951c8a086c7255595843a087c74a4e9380f201dc7494eb980f201dc17e82f49d270bec17a4e499c923a4c1108eb89a5b154469652e1838a4b8498653ef8ab64fbaac9c031005e0a6aac8c55109f9563e07681269bc70e546f18d40a57b3c546df87010b064af2ac6c02f08ee53be25494ef09494eb604082fd0aaa0944129820f019a4eb4019558ba3d60e34236934cab130bf4ac3820f27d1561e019813527c955c61c383f519a94abe2a9839b255d558612880c5010d479e26e81cd1a810a3618391e7292103a614680e9053d4bd618392f529214c4e2d785b11b6631a46da4f39991e3ce471452cf887615d2922c3cb07a255c470a4f3987963852233c16f1a710d962ca85f7005201e400b8075294a3ce43b1419386ca039c0939245259e119cab081929f4b0edc24744679f4a4c4c2d7858d0b5a164c233848ea87302ec05c8dbc9f4b4b3c1b28fa5020e16b46478d031b8e00e406980b92b0d4c4eaba8c8f00720d9496785ad248a50e47d281071a06034c9898e290176561e034862d24aa55ac0808df5054e0cf416953138b1a164c246848f087a4c4a7d2d245259e16342c983c1091e123421e8fa5191e0f549898e28ab0b034c080419f8332067c14e54398b5e16b42a28de09f4b16bc2d68fa4a48b16342c9848d091e10f49678365248a061c0c185af0b62561c1b292cf0306061c92295850b1a164c246848f087a562434a8365259e06240c18187248a56142c68593091a123c21e84ab2b1216b42d881070b5e12645ab8c0f0dce50e407492550202340c2338544ab1316bc2d881c52b0f21ec05548038b72200aac2d2cf06ca49140c38183031216c451585ad0b62295c2c68593091a12ac247843d0b2a17dc2d88a591f960c1c1818a1b19660bc2ac1ca730382266aac0ca6703822652abfc1c5037a27c2abec58705394b3e9678364aaf714fc1f255798b5e16b429f557787b61512abac5af0b5a1512ab9c6590dc6125a62cc1c5149d119e1dc853e86cb0d9408c810d18b1) (ReplayFast.packedGroup 6 0x32f21d9c00b1e1a03840728ef302023c14778802107663bf43218f090a263bd41358e3e8a27002c78683b31dfa3bc40828ef901c21cec0808f050a0e192a1d9c10502d356dc77c410581ca3bcc071802f00320084013802d1932325c0f581ed20ea144c78740e18042009c00880ad0d9202ac2198f08801700b40058ef92baa002c77c80e11de205a40728ef30e760344082926d00e23bec1779298820b00b408240e180163be4016852701c2041639b850503d90386780856d02023c140688ef10a4e041432c933900163be40b480e51de6038439d802d24da00341d985051a7207ba2b6c1011e0a03447788527020a196499c927100163be40b480590e7615b493692c12bb115b60728ef301c6326464b951f0a0a1cda293c00b1df20a9c08084ab01ca3bcc071802d19b207ba005cef10ada040478285271e22141c77881690e76034439b800b24d9192e339864b1e01149eadb8efd1de205a439d80d10022149c6378d9924da36b408382ab1dea3c041a08cbe98df0394779802f005a01c40398efb18de3c1a6d6c5271de205a439d80d1197b32f46cc4c6f8876085c09a933c81cb04b407281010cb91cde0808f051de203440108027002202b436480ab1e1210cc2178f0d0e6e3c1a369c4311e11078e07080e30a3d0406778810103c63be42b6ceff05563c0415380112b6e3bf419d832883c715b401781e3077e1b4caed8f088da7078c7788021004e53ac7868c6f02b6059c77a8f011ba23bf42bc86d298df00bc71f8dad0d923bc406892ab18de469421086331e22535c7818ee71e1d53ae3648ef102d2107c71f8c6f805e078c1df83c11de21cec0688dad255636648d2800129d5078e778873b01a2106421e843708623c347838f0902d201cc36491411b310406778873b01a2040420c843d086e10c47868f071e1205a403986c924d9040671f81011dfa00bc0f183bf03f231ba080c1011e12009c0088442820300bc0f183bf0a0a1cec3648f0b1c7e573c0808dad07aa3bf432b91a52b7e187c3198ef92bbf01a4002c00503cd573e08091a51b5a18ccae795e883c7577c8d286331c7e078c77c95bf1dfa576c7848dad2b9f5774a6b8f0329e23c3aadfc02d002256fcae741e39c7e577c8d2863303f2078c77e80912b9d078e78783db07b236b40f18f08abbf38fc080cef101a236b408055db87b63c3aae7cef10e7603440178021004e004464c8c97015602b40648e3f1dea043c0ad80fd24ba469403780010c663bcc03480e101c60f046298f0eab7f487ca6c8f10ab7714948cac1ef054e315a293c021004e004405686c9015610d4784451f8a3e149c2d5473b8e7600b40f5873b232a3c4413395daa32b1cec01695cf03d90be68ca90c305f11cee77c825d1df6098c780873b05de00bc013802100324f8496a473b9df2097477d802d042d1b8602b841f0d921b14370873aab47326464b893d1e1a3c2c78881ab1df6098403884210d92568ca788f031c7e015c7788dad02d24994a6b55a39e220edc71f83d51769567629f8f0ea43f108421584271e123c14783807b08851c560b3810f0e2a487c987c6c90e731ce4034471582ce01643648001000e000c01d80fd1dee19649388de72672141438a8f050a4a3c4433fc42104ce4a02317c05b1df601c431686c50c2b56fc78043518c5e0d441ed83dd1e023c14781826306c2579477d819d0c2a0344af28efb06a23c04316867f0022148410c930f0e7e4d92ab9c1371de5526625584909a6f56dc77e456f816e046c034415f8ade05ac0af8f011dea192eae293148adf0f2c364842b00ba098403882090c96469499c8d370ade141c77c81f1054e3bc4ace81048adf01c4130842b00ba1b242b74d3780ba1b2432593391a6d49d61309498a24714148918ef903e20a0413f82ff2b46154c29f82cb1dfd448e28285070da7322478843ab8da60eaa637cef90adb146c78740119c7e00442b68f090e730f5478541e3a9ae3c0a008cf0b00223be42b68f0903c6107c78681771e023bc415581711dea05d46cd86c90222448c57941e382ae1ce477a81e31e0205cc7788d9b197a3c2cab992aa83c715b478486c903c631bc7785123813a0cb419782811df931be0088ef90ada3c2436482630ce51ce62b68f090d92004477c815702da05bc71f8ef11de6366c780806f04c60aac6d6925c8d9302ec71f41e39c7e1b2400881e31df11b2628286c91e0a02a439c8f03195e3c3a39ccdad0ada3c240088ef900b6055ca6b862d03ca4954362800901fa3bc2364cef11e1615b4784841d00223be43648ef502da05bc71f8ef31e0202ec39c46c98ada3c241e4841d017e31bc32c844b8d92112a637c11100223be4ad695bb2bbd15b671f856d1e0205bc0b98ef51de2366c63791a50e3d31be787856d1e0205dc78695e31de205cc6cd816f1dea02dc63791231e0a579c779806f00223be402d815703ee3bdc93a8208abcf10b42128f112bd63c1a93ac0111df2097412b95e6a24715b478081731de601bc0b78ef5016e05dc7868ef12bc6004477c842903f249d477e825d1df607dcaf28ef698df0f041ee8f03007a448c637456d8ada3bc2af5c371218d57a60fc8ef88adb36b40088ef90556055c08180111df20aac13181570152195c8d286670c3e07dc0fc8ef71dfa3bfc2908cb1231208b41968ef51df6)) (q (ReplayFast.packedGroup 6 0x1c477d81ab00e63c1c003809b29ee3bdc0cb81ad1df9000615d800900020a9c7788167000e02b471f81011dfa03340648f091dea0f440878def00d1040615d806f1de601c477d8009054e3bc40b380071c7e002c00881011b4a3bd408780fd0cae199c22041019e1e04046f842bb854e3bc40b38007015a38fc02b928124fa49c418b819705763bf478181fb1e1e3bdc8c18de71e0a141421d43179de2001c0568e3f00ae002c0088f091b4a033477a8efd16f64d9467042bb9c7e001c04d80990016326464b81971dfa3bfc15b82bb2b6609560d18d94832f001c71f80c9032d05a61538ef11e02059c00380ad013e38fc02b914103ee07e477b8f0f1dfa0334784800f82be1b14940925d0c5a4aec001800f29ae01a40f38f03079614146578f0482bf001c0668f091de202b471f807100123bec07e8d25234a3c0c31994d681cb08b413e4007800e05a402f80072bba38fc02b801101ca3c249168f0700e6057c782842306ce07ec1a88ef71dfe3c446f3931b04b614147808ef102ce188a0afc0e51e12017c0088431015600ac787851b07b632ea072cf0f000e0394080c51720c903960728f05000e09a400884bb03da095481140e58a36144c28d8011087e408a003ce3f1dfa3c3c00380e51e12040477c851b07fd04060728f091dfa001c0308011075a040420d831682030fbc1d681011df609740388e3f1dfe039478486c91dfa001c030815f00ae004494092bb1d9a0a9c14080ab069e0cec7494317862e3c1a1f7ceff1dfa4cd430a43ad82023bec0ce825d1c7e039478486c91dfa001c02b8419087a10dc21f8f0d1e0e3c44ae4807125f61a1c29141019c7e07dc29340e59dfa0a04787800708620f6c64b8c99076609fa003c15f1e1e326464b8f050202001c1a88f1105020fdc1ee8f0306c238fc1ee8f03007a3c2c1e0842b075a4ce431a80e4876711743578460800f0404782815f00223c240038f0707663bec03c92eb1df219247788e3f07de077c131864687df056c0b3856c87673c140af8f0905020ecc77c862f1de10ece782815f1c7e3c240038f0724121b3c66381011e1e00441d983ef1e21001e78480070501192600891b51965001e080801100f64bac77c8f05000e15cc788462f883a38fc36480571dfe0cec780861505564b0495d8ecc800f107471f83cb0d92057c02b826503ee3bdc77f834b06763bd4780815d2bae3bec31792c124fa0eb400395cb00d1191eae28f00847f53f49028250832f10d477a41019e0a09fc20c8e3f00ae002c00882190c8e0a04119823f1df63bdc038819b03ee3be477f918906763bd478080b702ba040412f92fb03e207ac34381970e7e55ca323c2811932325c1a68efe8adb15b4780415f82be0a0218bc07b015503962b780e482bf057c77c8f0f1c7e015c00886491e121b2418b86471e0a01841ec8f03007a192c77d807104ba06743398f0d087a02ac03b807b1de63c1c20d8363202e3bc2339c3d91e0638fcae486e08c97018400883b71965191e0af8ef90a0a191a18bc15f1df2141418b8f050c8f141c2b88f10862f14140af8ef90c923c2400887d50c8e10f418b843f1e210c5e7868f07083601cc364832d1c7e015c13295c51e0217fc0b592fb0cce079418b464780c2191c05546498a0a3c3c00883511e22141c782843108860f6c323c02b077d057e2828de71be207c40af8f09196209fc17f82510aa64764ace415f8a0a3c3c6f88efb002215c478890230c8e3c1471f815f22463c32323ce3f07fe1b4a321c1af03d915b61a08ef48a4f3bf4aeb8ef68a4709fc10c9274888315b409b443b883a0f0c63542559e2210ec78384411e1a57041b3807300ba1b2420c81ab1df60954ae4924287ff0ffc21f8f0f0a27568cae643ff8a26004481141059932325c08241019dfe148c77e825f00e2572c05b82a707fe3bc47848d87019a004420c921f25d60404788452384be01c4ae595b5016e0a9c02f8057001600440fd8f0f1dee57440d184190a46191c03485271e06014432146478832017c0058035007a3c0c321d49d29e23c1c2118f048a470cbc31685230d5a15b616e8ce68a4f0f4c78545238016004431686ad174655ca289c1f101923bd40668f09086b3bfc1ffc2a705723bc438a8f0086a33c3c71f83511dfa10d432495e88767145c81143519e1e10d464c8c97019a0ecc1a883f788ba3bfc0668cb1069a155413f43518a2e3be471f83c107ba3c2c781803d1dfe462477a856f06a207dc77b43b3886a15d2072d5c31de9024e71f809301ca3bf402f8ef91dfe026c64b81f71dee09fc11f86468127040400883ff012504060058029002e00ac03d8f071e1e108c782851507b64632072c05f2bd1024e77a8e3f1dfa043c0488093083207e477c80e51e020cbc08082a715e605fc7858575000619a429285170c623c147ed856e820338fc90295b281cb3bd471f81f91df2326464b810101ca346c78384231e0a1494082c93d03d903960088d9b1de6039416e95b90655040620c8011089e322429285231e0a108c78390ef091d039604990790e3d002e0088027004200bc0808f0501ca3bcc00584190852108c20e8f0d1e0e3c2425183f7089e346a070cd371df1002e1d98f11020a3be40058f0d0042009c0708ef5284a34da070c3b31e2231bc0058f0d01c23bc439d80d102b6) (q (ReplayFast.packedGroup 6 0x286a8c1cc91169d450e0be901ea2830c1c8f0513d8b964d84247513b8bee17b428f82c69c1f10b4707513181d62472245c48b094933861478ce11a31448e7fe8cd10966130c229848aa237147c16150d788e2352486b953f2a9e3c2c3ea5115810603c2877c5c3091d437e23894baa1af11c4a618d49199e0154815448b88e2122a857d59908e2170c65b8d490e060e2caa785350916524c24750ab856a0c92843d1cd24ed41e60a09490a0cb0c1c6e25059943e28bc93b8a6ea0a3542c09b44c9a95612cc66684c8999f52ac2598ccea07f3334262502b81da03bc0194e878b763a1a811c1112b5932860ad8ca0a02f16c48154ffd87ea56327f9c1fb2a853f6e2f395449f8b18349bd4673859a19ca7c8d24724553db6057950c9ea7017c659418185920602791c06d1e453d3e23495349e33165c2cf8571055a14ba78bc0c72ad93c4617f94cc9e1f0bfca6547eb8bce1faa786c5e51f213c2e14993b09c1f1fe47074edd818633c276cc469094a04e276bc0c3010d271602691d4880f03c4079804f1a550d0e025836b080e0e8219cc3390685166e2cd913086470c8c4e283cd07920f1476c432386463b5c1e983cf1db93b5e89d83d51dad0c8e191913c9e1318242614f078aa2114c1c7840e9e0b0da49294f0389ca14fa6f3c1ed1bce137427f4f018d1e08aa77fc26503cd3bf62ab92789df703bc1c984809df337c41784a6b99a6123a51aca3514d53b9e0f481b4946b3b9c51a4ef7888a540277ac5bb1b6f157c29691e894f7083c8d94a79870a11f2530cdb70ba1295626c8d40946b295453d860914f216d43068a3504ea174439887350c4e1b0c2bf8445272129562618a6114aa34ac9ed8d1c9de715546894ef1899e1152777c4691c2211f2773c4b314c10c8e1919142964f14e45934edf8a6a1e2a6e4cf3b08ba130a604cc092466300a627c4e90f023722624c55b0abe3122626cc4d0ab2313a745c5c7091d3a1e26b85670a151b4e13886d28d0b133c8f486850c7939de2ad93031e291eee3dd857a93fb01c44fe4ba397463c5c78c4e3f88d612cc668836b091538468bd84c29bdf564c1b94dd18b5a4f126e4c289054136b69c28d109b4b07149c287d68c87190c1614da184ea0b8a6cdc4691a9211f402783a11a6f0da42474d2586360a4469c4d1b8cee1aec0fe833103ba4892686c67703fd2646aa489909a0f0724673c6fb23be55f4274411f80b2015c08f4ce18e821d1c8ef86a50d864bdca488141294533662b39452997f0b34708471d8e3a181a65ec45910b645ac42e426b883a09aa64cc28928c1325e1c7850298df3ef47348c6b83f23eca005c42700152e8e03e8f171fe608847fe4a5392b203ac5294b7b8186022a494c60d2005245e2ad943487d310941f44681833a1a0439f4905840a4f9a47fc0df26651cee25b84c50862124239cc3b50b9611a42d8839307b251bc36b958f290206bc0194737808e343238fc0c30e2b011c04346af8b1a165c3574649838a192415246e18dc21c5474481f720b11c560fd81f51d0d1b868298e8503f24142369c55f223646f2364d42f09d11b1686b90ab03ee3bba356ca5d132646f452f46738b8a1782325c17d01d64b32324c78109d5191e23983bb091d18be2f995648adb15b45f94623a22a437c170903e8c2b16d4151ca6517e63524073856d054630822b6d3bb17a1149e0338ed08a47509c2be4513882e104c1b5933c8977430caab4441805e0074078443f81d6293221ac07b00be4dca1ffc6a311fd0fde03d84391b91003e0078f531e8e086c7a743ef8be217e41aa43ad88a6105a1a8cfc506a23db408c8e7686a3044c0868e5c864727141e88ede862f4b4c315425580be095215dd1f31d1506b614394ce832f154c28041698b36341a0afc0e70fed0416102953082030c249ee40e5818e0212070c5b10bf5025620f816b0d89024e20393be80cb036c09c4011920a24a4184830b122d003e00790db043e4252007c221043a421a005c3631b4100262aa8416800f0314118827e8003000471f80071df2095c131825d03ee3bf47808efb1dee3bfc19d80e4800f002477a8001012a001c04c8e3f0022003c78082592ba63bf478484350015003e0008095001d002600380c91dfa000412c8f0104ae3be40d695c68003002400080651e0a001c04f8011243e3c4478785150ae9002600080e1000e38fc0048ef702020194782841f08423c347888525020901967788007083a10ac2148f091b4a3c440498f0c8013068c0f68f0f2306145c0328f04800300040048ef9001f56e47788007015a38fc0f892051dee07ec77e8f0f019a032428d8f091dea09ac782400980023bc400380ad1c7e015c0fc81f71dfa3c3c77b8eff019a032419d8f091dea043c0ad800f0d8a18b400480031b31003e778800701923bd40ad8e3f021e01c4037832302bd002600380ad0e7238fa000cef1000e02b404f8e3f00ae3c040b380091dfa03340648f091dea043c0008ef9055607dc787800f1ded00060048efd00023c04005ce3f240a3bdc01d80071de2032477a810f019a3c240b380ad00ae53f477d92c10c624c3a004c0011c7e07ec0fc80091dee068c77c40099c7e07e40f58ef880033c04003809b1c7e002c0b48ef9057601c40398efb1e0e06ac0008f0329ee3bdc00481019e12033485740098016) (ReplayFast.packedGroup 6 0xb540f790b6825f0bfc10c815f058a352475383ff0be604bc7a780f1095e130c25b84b919ee0bf4193802d0882009c45a8dcd01ba11a42fc85ff0e7a33bc490473d8aea1cf474545ff815a36347ae85ff0aca455a490d107229e15e48a545ff8bfe1d960b1816120211cf62fb85ed0a3a15d22ffceed00ae00dc4999152895f45dc54a43ff9a923d3c0788027196e17dc2f685f3098e132c25c83ff090e45e4a3b84d9089e3c121ffccb709963c5c23490ef241e172c16a8e08858b0bf416284b905fe0c9c17e815f058a12e491184b701e604bc17f85f70bda17cc2fc821907fe132c0c780ad0186032471685ff1f7a39a42578c6a8bff04c41838a2d0bfb03ac4974131826244c447744af8bee17b47c28f711f7a3f5c734800102c6016412c803722020a0c3888fdd083a18ec7e99271127a56ea1ffc2fd02be488c07991771be601d412080c7015603cc02f91af18dd0b16079812f02be0bf417f85f31242130c2638af5015205bc16284af00de0ffc8088e2d00b2035c12684030472091478b91a52266438484d912d033618721ffc2ff05fa04bc49085f30986131c57a80a902de057c16284af0f1a12440798011054e172c1638e370bfa45547ec81471eb6100c11c914d21d2151c1ff45fd8bfe3f7480e814701a656147af86510472492c87582e1214112be3c68491209641042ff8011209e172c71b82c6858b17cc2638af502de05ec07982c5209641047c285fd0bfe03ac098828d14550b162f984c715ea1e34248816f02ae03cc162843f1f923f64183830b05c217fc5498fb91fba172c16381ab29b10b160988fc91ee2035c577813306120b12098c0eb143504be0af82fd05fe17cc58f812f1242130c2638af502ae05bc4b580eb152a03cc5b28f851f923dc47ec8b07060a315c3b284ae825f057c17f812f12d605f45b2412f999e17cc39e84cb05fa057c25c9223163e0bfc816806f026204bc5b2896b01d63e6497b80f30d3611a423e8f4f0c5245d478b80f11fde04848358f4101ba02bc5b4864b16da49b4153830516dd333e0af82fd16352dbe192906696db0964193906696d317dc2f68423084e41a4837851d22f11cf60af82fd09722c7c17f85f70bda17cc2fc818f01861cf458d493388360a0a39ec4b9064e488c25b8b65126603cc39e800102963e12499c17b08d211f47a78d4901e2039c06e8b69126630b42e188ab21de2bc42d54b699a92039c234847d05120c1456885cb058e483ca788703185a185440d4b1f82be299257acf3b031a131a578c511195d2a56234917b08f92a160bd94b692670ccc35d86bd23be1cb469049218bee17b42f985f91e76131c0b6818e82bf17cc17e815f09663344891871da6c21242253cccf1a91057e57a82ff05fa1c740af85cb094e24cc2e38921150a2da457892731529248657a82ff05fa1c740af85cb094e24cc2e38920950b51d4542847116da2c7c582847d27820df48098b1c96db2c9497b901f0d260514a7c4b25829e052497a4af585fe0bf438e815f0b96129c49985b314de2c945b78ad728ea0c1440f814f1a1524ce61f8af514da2c8c5b68ad528ea33842558d171a9204b407394e8924329a450f9273141d129e17e8b0902be172c38e85c717fa2fec5fb92731575057e0af84a717f91cf6075895e894f057c238918d094e0bfc17e873d12e611c46b180e70882101c06e848f16de29bc59292f723be1aec5ec833319220c0c182949322762b5a39ec2ff05fa463470f815f1a92039c4908b6f14de0bf45928ad725ee0c1434991df25461aec17381450665057e238918d094e387c38e82ff05fa057c39e8b6d1ac6039c2558a6d1646338456a8921228625c2490c47108fa0dac2fb85ed0be6435c648913c8e7b1c745fd415f924216d417f82fd15e228bc39e8b4f02be352239ec2ff12420bf48c685f70bda17cc5a78af108e2129c2558e1f1ac611f4073836b0e7a437c1d489332b320ee45b3868516d124ce59e90d7092a24ca39eca2f05122a5414f830b0e7a1a4a490c471231a129c25582ff05fa24849569058924311c48c684a70956248493b83070512347c3a0874723be1b0c14f814106652486238918d094e12ac17e8921150a3f2a490c2fd08e2463425384ab160a2c845848c9115fe3ff42fb85ed0be6435c7ea8920a31b0bf4096911b0956440c8c691cd05fe0bf48f991d51ac62d3a8f9cd63149d47568ea8d1fa4ee347ca5451d59ac62c228e6c2fd2236440c6b18bfca31b0bf488d91030e3a358c5fd511b88e212325bec27516f943762fb85ed223542be18282e68e3b1c7461ec5c3186f11c4259848c8e3b0bf438e85f31776170c2388cb71a921c0c85790ef2a9e366c21b83b9195d1c762e185f30e3a176a604d18d169d1c7617f82fd0e392dae2d386428e3b30242f98c370a6a3ff4245912309562dac51a8a2f14de1c7450f4b6b987a2dac5b381c5273e2d3a61ecc3d21ba30c458e871d84ea156c183871ca3970a248c4c1c52851437686e8b212307071434bc289060e1a5c8e550dd838a4e7ca148289161130f661e8c34891711c42454c3d987a2ff40e2939e986f302486e8ffd0b8611c41df848e9813170c23885f3224647fc598887f1922460c8c48275186e2c241448c08986f47342af855b186d473638e918d860e2c228c4ca3504ea29bc2ad871d060e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1104172946f2516437432140c98be60bfc1178af5096e0bf40af92230bee17b42fc821901e604c47bd8e5d00ae09142658fc3031e02eca4480c301923efc0008fbb02c6096401b893319de3f02122c2fd026203cc2608f8f0286000412282411f4607ec7dd422f85fa0bfc2fb85ed0c5e12b418a832f0f1a04a425b822e880700540108402895b061c094432f864e34e218ac5cb08d23d3c6a48cb7242203b417284df16d50b967cb831528dd035619785f30bda17dc17f82fd02be03541728d4901ce2bbc1448b63086b185440f4425a9264a2a197c2ff02be28b218ac3692a7d0b9665b8d491e9e11a42e188ab2526486487783d906d21234a4984b90a6a144439e8d9b28ee03c465f81230536132c014844e858b170c455929306e60f6c65d851b2aae0b42097c2fd02be2c1a06ac15f05fe2d32057c15f05fa0bfc2f985f9025e18bc05784c3099612dc0c380d5047633dc05583f7062908ee2e5805f00c2123c1938e7e845f049c17f82fd024642b419381230bee17b4a5c82bd29063d4c07b95a91cd6005c6e6824881af352458340d5825e17cc05784cb02f6130c25b84ab05fa057c3179223020e0bfc2fb85ed04320c9411788ab2526048c6a480d701aa2c3c8138a8081ab12ac11d80d5158a0c14820913520223b4c12680bb00724694319911900d255a489783c1225a121465783690a6a314c6ce83a281ab0c1ca489041226a404476986bb0d7201bc06a876501761a948b386070c0a10842c18d9904c20b9211dcfc9060e0c1456840d7a4462bb45b28a930616410489a8ed3061616f41478e270c0a035c0b0824d0e821d0c8d286a50d4218cc88c82e5055e55a4897825d03ee44b48dc8d9f213208e602884f918d108be2f98325099605ec26184ab045e08ec53e8a17231e2bdc14385b90472371211dca83204e289459a8287256e16e440d80e7058908be0bd822f04760c1495b94e7185908ee117823b15a10b166a4935684774194567422f845e2a7c54e8a050b6a371414482399036039c6a4947a845f08bc0918d4916ca34d45ab422fa2260c2c5b240af85fa057c097862f244608e481e82c505fa057c097862f2446090411c8219045e0a9c11d923d015d08ee7f28f2f020e40b40ad81030ca218e43888e80845f0bf40af812f0c5e488c11c82c50476033417f85f3064a02bc26384b72992017c3c440af847204bc17e815f0c5e488c162822f2072410412f82411e463cbc08382ff194a048c8258f851fca12446748e812ad601648dc80af24e20cbc823440381ee049a162c2fd02be04bc317922304720b147f285f3054e40ec08385f70bda086474081fb2066091c2018f2f02ce040c32886390e21100e81e9041057207e481b42c5825e0bf40af862f244608e4162903a865f109494042c59d0207ec0fc9033240a40da11cc239025e0b14083815f05fe12448dc8cb1221e441c1979008847304bc2f982c52a5a0bf417f832704710cbe0b2851c847304bc162810702be086419784030472091421a8163095a17fc25790e90a3a3ffa2ffd0a71fee147621287f9049912be083819b0e7e1a0c93881fb049a39ea256d0e5214640640cd95af049910d689b913302ca109425686ef24e20934808432f825e0b14083815f065e44dc0b29011092209348dc865922661b9421284ac865f04bc2f982c52a5a3cec083832f016610d4257900f04b253542129126895f10d4162815f092246e48904435816609640b18269025e17cc162952d098e3cec083815f0246124421884350a3a12bc8dc90ca8a3b3bac0fc90d0886b02cc12c816304d23d4c12481a329b246e421a84af028e3f62257c06f084a025ca6a80571cf510d680c8c8529a90cbe12c81071eb63c7472680b929aa109421681f91eb23d7c21a8f48858b04bc2608129095e130428e82c51e820914120905503f64182162c12f097212bc28e810705fa0bfc10c8159016e0b1478e824d0ca249c4942866902fe0cbc7a8822f04763d347a2819b0e7e0c9c7ab432f83f60cbc7a28f57263607e47a442c5898204bc25c84b7024a0b1403a95a9018e0084055451d825e12bc083815f1cf609348d2851d1c9a08e41228ebb03363a8a28ece7b01ae01640378e4d0806091478b8ee31d46187476d44af825e08640a184c1020e3fbc12686510c721c4474643ffa37e569a162c12f05fa0bfc10c8cb70be63bbc2608d491e2e11a42fb85ed02520ffc162846900c2121c8bc8369095e1cf483681431eb912be09480ed020e42ac28e902b035e06c4257451d805201e414d82b7095f12bc78e8f571e9a1a047a444af895e050c7f744af8286419c82f868120b50ffe094910301da11a41ff848722f20da403084af0a3a00a414d904d056e49eca64451d81da17dc2f6902b138a544a257c5ed0e7a41321ffc469058b43bca9f82d2825f057c17e82ff0bee17b42f98219058a3d3c6a48cb701e23a9c220802d004e037406d812f1fca0ffc78b84af1e5e054481643ff80b232dc7a784690986132c82484b9096e22d467b83271b9a02b4797904120763a0412c8167006e24cc823917119220a0c880841d209e411428e83be825f0b146a48f4f01e203740138ea702be0bfc2f685f307fe12bc26184b71b9a04bc2ff873d88d2405c2888e8a8bff130c25b8d491e9e03c40168cb708d232bc877920f0b96) (ReplayFast.packedGroup 6 0x10948c9461d8b8614fa303c1c1287d1816a1180008bff0c949f094068a3b3124626451399fe0802250cc5d255110fe250910308fd10b60db92e882bf071464c40afa78216946a0401182be00440578c17085a00440af82fd0bee17b42f9843f17d1131e0be924e8933133c6d2443f8e06131c65f85c308d232dc877843f28fa1262263c4691a9232dc877843f088212661ec9492860b0c1465588a6887f170ca7d44358bf2144a216c0af0022057c60b801102be0bfc5ad85f3166200440af82fd14b610fc0758b11173a4bdc0338699086a19ec60881c50859125e92882a4887f00442f982fd02be296c4b08cbf0e0614d45888ac718220c1411d44358be648d2216c275040108ee13a9394819311a423e953f056254e2057c23b01920a24057815f08690ac61b49492849b11a46a4953f20560da423e423b82be004452d418f802e546a06bc537251d02d605a893281ab03ac48c40c982be0bf40088b10815f039c008815f1a922fa2008c15f01aa00440c780d7060a02bc0738d490192093411d428f8be6130c26584ab092d08ee06480e71a920a3c11d872b26090a3e52c8305049b126435282e7051e16e48cc8141087e0a348138e0f1c2503260738d4917e102be0c780d501ae0c1414782fd015e0324008815f049a298c14f869323be459c34f92a30d7645741738d01185a16f480f8a891a323534978842d04c20444765424d831e035406b815f0be6093415844998be61aec3a08333150a49da158c5b9060a342c2e8817b0e52131c8b384ab24ee2992126c28f025f0a7c34e87352609035e0c7815f05fa17cc00880d501ae09340978b1b08d232dc70884ab06123f2a14dc4b7098d093659a8a232622196c0bd8693098e459ca2d40d785fa057c07380d6831f035406482fd02be00445418ad1031e12ac506824d210e2b3a0c7c5f3098e05ec0c7824d81ce352455c418fa03e2832008c0c902be0044568801101aa057c0c78a65060a08ec35d92fc84770a3c8ef829f01ce35245f9418f999e004645585c30b9a032406a80af02be0bf417f85f70bda17cc00884ab0986131c777823b092205ec08383db091a11cc65d8535031e0c2419986bb0d7a1a943508b070b7a0c2414792db0562093432c86e30931063e58394910d76477c50592e9038a2af2008c2fd01920bfc94988ab0b8600442fb85ed0be6063c2348d49196e3bbc24783d928fa12e425b8caf18a614d406e829b05a2366c0148123089e132a233c4d10c91063e06a9473031d0b561e983c51cc5063e17e80c901aa057c0c78b07141a4bdc8ef86bb05c9063e5408b251419004606480d502be0bfc2f98011243222243fa8021002a486407b8da70956409c0bd81251b5100466d384ab05fa0324010801501aa119c00880e701ee0b5490888271012236c3ef85b3051e207a008c46705fe0bf406480a5064a026c2fb85ed0bf2352409391af031e004216ac2fd01ce3a9c16a8129092f05ec813446785fe032416942d58fc61ea4843880480230b548f880111f7d0c9e25c8d30858b397c0898f6e848b3d8c08b81111ca1061e03a8248819303242e580af02be0bf417f85f3048a041c3179223058a352465b92111dde54fc1b484b708ce37ac8bc83bf09960f0464881870246125c38a832701560af4373866b005201e492a86330a3a3cc47b68e828a3b465480a82e12001119e12285f3058a3bbc25b953f196e0da46a480ed0b9648447a7846905fa057c3179223197e032417f85f70bda0ee4785803300f202642b983272276169c23384c108ba4eeca3182b70251119e2f984cb02460af4ae68622858b09142f98cbf019203540af82c508ce12ac17286b922ce49dc5f84467819203541628307048a17cc65f815f098e05ec2338bf0895f0c9ca5f446786664c1c98642c582be2fca122c0c901aa02bc0af8245058a119c5f944ad92be03ac52c446782be02bc06a80c9048a0b14233955d095a12ac18391e30e8e1b0c0a79490895b0bfc2f984ac88cf032406a82ff02be02bc12282c50be6119c25584ad898e2bd40b7878d2b41119e256846711e912b6843914312b90b162e585f70bda11a47a78d49196e039c0789483241e123425584b715e20b14256908712d2407c08d81111cf912b647b8467860e05f453194e523c50b165328d4901ce4bdc34e8735185a18542e842458bee17b42f982c51e9e3524122832f804e03c2162c15f17e6057c4a980d50be617b42fb82ff047612ac064822f060e0b14172c27525e10b1635c91670c0e156c51a422f84ea192a064c15f05fa17dc2f685f3019232fc1178245160d08ee261823b098d091665f88ab0b9611a47a78d49196e484424690ef08820f6425b946f18a508ee652878d09222bd40b782c4845f035417e85f70bda17e400b80270132028405187af0eaa03c40c780eb02fa1ac446c88230ae63e6a064c15f05fa205c0af82fd16320324122812505fa032417f822f0476039c0af82fd0bda0cbc5838f4f196e03b469182e4865f0cbc58992e114390cbe51295491655032617f82db0191091611782fd05fe08ec17f80c9048a061c16d4245848a12dc11780aa862b14fc859424585fa057c2f984c3152a2c1a117c0c905fe17cc25c952d05b503262f980c90972131c3c68466819308bc2e582fd05fe17dc2f690ad019211a47a78d49196e)) (q (ReplayFast.packedGroup 6 0x44c08d80a71fd1166e012805f0b36044c84981f72161166e02f8ff503ee3fe213dd0571d1e07dc82e41d580be026c140802508060aec40b827505b6029c83187e90211029e2018e46804b100c40b80a70136017c012801500461edc3b4827b0502166c85981b703aa08dc2aa876d07f209d4a2391090a8e436a2cdc81708061d642cd82750a72026c14087b70ed2017c3e2876d0ee2156ca2382b5a16a07dc764427b88061d643db859b056a0c0c3de859b08061edc3b482bb0eb2205c04d806100be0054011874b04f6075413781c1216641cc2eb853929ba472215ac59b08061edc3b482bb0eb2205c04d805f002a008c3e0874b04f6075413781c1216641cc84585d70a721dac8e48d11056a1bec68d47c18b36100c3db87590f7b16b474f80610022369c90c85c3091e480c304917f22de51aa3dbc7b70576100c90182da8f6f100c3ac859b0a7622aa3d2c55928091e162598e168c4b01846d3928b09561fea2cdc40305b60aea284cf631cde043472a450780be07ec0fa8eb28807008c00a82bb0b36100c0eb8509059a026c02f82810629100e2cd85cb0b36205c02f82750a0e477c35d84028a0f189428385090576166c16688cb102e017c14282c70606478446d4507902e141c15d859b059a18943ec85091196017c14e829f27a606dc07387a1024a154c0bd924f0d72459c3c282c706064aa446d47858b4e14041c888848c4b14242cd88170c4a1f4c13a87a50f0a1cac39a86c3249e05ec8ef92ee8f0b4c34467466b8b6e19aa312c81704ea4df439a86c30b36017c201c3310606100c16345098a0e166c2e485090a6e468a284c2bb0b36142416688170f0a22fc13a86250b6a23123c2c81704ea0aec2cd8509059a205c3c287d9038a0cc467386ba8f0b14242cd95490b92018402f928b22da1f7a284c59b00be0c0caab84038b52100a283c59b08b2205c030805f0f66141c0e288550a12172426c853304ea155c3c283032aae0a44407830710b91e1629188168a130aec2cd82cd10b61ecc283854308b2071442a81bd0f0a154c0db881700be3fccaa3928f0b4e166442b82c70b6e4eca283c2bb0b361ecc166885b08b21edc3de885726fa16dc395873123be1bd414e8587050a21743e085090a0e142a3e0c56710b1141e22c885700be141c65e830318b51ef622c85c92346552442a47b7902e0aec2cd87b3059a216c030854304ea17243d2829d23be346c2d48e8a8f4b017c14285832829166e2cd84590fda205c22c8da7095651cc42e466b8ab229822cdc7b7036e166c40b866b04ea1ef49cb88888cd719ac15d87a500c21f023dbc09b05021edc02f90b28f6f19ac15d87a58a760b4a335c66b25e632443d2412f850e04ba3d2c66b024a039c2cd80610f4a0df41ef8445102e09d42bf871923be196c3db47a590ca19ac15d82d30f4a015430484cb088a1f3494188668f9b205c37d871904ea15fa335c2bb024635242cd881702f6041c13a83350d7a1cb498288850f4a19ac43e47a58a7220e2373c55504a519ae00a802101ee026c140845900be19ac0f28faa8cd7017c0f28ff91d5242c4069803909361b9c33592550c664aac04780688ebf32047b6459b80aa018424884b30fe9100e03094ba85771e942cd82bb08061dbc3af8cb7234256641be94e10ed5100e03084032a7e20ac20187cd0f4a049c07380612b3232dc90791a106fa16cc40f82870ffa404c3ff47cd8f4a566465b91a10f9a0df480987d2905704a4093859b0fb205ec07388171056236c988880485770aec052809b18e120fe07a83508f4b1e94030953f107e1d641a891ef107f100c3d2883b80c254fa3d2c7a5101304a415d87588f4b11643f6881702f61e943ac835101ce1ecc32d91df0d760ccc184885c8f4b11643f6812701ce166c42d85b9233e1eca2cdc05f0f4a166c45b939921591e9640487a5102e20ec22c883f265e1d14313943c907f156c42c483b8f4a4d12404c7a526dd1fa690c91ee8f4b026c1408817014a017c19487a50e4e14e4053857501360a0440487ff0abe1fa48794809902e0294194809b05020c2441d47a5901209d43d2483b84ea43b241cc0a700c2017c2e092069057017ca5790ac904f017c74b481b8ab215ea40bc841103601846d3928b0956482c40b94e2904707ec759481b905601846d3928b0956205c41f88ab0c122cc429d883b1dea20e240bc7fb264e20ea3fdc06100be3bf499647f988d62a1a2cec51d227114be2d3859d0b4616a48b2852e8fc715441ca8dfa8f5f14ec1c885db0be221a22aed421280615f2223c55d088e15ea3c4c5af0bce4f5c96f47658b6251dc23d89c48eab13740d184fe8e7f55fcac041418ff63ccc0a681411e3d1cf60e194968ca3156c5fc43ab87460e7c2a8928e82071944081400dab3e00341d54715aa464aaa377c2fd05e11b968b084808d630d8435846e3a1a6521a358c05d085649fa350d02b090111e62f285ab08ef11e423b46838c2611cc991447788ee00ca340c39103ad03f60ad811101f919a620d82088ca310aca914317862e05e210dc5d10e56076c530821b0a95192e2db8dba8c9301240eb420b833a0974105416382c605840ad81672049058e324815902c63fb2324cfe31fc1118604e80a908c113ae26781c509d5190e17d82f08c5f458c8b4932e8c473f9c67e93e6884b) (q (ReplayFast.packedGroup 6 0x1d62190c32101551ffe00882508ffb1fec23f847d070e1dc23fdc46d02c61dc41cb84828feb1dc423f47f18496192412747ef9e9e0e8465b47ed829e4bda3b2c3e71a3907460e8876501550b06148831b05811fa625988dc8fbf0e143b847d9a5d235ec97847d388e61db23e6c15104551f160248ed68f83477c3ded3a11a911ece32d8a2685cf0c2c8b392a323a612ac173812d222d05260a48a208f53183444647a18ab6017a3cbc24f035219223c9d15923791e26234876c880f4744203418d813e02a40c646538ca6092a3c3c5451c611d960c584ca8117031404544eb8f0213aa001c0030ec91b9600186e488f3000c23c4477800611da371c0030dc51a8600186a08d07000c341477f80061e22126c00304991de600189c48eeb000c6e64771800640aa2ffc0030bfd1ce6001873887ef000c1fb476f800623fa26fc00309bd1db600190fc8ed7000c6ca4769800656223acc00320e91d4e00195868ea3000c691474f80064eb23a5c00325bd0c7e001831e8dc3000c9f446258006534a2ebc0032939166e0018c9c889f000c2274507800651ba226c0030899116600193e088a3000c9f243fb800643fa1a8c0031a590d260018d76862b000c65942bd800633da13fc00307f508ce0018c94842b000c64d40ab800602aa0e8c00308a100ce001803282c7000c8b0413783924e0497f410982fa0cd207ac1b71c01035e1f38cd0814f1a3c9f640a58aaa4d2202fc62710a215f202ac54309fd009697f941b2809008615c94fc802b0bbc9114003800648644258015004a000c90c805525260b2c22b87f0802b017c00a802500064a44010921901ea46bc283405f800601546d384ab004a4a4c16592910c161d643a8877108ae21fc2de876b1b6e1da200fc28701ce207a001c00310b6029400f80a7020e008400a82d7107d007e02a80250c1a16c405380a5020e000c74f805f05ae007c41390b9250e0d2440440a7800620ec42540a5814a000c42540a580aa000c01280a50b36029c16485b926dd029e012859b1a920b2407384590f66467c3f640a580061d6204dc29106360b1a030c1f518cd008e0f2909c803f0054011801f03a1000e0018054803f009417f8e9f002a008c671889c80070184001801f0136201401282ff0c1a3a7c010801505ae1ea408480f70b6255242fd85530ff9026e00f8003004a0b240b1809b0ed21dbcaa4874e8137000c00f80250592029c0b18015004203c4052809b0c4a3d9472b834b021e3e1a052cd492061026e00a8025059200840788e9f0136017c05280870aaa3e2c62a81f7198902960128021014a017c10a80d7026e34f4148831b0466555c18a40d7802a0094164802101e2000402f802326e2085c06b8248842b009417f8e9f00be3e2c12985950b1a4c7a06bc34b01ad058e0128e9f2b2d035ea9781f71c85007e00f80a78006008c00a8ce3004a3a7caca81d6803f018400f859b0ea2008400a80f106a1007e413805f0b3600940108015057a0d0418d80f123e21dbc3a9874f0ee2555451087691aae46ba001c09b00be09fc43a8e9710ea0184001801f013609fc0128021002a1e84935880504e20b247fa8e9501e2029c3b7401f813609fc012801f205e035caa687a90bae0b247fa8e950e9e042c3de40d7a05e009401080150ffa09c41648ff51d2a03c43b480a78216189200fc7752a921e4a001c05f013609fc43a801f002a021403080250c1a0f0474f80230b5e035c2fd900329be0d1c19b82150dc2058c001874b0f41000e012832d1c8a2e8c05380b715e605fc00192b08e9700943bc87750f2e1dfc16485b705121d2c0ecc0eb103d007e04d827f004a008400a8023003e07440ec818901e21db431280eb235e1dbc6ab95490ed11db600f81bd235615443c3462580be3e7472b81f91f41076602f809b04fe008c00a81d103b217e40428061004a18341ac86e1029e1894164876c8c4b0094052805f0042005416b80f10636000409b8e431f1207dc0a04109a086009200fc025003e18940739043013609fc02f801500461d3c0e885d702121b8200fc02503121ef400f91ae83b3017c00a80231d2e0764a4247bd813609fc02f8021002a008c0e885d701e21ede7d58e5b03ee3e82312c5f9013609fc03080250c1a0d74312876d9c4a1fba312c09b04fe00940108015059203c43a785d702123e322ebc2710ee9018603082a70bae12ac16b8fc50049175e03082a7004a183416b818920863894073886d260a1cac39491df22ce175c32d87de8baf4ffc32d8a3480c3166c3b685d71b4e1dc425593270c4a1daa00fc0250c1a0294030801f20ee56648d084c12af51db62cd876f0baf00541a8802101e2166e0128509831204a2283c05f24263eca053cba3021e3912012c0a700490aeea1d8fbc804b0aec0128ea30a0e46d47624025804a07e48da859a804b0aec012805f242a41f498a85072161100e73981f51ce10aee2018e470a11075608c81131ed5029e01180a7002a075c0ea84030bae0aea284c0a703aa009420182bb00461edc3b68245848a14223dbd1b5004a017c37094ed023604448a281f51ce51db667585d78a760b6a053d1b50806029404d818d014e009440b827529da3a22053c0250576008405385d70216043c3b6859b1f7a2ccc830476d88b248e22ebc05f1bfd029e40b8275004a) (ReplayFast.packedGroup 6 0x2a823dec115092a010c65b837d0f7a2aa4a9b8aac8f7b32dc1be8c9111b22b846df8ab48acf4c3439581db0ace4dd48b583e719a24d723d9cdbf257a16d450a41d99ac634ac0ddc0e706fa4af2021c5b90f66076402181ba83b31ecc0ec81bb8f6606ec2dc89b90ba21cac8ef93c914551ece3d987bd08d24eec4a5959908fa38fc4a647bd8f6616e42e8872b0df6477c2348d4908fa039c1be865b12291ece2dc8115092a1ef43d985d10e561ca48ef91671a92039c32d959910f11ece3de8115092a16e46a4959901ce174439591df0f651ef62dc846f0ba21ca48b3872b23be1bec08a8495196e35241be80e71e2a196c51f8a7511b24cbc2b38a7088df16e42e8872b23be1bec65b8d4906fa039c78a865b146106ee23787bd125e16e4021c5d10e52459c43e40138b72174439591df0cb6200c02187290d3e0a1c9b581db09a233e46df81bb0e4a03a400947bd8b72174439586fb120e23cc65b93bb126911be23787bd03b316e42e887350d8607640be889114b107662dc81d88f7b16e40ec8a2a88df1ef408a849508de32dcacc93bb116d11be2dc85d10e56477c37d8cb71a920df40738f150cb628fc2378a488f7b16e43de81d9149d1ef608a85b90ba21cac8ef87bd0c5d076614381d890fb21f44af493586fa245678a88fa920f16e43e0c7c10ba121e6a068a408f7b1254acc87bd147918be2dc85d10e56477c37d84691a9211f4073837d0cb63c545334115822a18bc4898a9b0baa1cd436187330c521cac8ef817d02120b6451a4811841e1b823bec7bd146918be08a8a350c5e16e42e787350d860454446827528b230323b0c1ad17fd18be08a85b90b9e1cac8ef862f146a196c9bb8b5501ce06dc6f18b4a8c5f16e42e7872b23be2dcc51a81ad838a4dda08ac1ad022a241c13a945712290b660758811054904563b081ad0b9a0b644d0862f10f204544d281150efa267a08ac5d50e6a1b0c398867b02291df62e6877d1269045613792ff037a080408a93b4934318bc50289a1037a17549da873101ce19ec5488d57151a019ca25462f8c5e175439587310e6a1bec8ef867b0d86549c70089a9142209bc97f82a5022a0802317ca050c5e2a5a3b0c76115ea1752408c1fb02411d860d68a0501d618bc54b8553276a1d8454881b714fa0bf45478a55102121e650a827528ad18be26881c51959131e97f814f0cb506b643c84c7035a18bc2dc85cf0e6a1b0c39591df04ea0cd40a7865b120523860a7924e835b24bc0d688f090f32bdc43c85b90b9e1cac8ef88e1146d21e626385b90b9e1cc437a872b23be173443c85b90b9e1cac8ef8f7d145521e616c9421146621e47be8aec94673df45194af189b2405a18fc38b063d28de4c593ef146d2bb651380671d9d1f063e0872a926b566444e85432251131e578893512ae16e42e787350d86131c5a8493595e216e42e7872922ce24d457b85b90b9e1cc437a8aed28422dc2578c5b90b9e1cac37d8e0115e22bcc0e288f495e72bcc57bc5b90b9e2bd639a86c3098d2bce57885b90b9e1cac37d8e01038a28aa578c5b9283e173a576c5cd05b22364a2f48e1a792238254cc1c50382262a408ca991fce156431187310406189c408824a953f32dc1be8f15156a2b246488e3e939732dcacc93bb1c7e2ac24cfc9ad133e272a4bec97d0872312a42bc85714dd2a765a889b926f228aa470c65b01d62382496ca0b157a55344d2437788a611f42f98cf306ee130a0d6d2671e7a06b40db80e71bc624b2544c14f25fd25b64b68b66950b2074ac5483b89b220ea436c3c1248909ae05b826a86a3136c1a847df8f7e1f7a00ac1730029060e25c818289b7136c4364a8188da513a1abc5ed0bd60d5c128474f81321d3a3a5c5e70e9529e62e18d9a835b16e40d6497ba3ea2e423a9cf830ea5068612f81a08ed33ae43b446e1a7c61b821bfc37f09a6139a413c079004e02843df8c9e887305f444840f9904e0fe405480f9087120ae98687a10e6111ee054882a86df16ac1b7847b29a114ce1dd85328edb1794710876c92ef2abc5e08b4328ce2f1249ac977126a50344bd4a2586162322317c55b0c5d288e2f885f30495286e26f880e942f34ac40e846b096a22d41c283f8938b1834985496f88e212cc24449618c1a0624712493da5b24fda499c60d118911be1c6855523d622ec40e846d08de44549a6492188fe29e43b848ff84ca06742a389fc8a5f165429748ddaa5e3c84795902091b72acc9338a4691b3171c1dc920e919f11cc24748cb99a61242462c4b31ddd2106420824a917f0b5c10340c38186093a45bce3f17011d969ec854d09561d9245ac8271ac5229e2aa80e0913b13642e384691e9e32dc1c5877e911b3f3c79e486789b2219a3c4c5b10f1122263b88d48910b16d4301487d861223223b6c4710ed921d624a895690db0e24ac8486988ea214242cc38b10b1219e1ca95908fd333449b087e88feb058c3fa4865a6ea12aca84485d99a212d41fc485b89e61b8a19fc337067d216626c839b1009215e50f8307145d21562f98ef890a3172ca60484b82fa25ba420d36d049d20fe2838f969077136c21247df9ac61f7c6954439a22e10e44134839aa6a03c2415cd6d2a0a445a413c46b2a9d205e04e809f097912ee148831b097634f2407c5b10bca11ac2d548098caa3e42402c5b102c6)))) (q (q (ReplayFast.packedGroup 6 0x4c30689331c1a4a942908dc90eeb1dd426549338026173416b85af169624cc5998d2b1ac613d44948b349697425c87881fb1da124ce522893300252cd622080f89667241c5584b3184ca4402595c5c70e952c960de88028ca737c43294b1f842e167249ec537127a4fe2588cdf128112c3e306953a90bb183442e4af7977e2f1416f8bc0889b113420b4af58a224a2a579c07900ea02647aa4aed805200ac2714ae1889e2adc15e84ca95bf2a1c24649a193423b5256cc27515b12b760d48cc095b309c44e14acd81ce1842560d30527125082308cd5f0c212afe1388a60956f113c20946c9899e1b221f6c3ed2a0653ba556cf292a56000239bc71f0e6e132a3b7c76f09190de69a6804701ca0214207809f06f12aae3028f9e95531334694481b903647e48a84a9f899e142a54ec0e5081d2a6e2bd87cd888a1f32108d44316b505ce10882f102e646ca29ec41726a6105223dc0130ae22b9c29e43eda77e4edc23d83ec952f1a3c1124a919522156c6024575813e15d2548d2c518192a3e2ad8c0e8b3b5584125453d8a7a1672245c4b3091525f630485de89270dc42494937a9261e32425c84b126d253e5ea8bd728ae2f62124d5e104910dce1b9848e8a5f0eec297490b921607944a7492d92fa24b249ac935151e0f4c1ea90f8951f3b0c1e78ebe926b24d47624a7d82b61b7a51fd1b9091d28de0ba84908283050492f4a338b8e46dc2474a1586d246a24e5c3d324bd0f1e724925f078e3ca400089cb02863dfa3e9d2dd0fa600ca508d2591f9a0f1c7e84a05a4ae399a4e5cf93078e3e524e0c2171fb526a672b81f51cb1237601783a2828305040fb88dc934339f41558eb4933f3abc1e28eac92fb25f475883d3217925f61ea83cf1d5925de8368eed021e406a411c823246e3a8c0fc9092904742c4411907c92bf013c1d142bb92be07e415d495f9f66042c7fd4935a1f6442a496ceb3217e0f4486649159d6642fc1e390c4845b08b48dd4037807200dc000417f816e05fa1aacf9106a9244e83181512a491eee2ad87ba916f1544070445f8196117a449c1ed0585224633b820090fb172c61b482792a612545c746e58ea220fa308cde31e5a0e542a894a7269a012437291e7010a027c063933d0c211f3637d81db1e2a5044a2e47b3a5fe09bc0de87cc86ef0e341bb477d8f7e224a317c46b022a0dac25444df85223ff428340439b22137c3ac40138c5e004c0218ac127762ada3b0d4a920f24bda317c01300862b649de8ae5146a4c3439586fb15822b346b18d2b01ce0df46b7881e898f133498b40438026010c5488ac508df156c0ec4043802611bc4e5804288df010c009846f15ba4c3439586fb153e2af2237c01308de131c4968555002220ac56244c780262abc237cd49196e039c1be87b283b309d49e8404383b2010c0098abb072a34ac563430f9e5a378c6a080ed01de1d420ecc01303b22af4aa48a0e83b32b4c50781d9158d010e5598013803e010c00985b9146a1744143881f0e561cd407391df0d864ddc0db830f1bc611bc54489de88df004c51a82870b72174439591df00864f4c4e0433380f201d471e4043861e004c2dc8043146a0a1c00f87bd08de0ccc40f446f8086004c187801f0f7a2d5200fc013146a16e42e8872b23be007c3b043338b72174439a86c3029e2244606430f80262f042dc85d10e56477c009877c828b378c1ca91e7039e1b92009c30f028a004c45b93bb0b72174439a86c30e52459c39591df281a278c2638a58802722dc187846f104e16e42e8872922ce50340098a58828b22dc0a293bb061e16e42e887350d861ca48b3872b23be503452c88e10cb5051631788b7061e11bc2dc85d10e6a1b0c39491670e561a94413887d215e051419948278b72174439591df08d2324423f8cb701ce0df471f865b1b7e2972317c8b70aaa00442dc830f0ba21cc4021846f0c5e004c52887a114b1004e2dc85d10e6a1b0c39591df0cb6053c0098891180518be0088469192211fca9a8cb7104e0e1c71f845900c90cce199889126ad159e03c807504a111be3178a4f00262fd2187c8b70ace0c3c237483199221fee71f8cb688df16e423785d10e56477c54e4567916e159c187d3bb0b72174439886f50ff616e42e8872922ce1cc43138831105e2d6459c855b27fe23242238a610af60c4418780c1012d1fee99087fa8acf22dc2aa80110b721744398846f0ace2d4245bc8b712ee16e42e8872922ce1cac8ef8d4901ce196ca068a4a916f2d0c6a480e70b72467c514487da81a2c3a43cc5cd0a85188e101862280cb0bf4a5280650ee11feea108b528f7b3cb48f387fb2781159e3d08b5888730bf4032c297041e46cc78d8064837715449448502822b11aca3c91168087045402181bb122612545558ac1196e2364acc837d15be404c56c41bb808606ec2b3895a8377010c0dd8b5502fa342c1848c0c8377045424a80430b7206ec2e887350d861ef421c8bb68f7b32dc1be85b90ba21cd436188d92b3225f48098439188906ee0218b3f11b232dc5bb959906fa06ea2b3c043003f16e4234847f003e28d20ddd01316e5010e0218567121a010c2b381bb2776242a0ddc0430ace24442348d4908fa06ec47645678086045424a87bd15222aec5518ab9096611c456284890ace2afa3dec115092a010c3de93bb2b32) (ReplayFast.packedGroup 6 0x1cac2da821b05ce13446df837d107e28944d288a9130d20fe986872b0df64be44c442e7936627ac4d582e713bd086e986872b0df64ee451a84d11c0216d42ad821a8f0303048c245098f0228242dc84f5036e370c1be850914851e0627a81b70d2913d63c0800f17a613d40078781107e213c43e8bc8909f35240738781001e04bc55a483f801e1e045244827825e2b4a18dc31b29991fe62b0850a8fbf32dc5548f968f5316c42358f0b0fbd1e063c0954914951e061fe95490b6a291451a8dbf0eeb0df46954739838208a21b5c5d11b7e13441b546a18abe3bc2326c47f2a6a11f4a8180f08b3300bc43444e189c226d2236c46d28a105a60b487ae880f17948dc923f02f210f487185e902ee132c2f394b50676168c2cb832b05861b5c1ed92930a36150a1f6c7392a7d0db62038d6286d71cac394837d1151031e06395490d41031e1b5836d0d42003c3068781018e1dd41f6954917910fb62358a17166a0fb419b40c78d42031c00785992a924c3439491670e56076c17f8bdb12f634f43268bc88b331a84aa485988f03183498687310c4e031c17f81891f8a271425584451f960c0c49983588eeb55245de46a18d42292a3b3d19d274d1a8606386a1148e4c3439581db0df60bfc3068a43146a3c541be897b0ece52845228189066d1d9e51a8d3d0406245a350c00f149119361018764818f1934aa48a4b0c9a1a843268767018e4c3439586fb109e0df428447678c9a290c9dc89908d434ee4063464d801e2f7c00789d50b324c3439591df14922f240de92408b33003c5de45218f02496a284cd2b148913d60078bbd07fb5524521436d86da5524523436d801e2f4a1b5c00f17bd031eaa4898e80ab35a46c781f7191d003e063800f057e0db402a85af09b24abc0cb838b06d6154c57983fd0a0e4ea457881792912081c2bb924d142633c492344c98b5e17943df846b1a563c2c42c436d857e003c02a84d9018e54e49d480f9095635240738b03168a27445228273210e4bdc5f28699037a2a5a1b5c5e50f7e11ac3ac431b808e2c7a15fc0552b322da20d9c1350c5d049e23486a080ab031c5dd87e91771003e0079599001e24f457b400f80aa003c06385cd0636154c13c934319e206cc09382bf067106ce02a831b04f217342a9934319e20bfc06385af09ea3e2c2f381b2867311a41c5885081f322d46b18d2b06d603e218dc31b0a1201540638ddd0b3220ec9d4431b80aa18347068521254a1dd426140558a12031c2e680550aa60bfc12582530f524a3c03c864d09b23fac957838b19e23c5c1b640558a12003c063805506361d9c264846915660ce423e44c98bce0a442648af116650c6e02a80c70a120c6c6a48f4f196e2acc078802706710c6e30682fb06364dc41ac81850ff2060623f9535268d0156063850903020d542e680550b3354fc5a59361116901560c082c90bce0a449b880550ff238e2284cbbb09eb031c00783550fd2209a1aac2c90a1106ce2a98251057e150c0d9400f801e031c5b484d90b3209e40cb8cf109ea0afe2a982ff04a201e426c81970b9216bc957838b06aa141c94c880f07fa195415f459989ea031c5b484d9001e12ec91489b51c1a32dc492885889eb003c1348bc128ae2f12264c5e705220bec18d93af0b323e5a1cfc2c91a490ce61cd838b0b921364283880f277e1fac42c92291369003e0638b6909b216bc007855305fe092c12981970fce33c40258edd1e2e0ce41c5836d8a0e17244079507102e54e21aac5e7041e201219cd3f3073e085c1b69362801f003c2e6894f04e2274a007c339001e32da19bcb351ad9003e0638b69001e183419c84bb11060cdc2f68354866f031c26c9229136a3da442c400f818e2da425d8339066e48a465b80c709b226d42f5888309ea216400787bf13a10cde26c850107160e6c41f8337068e132241fc60d0b5e17ec58783fd0fd51326164860d06b217b441f80271e4d0ce65dd8b69018e12ec19c860d099217e491483ff16d60d7219ccbbb018e2da425d922916da031c30682c901e6132c88f833896db031c5b484bb24520b245b5c0f316f60ce24dac2931dcd132630680c716d2136425d8501237e13245dc47a98aa60bfc12589b50f5216642a1954696d3031c0648af6969711a42e5920c96670b24559cd4908d2110442849cf8636085a1f7c0530065015617d831b275e0fbc2cc8054936b150ca5882168f5334f4107831b052207b416343ff85921ea219cd0852b623ef473481fb1f4d0afe19c834d057d049e4da83ff0592049a456c36d1a6d1326a55905109911c7e2ad8a6e818f031c55780c700261c7c2dc82870ba21cac8ef88ad0c1a2ee49e985e51e26273a4bdc60d0b9a52842ad835383120b5c1a948ad818e2eea38fc0c71485193676e871f1159031e0638ab30c9a031c2dc85d10e56477c32d80e71ac62f1a499c2690afd1d4678086988c9b291c063d599002624cc7e289c50866117406680c70c9a1d4244ec55304a51d460098933138a3f14219845d01322d2c44e801312663f1425589c5086611746a4950b013203342228b6901de03b43a881890c1a25ec19583590bf22ccc317850096d328d48ce85d11b621ca48b393d904e226725a5c013126627147e2843308ba03342e6854303e242ca499d5990b9a0b5c009860d12660bfc1038df69267)) (q (ReplayFast.packedGroup 6 0x1c64390868b23be1b0c11582a5029a4bfa09fc7a517f104f605e8b4f05fe0bec5278b090512276c5fb93d30d321bfc4828bf8817b02f45a782ff05f6293c5fe8b0913b604f45fa8edf17f606f474c413d96120a244ed942b17f102f605e81098022276a05ec5c904320cb418080bd04320cb418082910bee2fa426c8f0c817b293c5fa954917f609bc68386770d76523c198810903ba0c0c4aa82cd23f9024e49f80eb147501e636293fb2165002e00586d680b305e4404931b040d002e2f3800b00b2073410b40598bce002c94c8d3f03e617b42f285a30b3e165c2d08553043218141c783892a221bcc3ce805b00b2094c36c8655007e10049948707113e08d40b28b3080b3179c94c879d00b601e42f280930102102c11881790aee227c109841b0182095c2bc8235218e08cc44a893906ce0fa40b2830c8017167c95a85ed0bca154c10c800b04a2362c3598093081648fc0bc8655027e15dc379813d02ae0c0c106819b0c6e37e436f854704c201644fe400b8bda154c27c94c5001602f41278cd5082e10bc06680aa817b13e42f28219245e02f40ac919b22ee05e4409813f0aee24e496c81c306c60fa4315879d0dba151c10541598aa6056205ec553043202f40acc4f9081e05640f0823482b348bc154415794fa1bc205ed22f233605e4a88813f04261bc42bb92d902b202f411a81c30a8e109c12e879c8017154c27c8d3f03e617940548157038e00bc9a69497267a48bc0bb816f081e4b64409813f04261bc436f89390aee08d439e8cb5001602f402c935f0619071e2a984f9298a073410c86cb0c8248bc2498a1302ae167c2d0919b06f605e42bb813f04261bc41d495cd02ee4b6430d80bd1c36071c47f879c942713e4207837123d9124e0b781710925025604a8c64892716842cb849302f119062f68553049e1b64a8881430c821bc24f4cbe1187230944188c068ea309c49e481bd0ea1249629f912a8c0b16bc28085eb0b55175e3028aaa8a67006ca8e44b197c247a45f3435f86be12c2297cddd259112c6a9489f886bf0714ac142e1840e0b8400e85e7005e00c41af852f0ae23c64968851502f222542eb84b08a5f0d7c170801d005e00c42998655142614ba299c35f0f3a08d4132805b05c2179c01882130a6605e42bb8325042e0cf4213813f1fb61bc494d819d0a8e480453e821913f914ce00e802f00620f9c297c5d713d212c640983c512490d7e01881ea85c300c40f585e7005e00c43ce852f25a2085c96184b1027e47dc2b482e106be29fa297c59f0b2e08d42998bb4805700ac29787d2966b17048ed41bb836e06ea42ac2850ddd177e2ef91db10a917762e085dc966711a42e18cb70716530258fc53511552bde13881e52aa64f22572c2910ddd1b1e13886c695af07149f6868d238a1bdc9e985870fad2aa613a93968d8f06f411286c7291926fe13a8271137d095612a94fe953b1b0c34e86ab0ec1214e4298a268d97073c0e6803287070b442e282da86c30f0c31d86cb24fa0d8421d83830a0a3c0a54cca99146206f44df4817891e12442388816953714d4aa34a9793ba06f4528407b80ea01ec20941118222044c7474a81890a314a3f9c7f3093d1dfe234838b07361dfa275c4eb24c5292e192817894931834368420591d608144934a25a842554432d450d899e1432243c487090a06a250bc83b278d284608c921d1413044c7b34245848a526a162d1a7058a04640868e7891bb006446e4a058abe00920b9c17302724eaa4eac295238d140e1ca8502857f378c15f49d3aabe23aa43dc4ad0abe294a12ec05b04b91df63be887a936b14fc36b45dd8a6a1772270c20f09c109760ce825d13f90d0623e838b0ee1030e17f834101850d46a588033039e0d424d6c5530036073c0418f109083154c0e7839b2685058e2d292af02c5030e06188409357179405249a58afa4cc49f348838b96220a18fc31f0fe925f614a92d4903b17144be481b9802307c40e8bdc8b9f173c39886271035264669584c90671263e187800e930f11ac4c3493d927a03224c4c3950375261e2f285b1273a4f324bdc4fd09fe0144371450787120e6428346718a7e4252257c27d0a8a425203bd4310146028403d8077197e17a42f986711f0212ba4a7c1c50382263249ec4691e160932499c1c50382264a302c0010c0a08847db48a98382071446f4883852a0b0a434ca11140921662208a8090a3093c12981a5139d213e2ad94650c0520fe0d8859c882b2a7420a47cd80f201d412747c188e600ca3ddc55b1535061e03c81868ecf058c49047258ab623243dd87cd0e811a1e0ba848c8a1300c4965448b83a6031a1b5cffd09664afc245421b8436004a105c6870415086e10d836b0a1216e456b450986d6213c10d87c10ece13446df837d0ba21cac8ef85890e4a0a1c56b436b8a12213c2d887c10436183441f855505fe3bcc5878a65163618541b5483f907e1d9e42787670f83086c4278a3515ca4ef43e0484faa92213a41fc21b107e5104401484f8436296241fd54d1359086e986877304360bfc39885090aaa1e823b9d54914690b9e8ef81ac84374c3439491670e62189c39581db0df616d417382dd043620fc2688e010ab64e3ca0988c9289a15ec060816b0336107c6f492f90ee520fe10d930d0e56477c51a81ad13550b9e986872922ce) (q (ReplayFast.packedGroup 6 0x6f453a4089915202220cdc5fb0b2a0bc20ccc7fd10b104ae17e84a90b5229ec23b412581d6282a081d34d010a4d4420a40d391f223d41bb87fb11ed02fe9188a3481632214058854b060623bc1018ae4816f0f4c1ea91ce81630c1c8b540918ab209d42ae404784de0c249ea403987a60f5484691792121001613e81d3011e0244138908905b609f40e9808f0122001401c827121120b4c15384af078242543389387020e011c277908d223a473c38083d9084219f48478e95076202ec0fe86d52672099430f86352bbd011eaa68271008e135427487010cfa1a440fe819d27d9011e083908905a60a9c84a80b10b0213a438086fb0cfa1c642be857f008e0802058d17309a228d2048c0050072023c34a81d3000a00e404793871316266413a84af133a4c049e883b903ba155c9459462811f2a6413a80050072023c54c8607261a1cd4171817b088a1cfc26284b31265023e6d885b50c0d011e28284210176337cab4908f0c5a146c3378eff20e500e600281d304fa26fc11a819b0a7e15142828047016e041c05f82d3054e02c482993191f423fd474a80d300720f04ac291a50c6601a404780911bbe1c541ed908e8163001402389bf15320cd435d86bd0e5a4c342e8858301622a5c6b18c208163477c05840bf937e074c13e908915320cd435d86bd23be1cb498685d10b0602fc058c0e7016102fe0e984f51176300a05bc1d305b6422454c8089066a1aec35e91df0e5a4c342e885831d7a0464058c29f14e9011e11a89bf03a609f402382db2112022408d8ebc811323a40de88fa808f066c2a283c10a7e08d44df800503a609f409580471d2a02247fa83c103c215ba044c03d211a0f741ec9091211e09ac7fa4047837e05ec0928103015a02fc05880b71d86392c39f804708a60222081c3c10a0a040c0f4825d1cea3b24760851720463aa432b86590332187c99c914703cd09762b781f70c5a495412e85172046403212ed0231ff107a628a851b0569040e1e081070a0a07a473a815b02060ee476041e9820e0f04282856f03ee18b492a81e904be097428d8ca11ff1097e215902319be401212ec56f0c5a495412e41e9a4aa0f041ec81e904bb328480341e98d9a1414ade412b82f6074c15385b905a61744844812b1d7a1cc439a8a9901ce015c01d80b70ade189c361812f0c620cc44cb87cf02ba2afc33f915e833708d44df800503a609f484a90f115320b6c169819b03a6425485981e9152e13d43be87fc83c318b492a8ca08337074c84a819b066a1af439685d10b6e07820cdc19b1d8d07864fb81bd14e1066e0bd90f103a6425402b803b016e049480580e702b641fc0ee82b91be243d486d807104be066c53885b714c236c42b083d503c1066e0cd81bd13ee16dc9be866b103e1cc44fe85870dea1fe211ac9bf000a08d454c827d04ba1514888425d8782175439a86c3066a3b840ae87310c4e19ec395868b227e15f4210826704ba359c130805b291e1f2a130c0bf2309097605f87910f2a461211ac9bf03a609f4849400584fa074c56c835f095e19c411a8ad904fa422484982d3054e0f04282825d1336270c3d1879f1406339c33b86bb0e3208040fe924f066215f42bf80b704c605742b1867f03c24aec002425d95b209f484482d305b6424c1538107078214146a8849d0dd6187c12e8a570f52298a12ecd0715ae19dc76681fc846b2b640e9835f103612ba119c16d15bd083664b800f041a56645e1423180222272106c5c304171ebc455805e83c3015c932856e838f066c93a41c39a9235d20b2c3d9196d037e07980f101be11f20acc11b165e15ba0abd27d2b7904f666e8cdb0bf504262df83090abe4f52082c27103821e4a05ec271038250ca02fc05f0ca22ff202fc0bd020a2fd410d8bfb17d217945dd8bf900be2d3c05289db0fe6505a02fcbfd017a2aec997810913b600445dd8bfd017a2aec997810913b615540828bf517f2017c3a241098e8e1b0c5fe80bd02022aea082c13d177615442d7810917f6182c8018b0917d2179452780a513b62ff405e8abb17f2041435391c5279104265fe8651177615445fe80bd1576055c5f48bf902b2293c401930d036e1cac28081db0b4a13640848bf682b32fa45dd8bfd017a2aec0ac830b16120c0c2de838907321da455f89da82b302f455d8bfd0b7a055c4648bf882af02f455d87430e5a4c1209ec0bd027a004c5fd413d969e02f455d8a4f17fa0c245dd8551155247840db94ff17ed04264328d14817b02f45fd8157017a2fec09e810917e904f605e8bfb17762fa42d78e2309b22ff409e827113b64ad426f8f0c82af2ff45fb82df17f104f6a098bf88213552452740bd817a1e2c0848bfd169e04f45fa413f83a609f484a40bd82122fd42d680bd17d217945dd813f0bb20b2c2fd8b4f0aaa2fe44ed94550ab62ff209fc13f23b2276c138810917ea070413e81d3211104fe0848bf517d217945dd80a5169e2ff409ecbf90ab63164a23410997d2179405e8bbb0aa22ff44668b4f1c46042426d813d17ee47841818c09149e0a44179813f026a0d444ed413d8aa217142d685e519ae136428393fc821316b45f485e5017a2eec2a885fb17fa23345a785c50a6a17645fb91e10606302414885df23f902f65278109017a2fdc09f813c829b06f4137814c827f06f4137813f029b) (ReplayFast.packedGroup 6 0x123436f856904264b4c0b08616835b22a40f1837d0359078e27787010d3a0a947e788e4835b32dc4724079aa920c82015c94300f224240f1802b11c6505c38c91df279202c203cc1e30056238ca0b87210d861c6434584db23b224ac3d980b08057136c03c860b05fe06b40f1802b05963b7c2b88de51bed00ae01581e38ab6251a015c02b03c6251a015c90900f206b405884db0eba1d043a191df0dfa50844a0802b085e10b448c41e3921201e40d6855309b612bc6e88918805714d401541ad8162136c19092f90e021a748ec81ad121101e64958079064214044a3407980f224ac13a84db0a6a25042ac857d0e321c848ef86c30162493c0f182fd0fda24620f1c07909b614d44a0892b04ea15642be871903b622641f38523060605e42a9933708ee017a03cc92b04ea078c4a084d70ab215f438c86fb23be076c2a5820301624be42918321060601e40db92e9053a215448c40798aa6379c03c41e39256078c2ab85131256251c05884db085e06dc13a875d0fb200ac48c41e389b6170413a85ad0eba251c2ad85370a564b941d48e1b0a020c842a994b1085e335c12f81b701620da401994370fb2078c48489190522465c17e8709263643ca280c55b0a0114de4a3855b09b2144e1908501a88e071405844db928a1d6c3ab8947012b4c342ad94130e6245ac93c82590c4e02542bd44af86164fc224ec94901d6290a15ac5c10569124e97b80b088ef05a45994455836e039c6f1800e88a302bc007444d82da0af203bc2cd00ed10de2d88f8a885f136454d41459e5a05121b8c371086e4d04611433987220ce20e8c60d03a1109e238885c882f5314226437388e60dca15bc2b7162100ae2f384d90b5e154ca58825f16561f4c148802a882b17a449e4351a5d222c40db84cd01a50b9698687310c4e157c8b5932706a20b949e740958182107c04a440f95420c8455183951a562a921f9d33700bd0f0e8c8813886432ea45c28b9310622e7a172c16b083e09643c04199946a0f0c0cc82e523b229b2172c2e514ce02f41e182ff148e15544158a6e85cb066415383c3065a1f0c3e383211dbe29b417282dd1a7a080c537855b282645ac93c930d04ee09b40b5872b0e620c4c0ed862726b61534334857a85cb06641e183211dbe29b417280bc864302f42a98199078629a42ac832114da0b2c2b88de52691066602f841514da283c5608a6907e6299c2078537260a1ca48b384d90b7202f41e182ff0f9221040698a47028a29bc0cc855b0c061f44365830306c6036c228440f941e105453683f314ce2b042078a68882b017c1e1860b017a0fcc533855305fe291c00580e087e7086c5368a0f148e0f0c30585ad017a155402f9003196e29bc1b1837d061616f442743c3948e28bc53783c3141e09d41f4d38314690f0e5378a350ab602f42aa8a2f078629a43e483e9282615f42918a6d0e320c0c42b85ad03b6179c17e829105e2080c1079435289a299c266853512f50fa613a8a2e87870f0c53680130a0a0f0c53693eb0e52459c39581db14de28bc05e947106c60bf41488d8314690f0e02f8a6f145e0fa450786210e861bf41e18a3d02d21a8453343c387860fca1f4c3e907e7299c9dd8a4687d329bc2af85bb145e02f413a91e10a5a15f442b871905fa0a4451a81db1b050f0e267855f0e821d0c3a286fb0dfa189c941863d078615ea023c5bf0abe011a05ec0bd082a28bc17d85e707d229b430583f3132a09c451a857d0e321bec24f805f14ce22dc52340bd882e0fa45368415145e265451a8363017a299c3059234882f29a41f48a6d082a28bc1f98a35132a476450794210dfa1c6ca0b441587e626541388a3507d229b4196827d082a29a426b87a5004a1c6c37e845526fe283c1669400882b28d44ca83f328aa299c1f48a6d0a6a103e02f8867148d0fce38f8a3487d328d453793ef1329066652380310f92066452742e586c629bc98687350d860fa41728a2e87d313643e48a4714b6017c4d685e51ffa479c402432194d229bc16f8a3482a30c840e48273045605440a982a482a3477c35d815125fd0c860e4868d0d1e471435f8a89054904ae095808107e60c821d8c51325d10e6613881bd0a264f4a1c4c1c50e150d8e1b18b1d143e071450f805f273e2c821bdc1c504ea0804673867686ef07141378d0711210d8e02f846927822c121a8c55f27a10c5e23584a9080a18ba186c2db11250b8e5c48af9138e1b1c51c40d39a82003a05fc9830ab225fa058c8f3017e240405888fb277623d205fc8f51206170c47c8609196e0df417188fb017e111478484cb095605ec77a88fd08ae366c236830d01a616042de84e711da1c048ec86c3249e23c2186c4b30ce9034e51a88f511f20b8c2e1890311f602fc2228f0909563bd447e84571b36182406942e391ea4eec47942b58b6214d459a84d90bb647042f4860b07360e2c3ac82d081a7156c069928d062e229c04442a982c64f0205fccb706fa39dc51a40b18b9a28d405884d1120602fc95382ff036e20ac2aa80c68163240c48088f1146a134410d80bf261a1cac39481db22ce156c05840bf920216d405f88de84d73bc4468928284cb0e446ab804d01bd0986026952084bf4b1c27f425d9e8e3d2c0fb8e4e846b0a4416341e993b229345928ab883c30c748d841bf8b5e4d620cec60713f6))))) (q (q (q (ReplayFast.packedGroup 6 0x179c24784910b5211c466981a72192365c11b83df086645fc87140a7a3b2381c0f8860b10fe074c05380b5867613ba053c60b10fe074c8ec81f105f61c0c2e183c10b5a3a4c053805305e600de297803709dd02a65358490806f381c0e982cf065a0d2c00392a5062a02b412280891f4e3d9472b8f8702b600dc0ac40538b52169c14b848f07b20ed4277874b000e014a053ce070c1621fc0e991d903e20b3c321878d09de0d2c6448245011202fc7d440419c0e0b3c07991d903e228d42b885591f6a079450540238c1600e443f83c11c0e0b3c8ec80e70082120c529808b20e2079400681052b62004405382dd095a21ec0118d050d423bd418881b90e0a1bf40ed871b0af615f420f826904ee488443b94350aaa1ed46f440a79c0e0b3c8ec808b026212b404fc30b00450106305803910fe381c16791d906fa3f3c529808b20e221ec13540399c0e0b3c30591d90b5a170c2ed804101ce02a401c809f0906294c049808b03ca1e744968501086232ec9009221076615642ba90d51d6e0f4c860409f89f21502045c125121900e6073860b0b86176c70385ad0072022c008809f0676090c2a080a7032e167c1a640a7838605e4466409f9c0e0b3c2e180e7016a294c8ec80a9055e24340f2860b0b86176c054879d0116004404f408b9c0e0b3c01c80a901ce47640458d4914a656c415780e48117381c167807d01ce09a41a580c5011640a46a48a5301ce3524ad88245142e022436490708073039c2e18e07059e476401c834b014e02d41228a532b6203960588af71219029e01c8e070c16170c2ed85410aa61ffc101826901ce0b3c05a8a53244221ec4d240398c16170c2ed80390462150201cc0a901ce170c70382cf23b200e410180b5055e56c405881bd014e1a649e4890c8073039c2e18e07059e02d4ad890851746024c08680b101ca06f411e810b0b52123c72282710071042e2e18e070c1616b42f382fb22b607848d98373084a16ac2388a8681cb06f4842828904e20e647a18039210502d62348483091e0ac424640a9a3b207c2020d1d903e20102043c5d713b10216042808700221aca020c60b0b86176c15980410152042c162848f0092381c16785c308061b6c30585db0b5a16a423480b502820d1c17f80e510d2091401541419c0e0b3c2e184030db62332085d1d91c0e0b3c2e1840309de0d2c2478471048a0d3a054ce07059e170c20180a902160d2c1558a3702810aae2478471150e0502085d1d91c0e0d1419d810b06960b3c2e18403119e182c2ed854109f2197424786cb08e2377454382aa8153381c16785c308061b6c30585db0b5a13bc05482c503aa1244703860b0b86176c1678403070213e42478cd305550e0630585c31e6d075670382cf0b5a075424842c589ee1502155c245077e00aa0eac34722f902a6201809d09de000436d848f0b5211c42348a87016a0754054802a83ab075425881f91cc2398c73483811ccd02d627c8c8c815321a406583c68083170c70382cf00821104079949329f5027e6fb854080831b6c04f82b300b6182c70391d90b5a02a4122833d06960b1427781d504b207e47348e510556059c0208049048e43da020c7d51cca398400080b3008202d49008cbb0822399c1e78aa0816b1b6c10c8283016a106473380cb076502a636d809f0faa0acc70382cf23b216b4054834b09de10342868cbb0862032c1d99200881b012487b80a50f8902a670382cf0566027c24187d50b8602a40178473091a10342548952881b05d409c878500bd0efe55689cb1be502a62d691d91c0e0b3c2e1809f0db6103417d802b19760efca4989370152123488d8a8723660bcc19d84ef126a4cac0fc925e881b120c206450d8822242a206cdef077e1cec02f434f92ca0794487409f8c16170c2ed8e07059e32bc051809f015210f41a786db091a446c2348a87047213bc1a2834b02821034466434f8a66013c3b742b38b86381c16785ad05661e74286917906d20d3c2a59514869f381c1678e591f663ec41ea834e8a1b381c16785c3080639647d98faf079a0d3e504802a8567170c70382cf05661404015834f0807483c07942b3856600ac2019493069e53ec079440388820d3e72c8a091f650ace4968cbb08823eb472c83d31f650abe2018822817f157c05f410ba7c60d3a006c1e5050e16fc26781c50fae1be4380869f0d6e19f434e82af0566142c28681fd03fe4cfc0b382670ac209dc085800c8aaf00b400c91c30e95152e21294768a8f32dc1ec920e8a6f46446d14513a8da505a280c915133e0f4c1e690ba85c30b84a4b41038f7a11b430883950aa203bc695810286f34bdc1b142bb90b20de20eac1d524363b120eac1d5057512c60658244880713bc50884b1021a100a277c7b7135207ec0fc8f9c89b73dd472981f91ef112c6508921a889b09c4a0c442d9c0228d21c1c9e917ba4a0c37c916709610b2e0c6844c84bf13f42d794830b9622b4019423d80b20d8a0d6c6090a76176c1c185e280b302c448d891f123a34ac6b1837d072a039c491874900b102be1ca8611015e01340d6405980b2078a109c213001609f20f1c91b123a078c9dd892283c7249caa480b081f311ac8f580f8835b037c2414059835a16b43048ef30aaa170c9498011266e45bca9d84e5038a1bcc2849191244e05e402c949f047a) (ReplayFast.packedGroup 6 0x16bc0118019052a00bc013802d0b9603cc1ca865d0ede20ec9b0836f006e551c20387ea804700bc00c8027005a172c3b8808b237e237404480230edd022600c8027005a02240058cf4811711d414a8019004e00b42e5848d1f4a19741eb83d90116023c4418c5b2322338c09184fb09e6097c786918121c5023e013802d00321a0c0f6408b8b9619741ec867308ea3e942468027005a0064341808f005e1dc4083808b0592083432281ed041a0f0414a802d18b605dc002821900223a940538e1d0c9e0972047c02d004e00bc3b88107052a034400c85cb054e06dc04982cd0592048c32e876f087a008c1e0868307b208340528c5b02ee023a053c55504a61fc40408314811f06dc859827b015602b4062825d007e06dc0478219215201fc70e863b1cfa49c407e40a5805a07b2011c5cb0cba11d414a802f0032009c01688dd0b32558c41d83ab004638e2049c1b701170a54441802f003200b401387710b9619743b7843d29e252541dc83aa811316bc283885a810f0edc32e87c1091d018e98e835c80b7171c323405386c23322025c1a30c910126669818080830cf48d69496802b39f408d8ff0801314849bc40018002002400a81991a92170461b8a4c8073146c74540159c0e0b3c2e086470c16176c29a85390b5a03cc90787230a2206647778f4f006d002600080090c1617042ed85350a72381c16786470b5a2bd400a8469091e12346a487232a6600de299846901e2009c06e947700471d2c1b884071381005630585c10bb614d402f8c3717d500268ec8e07059e00042e0860b0bb614d42d68009004603cc01b808b050e0e64ad88015093a26ac1228952802b381c30585c10bb614d429c91d9059e191c00485ad0046022c14383992b62004400a833d2726024c24e80a700722a2caac9497076500e670385c10c8e0cf419183bd292e029200ace07059e07148ec808b050e0e64ad880930b5a3a8c00a834b00823a6c1e7803901963a82020c39d0746012c3734015ab62024c0e2860b0b5a3a1408b80150072057c74d823d1de60e7201cc6f3079e0f147508e9d08620eca00ac60b04f20d6424e89ab0d66020400a8e40806f000401b8e07059e16b42e0860b0bb614d4004802301e61b6c0e28e57014a074a01bc0091c0e0b3c2d685c10c16176c29c8535004603cc32381c51cae4e4c73081d30db639a45bf8949079e0b5473383bd09620eca011c1c51a92039c90787230a62146c33b8e91040211a46a4920f0e4654d428892b32a31002607f8e07059e170430585db0a7216b400480231a92381c167802b23b2024c01b8aa3038a0a8434c86ed0fae134c26a85850d360e240318057109a118c07d80d9025a2e3ca55805e806f161c6d2402381e6483c234851128ee20e2004c0ff0c1617042ed85ad001211a46a48a3301ce0a1469983888013381c16791d900ce2434a16895a800300e430585c30e06151c000400780b6543a000c00923b2381c00382cf01e6008c30580390e0621fc2e183c10b9a0cb412280b1047a4bdc34c867b006e0864020800103e2014c1ec83db009225d448881e51c3a3962024c001038a38741008e5904d21434967804880a7000412280a91c3a497a020ce07059e03cc36d860b0b5a091c36d91d90082090c9a44037848a0f040e980891cae3e9c7c38f6502b6126c336817e801300e401191d91c0e182c43f82cf01e60d2c2e185ad0db600240e984ef12ce07bc0d7801b08e2021a004c00723b2381c01c860b10fe008c16780f3069600dc6668009078201048c384db00a6000405a80bf1f663d9c72c81130ebd02fe0f28aae816b1b6c05240498092396a029d1d91c0e182c16780f30696010436d85ad048d012673685791ccd0026703834b059e03cc305887f0e06170c8ec804902e207c424684910b420f641ed84ef03a6103400440498c1621fc2e18049091e11c40298e0703a60d2c16780f323b213bc4b381ef0036021e87b808680a701248ec8e0706960b3c07980410b861244467860b10fe014cad583df0866130422f40538b86123c2d08e07068e155499b881703a901268ec8e07059e182c381887f01e60d2c1ec83db076e01040e982bd001300245df404183e213ba01bc02d232207bc27740079c0e0b3c079802300720bec003803700820edc024833d00a63a4c05580a78316017a029c17102da1e3417940499c0e0b3c079824512b101068ec8e0703e20bec30587030b8616b4020833b063a02fc277404185f6170c0724037a3b2381c0f882cf01e6182c43f81d3016a381c305887f03a647640f882fb059e03cc1e0804105e600dc32140419d26381c305887f03a60b3c07991d903e20bec38185c30b5a0a6402982f50a5e1e3409c84b300bd001e8ec8e0703e20bec16780f30046182c01c870310fe170c2d680a70082033c749804901ca0f641da83b709de155c312800705ea1bbc0ba878c800f083c00383ee80930bec2e1804901cb123c2d488cb05e5012617d85e70c161c0c43f85c323b216b41ec83db076e03941ac80490b5211c4242823305e5012628481b703522b740eb828500920a8400486990dda34445ed8a251569039674982fb0c4a08b478d82f50b521a1a067c0390c161c0c0118e07059e03cc05391d903e20bec2f385c30b5a0cf419d831d0fce13bc05f83db076e166c12380ce817f)) (q (ReplayFast.packedGroup 6 0x14f2064c89b1166221c418886e818b01b40388d091079030e2af855911ad02fe05587e0816b203468087b0815334fc0f940a78002221c06187a311a602a405a88c10b5e02fc037807300da01c449487db104a0bac354868f0dfe029c11484c70a9d030e05a88c10b5e02fc05482ff161e226a05ac0bf11a602a467c87130d56030c3d180b5104a221c2f38436818733e43898691018502fe46980a90c1a17ac2fc87db110e21bc45388b70f4602fc46040c380da01c439c40bf80da01c467c8d4524dd02d668087da815734ec68040a9800222ca053c06d00e249bc460839510dd02962e68004814355340cc407586f20662032c06500824eec00687fb00262f3a032c0a51062155465b800d00ca0d0c20083f123721242032c0a5014e019425c8075096e02040554065814a32dc205846d10623524006804108d2131424680a10f1a171c0c6934b00ca11ea053c041014e02942aa80110b62104c8bf8a94814f179c52540a59a9200340208cb7274a02940098cd1179d0296020801317ad028e1b493a28143124450a848c806f1e5c12540338022229c0068df714f1003646c8033008200dc10d8cb70722003428e857105ae249201bc0371a91021e99d8252806f32dc019839119220e4c1c2800d01e2036c08a8037183d010e66884b30e3900de39184f4806732dc006804108d200042e1848f07b20b442f0400d996e324401984f5006e000400680f9179d0036006838508d23bec00893e30dc2083c3fa4037801a0e142348efb0022021c4088d49192200cc27a839106fa010c00884690b62184c050848f091a00dc1ec84ab0be21c0c1c140a1992203e427a85c3179d021e019838515e62222019c00d070a0e442348efb002200cc94a86e08067010c1c884691df616c463c85c3192203e40208391179e086c5e4402980661164aa5400d8082021ca45832b010e522c0508d49192213d41c883c10082004405280290146529419485730b4e00040f5932d13d2201c461800d0fb90296076838508d23bec02180410ee211641078789251607c40da40a188d2184c6a480a501420f74043948b072211a477d8041014e02a494f8325138a12f2054c43903ad029e07680a1070a0e4402184690b621efc30e8778814b0284043839125ce14fa050c391010e38d405083e5092209fc09440a19a920e44234931b010e3bec09183e51c5e556c24882151225021e1c884691df632449b08f05010e02841c88c9108d23bec7829361070a010c02080110b6238bc052802d090e3b6468e85ff138a2f1a052c469124102861ec83b9008202840528029030e07bc194833b2171029602080a1065611a477d8767192211a477d801107b20e1422c84f5005a083c2ce82f70be204e438188c517ad0286648839108d23bec7829361010f060c0bb8d1d178d010e02085e71922179465b93bf02f20c94000846923f6184c4da404188d211f423480412736008c0438d48804701040498023002254fca9c843d008603241dd80a10bd617a42f28407292e438c9a087cd02ee2b843f740a1aa7e0eec2e584690b6206a471a91910ed6049a021d5392a7e10f402080930046172c23485b11922184c1da8add0bd217942039497014211fa020c08f0116010c27a953f196e0da423480a70c2635242d885cb0046024c05283d707b2004436b83ed1f2e048c02085f109962f5a053c0430116024c63a818f0499010e2348c910aaa32dc23f839700850296014807515da0d5c2d540438022159c04980230b9611a42478d3106d212ac21e94930742010c2f485e5292e1c1c871817715c1010e23485b1002a010a04cc04f010d00de01b831a8127024cacc800b0bca17a42348d4908fa0e2c9df8179013252ec1de8d31080e02868718737248d0266234872f2975024e65b802308d206fc19c408f8002008c2e584690b62022c65f8077059a0b0c2f481af0499022e6a4808988d254d465b8087802a03c2020c4e315ba00de00d883e8047008c65b40278a821c9a011cf4f052a0a4c00880231a9203c4126809906aa3dca011c5cb08d23d3c1498295004634dc01940238f7e02845a5401588ea0064013802d0b9600dc0438015064e074401b85cb0cba0f6400a88ab08ea184c0118295005a172c1864015806e00640168023002a1a040794015808205ec01b85cb0cba0f641d484750c261234255802301e60e341c8808912da25cc34280151095022627a800117ad010601b84750c26008c07985b10722022401780412386520a020c20700821bc2044c5b10b9611d430981910de2275201bc03708ea0a5400c8027005a172c32e876f0b32558c04484070115022601b85990b96009c00c802d0ede197421e9563011e008c07982950112273c8c88cf509f60e544c88af10022030c42890e30bd23c5c265408f88ea0a5401785cb292e022e0df95168113008c01b85cb0cba166400c956301e611d4044802723220ad416d4037804600bc00c8027005a172c01b895f0cba1dbc21e808b0bce17ac2f684072682085c3f887ea811700642d885cb0cba2acc013802d0ede10f423a80db052a147c16381770b960a542d8865d08ea2acc28f82c70a32022401380ab2166329c062844306760b6ca808015011609ec12e81432069022e05881c512da09ea00ac97702220052044c475052a220c103851e806f) (q (ReplayFast.packedGroup 6 0x2d45688c190c1248d46108a650152071463e8b1b1de62f42013c3c1016e02fc033896b017a2b441668026817b02dc05e40bf816e308461383c10a8202fc610878b01872d941bd8a64817f2b4453281e505ce071468640b7816e15445e840b780022d9413a80b712d6019c2d680ab1832182405f844517a2084c2fd8ec504fa485c1208434817f25ac5b2827502fa15aa05bcc27183250c40008ad1016e2d92055c0ab054630b2055c0ab016a2b442b680bd98422fcc53282871a9232dc073837d071102de0488c2a816b50c460c40ab914625ac033849517e630b460c80010c12170c4558cb716ca02ac610923509e2309c3bf827516360c1419c8ad081574a4c5b282d1008229941bb89ee81532994143832d09ca27bc0e4827d03a609c41cc80b72125020e9aa83f880e701cc10f82211b2501ce6a5821d1a9d01be5678af713d901b65a88b591dea2d4a02ccda10e01011e4b8802d92a20164016893b0c1a02c4023806d03c6179c17d8a4912f201cc77988a701e601ba039c98100da078c2f3802d12760bec5248979008e02c447589d300e30a9434c86ed093d01b602c898101620b7403688eb040a25744c280710d321a4c34786ff2546336417589e902962954937897880e3011c249406d808e0164016893b01620bfc2aa806d01e625a42f28b0f2b2e25e4037c1c5198501b62aa802d12760bfc306953d12d10166036806f12a21554aae80590b62020c0f1405981620a24016893b0c1a01b417f895122de01bc073898100b225e40db955d09da1202037c95100de078c2f3802d127601b417f860d114e2572037c0b1036e260402c897909a2313a036c1d300b306dc016893b00da016434c86930d1e4a8c03885af005a24ec306806f05fe154c039406f81620b744c088eb040a0bac0a3822880b306dc0588059005a01bc49d4083805a24a449d406d836e02c4971802d127601b417f85530b5e00b449d860d00e754ec4b4406d805a24ec036807183c601be2f382fb14922542036c8eb0d1a26040db827104490166974823c808f039c6a4955c805b25a44c2895d12a200b40f180b1008e25e40a888eb05fa179419688a71062183a023c95d27762542016c3070162254434b91e1230606dc4f4897914aa257200ac047002a00b467c870f0e5a1bdc9868f1506fa32dc445402d91ae011c00a802d065a004c986872b11021bec03780710d4a0ba4410829101521f7a023c015005a0cb4009804711ae4c34395868b018a1e6c0208880808f0054023870f0e5a4c3446388712776222a023c015005a01cc03880830a9e16042c385d10e561cd48ef86c30fc2238414f402d802a011c2e880150b6a1f8400a85b50b72202c02c80150b6e1e642da806d0bce0a4401688c715e2222a053c04100bd01b600a85b510510166055801501ce16d46a4888a805b235c0e2802c808f0164023872b00da029c00a821b117a01b439580a70152565c45740a785fe005410d81db00e601c42a688c7014e183445c40a7815237da036c72b00da076c03880730a9a477c3d387e12792202a036c01504361cac8ef868b00da01c440088bd0f3628d432d822901ce06dc0078de31101011e02c872b008e076c67c8773002901ae07985b12a31011e39580a700d6011c395806b1469011e39580a70b5e02d417d8047249222bc5878896808f1cac3458046816b1a94680882080d7076c35291df002a01ac03980710c96020c2a787990b0e1f8468093d310521e9c2f382911a7a083c71c81631115029e45e88c701070054039807125424c3202cc07300e2020c39581db00b1020e00a930d108500b670083a719f1005601680a700e601c400a86890dd20166421854d10790056053802d002a1e0c023c06d00e209c4113402d802a00b43bb8015005a1e3c016801500de01b4023874d02fa03ac0aa86630d82493a023c0c90c1200b400a94310ef61e9c13a802d002a03245548109038a1e6491a8794805b032402c802d036e06f43d581c10f721f3ca7f8799008e1f82016c02d04de01b403882230d1e1afc02c87ab02021f8202cc015019201b403882731a121a3c35f833502fa0164016801880b3005406481bd003100b6139806d00e2342434786bf066a1a348e2814f0549006605e94310161005600a88a1002a223c064860900321c4c3558015019216b4053806f00e220d417488151de6217a00cc015112e01cc038854c802b005406488b90c12006400a8829019216b477988708033005400c8d6301ce02fa00cc88b002b005400c807300e2153438986ab005a029c05a402d80e601c42a686ff0e8a1c4c3558665019201bc03682e9281a0d8c3f294310f5a01640be802c8033032461e88ae802b005400c886b00e601c42a6855b03b600be38c943c805b03ac0aa4019802a029c416401588e2033c04180c905fa029c035806f00da00b400c802f053204d43a990d9280e04ac4be8f25002a0b3406f4083819e03242d68ef301520bf42aa9337014e01ac039807100be11b404180290ed2128c17792d3253a439c06880c30f31033e05482fd0192155499b9369094a0fd403580cf0b6616ec3cc805f01a3020c22c8a1a819f12949b480c901520bf42aa9337115e0fd406480a905fa155499b807300e24ae418187690106032405482fd0aaa0fca041c0830aaa2a149ce83970e9e) (ReplayFast.packedGroup 6 0xaa2096c0790c12029e09a805e805f006401280790b5a374401789b7151a344c30480a6805f157c2dd807923c209d42be83030e321c6c39086fb23be1bf43619367249e103c2e28291029e0a7c2c3850b03ba0b1a00cc02500f200bc6e880190abe08642269417037a1c64289868b01b7054c115402f803200bc06d855f00f21b4ca0b8271037a103c38c871b0e2e477c33c9167291a0a74a4792a915d20a140ee83032715036e00c80b58abe0534a0b40198032157c2dd8079143202d40008a26816b09cca634019804a01e46e88a27005e157c10c80790032281a017c5bb03ca157ca0b871b0e2e1bf48b3850f23d20ea4a4c402581b602d40968129005e289c03c8555146a26342ad8019804a05f400c412d805e290206dc02f147102d60178a35005e281c094802f144e29049c18273131a155451c402f805e0c842a88129166e02d42fc85f10bd600bc1908df700f215445c489c7108e156c1399383081e0b8c148940f170e036c2ee40b5805e0c842a88b8c805f00bc09689cd02522d0403c8d0717621aec38c92ff016a457a096c02f025217e409c89b703922cfc2ad942b1c020a142c182890dee04b45744139805e05444e4855b027104fea388a9d0e8d04e64a79446805f15545c6855502522cdc5c4855b005e1bec97c4129800201e609481390642086c03c8a351476507c00a4079825201e409cc129027204fc5cb93bb171104fe04a88492776211209ccb8d17364f0c013413580822a9a098c80308aa04ba096c70f0e8635fc48b412b861208ea094cb99174a2ebc4188b8a824b03ac0cc40d38aa22954069830f057e0e5415d411b831606142278ab707ee355208ad191018d02fe05f8bc8822303ac4b141099a9221d2080c1db17da360c5f940fd820213641488f350bce16bc08486e281c7002c5a1406d82d603f2005c0e302222d4409285af00da2d4c26c800b29064ad44198b4d09be1db2088ca2b022e55245ab40e38222038c5a889b900da2d4c092827d04e2070451581d3027e341c84485390cee0b3408d8b388223038c5a889b928d22d5a071c9b901c62d5c5ac93ef16a9038e036811516a5036e26c85350b92036ca5982ad0a55036e26c93990522179c2d785c905720be4a0580e30bf2095466b406d80da157c5ac406d80da2d4406d8b570a0a15c4088812900be04942e294f482530494166892f145614ec59c806701e617f473641118a0a15c409280db16ae28ac02f943101e617f47e340fd81fa0c4a06dcb5905be2d52036cb5909ca141408880db00d904462dd855f0a5a375a06dc55f01b604442bd40db8abe036c2be811182561c6206dc41f02d604942dd855f054e20bc12c80c101b6199c18981290d32044454f870502571bec9b38a2a822307d408841298b76157c26786ed0dea4bb46884125822e004c5ab4117822e017a08dd449125d045e61e8b4c822b2c7c02f4111a5d228aa086d4bd0ee2137427e800309fd042e2ad8bee82030734270409b8016565a018c2911e6a1da40188478802b17442db930d0202010465b801513fe29dcaa68339188100560808cb706fa352407380410ba2160c2c0930d021600544fd84e70e021a74020829f133900560858015261a21f404d8a648217040498684c9015100560808041261a00549dd8bd88213073c95a800e820b0ee42c994ba82034c3402f80ff90fa2fca07ec66701b5005661a80a113e9001e00a800681f700541724095802a025207cc0150d61025e00a809681cb00546c340df802a082206ec0152501036e00a92fa81b3005430c4059838a133c6d28d11029e0162068c163068211fa067c4b31f890326596800105a103162e8872b23be03141528acd018503162e8872b23be4ba458340c38ba21cac8ef92e9160502fe4538bea817b0f0c9b840b79836115c60840ab84e209d44dd402798320a8c6168027174e115c61382a3185a009c5d38bf302d2308453280a9283a2b42054c2a3185a02a40008b64815329941518c2d004e2e9c0548c27015630842678bf30fae09d46d287010df6039c361871911760cd42bf8bd9016b05ec77b40ab854630b42e28027174e14ec10540a9804e2e9c1518c2d08ae306204dd54d1841009e0138c2d01363084aa48a648137009c61680ab0baa1cac8ef809b015206dc9bb8a648153026c0138c2d0156175439591df001e29947be8bf3061e25aa04dc027185a2b4404d80a9001e2fcc15f830f011102a6532809b184e2b440138c2d0156175439591df036e4ba458d80a91a7a188c61540a9804e30b405585d50e6219ec0db80a912d6019c100827516c902a60138c2d0156175439591df14ca06dc9748b1b0136309c568839f16ca09d40138c2d01561754398867b03fa0774568872b23be4ba458d82910b6e52b204dcad1015229944b580670b92009c61680ab0baa1cc433d872b23be02d40db820125d207fc58d81dd04ea026c5b240b589b2009c61680d317e502a656885c90a0a009c61680b5015202da05acb6514ca09d40138c2d0156175439a86c30e6219ec39591df249e4bf40ae80b5036e02de4c78bf2816b07f4974819f04c60c641ad81e6815306dc0138c2d0156175439591df0592299497482c11635009e01380a90a6a22ac02f8027015214d44338bd0815302a44b580671842000406140a9804e16b40008b6504ea)))) (q (q (ReplayFast.packedGroup 6 0x21a022c2190042141401785af0b2216342d685290a8a0f04022804f00a6381421d86cf0c7233240fd8cb9009635aa029c5790041013e01594390b5a38ac6fe825b0856337c07c81071bb60b5c15c8ded02ce33ea022c03d007700ec0fd8d60807715e40fd8d6a80431414017802b0bee17d46e38dbd18da146c28b80bb1b6a372c1e5804f007632a4029824b1b5600846d78ced04ce059c07c81df008a36ca029c02b005e14146368dc70a3636d428b8dcb1b7a00ec654804f1a9e44142d785ad06be06746d5805300aa36ccab78db92412430c3678d93250a071a02ac057017600ac2d6843b19be49f408382d7057215946d78ced02ce0372029c02f005636f46368db50796006428283df2ade36e490483670d9e331c9f783ea807700ac6e38dbd0176013c6a7803b079616bc2fb85ef0b5a16c42fa807d04a600141af80c700f6014c03994fd00be046c031405380fe055c31d404f805616bc2d6803d0c7e012c0e98db3006a32a410c8052808b55bc6dc403d80a218fa017c58d0b2600bc2189268805f01e4017805d1ac900be02a8079005600bc01e802b1a9e00fe0fc8d46807b07ec01cc1f71ae100be03c803d007e0154034804f015a0f7401c83c1005e06ac9308045016618b43668dd5075e374a059c02b0ade34bc0fd8d26808b032c1a4402f87ba0f0401585f70bea092c059862d008a0f042b7802b0b5e16b42fa81fb1a5e05bc15e835f005e0012059c3dd0d9a02cc1e08d5b075e3562059c6cd078200ac0fd8db5075e36ca056cd69005602ca034c05500f200ac05685052af101562d685af191e14fc02a803d80f216bc2d68545191e35a4718803d021d01160158d4f017201a40898ce4807f00fc02a8044816707ec6e3405d8056321c0fd8dc0807f013c03c85af0b5a00640828787003200ac2d785b1021e31b46398c7b04b201741e28c77073a10042058c7f18a2108c01f80b304420a0c0ae816b18be2a2c645410f803200ac1e681fb1b6904166318d5b079a3592027c045009e16bc2d6957681072a3c605404f991e38c41dc803d8bee17bc2fa8019007a020c02781930279011603c802b2af2041201cc03918ee01146314105991e02b66e3808783f635a203cc079010e00ac2d785f70bde17d405683db191e371c082813d2a8207e46c74105810e02b41ed95a4815b021c05683e281ab1fc40e940ad8b5a16bc29f8055010d029e64385af232216c40c98e6b18a9021eaba8019191e00f471840838b5e16c41eb8c6080f3014401585af0bee16c42fa81d30a12338c1d2840b010d00f61e98e02807300f401d8d58805f105c063402b807200bc01580250b1a1654161833b2aad00e60128593007200bc0ee802b04d216bc2d685b11bc20d2c1648d431a0601e402380b1002a1cc433d81fd038a255a03cc10f191d00be2d7807903a600942d685b1005e0d7c10d8a9680f300ac1b280250b5e16442d68079003215146f082d7010618941de909f25b23ce2041c5b12ace017a03cc02500ab164c309402f8b5e16b42c98d690c261512015c079005e01542fa85f7004a164c658864f047e00ac687848880f300bc90b80250b5a0b4c6e785af0b2217dc2c785ef0bea004c573819b29fa15cca314055832a16b416985af03a6354c54c9527065206741848dce805f4c5415380250b5a32c414080ad005e041400c95751a8638a479c8de10a4a0b6c15c8e3b020e37d4681842104ce0392017c105005716b42d780190a8a38a4647886d00a900962d785ad0a7e16c42b88a911c75006603c8001004a006403c8129014e00bc3048083246a0c8434b91cb167d009601280a7003200bc03c8ae90106045ca18802b01aa05f424b4117814e00640418ae902522aa453f40258256029c00c802f00f2020c0129377054a2a3407594310055009609580a700f200640178609004a16b434c86ed1a26045c59d89b71a5648d41be925b064104ae053801900f200bc0959431005603ac0be8083092d04ae094801900f2029c0178609004a16b409683211a2604ac0a889a2825b00bc58f8078803300645ca80a700322e845c38d6308d634ac07393c106fa0c842338bb2825300bc03c8c3d004d029e5208079014e281c0008a27147601e401786091dde12aca3940a7947601e401794310115020e0128079036e53fc053402f80f200645d5805f004a00bc1908cd7072a2e0a017c199005e2cf45d881c519ce1c64a1e855b175900be04182a7005d020e0948b3d01062ec2053c1c50641020e55383090332017c5ce8b8308d64f0411d8320805f01e48ec8aa6803301e40008019005e009c520802500f216b45d886091a262c045c68b9b08d634ac9e0837d09d60c82017c0191682006452089cd176e05343d2401980f200040178083140e00644c68a270abe478413a885305fa0a44a078a348107027c0178019131a029c50c402f805e027c01782870032009403c8083136237444db83090c4212843a091df029e0a7a041c02f0106029e012807905fa179c99b8dd1252e2cf2041c02500f216b457e8aff0bca1824a9d8af915f63e2c7fe846b15d20a3c45a84b5010500be00c8079014e00bc00089b6805f006401780a7228226c2053c02f025a009403c85ad014e04e453f8aa5027e17947c58a8c8273141409c8c3d00f104e603c8b81171e3d8409ad1e71e5a) (ReplayFast.packedGroup 6 0x207415b8234807f009401781070076006401f81ad01d6009c304804502fa407c58985e705fa02fa022c03b003200945ae8169169900fe01780eb0076006422b8027007e01140be901f00b22c52022c02509322d7a01fc02f0c1200940288b45005e1824028803b0032115c02c8bca807b2f3c01d801919222fc201dc02f004a00ec01e8065007601140268c1f004a2d8c0be803f01d604dc4f6404d807600940228b6302fa00fc075804d036e125a026c03b008a00f45e783c11311011601f80eb007a185424a8045009a05f499285d30e561ccc8ef862905b1013630a802516ba4d3c0db84f514aa0e542a88b5f0b9e2d82022c4950c2a00fc0758025043600543fb872b0e661bec33091df1a0e14c431480e9051606dc0e584f5008a05f457789bb05fa1554013882b16c1011608f8121023a01141bf80d8808b18ec32f871102aa0584099403f807a3f3c01d8a630c2a12540128a2d0ba61ccc314817d00ce048201eca4d004a00f424a802723ae1cac399873523be18a436180e302fa0b6419a403d97e200ee017803b0c12041c01e8089019100f66a4803b807603ac0178609004a038c0be822f249e2c1c35d91df17720a9402881bd13b100ee083802f004a4a4c168810701162932017c03b004a2d6c0cc8363005e30448c18026807700ec01e803f033200945ad80451822084411d4045804a2d6c0cc804526ee4f240db89e5085e30540488c12808b00945ad91df0d76084497e403f80762b1a01ec0250076004c60b403b807600f44f28c17011e017a01ec0270332009460b8b5b00be2f1c0a88c110aa20e5466b80b5182500ee012802f007601145ad89e502a2304201dc0250b9a183c0108ef3178d00be02f93bb178d0096017803d00760054013872b0e5216d48ef81db22ce0094026803f13ca4ee46088bc700be0e542c4835106c60a4417d84bb288a305201fc055009e01340128053007e27643638b0680ab0154027860d004a00bc01e803b002a1ca48b3872b03b6009c2f3829105f634f425d86d10406245c6c18c1a80ab0134012802f007a00ec00a872b23be009c2da84f5036e0a74061828505f634f40d28cf502e5013e5e68021009e1544494804d004a00fc5f7404f809a009401e803b009e009a029c04d004a00bc01e803b002a1cac8ef805313ce52345894053809a009401e803b12661a52027c9eb27723072026ca35007a00ec012899327de009a012c04f0c1a0094028804d148901460108ef2809b00bc012804f0c1a34941648d3d26e20a442f382ff007a00ec00a872922ce1cac8ef84f5036e3c3c11b82a502da10dc05e86a301fa0402012c04f004a026c522803d0076013c04d84f5036e009c2da80c4804b0094027804d095600f401d802714ba2c4c5108fc502210096010804f005e00f401d80150e62189c39586fb004e00942aa87bb1f1628d458b8d3f029204ea027c02f007a00ec00a872b23be06645e3804f00ea039c02f814500963042027c03d005e00ec00a8027178e155417f87310bce0a4469e8c150406192c3d08c1300be2bc4608404d805e00f401d8027002a1ca48b393d9005e01045f7404b838a339a022c9930142297201fc03d0076009c2da80c5036e034c27a403da3b200ba01dc03b005e01045f8403b805e02a44f68a63179e2fc464881bd007627a42a186d30abe307c28980e70fc500ee4f68a63005e12ec58c86c7185100be01780010076307c5678a63285a30a201dc001005e298c5678287007627b4037875113d201f45e7932100320e64033804717e215441ca830f24024d3201dc001005e2f3c000802f0136305a01cc1cf039a154c21b8f77063e22fa01ac131156100be010802b004e16d4017805f15722ee42a8923b12521d0c583810b095d00be015802f27762ac2017c02b02624eec522402b84362b2452e890717d5009627a80f51799007e153801e804300d40128021005e00e401d80a70bea00ac2fb85af03a61fc400d824f232216b42d8943903f236146c78545007a041c29b8cc50232362201ec3c11b1e141401e8d792ad218b4366843b077235f201ec5b1047255bc6be8d81241203dc99c803f198900ee01a85f5005617dc2d780210072074c3f8801b049e46440128505005e16b42d88dbd18da364c6b88dab2872371c2a283c1007a36cc989956f1b8236e401d920901ee4ce4665803f8c6a3aaa01ec505005616b41dc8db5083a10ec66f86d5020e187c16b82a71d9900ee01585af0b62041c08c8537199500d6017802b0b5e00ec0e981a5265608646718051009a00d46de8c6d195236cc66583d11c3a04646e0403580760694671804d00a200d42d781d304324cac0128021005e16b401e81f91b0a328c6bc8cc51b1e33241e883611c3a35f408c85790a2a38ca01ec02f00764cac0d28ce300a200d42d781d3043200942d68c8318a231dc2bc8cc9191e324c1b0851518f500ee0108039807200ec01f8c62807707ec0304039805631b401c8d4e804300ac2d785ad004214fc6f88c8f1b8e021c01585af0bee17d40d180d4804300840178045009600f4010802f0b5e074c01d8517010d00ee2d781d30075012e010802f0a36149471485791c7500f6010802f007a01166478517192615e4641403d804200bc01e8e0b1c2a145c2bc8e18807b008401780450a2e3ce400c83e1007a)) (q (ReplayFast.packedGroup 6 0x4d6c06f88370072218a02ac037261a1ca48b387310c4e16d401580550032009c153806710324f64a0988c908de111c13b826d00d9019ea098269005600dc02a8011004e008c2f280670c1a014c01c811529420ffc5de8ccd062e0cda033c5e5282609a4237930d0e52459c39581db005601a45a3800b1d3215543b280e1036e080c51140558782015417f846f00e5015602a83c10056218c04a40559922114c033805500dd01ce0158837012901562f2896f0966172ca55847100aa40fa037c02b17d5019e2aa80130c1a014c357803922de004c2298d55147e12ac96b8178806f00ac452806705fe00dc01283c1012900de986872922ce504c01582df185e09a439581db0b92008c5e9805f0bca15543b2846b040600da034c02b146a11bc5184067805630c42378b6680c34ba40db84508057086c015806107f900ae020802a804317240104061aa920182031ce3515e5018610d80150e5628d401587310aaa1bec78a837d0c4e1eec65b8a58805700ac10d80150e52459c39581db0df60a9c19680610ee6134470086070b6a156c9c7891711925174255816b03420f9c2c58465094a008a030c21b002a1cac68386fb038210b2024c627282d00166008a7300c201245948047000a2dd4619828917ba206c01180190bca00e44fc8067073101860118c33000a2dd44e280491a5622d42008bdc8093008c0248c32800b00140114049800a2dd417d8053180201244e28d2b08122f72024cc01000a2dd417d8053103611ac695836d0c9a012420284a8800b311c6198063065a00140308303061201a456d406180c24bf2034c29104ea0bf417882031886156ca0789e90b9247740ed944d180213344074063865a26bc030832d135e4bf2030cc430d72459c35d81db01ae4f2a02ec55305fa0a440e6820f27be34f432940398aaa00e2018cc3d004500860108030806f008401b40598042105202bc0211501015601089d480a70084587404f80420922026c021125101160109516807f0084a79403d80420fea01dc0211a2500e60108f8a806b00848b2402f804206c2016c02106e9006e01085fa802f00bc01385cd002e006c016803904c23522016cd49005e00b400b8260805b1734032801a803b073c36580f1294d006e00d8017005e06dc01688da8037005c0578026802f009c9dd802f036e009c00c8017196e13ec1c584f90036116c009801d006a12fc0cc9361007600f41ea8ee5007e09a4116834506760ec43708362807f008420d8eb50dae041c76380c104ae352419f8123134239f40728e8e807b13e436b8ee9219e13e427d8021069a07e48864035803600d201dc75503d500d601781b711b50076013802f196e13e400d845b00323b4489283d52251006e0098021004e00bc65b84f909f6005c2e680390c1a06244e28929011a0a6c3b1845d063e03340d18912802f009c00d8017003a0e6c093402f804e003c0178a5510f2140a017c021004e003c2a8801300be026c494836b03d100b600c84951299009e10d8025804e00940524027804a009c00f85cd00ca2b4a013c025003e2af2012c019005e009c10d8875006a1cac8ef90710049009e017802704360064016849502122444073812e805b00b4013888d04362b2201ad1d72b3500be0178035005b086c01680271ac6039c4188826806b00bc067805e805f086c5f5821b004e3524073812f159100b62458027005a017c10d890715a500b6010802705fe00b42aa8b0f004500b610d84f5036e200c55a4027843617342a2802714ea4c34394916703323f1425593d91469009e00c85cd05ae149c058402594a2196c55e40238076009c0118025006a00bc5f8802d183e054403289ec805b00b4011802717e2040c5e74027804e00b40179431007e2ac4016802f286200fc01a8609007600f456592351592460c0a88a8300a2269a01ec02d005e50c401f803d006a00ec2af80590afa2b240a68ab90f7a269a01fc035004e0c240178609007a0cc48f286bf0956189c26184450afd00f613a8034807700d413a802d005e008c5319431141a0fa40134035804a00ec01a8b5c8077009c0108025005a00bc0118b6328622a4c5168609246a2d7c57b89bb0aa6027c6898aee806b0094516802d005e008c5b1943115260a1c8c48b60805b00ec016896312a602bc4a5402d807600944988023005e00b40138609016205448c188e7047a01444a54023804600d4013846f17dd00d601180251699008e011802f0b9a009403280250057139405240238076008c52e80b102062914011c023005604d401584f5039a00ec4a5886101a100ae01293bb09ea06dc01580150e561cd48ef86c3054a27445448b4480574eec01a4023804a1734002802b0076008c4b1403b820e00ec00c803d007e011464884f5036e09940158a5d271a0052022cbb9007e00f401d802700322fac439932101f62fb201fc03b003200fc0228c9114990116522803f807a009c07592e0807b00f40268045004a013451680eb007e26ec01d8019005e00f422b8b5f039236b2026c04d09ca00ec0be803f003200bc01e8457004a24cc05583350d761bec8ef84e92afa1ab2026c03b004e05f401f803d003200bc455853b016e28144f3403f807a0094017803b0032115c013803f145a297c0be85bb0abe128414683030612287450682fd0b8a) (q (ReplayFast.packedGroup 6 0x54d416882070e4e1504288806a800f003400180010012002c003860914f23bbc0288033096e0c94170400788d2003c74580010006002c007806301da03bc23485c307761234003843f007a32da003c4690b86123400080030016003c03183bb0ee20ef407680ef002200340048029064a525c022802f0026001c9b08cb70aaa0d0c1284013813a0654042804e801f11a400685c3001e11b4a60400f801a000c53c400b801618240078eee8017000c0e984690b86002400d873f0de6002c01a90b28017003423485c30036000c39f8017091e074c00e843d0de6002c14285410a36208c00c801500260e640cc401d8b86123200dc00104f9005e00181d30b86002423486f3002e005401a8019801a170c23490b31d2e1764246848f087a002c65b843d001a000c00080a308021024230801b000e0bb418040178006074c0068001002e208c00989bd1d29005e37984690b86002401a401588d2003400185c31d4242440fc848f214a41ec28d8540801b170c234800d0e060594247400d8bd2003400185c303a6000413e846900120054593803f1d2d00562f4800d0006170c0e9800104fa11a400485d90c2600fc859400388ee00542e192350a6a136402d85f10bd2352484084fd09fe0cbc00140158b86000423b92350a6a13642f885e90be6352408684ff06663cfa004cd49000a32dc04c8009197e54fc33983d900b1004e1ea8018801f12cc011400b805a015a004d29100ed001e70f84bc800b003c002804300f5001601180051062003a002c009001e004c002806d000e136400580730bca005400b8039256a014c13a93830a4600dc181802100c1005e005802704e2505c38c868b23be00ac02540138012004c0e08027002a00242ad806d001e01cc2f2803909a2005c1f3854903b61c64a1e8052802f003c6688072802701cc2f2801500da003c2ad8e01288e1bec38c9417004e00e40714007800e4eec033800f00e600242b88cd100fe135c2a1801907ce1f5498491490792455a003c01300fe003c1e08f0712c20f9c00480671132076c38c870f0dfa135c984857d018201bc2dd8d730e1a3a1c31e842902d6001c6324013801e4eec039855100260e3c229802480274eec2a180670ae203cc0348fde801f003c02f8055192201742358d5d01ce0e5403e801303760a92009c00f00ba015402f8009002e156c648846b00323574073807d00260074049807500921a62009c55b050e16f432d86990d26189c8b3869f088e4fd42be86030c024dac22482590622025a007c01700be0174002807d0012003c02387750ab6134427388d50df21c041f3812522ce1a7468e829f0956160c300400f80ba017c6b1805d00be01540098009000a005c3df80e701da03bc00f80750aaa003c01d87690052183c1818dd91a7a1c942de801c803f002403e8005039201c2009c00500f201f48e58008801f155464883f52ae20e1c68e8081231651fa004c00f003e00240328012803f0134007801f0012010451a815127760012005c00b010500160058004808f002c023407f801627a203ec00b14d901ee0058bce80f3002c5914075801627ca039c00b17e101be0058b7c80db002c5e1406980165572033c00b0a3901860058b0c80bb002c60b405580162f5a029c00b16ad01360058be28097002c52b404180162de201bc00b1585009e00589e0803f002c500401d80162b5200bc00b187d00560058c0e8013008c0058c3b001600242f2803917c5002600480130c1a008c253800e8027002c61d400f8016302a004c00b18760bec2f3800914922f8a004c00b146a28040de800504e22b5c0258c0b040619dc38c8be31a7a08042bf8c9115c600641e880088017002c007805f002e2f1a007c00b00be4eec00f400b801e007c9dd800b0026007439580150ba216e4562401d8d16477c4f1827100562962009c00f003e026c0098027001603fa007c0230fd2008c00f85e50026565c0079201084e004a005c023001621f4009400ba61a1cac8ef868b00a600dc00f800b00a64c3439591df008200744eb855100990106986872922ce1cc4313804080a74c3439491670e62189c51a8041a7b24fd425584451aa900de138802b837a036c152401d93be01844d9400b803e154c00582ff00a6008a005c00b0b9a00740158065161500ae2e6802a803b173400e802b88de0194071401da61a1cd4361872b0d4a477c00f8a3500c21d84071400b803e004c07e801d004e002c54881d8803b003c0e781b7002603f402e8f35261a1cac8ef802b146a0a940738bc1179a0c7c6b681b3003900ae00781b708de0b7c5a48a2901fa3a645754025875a12cca5584c51aaa0b2a00bc025003e009c64880170b96261c22840279922009a012c01f2b32007c01280278126005a012c01f001e4e743df85e5004a005c67a92010dc90096a6d801f804a00ac0118037003e010c5e9401f804a007c0158831004d00de5ef88311869009e61893ef13e1009600f802b13ba300c9f78bfe803f007c012802b1805007e015801f17fe00960158041001a009200fc05505fa179c16e8037261a1ca48b387310c4e16d42e693d928264fd42ad88c908de09dc136841f02d6009c0338313054e007c30683532941019e22586b4804f4c34394916727b216d4464816b0e62189c9fa841f00560f0401382a70626) (ReplayFast.packedGroup 0 0x805f00620012000c0051a9200242e18007241e0034001800108d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36439 : (runProg 6 (evenMask 217) (s36439,get4 s36439 0) p36439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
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
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h46 h52 h56 h64 h68 h75 h78 h84 h87 h90 h107 h108 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u42 := (R u62 (R u46 (R u14 Z2367 14) 46) 62)
  have u38 := (R u62 (R u46 (R u14 Z2368 14) 46) 62)
  have good : Claims4 f s36439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4355 u117 117),(R (R Z7236 u52 52) u75 75),(R u1 Z4 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z5308 u117 117),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z1951,(R Z5777 u42 42),Z1951,Z1951⟩,⟨(R (R Z3232 u61 61) u64 64),Z6620,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4575 u42 42) u117 117),Z7503,Z289⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5421 u42 42),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R Z2187 u110 110),(R Z6008 u68 68),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3519,(R (R Z6775 u68 68) u108 108),Z3519,Z3519⟩⟩,⟨⟨(R Z517 u43 43),(R Z4797 u90 90),Z7715,(R Z517 u43 43)⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5531 u127 127),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2611,(R Z6224 u75 75),Z2611,Z2611⟩,⟨Z3783,Z6892,Z3783,Z3783⟩⟩,⟨⟨Z790,(R Z4899 u117 117),Z790,Z790⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5655 u38 38) u45 45),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u57 Z2939 57),Z6426,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4200,Z7061,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4407 u117 117),Z7294,(R u65 Z25 65)⟩,⟨Z1088,(R (R Z5336 u90 90) u117 117),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R (R Z5827 u45 45) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3327,Z6664,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4647 u45 45) u127 127),(R Z7550 u52 52),(R u71 Z324 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5443 u38 38),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2334,Z6048,Z2334,Z2334⟩,⟨Z3575,(R Z6801 u68 68),Z3575,Z3575⟩⟩,⟨⟨(R Z572 u28 28),(R Z4819 u48 48),(R (R Z7755 u28 28) u108 108),(R Z572 u28 28)⟩,⟨Z1591,(R (R Z5568 u48 48) u117 117),Z1591,Z1591⟩,⟨Z2656,Z6284,Z2656,Z2656⟩,⟨Z3832,Z6919,Z3832,Z3832⟩⟩,⟨⟨(R u1 Z828 1),Z5209,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1761,(R Z5682 u45 45),Z1761,Z1761⟩,⟨(R u121 Z2959 121),Z6476,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z4246,Z7084,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4466 u127 127),(R Z7366 u108 108),(R u1 Z42 1)⟩,⟨Z1116,(R (R Z5362 u90 90) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2023 71),(R Z5856 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3382,(R Z6715 u68 68),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z344 7),Z4687,Z7611,(R u7 Z344 7)⟩,⟨(R Z1390 u75 75),(R (R Z5469 u42 42) u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2489,Z6112,Z2489,Z2489⟩,⟨Z3618,(R Z6832 u68 68),Z3618,Z3618⟩⟩,⟨⟨(R u14 Z653 14),Z4844,(R Z7808 u108 108),(R u14 Z653 14)⟩,⟨Z1640,(R Z5597 u127 127),Z1640,Z1640⟩,⟨(R (R Z2715 u84 84) u120 120),Z6340,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3882,(R Z6942 u108 108),Z3882,Z3882⟩⟩,⟨⟨(R u20 Z877 20),(R Z5243 u117 117),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1818,(R (R (R Z5713 u38 38) u42 42) u117 117),Z1818,Z1818⟩,⟨(R u121 Z3046 121),(R Z6518 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R (R Z4284 u45 45) u90 90),(R Z7131 u28 28),(R (R Z4284 u45 45) u90 90),(R (R Z4284 u45 45) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4524 u38 38) u45 45),(R Z7440 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5393 u45 45) u90 90) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2081 u120 120),(R Z5972 u68 68),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3452,(R Z6740 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z430 65),Z4771,(R Z7656 u108 108),(R u65 Z430 65)⟩,⟨Z1461,(R Z5502 u127 127),Z1461,Z1461⟩,⟨(R u121 Z2548 121),(R Z6172 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,(R (R Z6867 u52 52) u68 68),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4876 u45 45) u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R (R Z5628 u45 45) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2831 56),Z6382,(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨(R Z4012 u42 42),(R Z7037 u75 75),(R Z4012 u42 42),(R Z4012 u42 42)⟩⟩,⟨⟨(R u20 Z922 20),(R Z5275 u42 42),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1867 u68 68),(R Z5745 u38 38),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z3121 u108 108),(R (R Z6562 u28 28) u52 52),(R Z3121 u108 108),(R Z3121 u108 108)⟩,⟨(R (R Z4311 u90 90) u127 127),(R Z7173 u75 75),(R (R Z4311 u90 90) u127 127),(R (R Z4311 u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4366 u127 127),(R (R Z7244 u75 75) u108 108),(R u1 Z12 1)⟩,⟨Z1044,(R (R Z5316 u38 38) u90 90),Z1044,Z1044⟩,⟨Z1962,(R (R Z5782 u42 42) u127 127),Z1962,Z1962⟩,⟨(R u126 Z3302 126),Z6632,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z296,(R (R Z4586 u42 42) u127 127),(R Z7512 u28 28),Z296⟩,⟨(R u57 Z1242 57),Z5429,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z6016 u68 68) u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3527,(R Z6782 u68 68),Z3527,Z3527⟩⟩,⟨⟨Z547,Z4801,(R Z7721 u52 52),Z547⟩,⟨Z1560,(R (R Z5544 u42 42) u48 48),Z1560,Z1560⟩,⟨(R Z2634 u52 52),Z6236,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3789,Z6896,Z3789,Z3789⟩⟩,⟨⟨Z803,(R Z5194 u90 90),Z803,Z803⟩,⟨Z1744,(R (R Z5659 u38 38) u117 117),Z1744,Z1744⟩,⟨(R u57 Z2947 57),(R Z6434 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4216 u42 42),Z7069,(R Z4216 u42 42),(R Z4216 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4419 u127 127),Z7300,(R u65 Z29 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5341 u38 38) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),(R (R Z5833 u45 45) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3337,(R Z6682 u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z331 71),(R Z4654 u48 48),(R (R Z7562 u52 52) u108 108),(R u71 Z331 71)⟩,⟨Z1353,Z5448,Z1353,Z1353⟩,⟨(R Z2346 u110 110),Z6058,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3594,(R Z6807 u68 68),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z597 u68 68) u75 75) u108 108),(R Z4825 u127 127),(R (R (R Z7764 u28 28) u52 52) u108 108),(R (R (R Z597 u68 68) u75 75) u108 108)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5575,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2660,Z6296,Z2660,Z2660⟩,⟨Z3858,Z6924,Z3858,Z3858⟩⟩,⟨⟨(R u65 Z847 65),Z5216,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z5687 u48 48),Z1765,Z1765⟩,⟨(R u121 Z2963 121),Z6492,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4254 u90 90),Z7094,(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4473 u42 42),(R Z7388 u108 108),(R u65 Z67 65)⟩,⟨Z1123,(R (R Z5367 u38 38) u90 90),Z1123,Z1123⟩,⟨(R u56 Z2049 56),(R Z5864 u117 117),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3388,(R Z6719 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z368 71),(R Z4695 u117 117),(R Z7616 u52 52),(R u71 Z368 71)⟩,⟨Z1426,(R Z5482 u45 45),Z1426,Z1426⟩,⟨(R Z2504 u110 110),Z6124,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3633,(R Z6838 u68 68),Z3633,Z3633⟩⟩,⟨⟨(R u46 (R u14 Z659 14) 46),(R (R Z4849 u38 38) u42 42),(R Z7832 u52 52),(R u46 (R u14 Z659 14) 46)⟩,⟨Z1646,(R Z5603 u38 38),Z1646,Z1646⟩,⟨(R (R Z2740 u54 54) u61 61),Z6352,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3907,(R Z6967 u108 108),Z3907,Z3907⟩⟩,⟨⟨Z882,(R Z5254 u117 117),Z882,Z882⟩,⟨Z1823,(R (R Z5726 u38 38) u45 45),Z1823,Z1823⟩,⟨(R u121 Z3059 121),(R Z6528 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4288 u48 48) u90 90),(R Z7141 u108 108),(R (R Z4288 u48 48) u90 90),(R (R Z4288 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨Z163,(R Z4535 u38 38),(R Z7470 u108 108),Z163⟩,⟨Z1182,(R (R Z5398 u48 48) u90 90),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5980 u68 68),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3471,(R (R Z6744 u68 68) u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u14 Z446 14),Z4778,(R Z7682 u108 108),(R u14 Z446 14)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5509,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6184 u75 75),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3729,(R (R Z6876 u52 52) u68 68),Z3729,Z3729⟩⟩,⟨⟨(R u7 Z723 7),(R Z4881 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5633 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2837,(R Z6394 u52 52),Z2837,Z2837⟩,⟨Z4026,(R Z7041 u75 75),Z4026,Z4026⟩⟩,⟨⟨Z958,(R Z5287 u45 45),Z958,Z958⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R (R Z5761 u42 42) u45 45) u48 48),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u126 Z3195 126),Z6576,(R u126 Z3195 126),(R u126 Z3195 126)⟩,⟨Z4318,(R Z7191 u75 75),Z4318,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4384 u42 42),(R (R Z7261 u75 75) u108 108),(R u1 Z16 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5321 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z1972 u110 110),(R (R Z5817 u45 45) u48 48),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3317,(R Z6640 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4624 u45 45) u48 48),Z7517,(R u7 Z306 7)⟩,⟨(R u121 Z1274 121),(R Z5433 u42 42),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R Z6024 u52 52) u68 68),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨Z3534,(R Z6793 u68 68),Z3534,Z3534⟩⟩,⟨⟨Z553,Z4807,(R (R Z7728 u52 52) u108 108),Z553⟩,⟨Z1572,(R (R Z5559 u45 45) u48 48),Z1572,Z1572⟩,⟨Z2642,Z6252,Z2642,Z2642⟩,⟨Z3806,Z6900,Z3806,Z3806⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z5198 u42 42) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1752,(R (R Z5665 u42 42) u48 48),Z1752,Z1752⟩,⟨(R u121 Z2951 121),Z6448,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4229,Z7073,Z4229,Z4229⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4431 u42 42),Z7309,(R u65 Z33 65)⟩,⟨Z1105,(R Z5346 u90 90),Z1105,Z1105⟩,⟨(R u71 Z2010 71),(R (R Z5839 u48 48) u117 117),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3353,(R (R Z6694 u52 52) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z336 7),(R Z4666 u48 48),(R Z7584 u108 108),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R (R Z5456 u38 38) u45 45),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2427 u43 43) u45 45),Z6072,(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,⟨Z3610,(R Z6813 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u14 Z605 14),(R Z4830 u45 45),(R Z7780 u52 52),(R u14 Z605 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5582 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2664,Z6308,Z2664,Z2664⟩,⟨Z3862,(R Z6930 u52 52),Z3862,Z3862⟩⟩,⟨⟨(R u65 Z854 65),Z5223,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1790 u43 43),(R (R Z5692 u48 48) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6500,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4263 u90 90),Z7102,(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4486 u48 48),Z7398,(R u65 Z71 65)⟩,⟨Z1127,(R (R Z5376 u42 42) u90 90),Z1127,Z1127⟩,⟨Z2061,(R Z5954 u68 68),Z2061,Z2061⟩,⟨Z3424,(R (R Z6731 u68 68) u75 75),Z3424,Z3424⟩⟩,⟨⟨Z387,(R Z4707 u127 127),(R Z7627 u108 108),Z387⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5487 u45 45) u127 127),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),Z6140,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3645,Z3645⟩⟩,⟨⟨(R u46 (R u14 Z667 14) 46),(R Z4857 u38 38),(R Z7843 u108 108),(R u46 (R u14 Z667 14) 46)⟩,⟨Z1652,(R Z5611 u42 42),Z1652,Z1652⟩,⟨(R u126 Z2815 126),Z6360,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3990,(R Z6988 u108 108),Z3990,Z3990⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5260 u38 38) u45 45),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1831,(R (R (R Z5731 u38 38) u45 45) u127 127),Z1831,Z1831⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6536 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4292 u90 90),Z7153,(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4551 u38 38) u127 127),Z7489,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z5403 u90 90),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5992 u28 28) u68 68),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3501,(R (R Z6750 u68 68) u75 75),Z3501,Z3501⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4786 u90 90),(R (R Z7695 u28 28) u52 52),(R (R Z487 u78 78) u90 90)⟩,⟨Z1495,(R Z5514 u48 48),Z1495,Z1495⟩,⟨Z2589,(R (R Z6196 u28 28) u75 75),Z2589,Z2589⟩,⟨Z3754,(R Z6884 u75 75),Z3754,Z3754⟩⟩,⟨⟨(R u71 Z740 71),(R Z4887 u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),Z6406,(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4046 u127 127),(R (R Z7049 u75 75) u108 108),(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5292 u48 48),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1898,(R (R Z5766 u42 42) u45 45),Z1898,Z1898⟩,⟨(R u126 Z3201 126),(R Z6588 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩,⟨(R Z4330 u42 42),(R (R Z7200 u52 52) u75 75),(R Z4330 u42 42),(R Z4330 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4397,(R (R Z7279 u75 75) u108 108),(R u65 Z21 65)⟩,⟨Z1076,(R Z5328 u90 90),Z1076,Z1076⟩,⟨Z1977,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1977,Z1977⟩,⟨Z3321,Z6650,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4636 u45 45) u117 117),Z7533,(R u71 Z318 71)⟩,⟨(R u121 Z1280 121),Z5438,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2265 u42 42) u43 43) u48 48),Z6032,(R (R (R Z2265 u42 42) u43 43) u48 48),(R (R (R Z2265 u42 42) u43 43) u48 48)⟩,⟨Z3568,(R Z6797 u68 68),Z3568,Z3568⟩⟩,⟨⟨Z561,Z4814,(R (R Z7744 u28 28) u108 108),Z561⟩,⟨Z1579,(R Z5564 u45 45),Z1579,Z1579⟩,⟨Z2647,Z6268,Z2647,Z2647⟩,⟨Z3827,(R Z6905 u75 75),Z3827,Z3827⟩⟩,⟨⟨(R u1 Z814 1),(R Z5203 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z5670 u42 42),Z1757,Z1757⟩,⟨(R u121 Z2955 121),Z6460,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4235,(R Z7078 u108 108),Z4235,Z4235⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4446,(R Z7339 u108 108),(R u1 Z37 1)⟩,⟨Z1110,(R (R Z5352 u38 38) u90 90),Z1110,Z1110⟩,⟨(R u71 Z2018 71),(R Z5845 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3373,Z6708,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4671 u48 48) u127 127),(R (R Z7595 u28 28) u52 52),(R u7 Z340 7)⟩,⟨Z1372,(R (R Z5465 u42 42) u45 45),Z1372,Z1372⟩,⟨(R u107 Z2434 107),Z6098,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3614,(R Z6818 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R Z647 u78 78),(R Z4834 u117 117),(R Z7796 u52 52),(R Z647 u78 78)⟩,⟨Z1634,(R Z5588 u42 42),Z1634,Z1634⟩,⟨Z2700,Z6324,Z2700,Z2700⟩,⟨Z3868,Z6937,Z3868,Z3868⟩⟩,⟨⟨(R u20 Z868 20),(R Z5237 u42 42),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u107 Z1799 107),(R (R (R Z5709 u38 38) u42 42) u45 45),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u57 Z3022 57),Z6510,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4271 u38 38) u90 90),(R Z7114 u108 108),(R (R Z4271 u38 38) u90 90),(R (R Z4271 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4498 u117 117),Z7412,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5381 u42 42) u90 90) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,(R (R Z5962 u68 68) u75 75),Z2074,Z2074⟩,⟨Z3430,(R Z6735 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z410,(R (R Z4720 u117 117) u127 127),(R Z7639 u108 108),Z410⟩,⟨(R Z1445 u84 84),(R Z5495 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u121 Z2535 121),(R Z6156 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3663,(R Z6858 u68 68),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z707 7),(R Z4863 u42 42),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,(R (R Z5616 u42 42) u127 127),Z1656,Z1656⟩,⟨(R u56 Z2826 56),Z6370,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z4002,(R Z7023 u108 108),Z4002,Z4002⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5269 u42 42) u45 45),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1847,(R (R (R Z5737 u38 38) u48 48) u127 127),Z1847,Z1847⟩,⟨Z3115,(R Z6548 u28 28),Z3115,Z3115⟩,⟨(R Z4306 u90 90),(R Z7167 u108 108),(R Z4306 u90 90),(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4564 u42 42) u48 48),Z7494,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1222,(R (R Z5413 u90 90) u117 117),Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z6000 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3510,(R (R Z6755 u68 68) u75 75),Z3510,Z3510⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4792 u48 48) u90 90),Z7707,(R (R Z492 u78 78) u90 90)⟩,⟨Z1499,(R Z5521 u38 38),Z1499,Z1499⟩,⟨Z2602,(R Z6212 u75 75),Z2602,Z2602⟩,⟨Z3775,Z6888,Z3775,Z3775⟩⟩,⟨⟨(R Z754 u75 75),Z4892,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u65 Z1704 65),(R Z5648 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u56 Z2888 56),Z6418,(R u56 Z2888 56),(R u56 Z2888 56)⟩,⟨Z4194,Z7057,Z4194,Z4194⟩⟩,⟨⟨(R u20 Z976 20),Z5301,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z1920 u117 117),(R (R (R Z5770 u42 42) u48 48) u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3208 126),Z6600,(R u126 Z3208 126),(R u126 Z3208 126)⟩,⟨(R Z4342 u48 48),(R Z7216 u75 75),(R Z4342 u48 48),(R Z4342 u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4356 u117 117),(R (R Z7238 u28 28) u75 75),(R u1 Z5 1)⟩,⟨Z1023,(R Z5312 u127 127),Z1023,Z1023⟩,⟨Z1954,(R (R Z5778 u42 42) u127 127),Z1954,Z1954⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6622 u52 52),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z292,(R (R Z4576 u42 42) u117 117),Z7505,Z292⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5423 u45 45),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6010 u68 68),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3521,(R (R Z6777 u52 52) u68 68),Z3521,Z3521⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4798 u90 90) u127 127),(R Z7716 u52 52),(R Z518 u43 43)⟩,⟨Z1553,(R (R Z5534 u38 38) u45 45),Z1553,Z1553⟩,⟨Z2612,(R (R Z6226 u52 52) u75 75),Z2612,Z2612⟩,⟨Z3784,Z6893,Z3784,Z3784⟩⟩,⟨⟨Z791,(R (R Z4900 u117 117) u127 127),Z791,Z791⟩,⟨(R Z1735 u38 38),(R (R Z5656 u38 38) u48 48),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u57 Z2941 57),Z6428,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4203,Z7062,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4408 u117 117),Z7295,(R u65 Z26 65)⟩,⟨(R Z1097 u30 30),(R Z5338 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1990 7),(R (R Z5828 u45 45) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3328,(R Z6668 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4648 u45 45) u127 127),(R Z7553 u108 108),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5444 u42 42),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2336,Z6050,Z2336,Z2336⟩,⟨Z3589,(R (R Z6802 u68 68) u108 108),Z3589,Z3589⟩⟩,⟨⟨Z584,Z4820,(R (R Z7759 u28 28) u108 108),Z584⟩,⟨(R Z1600 u87 87),(R Z5570 u48 48),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨Z2657,(R Z6288 u52 52),Z2657,Z2657⟩,⟨Z3833,Z6920,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z840 65),Z5210,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1762,(R (R Z5683 u45 45) u117 117),Z1762,Z1762⟩,⟨(R u121 Z2960 121),(R Z6480 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z4247,(R Z7085 u28 28),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4467 u127 127),Z7367,(R u1 Z43 1)⟩,⟨Z1118,(R (R (R Z5363 u38 38) u42 42) u90 90),Z1118,Z1118⟩,⟨Z2024,(R Z5858 u117 117),Z2024,Z2024⟩,⟨Z3384,(R Z6716 u68 68),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z362 71),Z4688,Z7613,(R u71 Z362 71)⟩,⟨(R Z1391 u75 75),(R Z5471 u42 42),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6114,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3619,(R Z6834 u68 68),Z3619,Z3619⟩⟩,⟨⟨(R u14 Z654 14),(R Z4845 u117 117),(R Z7823 u108 108),(R u14 Z654 14)⟩,⟨Z1641,(R (R Z5598 u38 38) u42 42),Z1641,Z1641⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6342 u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3883,Z6948,Z3883,Z3883⟩⟩,⟨⟨(R u20 Z878 20),Z5245,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1819,(R (R Z5715 u38 38) u42 42),Z1819,Z1819⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6520 u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,⟨(R (R Z4285 u48 48) u90 90),(R Z7132 u28 28),(R (R Z4285 u48 48) u90 90),(R (R Z4285 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4529 u38 38),(R Z7442 u52 52),(R u20 Z155 20)⟩,⟨(R u7 Z1146 7),(R (R Z5395 u45 45) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2082 u120 120),(R Z5974 u68 68),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3456,(R Z6741 u68 68),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z431 65),Z4772,Z7659,(R u65 Z431 65)⟩,⟨Z1464,(R Z5504 u117 117),Z1464,Z1464⟩,⟨(R Z2556 u117 117),(R Z6176 u75 75),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3696,(R (R Z6870 u68 68) u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z719 7),(R Z4877 u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z5630 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2833 56),Z6384,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨(R Z4020 u45 45),(R Z7038 u75 75),(R Z4020 u45 45),(R Z4020 u45 45)⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5276 u42 42) u127 127),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5748 u38 38) u117 117),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R Z3123 u108 108),(R (R Z6564 u28 28) u52 52),(R Z3123 u108 108),(R Z3123 u108 108)⟩,⟨Z4314,(R Z7179 u75 75),Z4314,Z4314⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4367 u127 127),(R (R Z7246 u52 52) u75 75),(R u1 Z13 1)⟩,⟨Z1046,(R (R Z5317 u42 42) u90 90),Z1046,Z1046⟩,⟨Z1963,(R (R Z5784 u42 42) u117 117),Z1963,Z1963⟩,⟨(R u126 Z3303 126),Z6634,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4587 u42 42) u127 127),Z7513,(R Z297 u78 78)⟩,⟨(R u57 Z1244 57),(R Z5430 u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z6018 u68 68),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨Z3528,(R (R Z6783 u28 28) u68 68),Z3528,Z3528⟩⟩,⟨⟨Z548,(R Z4802 u38 38),(R Z7723 u108 108),Z548⟩,⟨Z1566,(R (R Z5547 u42 42) u117 117),Z1566,Z1566⟩,⟨(R Z2635 u52 52),Z6240,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3801,(R Z6897 u108 108),Z3801,Z3801⟩⟩,⟨⟨Z804,(R Z5195 u90 90),Z804,Z804⟩,⟨Z1746,(R Z5661 u38 38),Z1746,Z1746⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6436 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4224 u45 45),Z7070,(R Z4224 u45 45),(R Z4224 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4422,Z7301,(R u65 Z30 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5342 u42 42) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),(R (R (R Z5834 u45 45) u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3341,Z6686,Z3341,Z3341⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4655 u48 48),(R Z7566 u52 52),(R (R u71 Z333 71) u87 87)⟩,⟨Z1358,(R Z5450 u117 117),Z1358,Z1358⟩,⟨Z2401,Z6060,Z2401,Z2401⟩,⟨Z3596,(R (R Z6808 u28 28) u68 68),Z3596,Z3596⟩⟩,⟨⟨(R (R Z598 u68 68) u108 108),Z4826,(R (R Z7768 u28 28) u52 52),(R (R Z598 u68 68) u108 108)⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5576 u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2661,Z6300,Z2661,Z2661⟩,⟨Z3859,Z6925,Z3859,Z3859⟩⟩,⟨⟨(R u65 Z849 65),(R Z5218 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1787 u43 43),(R Z5688 u48 48),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u121 Z2964 121),(R Z6494 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4255 u90 90),Z7096,(R Z4255 u90 90),(R Z4255 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4474 u42 42),(R Z7392 u108 108),(R u65 Z68 65)⟩,⟨Z1124,(R (R (R Z5372 u38 38) u90 90) u127 127),Z1124,Z1124⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5865 u117 117) u127 127),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3390,(R Z6720 u68 68),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z369 71),Z4702,(R Z7619 u108 108),(R u71 Z369 71)⟩,⟨Z1427,(R Z5483 u45 45),Z1427,Z1427⟩,⟨(R (R Z2506 u108 108) u110 110),Z6126,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3635,(R (R Z6841 u28 28) u68 68),Z3635,Z3635⟩⟩,⟨⟨(R u46 (R u14 Z661 14) 46),(R (R Z4851 u38 38) u45 45),(R Z7833 u108 108),(R u46 (R u14 Z661 14) 46)⟩,⟨Z1649,(R (R Z5604 u38 38) u117 117),Z1649,Z1649⟩,⟨(R (R Z2741 u54 54) u61 61),Z6354,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3982,(R Z6969 u52 52),Z3982,Z3982⟩⟩,⟨⟨Z884,Z5256,Z884,Z884⟩,⟨Z1825,(R (R Z5727 u38 38) u45 45),Z1825,Z1825⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6530,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩,⟨(R Z4289 u90 90),Z7145,(R Z4289 u90 90),(R Z4289 u90 90)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4539 u38 38) u117 117),(R Z7475 u108 108),Z194⟩,⟨(R u20 Z1187 20),(R (R (R Z5399 u48 48) u90 90) u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u121 Z2115 121),(R Z5984 u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3472,(R Z6745 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u14 Z452 14),Z4782,(R Z7684 u108 108),(R u14 Z452 14)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5510 u38 38),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6188 u75 75),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3730,(R (R Z6878 u68 68) u108 108),Z3730,Z3730⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4882 u45 45) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R Z5634 u48 48) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2839,Z6398,Z2839,Z2839⟩,⟨Z4030,(R Z7042 u75 75),Z4030,Z4030⟩⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5288 u45 45) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z1894 u38 38),(R (R Z5762 u42 42) u45 45),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z3197 126),Z6580,(R u126 Z3197 126),(R u126 Z3197 126)⟩,⟨Z4319,(R (R Z7192 u28 28) u75 75),Z4319,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4390 u45 45),(R Z7262 u75 75),(R u1 Z18 1)⟩,⟨(R (R Z1073 u87 87) u117 117),(R (R Z5323 u90 90) u117 117),(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,⟨(R Z1974 u110 110),(R (R Z5818 u45 45) u48 48),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3318,Z6644,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z315 7),(R Z4628 u45 45),(R Z7518 u108 108),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z5435 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6026 u68 68),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3563,(R Z6794 u68 68),Z3563,Z3563⟩⟩,⟨⟨Z555,(R Z4809 u117 117),(R (R Z7737 u28 28) u108 108),Z555⟩,⟨Z1574,(R Z5560 u45 45),Z1574,Z1574⟩,⟨Z2643,(R Z6256 u28 28),Z2643,Z2643⟩,⟨Z3809,(R Z6901 u75 75),Z3809,Z3809⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z5200 u45 45) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1753,(R Z5666 u42 42),Z1753,Z1753⟩,⟨(R u121 Z2952 121),Z6450,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4230,Z7074,Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4432 u42 42),(R Z7316 u108 108),(R u65 Z34 65)⟩,⟨Z1106,(R Z5347 u90 90),Z1106,Z1106⟩,⟨(R u71 Z2012 71),(R Z5841 u48 48),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3355,(R Z6698 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z337 7),(R Z4667 u48 48),(R Z7586 u52 52),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),(R (R Z5457 u38 38) u48 48),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2428 107),Z6076,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3611,(R (R Z6814 u68 68) u108 108),Z3611,Z3611⟩⟩,⟨⟨(R Z625 u45 45),(R Z4831 u48 48),(R Z7783 u108 108),(R Z625 u45 45)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5583 u117 117) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z6312 u28 28),Z2665,Z2665⟩,⟨Z3863,Z6932,Z3863,Z3863⟩⟩,⟨⟨(R u65 Z856 65),(R Z5231 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1791 u43 43),(R Z5698 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z3018,Z6502,Z3018,Z3018⟩,⟨(R Z4266 u90 90),(R Z7103 u108 108),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4488 u48 48),Z7400,(R Z87 u68 68)⟩,⟨Z1128,(R (R Z5377 u42 42) u90 90),Z1128,Z1128⟩,⟨Z2067,(R Z5956 u68 68),Z2067,Z2067⟩,⟨Z3425,(R Z6732 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z389 1),(R Z4715 u117 117),(R (R Z7628 u52 52) u108 108),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5488 u48 48),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2515 57),Z6144,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3647,(R (R Z6852 u68 68) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u46 (R u14 Z670 14) 46),(R (R Z4860 u42 42) u45 45),(R (R Z7844 u52 52) u108 108),(R u46 (R u14 Z670 14) 46)⟩,⟨Z1653,(R Z5612 u42 42),Z1653,Z1653⟩,⟨(R u126 Z2816 126),(R Z6362 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3994,(R Z6990 u52 52),Z3994,Z3994⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5261 u38 38) u48 48),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1833,(R (R Z5732 u38 38) u48 48),Z1833,Z1833⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6538 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨(R Z4294 u90 90),(R Z7154 u108 108),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4557 u42 42) u45 45),Z7490,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u56 Z1197 56),(R Z5406 u90 90),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5994 u68 68),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3503,(R (R Z6751 u68 68) u75 75),Z3503,Z3503⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4788 u38 38) u90 90),(R Z7696 u28 28),(R (R Z489 u78 78) u90 90)⟩,⟨Z1496,(R Z5517 u117 117),Z1496,Z1496⟩,⟨Z2596,(R Z6200 u75 75),Z2596,Z2596⟩,⟨Z3756,Z6885,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4888 u48 48) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z5639 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6408,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,⟨(R Z4189 u90 90),Z7054,(R Z4189 u90 90),(R Z4189 u90 90)⟩⟩,⟨⟨(R Z969 u87 87),(R Z5296 u48 48),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1899,(R (R (R Z5767 u42 42) u45 45) u127 127),Z1899,Z1899⟩,⟨(R u126 Z3203 126),Z6592,(R u126 Z3203 126),(R u126 Z3203 126)⟩,⟨(R Z4332 u42 42),(R Z7203 u75 75),(R Z4332 u42 42),(R Z4332 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4400,(R (R (R Z7288 u52 52) u75 75) u108 108),(R u65 Z22 65)⟩,⟨Z1077,(R (R Z5330 u42 42) u90 90),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z5823 u45 45),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3322,Z6652,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z319 71),(R Z4643 u45 45),(R Z7535 u108 108),(R u71 Z319 71)⟩,⟨(R Z1282 u90 90),(R Z5439 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2267 u43 43) u48 48),(R Z6036 u75 75),(R (R Z2267 u43 43) u48 48),(R (R Z2267 u43 43) u48 48)⟩,⟨Z3569,(R Z6798 u68 68),Z3569,Z3569⟩⟩,⟨⟨Z564,(R Z4815 u38 38),(R (R Z7750 u28 28) u108 108),Z564⟩,⟨Z1580,(R (R Z5565 u45 45) u127 127),Z1580,Z1580⟩,⟨Z2649,Z6272,Z2649,Z2649⟩,⟨Z3828,(R Z6906 u75 75),Z3828,Z3828⟩⟩,⟨⟨(R u1 Z817 1),(R Z5206 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R (R Z5671 u42 42) u127 127),Z1758,Z1758⟩,⟨(R u121 Z2956 121),Z6464,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4239 u117 117),Z7081,(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4450,(R Z7349 u108 108),(R u1 Z38 1)⟩,⟨Z1113,(R (R Z5353 u42 42) u90 90),Z1113,Z1113⟩,⟨(R u71 Z2019 71),(R (R Z5848 u48 48) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3375,(R Z6710 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z341 7),Z4675,Z7605,(R u7 Z341 7)⟩,⟨Z1376,(R (R Z5466 u42 42) u48 48),Z1376,Z1376⟩,⟨(R u107 Z2438 107),Z6100,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3615,(R (R Z6825 u68 68) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R Z649 u78 78),Z4836,Z7798,(R Z649 u78 78)⟩,⟨Z1637,(R Z5590 u45 45),Z1637,Z1637⟩,⟨Z2706,Z6328,Z2706,Z2706⟩,⟨Z3875,Z6938,Z3875,Z3875⟩⟩,⟨⟨Z873,(R Z5239 u45 45),Z873,Z873⟩,⟨(R u107 Z1805 107),(R (R (R Z5710 u38 38) u42 42) u48 48),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z3029 57),Z6512,(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R (R Z4272 u38 38) u90 90),(R Z7118 u28 28),(R (R Z4272 u38 38) u90 90),(R (R Z4272 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4506,(R Z7419 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5390 u45 45) u48 48) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2077 u120 120),(R (R Z5964 u68 68) u75 75),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3437,(R Z6737 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z418 65),(R Z4730 u127 127),(R Z7641 u52 52),(R u65 Z418 65)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5497,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R Z6162 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3665,(R (R Z6859 u68 68) u108 108),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4864 u42 42) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1657,(R (R Z5625 u45 45) u48 48),Z1657,Z1657⟩,⟨(R u56 Z2827 56),Z6374,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z4003,(R Z7031 u108 108),Z4003,Z4003⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5270 u42 42) u48 48),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1850,(R (R Z5739 u38 38) u117 117),Z1850,Z1850⟩,⟨(R Z3118 u108 108),(R Z6550 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩,⟨(R Z4307 u90 90),(R (R Z7168 u52 52) u108 108),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4568 u42 42),Z7496,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2171,(R Z6002 u68 68),Z2171,Z2171⟩,⟨Z3512,(R (R (R Z6760 u68 68) u75 75) u108 108),Z3512,Z3512⟩⟩,⟨⟨Z496,(R Z4793 u90 90),(R Z7708 u108 108),Z496⟩,⟨(R u126 Z1530 126),(R Z5522 u42 42),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2605,(R Z6214 u75 75),Z2605,Z2605⟩,⟨Z3776,Z6889,Z3776,Z3776⟩⟩,⟨⟨Z758,(R Z4893 u127 127),Z758,Z758⟩,⟨Z1706,(R (R Z5649 u117 117) u127 127),Z1706,Z1706⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z6420,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,⟨Z4195,(R Z7058 u28 28),Z4195,Z4195⟩⟩,⟨⟨(R u20 Z982 20),(R Z5302 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1921 u117 117),(R (R Z5772 u42 42) u48 48),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6602,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,⟨(R Z4344 u48 48),(R (R Z7223 u75 75) u108 108),(R Z4344 u48 48),(R Z4344 u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4362,(R Z7240 u75 75),(R u1 Z6 1)⟩,⟨Z1032,(R Z5314 u90 90),Z1032,Z1032⟩,⟨Z1956,(R (R Z5779 u42 42) u117 117),Z1956,Z1956⟩,⟨(R (R Z3234 u61 61) u64 64),Z6626,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4582 u42 42),(R Z7508 u108 108),(R Z294 u78 78)⟩,⟨Z1235,(R Z5424 u48 48),Z1235,Z1235⟩,⟨(R u107 Z2226 107),(R Z6012 u68 68),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3522,(R Z6779 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R Z519 u43 43),Z4799,Z7717,(R Z519 u43 43)⟩,⟨Z1554,(R (R Z5535 u38 38) u48 48),Z1554,Z1554⟩,⟨Z2613,(R (R Z6228 u52 52) u75 75),Z2613,Z2613⟩,⟨Z3786,Z6894,Z3786,Z3786⟩⟩,⟨⟨Z794,(R Z4903 u127 127),Z794,Z794⟩,⟨Z1740,(R Z5657 u38 38),Z1740,Z1740⟩,⟨(R u57 Z2945 57),Z6430,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4206,(R Z7064 u108 108),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4415,Z7298,(R u65 Z27 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5339 u90 90) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5830 u45 45),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3333,Z6672,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z327 71),(R Z4649 u48 48),(R Z7559 u52 52),(R u71 Z327 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5446 u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u110 110),Z6052,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3591,(R (R Z6804 u52 52) u68 68),Z3591,Z3591⟩⟩,⟨⟨(R (R (R Z594 u68 68) u75 75) u108 108),(R Z4822 u117 117),(R (R Z7761 u28 28) u52 52),(R (R (R Z594 u68 68) u75 75) u108 108)⟩,⟨(R (R Z1601 u87 87) u127 127),(R (R Z5571 u48 48) u127 127),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨Z2658,Z6292,Z2658,Z2658⟩,⟨Z3835,(R Z6922 u28 28),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z843 65),(R Z5212 u42 42),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R Z5685 u45 45),Z1763,Z1763⟩,⟨(R u121 Z2961 121),Z6484,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4248,Z7090,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4469 u38 38),(R Z7379 u108 108),(R u1 Z45 1)⟩,⟨Z1119,(R (R (R Z5365 u38 38) u45 45) u90 90),Z1119,Z1119⟩,⟨Z2030,(R (R Z5859 u117 117) u127 127),Z2030,Z2030⟩,⟨Z3385,(R Z6717 u68 68),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z363 71),(R Z4690 u127 127),(R Z7614 u108 108),(R u71 Z363 71)⟩,⟨(R Z1392 u75 75),(R (R Z5472 u42 42) u127 127),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6118,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3620,(R (R Z6835 u68 68) u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u46 (R u14 Z656 14) 46),Z4847,(R Z7825 u52 52),(R u46 (R u14 Z656 14) 46)⟩,⟨Z1643,(R (R Z5600 u38 38) u45 45),Z1643,Z1643⟩,⟨(R (R Z2718 u84 84) u120 120),Z6348,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3884,(R Z6955 u108 108),Z3884,Z3884⟩⟩,⟨⟨(R u20 Z879 20),(R Z5246 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1820,(R (R (R Z5716 u38 38) u42 42) u127 127),Z1820,Z1820⟩,⟨(R u121 Z3048 121),Z6524,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4286 u48 48) u90 90),(R (R Z7133 u28 28) u108 108),(R (R Z4286 u48 48) u90 90),(R (R Z4286 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4530 u38 38),(R (R Z7449 u28 28) u108 108),(R u20 Z160 20)⟩,⟨(R u7 Z1148 7),(R (R (R Z5396 u45 45) u90 90) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z5976 u68 68),Z2083,Z2083⟩,⟨Z3458,(R Z6742 u68 68),Z3458,Z3458⟩⟩,⟨⟨(R Z436 u75 75),(R Z4774 u42 42),(R Z7674 u108 108),(R Z436 u75 75)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5505 u117 117) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2560,(R Z6178 u75 75),Z2560,Z2560⟩,⟨Z3706,(R (R Z6872 u52 52) u68 68),Z3706,Z3706⟩⟩,⟨⟨(R u7 Z720 7),(R Z4878 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1668 1),(R (R Z5631 u45 45) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u56 Z2834 56),(R Z6386 u108 108),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨(R Z4022 u48 48),(R Z7039 u75 75),(R Z4022 u48 48),(R Z4022 u48 48)⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5285 u45 45) u48 48),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R (R Z5749 u38 38) u117 117) u127 127),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4315,(R (R Z7184 u75 75) u108 108),Z4315,Z4315⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4371,(R Z7247 u75 75),(R u1 Z14 1)⟩,⟨Z1049,(R (R Z5319 u45 45) u90 90),Z1049,Z1049⟩,⟨Z1969,(R (R (R Z5785 u42 42) u117 117) u127 127),Z1969,Z1969⟩,⟨(R u126 Z3306 126),Z6636,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4588 u42 42) u127 127),Z7514,(R Z298 u78 78)⟩,⟨(R u57 Z1245 57),Z5431,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6020 u68 68),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨Z3530,(R (R Z6789 u68 68) u108 108),Z3530,Z3530⟩⟩,⟨⟨Z550,(R Z4803 u42 42),(R Z7725 u52 52),Z550⟩,⟨Z1568,(R Z5549 u42 42),Z1568,Z1568⟩,⟨(R Z2637 u52 52),Z6244,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3803,Z6898,Z3803,Z3803⟩⟩,⟨⟨(R Z805 u78 78),(R Z5196 u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1749,(R (R Z5662 u38 38) u127 127),Z1749,Z1749⟩,⟨(R u121 Z2949 121),Z6440,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4226 u48 48),Z7071,(R Z4226 u48 48),(R Z4226 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4427 u38 38),(R Z7303 u108 108),(R u65 Z31 65)⟩,⟨Z1103,(R (R Z5344 u45 45) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R (R Z5837 u45 45) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3351,Z6688,Z3351,Z3351⟩⟩,⟨⟨Z334,(R (R Z4658 u48 48) u117 117),(R Z7578 u28 28),Z334⟩,⟨Z1360,(R Z5453 u127 127),Z1360,Z1360⟩,⟨(R (R (R Z2423 u43 43) u45 45) u48 48),(R Z6064 u28 28),(R (R (R Z2423 u43 43) u45 45) u48 48),(R (R (R Z2423 u43 43) u45 45) u48 48)⟩,⟨Z3606,(R Z6810 u68 68),Z3606,Z3606⟩⟩,⟨⟨Z599,(R Z4827 u38 38),(R Z7772 u108 108),Z599⟩,⟨Z1606,(R Z5577 u117 117),Z1606,Z1606⟩,⟨Z2662,Z6304,Z2662,Z2662⟩,⟨Z3860,Z6926,Z3860,Z3860⟩⟩,⟨⟨(R u65 Z851 65),(R Z5221 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R (R Z5689 u48 48) u117 117),Z1788,Z1788⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6496 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4259 u90 90),Z7099,(R Z4259 u90 90),(R Z4259 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4475 u42 42),(R (R Z7393 u52 52) u108 108),(R u65 Z69 65)⟩,⟨Z1125,(R (R (R Z5374 u42 42) u45 45) u90 90),Z1125,Z1125⟩,⟨Z2057,(R Z5868 u127 127),Z2057,Z2057⟩,⟨Z3408,(R (R Z6727 u68 68) u108 108),Z3408,Z3408⟩⟩,⟨⟨(R u71 Z370 71),Z4703,(R Z7623 u108 108),(R u71 Z370 71)⟩,⟨Z1430,(R (R Z5484 u45 45) u117 117),Z1430,Z1430⟩,⟨Z2507,Z6128,Z2507,Z2507⟩,⟨Z3642,(R (R Z6843 u28 28) u68 68),Z3642,Z3642⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4852 u38 38) u48 48),(R Z7837 u108 108),(R u14 Z663 14)⟩,⟨Z1650,(R (R Z5609 u42 42) u45 45),Z1650,Z1650⟩,⟨(R (R Z2743 u54 54) u61 61),Z6356,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3983,(R Z6978 u108 108),Z3983,Z3983⟩⟩,⟨⟨Z897,(R Z5257 u127 127),Z897,Z897⟩,⟨Z1827,(R (R (R Z5728 u38 38) u45 45) u117 117),Z1827,Z1827⟩,⟨Z3071,Z6532,Z3071,Z3071⟩,⟨(R Z4290 u90 90),Z7147,(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4546 u38 38),(R (R Z7484 u52 52) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R (R Z5401 u48 48) u90 90),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u121 Z2117 121),(R Z5986 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3475,(R Z6747 u68 68),Z3475,Z3475⟩⟩,⟨⟨Z470,(R Z4784 u90 90),(R Z7688 u28 28),Z470⟩,⟨Z1479,(R Z5511 u42 42),Z1479,Z1479⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6190 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3732,(R (R (R Z6879 u52 52) u68 68) u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z733 71),(R Z4883 u48 48),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R Z5636 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2842,Z6400,Z2842,Z2842⟩,⟨(R Z4034 u117 117),(R (R Z7043 u28 28) u75 75),(R Z4034 u117 117),(R Z4034 u117 117)⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R Z5290 u45 45),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R (R Z1895 u38 38) u45 45),(R (R Z5763 u42 42) u45 45),(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨(R u126 Z3199 126),Z6582,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨Z4322,(R Z7193 u75 75),Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4391 u45 45),(R (R Z7263 u52 52) u75 75),(R u65 Z19 65)⟩,⟨(R Z1074 u117 117),(R (R Z5326 u90 90) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1975 u110 110),(R (R (R Z5819 u45 45) u48 48) u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3319,(R Z6646 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z316 7),(R Z4630 u45 45),(R Z7520 u52 52),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R Z5436 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,(R Z6028 u68 68),Z2262,Z2262⟩,⟨Z3564,(R Z6795 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z557,(R Z4812 u127 127),(R (R Z7739 u28 28) u52 52),Z557⟩,⟨Z1577,(R Z5561 u45 45),Z1577,Z1577⟩,⟨Z2645,Z6260,Z2645,Z2645⟩,⟨Z3823,(R Z6902 u75 75),Z3823,Z3823⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z5201 u48 48) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1755,(R Z5667 u42 42),Z1755,Z1755⟩,⟨(R u121 Z2953 121),Z6452,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4231,Z7075,Z4231,Z4231⟩⟩⟩,⟨⟨⟨Z35,(R Z4439 u45 45),(R Z7318 u52 52),Z35⟩,⟨Z1108,(R (R Z5348 u90 90) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2013 71),(R (R Z5842 u48 48) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3359,(R Z6700 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z338 7),(R Z4668 u48 48),Z7587,(R u7 Z338 7)⟩,⟨Z1368,(R Z5458 u38 38),Z1368,Z1368⟩,⟨Z2429,Z6080,Z2429,Z2429⟩,⟨Z3612,(R (R Z6816 u52 52) u68 68),Z3612,Z3612⟩⟩,⟨⟨Z644,Z4832,(R Z7787 u108 108),Z644⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5586 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2694,Z6316,Z2694,Z2694⟩,⟨Z3864,Z6933,Z3864,Z3864⟩⟩,⟨⟨Z859,(R Z5234 u127 127),Z859,Z859⟩,⟨(R u107 Z1793 107),(R Z5701 u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u57 Z3019 57),Z6506,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R (R Z4269 u38 38) u90 90),Z7106,(R (R Z4269 u38 38) u90 90),(R (R Z4269 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨Z88,Z4490,(R Z7407 u108 108),Z88⟩,⟨(R u7 Z1132 7),(R (R (R Z5378 u42 42) u90 90) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,(R Z5958 u68 68),Z2069,Z2069⟩,⟨Z3427,(R Z6733 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z392 1),(R Z4716 u117 117),(R Z7629 u108 108),(R u1 Z392 1)⟩,⟨(R Z1443 u90 90),(R Z5492 u48 48),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u57 Z2516 57),Z6148,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3649,(R (R Z6854 u52 52) u68 68),Z3649,Z3649⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R (R Z4861 u42 42) u48 48),(R Z7850 u108 108),(R (R u14 Z673 14) u30 30)⟩,⟨Z1654,(R (R Z5613 u42 42) u117 117),Z1654,Z1654⟩,⟨(R u126 Z2818 126),(R Z6364 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3996,(R (R Z6997 u28 28) u108 108),Z3996,Z3996⟩⟩,⟨⟨(R Z913 u84 84),(R Z5262 u38 38),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1836,(R (R (R Z5734 u38 38) u48 48) u117 117),Z1836,Z1836⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6542 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4295 u90 90),Z7155,(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4558 u42 42) u45 45),(R Z7491 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5407 u90 90) u127 127),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5996 u68 68),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3505,(R (R Z6753 u68 68) u75 75),Z3505,Z3505⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4789 u42 42) u90 90),(R Z7703 u52 52),(R Z490 u90 90)⟩,⟨Z1497,Z5519,Z1497,Z1497⟩,⟨Z2598,(R Z6204 u75 75),Z2598,Z2598⟩,⟨Z3757,Z6886,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z746 71),Z4889,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z5641,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6412 u28 28),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,⟨(R Z4190 u90 90),Z7055,(R Z4190 u90 90),(R Z4190 u90 90)⟩⟩,⟨⟨(R u20 Z971 20),(R (R Z5297 u48 48) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1902,(R (R Z5768 u42 42) u48 48),Z1902,Z1902⟩,⟨(R u126 Z3204 126),(R Z6594 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩,⟨(R Z4338 u45 45),(R Z7204 u75 75),(R Z4338 u45 45),(R Z4338 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4403,(R (R Z7289 u75 75) u108 108),(R u65 Z23 65)⟩,⟨Z1079,(R (R Z5332 u45 45) u90 90),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R (R Z5824 u45 45) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3323,Z6656,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z320 71),(R Z4644 u45 45),Z7547,(R u71 Z320 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5441,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6040,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3570,(R Z6799 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R Z569 u28 28),(R Z4816 u42 42),(R Z7751 u28 28),(R Z569 u28 28)⟩,⟨Z1582,(R Z5566 u48 48),Z1582,Z1582⟩,⟨Z2651,Z6276,Z2651,Z2651⟩,⟨Z3829,(R (R Z6913 u75 75) u108 108),Z3829,Z3829⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5207 u90 90) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,(R (R Z5680 u45 45) u48 48),Z1759,Z1759⟩,⟨(R u121 Z2957 121),Z6468,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4240 u117 117),Z7082,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4455 u117 117),(R (R Z7358 u28 28) u108 108),(R u1 Z39 1)⟩,⟨Z1114,(R (R Z5356 u48 48) u90 90),Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R (R (R Z5849 u48 48) u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3376,(R Z6712 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z342 7),(R Z4679 u117 117),Z7607,(R u7 Z342 7)⟩,⟨(R Z1388 u75 75),(R Z5467 u42 42),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R Z2451 u127 127),(R Z6104 u75 75),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3616,(R (R Z6829 u28 28) u68 68),Z3616,Z3616⟩⟩,⟨⟨(R Z650 u78 78),(R Z4837 u127 127),(R Z7799 u108 108),(R Z650 u78 78)⟩,⟨Z1638,(R Z5591 u48 48),Z1638,Z1638⟩,⟨(R Z2713 u120 120),Z6332,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3880,Z6939,Z3880,Z3880⟩⟩,⟨⟨(R u20 Z875 20),(R Z5240 u48 48),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u107 Z1808 107),(R (R Z5711 u38 38) u42 42),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u57 Z3031 57),Z6514,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4274 u42 42) u90 90),(R Z7124 u108 108),(R (R Z4274 u42 42) u90 90),(R (R Z4274 u42 42) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4510 u127 127),(R Z7421 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5391 u45 45) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2079 u120 120),(R Z5968 u68 68),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3443,(R (R Z6738 u28 28) u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z421 65),(R Z4732 u127 127),(R (R Z7648 u28 28) u108 108),(R u65 Z421 65)⟩,⟨Z1447,(R Z5498 u127 127),Z1447,Z1447⟩,⟨(R u121 Z2542 121),(R Z6164 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3668,(R Z6864 u68 68),Z3668,Z3668⟩⟩,⟨⟨(R u7 Z713 7),(R Z4866 u42 42),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,(R Z5626 u45 45),Z1658,Z1658⟩,⟨(R u56 Z2828 56),Z6376,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z4004,(R (R Z7032 u52 52) u108 108),Z4004,Z4004⟩⟩,⟨⟨Z917,(R Z5271 u42 42),Z917,Z917⟩,⟨Z1856,(R Z5741 u38 38),Z1856,Z1856⟩,⟨Z3119,(R Z6552 u28 28),Z3119,Z3119⟩,⟨(R Z4308 u90 90),(R Z7169 u108 108),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩,⟨⟨⟨Z247,(R Z4570 u42 42),(R Z7497 u108 108),Z247⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z5418,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6004 u68 68),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3515,(R (R (R Z6762 u52 52) u68 68) u75 75),Z3515,Z3515⟩⟩,⟨⟨Z514,(R Z4794 u90 90),Z7713,Z514⟩,⟨(R u126 Z1535 126),(R Z5524 u45 45),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2607,(R Z6216 u75 75),Z2607,Z2607⟩,⟨Z3778,Z6890,Z3778,Z3778⟩⟩,⟨⟨(R u14 Z770 14),(R Z4894 u117 117),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1712,(R Z5652 u127 127),Z1712,Z1712⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z6422,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,⟨Z4196,Z7059,Z4196,Z4196⟩⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z5303 u117 117),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1922 u117 117),(R (R (R Z5773 u42 42) u48 48) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3230,Z6610,Z3230,Z3230⟩,⟨Z4346,(R Z7227 u75 75),Z4346,Z4346⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4364,(R Z7241 u75 75),(R u1 Z7 1)⟩,⟨Z1038,(R Z5315 u90 90),Z1038,Z1038⟩,⟨Z1957,(R Z5781 u42 42),Z1957,Z1957⟩,⟨(R (R Z3235 u61 61) u64 64),Z6628,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4583 u42 42),(R Z7510 u52 52),(R Z295 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5427 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2232 107),(R (R Z6014 u68 68) u108 108),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3524,(R Z6780 u68 68),Z3524,Z3524⟩⟩,⟨⟨Z546,Z4800,(R Z7719 u108 108),Z546⟩,⟨Z1557,(R (R Z5543 u42 42) u45 45),Z1557,Z1557⟩,⟨Z2632,(R Z6232 u75 75),Z2632,Z2632⟩,⟨Z3787,Z6895,Z3787,Z3787⟩⟩,⟨⟨Z802,(R Z5193 u90 90),Z802,Z802⟩,⟨Z1743,(R Z5658 u38 38),Z1743,Z1743⟩,⟨(R u57 Z2946 57),Z6432,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4210 u38 38),Z7068,(R Z4210 u38 38),(R Z4210 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4418 u127 127),Z7299,(R u65 Z28 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5340 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R (R Z5831 u45 45) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3335,Z6680,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z329 71),(R Z4650 u48 48),(R Z7561 u108 108),(R u71 Z329 71)⟩,⟨Z1341,(R Z5447 u48 48),Z1341,Z1341⟩,⟨(R Z2344 u110 110),Z6056,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3593,(R Z6806 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R (R (R Z596 u68 68) u75 75) u108 108),Z4824,(R (R Z7763 u28 28) u108 108),(R (R (R Z596 u68 68) u75 75) u108 108)⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5573 u117 117),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2659,Z6294,Z2659,Z2659⟩,⟨Z3854,Z6923,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z845 65),(R Z5214 u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1764,(R (R Z5686 u45 45) u127 127),Z1764,Z1764⟩,⟨(R u121 Z2962 121),(R Z6488 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4251 u127 127),(R Z7091 u108 108),(R Z4251 u127 127),(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4472 u38 38),(R Z7384 u108 108),(R u65 Z66 65)⟩,⟨Z1121,(R (R (R Z5366 u38 38) u48 48) u90 90),Z1121,Z1121⟩,⟨(R u56 Z2036 56),(R Z5862 u127 127),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z3386,(R Z6718 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z364 71),(R Z4691 u127 127),Z7615,(R u71 Z364 71)⟩,⟨(R Z1393 u75 75),(R (R Z5481 u45 45) u48 48),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2503 u108 108) u110 110),Z6120,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3632,(R (R Z6837 u52 52) u68 68),Z3632,Z3632⟩⟩,⟨⟨(R u14 Z657 14),(R Z4848 u127 127),(R (R Z7828 u52 52) u108 108),(R u14 Z657 14)⟩,⟨Z1644,(R Z5602 u38 38),Z1644,Z1644⟩,⟨Z2735,Z6350,Z2735,Z2735⟩,⟨Z3886,(R Z6957 u52 52),Z3886,Z3886⟩⟩,⟨⟨(R u20 Z880 20),(R Z5247 u38 38),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1822,(R (R (R Z5725 u38 38) u45 45) u48 48),Z1822,Z1822⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6526 u52 52),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩,⟨(R (R Z4287 u48 48) u90 90),(R Z7136 u28 28),(R (R Z4287 u48 48) u90 90),(R (R Z4287 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4534 u38 38),(R Z7457 u108 108),(R u20 Z161 20)⟩,⟨(R u7 Z1149 7),(R (R Z5397 u48 48) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2105 u42 42) u43 43) u45 45),(R Z5978 u68 68),(R (R (R Z2105 u42 42) u43 43) u45 45),(R (R (R Z2105 u42 42) u43 43) u45 45)⟩,⟨Z3469,(R Z6743 u68 68),Z3469,Z3469⟩⟩,⟨⟨Z440,(R Z4776 u45 45),Z7677,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5508 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6180 u75 75),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3725,(R (R Z6874 u68 68) u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4879 u45 45) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5632 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2836,Z6392,Z2836,Z2836⟩,⟨(R Z4024 u48 48),(R Z7040 u75 75),(R Z4024 u48 48),(R Z4024 u48 48)⟩⟩,⟨⟨Z943,(R Z5286 u45 45),Z943,Z943⟩,⟨Z1871,(R (R Z5752 u38 38) u127 127),Z1871,Z1871⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6572,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨Z4316,(R Z7185 u75 75),Z4316,Z4316⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4374,(R (R (R Z7253 u28 28) u75 75) u108 108),(R u1 Z15 1)⟩,⟨Z1054,(R (R Z5320 u48 48) u90 90),Z1054,Z1054⟩,⟨(R Z1971 u110 110),(R (R Z5788 u42 42) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6638 u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4623 u45 45) u48 48),Z7515,(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),(R Z5432 u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R Z6022 u52 52) u68 68),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨Z3531,(R (R Z6791 u52 52) u68 68),Z3531,Z3531⟩⟩,⟨⟨Z551,(R Z4805 u45 45),(R Z7727 u108 108),Z551⟩,⟨Z1571,(R (R Z5550 u42 42) u127 127),Z1571,Z1571⟩,⟨(R Z2638 u52 52),Z6248,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3805,(R Z6899 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5197 u38 38) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1750,(R (R Z5664 u42 42) u45 45),Z1750,Z1750⟩,⟨(R u121 Z2950 121),(R Z6442 u52 52),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4227 u48 48),(R Z7072 u28 28),(R Z4227 u48 48),(R Z4227 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4429 u42 42),Z7308,(R u65 Z32 65)⟩,⟨Z1104,(R (R Z5345 u48 48) u90 90),Z1104,Z1104⟩,⟨(R u71 Z2007 71),(R Z5838 u48 48),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3352,(R Z6692 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4659 u48 48) u117 117),Z7581,(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R (R Z5454 u38 38) u42 42),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2424 u43 43) u45 45) u48 48),Z6068,(R (R (R Z2424 u43 43) u45 45) u48 48),(R (R (R Z2424 u43 43) u45 45) u48 48)⟩,⟨Z3609,(R Z6811 u68 68),Z3609,Z3609⟩⟩,⟨⟨(R u14 Z602 14),(R Z4828 u42 42),(R Z7778 u108 108),(R u14 Z602 14)⟩,⟨Z1614,(R Z5580 u127 127),Z1614,Z1614⟩,⟨Z2663,Z6306,Z2663,Z2663⟩,⟨Z3861,(R Z6928 u108 108),Z3861,Z3861⟩⟩,⟨⟨(R u65 Z853 65),Z5222,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1789 u43 43),(R Z5691 u48 48),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6498,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4260 u90 90),Z7100,(R Z4260 u90 90),(R Z4260 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4484 u45 45),(R Z7394 u108 108),(R u65 Z70 65)⟩,⟨Z1126,(R (R (R Z5375 u42 42) u48 48) u90 90),Z1126,Z1126⟩,⟨Z2058,(R (R Z5871 u117 117) u127 127),Z2058,Z2058⟩,⟨Z3422,(R (R Z6729 u52 52) u68 68),Z3422,Z3422⟩⟩,⟨⟨(R Z386 u68 68),(R Z4706 u127 127),(R Z7625 u52 52),(R Z386 u68 68)⟩,⟨Z1439,(R Z5486 u45 45),Z1439,Z1439⟩,⟨(R u57 Z2509 57),Z6136,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,(R (R (R Z6844 u28 28) u68 68) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u46 (R u14 Z665 14) 46),(R Z4854 u38 38),(R Z7839 u108 108),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1651,(R (R Z5610 u42 42) u48 48),Z1651,Z1651⟩,⟨(R (R Z2744 u54 54) u61 61),Z6358,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z3986 u90 90),(R Z6980 u52 52),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩,⟨⟨Z909,(R (R Z5258 u38 38) u42 42),Z909,Z909⟩,⟨Z1829,(R (R Z5730 u38 38) u45 45),Z1829,Z1829⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6534 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨(R Z4291 u90 90),(R Z7148 u108 108),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4547 u38 38),(R Z7485 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1193 20),(R (R (R Z5402 u48 48) u90 90) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2119 121),(R Z5988 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3498,(R (R Z6749 u68 68) u75 75),Z3498,Z3498⟩⟩,⟨⟨Z481,(R Z4785 u90 90),(R (R Z7693 u28 28) u108 108),Z481⟩,⟨Z1487,(R Z5513 u45 45),Z1487,Z1487⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6192 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3753,(R (R Z6883 u52 52) u68 68),Z3753,Z3753⟩⟩,⟨⟨(R u71 Z739 71),(R Z4884 u48 48),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R (R Z5637 u48 48) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6404,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨Z4042,(R Z7044 u75 75),Z4042,Z4042⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5291 u45 45) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1897 u45 45),(R (R (R Z5764 u42 42) u45 45) u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 Z3200 126),Z6584,(R u126 Z3200 126),(R u126 Z3200 126)⟩,⟨(R Z4326 u38 38),(R (R Z7198 u75 75) u108 108),(R Z4326 u38 38),(R Z4326 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4392 u45 45),(R (R Z7276 u52 52) u75 75),(R u65 Z20 65)⟩,⟨(R (R Z1075 u87 87) u117 117),(R Z5327 u90 90),(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,⟨(R Z1976 u110 110),(R (R Z5821 u45 45) u48 48),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3320,(R Z6648 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4635 u45 45) u117 117),(R (R Z7529 u28 28) u52 52),(R u7 Z317 7)⟩,⟨(R u121 Z1279 121),Z5437,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2264 u42 42) u43 43) u48 48),Z6030,(R (R (R Z2264 u42 42) u43 43) u48 48),(R (R (R Z2264 u42 42) u43 43) u48 48)⟩,⟨Z3566,(R (R Z6796 u28 28) u68 68),Z3566,Z3566⟩⟩,⟨⟨Z559,Z4813,(R Z7741 u28 28),Z559⟩,⟨Z1578,(R (R Z5562 u45 45) u117 117),Z1578,Z1578⟩,⟨Z2646,Z6264,Z2646,Z2646⟩,⟨Z3826,(R Z6903 u75 75),Z3826,Z3826⟩⟩,⟨⟨Z811,(R Z5202 u90 90),Z811,Z811⟩,⟨Z1756,(R (R Z5668 u42 42) u117 117),Z1756,Z1756⟩,⟨(R u121 Z2954 121),(R Z6456 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4234,Z7076,Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4445,(R Z7328 u108 108),(R u1 Z36 1)⟩,⟨Z1109,(R (R Z5351 u90 90) u127 127),Z1109,Z1109⟩,⟨(R u71 Z2016 71),(R (R Z5843 u48 48) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3372,(R Z6704 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4670 u48 48) u127 127),(R (R Z7593 u28 28) u108 108),(R u7 Z339 7)⟩,⟨Z1369,(R (R Z5460 u38 38) u117 117),Z1369,Z1369⟩,⟨(R u107 Z2432 107),Z6084,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3613,(R Z6817 u68 68),Z3613,Z3613⟩⟩,⟨⟨(R Z646 u78 78),Z4833,(R Z7791 u108 108),(R Z646 u78 78)⟩,⟨Z1633,(R Z5587 u38 38),Z1633,Z1633⟩,⟨Z2695,Z6320,Z2695,Z2695⟩,⟨Z3866,Z6934,Z3866,Z3866⟩⟩,⟨⟨Z864,Z5235,Z864,Z864⟩,⟨(R u107 Z1796 107),(R (R Z5704 u117 117) u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u57 Z3020 57),Z6508,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4270 u38 38) u90 90),Z7107,(R (R Z4270 u38 38) u90 90),(R (R Z4270 u38 38) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4494,(R Z7409 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5380 u42 42) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R Z5960 u68 68),Z2071,Z2071⟩,⟨Z3428,(R Z6734 u68 68),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4719 u117 117) u127 127),(R Z7632 u52 52),(R u1 Z398 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5493 u48 48) u127 127),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u57 Z2518 57),Z6152,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3651,(R Z6856 u68 68),Z3651,Z3651⟩⟩,⟨⟨Z705,(R Z4862 u42 42),(R (R Z7851 u52 52) u108 108),Z705⟩,⟨Z1655,(R Z5615 u42 42),Z1655,Z1655⟩,⟨Z2825,Z6368,Z2825,Z2825⟩,⟨Z4001,(R Z7005 u108 108),Z4001,Z4001⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5264 u38 38) u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1845,(R (R Z5736 u38 38) u48 48),Z1845,Z1845⟩,⟨Z3106,(R Z6544 u28 28),Z3106,Z3106⟩,⟨(R (R Z4299 u90 90) u117 117),(R Z7163 u108 108),(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4562 u42 42) u48 48),Z7492,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R (R Z5411 u90 90) u127 127),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R u121 Z2126 121),(R Z5998 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3509,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3509,Z3509⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4791 u45 45) u90 90),Z7705,(R (R Z491 u78 78) u90 90)⟩,⟨Z1498,(R Z5520 u127 127),Z1498,Z1498⟩,⟨Z2599,(R Z6208 u75 75),Z2599,Z2599⟩,⟨Z3763,Z6887,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z751 71),(R Z4890 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5643 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6416,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨(R Z4191 u90 90),Z7056,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨(R u20 Z973 20),Z5298,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1919,(R (R Z5769 u42 42) u48 48),Z1919,Z1919⟩,⟨(R u126 Z3206 126),(R Z6596 u52 52),(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨(R Z4340 u45 45),(R (R Z7211 u75 75) u108 108),(R Z4340 u45 45),(R Z4340 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4406 u117 117),Z7293,(R u65 Z24 65)⟩,⟨Z1082,(R (R Z5333 u48 48) u90 90),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z5826 u45 45),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3326,(R Z6660 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4646 u45 45) u127 127),(R Z7548 u108 108),(R u71 Z322 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5442 u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2332,Z6044,Z2332,Z2332⟩,⟨Z3572,(R Z6800 u68 68),Z3572,Z3572⟩⟩,⟨⟨(R Z571 u28 28),(R Z4818 u45 45),(R (R Z7752 u28 28) u52 52),(R Z571 u28 28)⟩,⟨Z1585,(R Z5567 u48 48),Z1585,Z1585⟩,⟨Z2655,(R Z6280 u108 108),Z2655,Z2655⟩,⟨Z3830,Z6918,Z3830,Z3830⟩⟩,⟨⟨(R u1 Z825 1),Z5208,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1760,(R Z5681 u45 45),Z1760,Z1760⟩,⟨(R u121 Z2958 121),Z6472,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4245,Z7083,Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4462,(R (R Z7360 u28 28) u52 52),(R u1 Z41 1)⟩,⟨Z1115,(R Z5357 u90 90),Z1115,Z1115⟩,⟨(R u71 Z2022 71),(R (R Z5852 u48 48) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3380,(R Z6713 u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z343 7),Z4686,(R Z7608 u108 108),(R u7 Z343 7)⟩,⟨Z1389,(R Z5468 u42 42),Z1389,Z1389⟩,⟨Z2488,Z6108,Z2488,Z2488⟩,⟨Z3617,(R Z6831 u68 68),Z3617,Z3617⟩⟩,⟨⟨Z651,(R Z4839 u42 42),(R Z7801 u52 52),Z651⟩,⟨Z1639,(R Z5594 u117 117),Z1639,Z1639⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6336 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3881,Z6940,Z3881,Z3881⟩⟩,⟨⟨(R u20 Z876 20),Z5241,(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1814,(R (R Z5712 u38 38) u42 42),Z1814,Z1814⟩,⟨(R u57 Z3033 57),Z6516,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4276 u42 42) u90 90),(R Z7128 u28 28),(R (R Z4276 u42 42) u90 90),(R (R Z4276 u42 42) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4523 u38 38) u45 45),(R Z7430 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5392 u45 45) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2080 u120 120),(R Z5970 u68 68),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3445,(R Z6739 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z422 65),(R Z4768 u90 90),(R (R Z7650 u28 28) u52 52),(R u65 Z422 65)⟩,⟨Z1458,(R Z5499 u117 117),Z1458,Z1458⟩,⟨(R u121 Z2547 121),Z6168,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,(R (R Z6865 u68 68) u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4867 u42 42) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5627 u45 45),Z1659,Z1659⟩,⟨(R u56 Z2830 56),Z6380,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨(R Z4010 u42 42),(R Z7033 u108 108),(R Z4010 u42 42),(R Z4010 u42 42)⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z5273 u42 42) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5742 u38 38) u127 127),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R Z3120 u108 108),(R Z6560 u28 28),(R Z3120 u108 108),(R Z3120 u108 108)⟩,⟨(R (R Z4310 u90 90) u127 127),(R Z7172 u52 52),(R (R Z4310 u90 90) u127 127),(R (R Z4310 u90 90) u127 127)⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z4571 u42 42),(R Z7499 u52 52),(R Z270 u38 38)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),Z5419,(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6006 u68 68),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3517,(R Z6764 u68 68),Z3517,Z3517⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4795 u90 90) u117 117),(R Z7714 u108 108),(R Z515 u43 43)⟩,⟨(R u126 Z1541 126),(R Z5525 u48 48),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2608,(R (R Z6220 u75 75) u108 108),Z2608,Z2608⟩,⟨Z3780,(R Z6891 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R Z783 u48 48),(R Z4897 u127 127),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1715,(R (R Z5653 u38 38) u42 42),Z1715,Z1715⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),Z6424,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,⟨Z4198,Z7060,Z4198,Z4198⟩⟩,⟨⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R Z5306 u127 127),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R Z1923 u117 117),(R (R Z5775 u42 42) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3231,(R Z6614 u108 108),Z3231,Z3231⟩,⟨Z4350,(R (R Z7234 u75 75) u108 108),Z4350,Z4350⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36439 ok36439)
