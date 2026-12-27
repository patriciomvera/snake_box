import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s23456 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 100064014286888) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 9150620994035402981440) (lf 26940786663433) (lf 26940786663433)) (node (lf 8191327264458147414166) (lf 134703328641092) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3490121) (lf 122058139484208) (lf 3490121) (lf 3490121))) (node (node (lf 1155085) (lf 94562832302124) (lf 1155085) (lf 1155085)) (node (lf 101717107957911) (lf 1117010363788755030) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160269340830) (lf 891802890870751240) (lf 123160269340830) (lf 123160269340830)) (lf 3383707)) (node (node (lf 116558232961156) (lf 117653516124212) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161584323) (lf 137998641659924) (lf 14161584323) (lf 14161584323)) (node (lf 1666396739890462770) (lf 8191029990041315360788) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1117010364392734806)) (node (node (lf 4228112411) (lf 100064014581814) (lf 4228112411) (lf 4228112411)) (node (lf 13758980293) (lf 1103489671851704356) (lf 13758980293) (lf 13758980293)) (node (lf 3178765) (lf 8191237156723686408214) (lf 3178765) (lf 3178765)) (lf 9150449837458353291292))) (node (node (node (lf 1204359) (lf 1008911876090232872) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 123151745499208) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287332425) (lf 138003608354910) (lf 53332287332425) (lf 53332287332425)) (node (lf 3539285) (lf 108864000081990) (lf 3539285) (lf 3539285))) (node (node (lf 253963) (lf 864785694911365164) (lf 253963) (lf 253963)) (node (lf 16644513974) (lf 1117015861346893920) (lf 16644513974) (lf 16644513974)) (node (lf 15369789635) (lf 111063023042568) (lf 15369789635) (lf 15369789635)) (lf 125353386082344)) (node (node (lf 1543675913) (lf 1008922871206674484) (lf 1543675913) (lf 1543675913)) (node (lf 97926681115941660810297348) (lf 1130496975025029142) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2040053) (lf 7305658332095684329492) (lf 2040053) (lf 2040053)) (lf 954848888546983964)) (node (node (lf 87046201075363972919820304) (lf 125351037042746) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1679505) (lf 1103500667102363686) (lf 1679505) (lf 1679505)) (node (lf 3522841) (lf 101166210138144) (lf 3522841) (lf 3522841)) (lf 8412670146501176623132))) (node (node (node (lf 4630618117) (lf 1026937269984591912) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 112157300310092) (lf 4228259887) (lf 4228259887)) (node (lf 136354006221012) (lf 855765297221763080) (lf 136354006221012) (lf 136354006221012)) (lf 3375461)) (node (node (lf 1140957193) (lf 94566456573996) (lf 1140957193) (lf 1140957193)) (node (lf 368669) (lf 16844718088) (lf 368669) (lf 368669)) (node (lf 1892455) (lf 6051198665889813790732) (lf 1892455) (lf 1892455)) (lf 125351036878859)) (node (node (lf 85231410240267290920763402) (lf 136347495645236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98531217821735768226848774) (lf 1130494776270176282) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16577781975) (lf 7453367392674450538516) (lf 16577781975) (lf 16577781975)) (lf 774704906270769180)) (node (node (lf 29140078370853) (lf 1035945568885194810) (lf 29140078370853) (lf 29140078370853)) (node (lf 1531270608053633044) (lf 138001460478000) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162411) (lf 828753601907441700) (lf 3162411) (lf 3162411)) (lf 1026906485403975708))) (node (node (node (lf 1368199) (lf 136347495776296) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 9150621005030519259220) (lf 1466419) (lf 1466419)) (node (lf 53332690034767) (lf 972859988789870600) (lf 53332690034767) (lf 53332690034767)) (lf 3482023)) (node (node (lf 14161191059) (lf 7114014772) (lf 14161191059) (lf 14161191059)) (node (lf 105015575691422) (lf 1130484879725854732) (lf 105015575691422) (lf 105015575691422)) (node (lf 1630363545429098570) (lf 828747003226963980) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 7114014731)) (node (node (lf 18143888187405) (lf 963870381587251254) (lf 18143888187405) (lf 18143888187405)) (node (lf 58829979623499) (lf 16845832224) (lf 58829979623499) (lf 58829979623499)) (node (lf 1720444884563640414) (lf 7969732112650693017622) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 7896026204447548293148)) (node (node (lf 56627600613411) (lf 126452293746746) (lf 56627600613411) (lf 56627600613411)) (node (lf 52232775720983) (lf 138003608961118) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277119) (lf 972868784883105830) (lf 3277119) (lf 3277119)) (lf 105557411659816)))) (node (node (node (node (lf 155659) (lf 116553870164008) (lf 155659) (lf 155659)) (node (lf 1333091880732491784) (lf 954875276826345544) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 9076798001593970114710) (lf 1130522267014070342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293515) (lf 972886377069330480) (lf 3293515) (lf 3293515))) (node (node (lf 81000834017446539126980612) (lf 1026915279751823404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 123153758814298) (lf 101717107859607) (lf 101717107859607)) (node (lf 1585320401457315872) (lf 882796790993436680) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 85765799510027)) (node (node (lf 3691241495) (lf 126450682888244) (lf 3691241495) (lf 3691241495)) (node (lf 15235342531) (lf 137998641790996) (lf 15235342531) (lf 15235342531)) (node (lf 2007219) (lf 101165002129428) (lf 2007219) (lf 2007219)) (lf 1117015861950873696)) (node (node (lf 6375858207) (lf 918839882200645690) (lf 6375858207) (lf 6375858207)) (node (lf 14832738501) (lf 1103500666968145956) (lf 14832738501) (lf 14832738501)) (node (lf 3326221) (lf 8191327228716233981974) (lf 3326221) (lf 3326221)) (lf 1035913683047874588))) (node (node (node (lf 1597579) (lf 112155286896680) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 1117015860944044104) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973385289) (lf 738667307118723080) (lf 5973385289) (lf 5973385289)) (node (lf 3391835) (lf 8191327254005001420868) (lf 3391835) (lf 3391835))) (node (node (lf 81605370723245044590002182) (lf 8265060173910305767468) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228341787) (lf 134700106678280) (lf 4228341787) (lf 4228341787)) (node (lf 1035953273856082082) (lf 891820483057057800) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 136348502523944)) (node (node (lf 5972877321) (lf 1117009263874179124) (lf 5972877321) (lf 5972877321)) (node (lf 117111747289221) (lf 1130507970141470742) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523817079) (lf 7231889370199221420052) (lf 8523817079) (lf 8523817079)) (lf 85769020833820)) (node (node (lf 6644080675) (lf 8456306746) (lf 6644080675) (lf 6644080675)) (node (lf 5839167571) (lf 138000118186026) (lf 5839167571) (lf 5839167571)) (node (lf 3277089) (lf 108863999754272) (lf 3277089) (lf 3277089)) (lf 954848891365916700))) (node (node (node (lf 11074117765) (lf 1008923970718318632) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 9150611993433217990732) (lf 7449468971) (lf 7449468971)) (node (lf 1558297154224275530) (lf 972858889278226440) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3506533)) (node (node (lf 3288473609) (lf 963870381587218484) (lf 3288473609) (lf 3288473609)) (node (lf 69823350956087) (lf 134703328296968) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007367) (lf 828743704692031500) (lf 15504007367) (lf 15504007367)) (lf 100059450884107)) (node (node (lf 711654513434574986) (lf 123152416636980) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 126457193447558) (lf 1130507970409906202) (lf 126457193447558) (lf 126457193447558)) (node (lf 206716307161176) (lf 8191246162823429537812) (lf 206716307161176) (lf 206716307161176)) (lf 85766739230748)) (node (node (lf 88253503491431971867082756) (lf 126450683035706) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117112149942421) (lf 138001997414448) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326251) (lf 101166076002340) (lf 3326251) (lf 3326251)) (lf 1116978477951549468))) (node (node (node (lf 2751602697) (lf 864785690750517292) (lf 2751602697) (lf 2751602697)) (node (lf 12282388643) (lf 1035945568885227606) (lf 12282388643) (lf 12282388643)) (node (lf 52232909938767) (lf 91262015504392) (lf 52232909938767) (lf 52232909938767)) (lf 3506547)) (node (node (lf 14161240211) (lf 918839882200645684) (lf 14161240211) (lf 14161240211)) (node (lf 35738356162593) (lf 1130494775330652172) (lf 35738356162593) (lf 35738356162593)) (node (lf 69826438324327) (lf 972854491231813644) (lf 69826438324327) (lf 69826438324327)) (lf 8456192011)) (node (node (lf 121506572181645) (lf 100062672142390) (lf 121506572181645) (lf 121506572181645)) (node (lf 99740291179273090748661770) (lf 138001997414432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 3195139) (lf 7969741119849947774998) (lf 3195139) (lf 3195139)) (lf 954848888547131420)) (node (node (lf 88859811084653856798556166) (lf 963875879145504832) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 65426780905495) (lf 1130512370872401982) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178821) (lf 909828290939273254) (lf 3178821) (lf 3178821)) (lf 117653515960360)))) (node (node (node (node (lf 548883) (lf 126450682773544) (lf 548883) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1008922871206674504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 66526426882133) (lf 1103500669518282826) (lf 66526426882133) (lf 66526426882133)) (node (lf 3440973) (lf 891820490707484740) (lf 3440973) (lf 3440973))) (node (node (lf 112711552835717) (lf 94566456180780) (lf 112711552835717) (lf 112711552835717)) (node (lf 7010591510958326464662) (lf 8456585306) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321433) (lf 93461709930504) (lf 15101321433) (lf 15101321433)) (lf 85769020735495)) (node (node (lf 118209782145171) (lf 954875276826345524) (lf 118209782145171) (lf 118209782145171)) (node (lf 46734412161093) (lf 1130512368053829652) (lf 46734412161093) (lf 46734412161093)) (node (lf 2023603) (lf 999880487445200916) (lf 2023603) (lf 2023603)) (lf 8456585227)) (node (node (lf 12819095703) (lf 1008911876090232890) (lf 12819095703) (lf 12819095703)) (node (lf 990904631520952460) (lf 137999849750566) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3260687) (lf 882806692369694746) (lf 3260687) (lf 3260687)) (lf 7822338307344378200092))) (node (node (node (lf 7158066364012550996100) (lf 136347495497768) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119165653132) (lf 136347495776328) (lf 95119165653132) (lf 95119165653132)) (node (lf 8120967257) (lf 891789696731021320) (lf 8120967257) (lf 8120967257)) (node (lf 3318163) (lf 972886378545872966) (lf 3318163) (lf 3318163))) (node (node (lf 1433745) (lf 963864884297777196) (lf 1433745) (lf 1433745)) (node (lf 483381) (lf 137999044263944) (lf 483381) (lf 483381)) (node (lf 195719848542244) (lf 972886377069330440) (lf 195719848542244) (lf 195719848542244)) (lf 94564040146951)) (node (node (lf 5972959241) (lf 1035945568885194804) (lf 5972959241) (lf 5972959241)) (node (lf 1026932878448541828) (lf 1130514567211335702) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8523800679) (lf 972858889278455828) (lf 8523800679) (lf 8523800679)) (lf 6715389547731715719196)) (node (node (lf 12013838499) (lf 1117004865827602490) (lf 12013838499) (lf 12013838499)) (node (lf 14295916739) (lf 1130512369530224682) (lf 14295916739) (lf 14295916739)) (node (lf 3162407) (lf 891820483057057824) (lf 3162407) (lf 3162407)) (lf 1035913683048022044))) (node (node (node (lf 13221798021) (lf 8456454184) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 8486466160781729382484) (lf 11745452199) (lf 11745452199)) (node (lf 15101305045) (lf 82465519747080) (lf 15101305045) (lf 15101305045)) (lf 3457383)) (node (node (lf 1543675923) (lf 4832313396) (lf 1543675923) (lf 1543675923)) (node (lf 96114251527134608588390430) (lf 138002265882632) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15503777959) (lf 7453151215494289850380) (lf 15503777959) (lf 15503777959)) (lf 116553870163979)) (node (node (lf 86871821664394) (lf 1117018059967332404) (lf 86871821664394) (lf 86871821664394)) (node (lf 40136939708425) (lf 1130522264061280282) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712130777) (lf 101165136347158) (lf 16712130777) (lf 16712130777)) (lf 1008892084880834588)) (node (node (lf 125905692565637) (lf 1026943867054456890) (lf 125905692565637) (lf 125905692565637)) (node (lf 121510330671253) (lf 138003608223792) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260721) (lf 891813892295540772) (lf 3260721) (lf 3260721)) (lf 94562832187432))) (node (node (node (lf 106507) (lf 94564040212524) (lf 106507) (lf 106507)) (node (lf 3557072917) (lf 8486511197877514797142) (lf 3557072917) (lf 3557072917)) (node (lf 105784551419033653416149022) (lf 108856349032456) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424633)) (node (node (lf 5704491029) (lf 1008911876090232884) (lf 5704491029) (lf 5704491029)) (node (lf 1581246) (lf 1130511268005314572) (lf 1581246) (lf 1581246)) (node (lf 13503516619794991923246) (lf 972854491231944716) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 116557292929096)) (node (node (lf 990878240020267148) (lf 864791191127326774) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13691871370) (lf 134705073340448) (lf 13691871370) (lf 13691871370)) (node (lf 3285391) (lf 972859988790083606) (lf 3285391) (lf 3285391)) (lf 85769020981276)) (node (node (lf 127005875298467) (lf 9150539929242110165056) (lf 127005875298467) (lf 127005875298467)) (node (lf 122610110881991) (lf 1130525565012131902) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162439) (lf 7305793449980110340134) (lf 3162439) (lf 3162439)) (lf 126450682724392)))) (node (node (node (node (lf 1138821) (lf 105557948629032) (lf 1138821) (lf 1138821)) (node (lf 95669055742090) (lf 117653784674376) (lf 95669055742090) (lf 95669055742090)) (node (lf 6510288983) (lf 1103503968992739416) (lf 6510288983) (lf 6510288983)) (node (lf 3391829) (lf 107764488454212) (lf 3391829) (lf 3391829))) (node (node (lf 7527046280383705464964) (lf 8412580083304722071596) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076653869361651826838) (lf 9150621011627589025888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6913040483) (lf 118753161773064) (lf 6913040483) (lf 6913040483)) (lf 9060286504)) (node (node (lf 963870385950048390) (lf 112157300195380) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734143692805) (lf 1130488178931875862) (lf 46734143692805) (lf 46734143692805)) (node (lf 1859795) (lf 7969732111551181389844) (lf 1859795) (lf 1859795)) (lf 85765799608348)) (node (node (lf 4362346525) (lf 1116998268757737530) (lf 4362346525) (lf 4362346525)) (node (lf 6375989319) (lf 1103489671985922086) (lf 6375989319) (lf 6375989319)) (node (lf 3227927) (lf 90163174998048) (lf 3227927) (lf 3227927)) (lf 9150503880653881835548))) (node (node (node (lf 2483101701) (lf 1035940071326973992) (lf 2483101701) (lf 2483101701)) (node (lf 11611177100) (lf 9150539935839179931724) (lf 11611177100) (lf 11611177100)) (node (lf 136904298930391) (lf 738671705165299720) (lf 136904298930391) (lf 136904298930391)) (lf 3440993)) (node (node (lf 1433735) (lf 1116987273641672748) (lf 1433735) (lf 1433735)) (node (lf 532525) (lf 137999715434504) (lf 532525) (lf 532525)) (node (lf 15369789605) (lf 118754638495752) (lf 15369789605) (lf 15369789605)) (lf 9060286516)) (node (node (lf 1261056276323008520) (lf 123151745499188) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 56630151028807) (lf 1130525562327777302) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986667575) (lf 909828289731313684) (lf 7986667575) (lf 7986667575)) (lf 774704903854850076)) (node (node (lf 15235080355) (lf 1117009263874179130) (lf 15235080355) (lf 15235080355)) (node (lf 963886882651390098) (lf 1130525563669954602) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3309863) (lf 909835981346619424) (lf 3309863) (lf 3309863)) (lf 8412724189696705167388))) (node (node (node (lf 188423) (lf 1117018059967332392) (lf 188423) (lf 188423)) (node (lf 91880723694654925561987088) (lf 8412724220483030745172) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832803997) (lf 101165136265224) (lf 14832803997) (lf 14832803997)) (lf 3506539)) (node (node (lf 3422773267) (lf 6040272948) (lf 3422773267) (lf 3422773267)) (node (lf 105565935550638) (lf 138003608223752) (lf 105565935550638) (lf 105565935550638)) (node (lf 2040039) (lf 6051207673089068548108) (lf 2040039) (lf 2040039)) (lf 9328869434)) (node (node (lf 2214830107) (lf 136347495776308) (lf 2214830107) (lf 2214830107)) (node (lf 12101460469257547055112) (lf 137999849668640) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2056413) (lf 999881586956828694) (lf 2056413) (lf 2056413)) (lf 1116978477548339228)) (node (node (lf 125355399856260) (lf 123153758814266) (lf 125355399856260) (lf 125355399856260)) (node (lf 9003002017000365523092) (lf 134703463465030) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3522869) (lf 972867686848200740) (lf 3522869) (lf 3522869)) (lf 94565113888808))) (node (node (node (lf 1155211) (lf 94565113954348) (lf 1155211) (lf 1155211)) (node (lf 11437512784544503578662) (lf 1026938371241181270) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025162911) (lf 747687700647411720) (lf 123710025162911) (lf 123710025162911)) (lf 3187075)) (node (node (lf 117108525670533) (lf 1116998268757737524) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033730115) (lf 1130525561656688652) (lf 5033730115) (lf 5033730115)) (node (lf 974899) (lf 828744804740546580) (lf 974899) (lf 974899)) (lf 1117009264881107028)) (node (node (lf 2214846487) (lf 7822338321638029361206) (lf 2214846487) (lf 2214846487)) (node (lf 42336231399437) (lf 134701180649508) (lf 42336231399437) (lf 42336231399437)) (node (lf 3383707) (lf 972878684648833046) (lf 3383707) (lf 3383707)) (lf 7822284264148849655836)) (node (node (lf 1035927981531652230) (lf 1116998268757950528) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 118211661586583) (lf 1103500669115629636) (lf 118211661586583) (lf 118211661586583)) (node (lf 3342663) (lf 972870983906361386) (lf 3342663) (lf 3342663)) (lf 100059450884136))))) (node (node (node (node (node (lf 286725) (lf 105557411708968) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 1035933475868033088) (lf 26940786647049) (lf 26940786647049)) (node (lf 9076798002144061571222) (lf 138001863524420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162443) (lf 12348932144) (lf 3162443) (lf 3162443))) (node (node (lf 42334217805837) (lf 918828887084318764) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091751) (lf 1026943867054456922) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967029918) (lf 972867685371379720) (lf 14967029918) (lf 14967029918)) (lf 3408255)) (node (node (lf 954848892909928580) (lf 6040387636) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235326147) (lf 1103472078591655956) (lf 15235326147) (lf 15235326147)) (node (lf 2023669) (lf 828747003763834900) (lf 2023669) (lf 2023669)) (lf 9329000538)) (node (node (lf 6375596059) (lf 1035927978309894198) (lf 6375596059) (lf 6375596059)) (node (lf 14832738507) (lf 1130511269615927332) (lf 14832738507) (lf 14832738507)) (node (lf 3195149) (lf 7969885235038023893014) (lf 3195149) (lf 3195149)) (lf 918820090991411228))) (node (node (node (lf 1335431) (lf 1026926274868150312) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 7114276936) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769429) (lf 666609712007053320) (lf 66526963769429) (lf 66526963769429)) (node (lf 3359063) (lf 999917876880851032) (lf 3359063) (lf 3359063))) (node (node (lf 385055) (lf 954857684640268332) (lf 385055) (lf 385055)) (node (lf 136352328261814) (lf 136347898544234) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789603) (lf 118759604551688) (lf 15369789603) (lf 15369789603)) (lf 126452897726504)) (node (node (lf 5972877333) (lf 1026937269984591924) (lf 5972877333) (lf 5972877333)) (node (lf 117111747289283) (lf 137998776008726) (lf 117111747289283) (lf 117111747289283)) (node (lf 2007269) (lf 7969741118750436147220) (lf 2007269) (lf 2007269)) (lf 85767947091996)) (node (node (lf 1335331) (lf 126450682888250) (lf 1335331) (lf 1335331)) (node (lf 1843345) (lf 1130522264866586662) (lf 1843345) (lf 1843345)) (node (lf 3195163) (lf 882796790993436704) (lf 3195163) (lf 3195163)) (lf 8486457122796149047324))) (node (node (node (lf 4630683653) (lf 1035944469373550632) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 112158642487372) (lf 7449485359) (lf 7449485359)) (node (lf 136354476007638) (lf 882786895388639240) (lf 136354476007638) (lf 136354476007638)) (lf 3391845)) (node (node (lf 2214731789) (lf 100059450884148) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 16443179016) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231)) (lf 126450682724363)) (node (node (lf 85232590831888008332066826) (lf 8456454196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217821735768159698950) (lf 1130496975293464602) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781943) (lf 7969876226739257507860) (lf 16577781943) (lf 16577781943)) (lf 819740897712701468)) (node (node (lf 55528357437477) (lf 117654858416186) (lf 55528357437477) (lf 55528357437477)) (node (lf 1531272257522401300) (lf 134703328297008) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195179) (lf 7305658340891777351716) (lf 3195179) (lf 3195179)) (lf 1035913684658733084))) (node (node (node (lf 1630343) (lf 8456585256) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 1117009263874359380) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701915) (lf 999881586956746760) (lf 69825498701915) (lf 69825498701915)) (lf 3359091)) (node (node (lf 10403111059) (lf 136347495383092) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 1130485979237498892) (lf 1581121) (lf 1581121)) (node (lf 1630363545429098538) (lf 7969687071156861091852) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 9329000506)) (node (node (lf 2214830093) (lf 100061598400566) (lf 2214830093) (lf 2214830093)) (node (lf 58829979639883) (lf 138001460477984) (lf 58829979639883) (lf 58829979639883)) (node (lf 1720444884563640382) (lf 747680004737122326) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 864776894657544220)) (node (node (lf 56628003282983) (lf 136347495776314) (lf 56628003282983) (lf 56628003282983)) (node (lf 48934106488855) (lf 16845832302) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309887) (lf 855785095410728998) (lf 3309887) (lf 3309887)) (lf 4832264232)))) (node (node (node (node (lf 286731) (lf 117653516009512) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1117004865827602504) (lf 1400875) (lf 1400875)) (node (lf 1777753) (lf 1103503967784779846) (lf 1777753) (lf 1777753)) (node (lf 3342667) (lf 882809992917844030) (lf 3342667) (lf 3342667))) (node (node (lf 95118293082253) (lf 1035922479140782124) (lf 95118293082253) (lf 95118293082253)) (node (lf 135802102669479) (lf 125352782102618) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585320401457315872) (lf 891803990382395400) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 918820090991050763)) (node (node (lf 5838725143) (lf 7114129460) (lf 5838725143) (lf 5838725143)) (node (lf 15235375299) (lf 1130507970007253012) (lf 15235375299) (lf 15235375299)) (node (lf 2056439) (lf 882786895388737556) (lf 2056439) (lf 2056439)) (lf 1117015860944044043)) (node (node (lf 10671579287) (lf 954868679756480570) (lf 10671579287) (lf 10671579287)) (node (lf 13758931085) (lf 1130525563267301412) (lf 13758931085) (lf 13758931085)) (node (lf 3162383) (lf 101165404782618) (lf 3162383) (lf 3162383)) (lf 85769021095964))) (node (node (node (lf 1335443) (lf 116553870278696) (lf 1335443) (lf 1335443)) (node (lf 3288702989) (lf 123153758814280) (lf 3288702989) (lf 3288702989)) (node (lf 8120901717) (lf 765688905285599240) (lf 8120901717) (lf 8120901717)) (node (lf 3440987) (lf 972885279034245188) (lf 3440987) (lf 3440987))) (node (node (lf 1187979) (lf 9150503889449974857772) (lf 1187979) (lf 1187979)) (node (lf 3959775259) (lf 137998641561608) (lf 3959775259) (lf 3959775259)) (node (lf 1876069) (lf 972885277557686280) (lf 1876069) (lf 1876069)) (lf 94567328546860)) (node (node (lf 2214764553) (lf 116556688949300) (lf 2214764553) (lf 2214764553)) (node (lf 125908377182341) (lf 1103489670912180246) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121147495) (lf 7969759133148945661972) (lf 8121147495) (lf 8121147495)) (lf 1116978477548240924)) (node (node (lf 2886000675) (lf 954875276826345530) (lf 2886000675) (lf 2886000675)) (node (lf 6107603027) (lf 138001058709546) (lf 6107603027) (lf 6107603027)) (node (lf 3293473) (lf 111063023042592) (lf 3293473) (lf 3293473)) (lf 963856088204754972))) (node (node (node (lf 13221601413) (lf 126450683035688) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1035940072937799756) (lf 4228243495) (lf 4228243495)) (node (lf 1558297154224275482) (lf 999880487445102600) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3539301)) (node (node (lf 3288604689) (lf 1008906378532012084) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705591) (lf 138001863180296) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007335) (lf 7010429357724455305228) (lf 15504007335) (lf 15504007335)) (lf 864791188308672523)) (node (node (lf 711654513434574986) (lf 1117015860944044084) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 126458200121478) (lf 1130511268944838682) (lf 126458200121478) (lf 126458200121478)) (node (lf 25233924214) (lf 8191327227616722354196) (lf 25233924214) (lf 25233924214)) (lf 918820090991247388)) (node (node (lf 88255274378863047984037892) (lf 7114276922) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121510599237829) (lf 138002265882672) (lf 121510599237829) (lf 121510599237829)) (node (lf 3178801) (lf 891802890870849572) (lf 3178801) (lf 3178801)) (lf 94561490010152))) (node (node (node (lf 4899282953) (lf 94562832252972) (lf 4899282953) (lf 4899282953)) (node (lf 12282388627) (lf 1117010363385856086) (lf 12282388627) (lf 12282388627)) (node (lf 69825364451415) (lf 3221487624) (lf 69825364451415) (lf 69825364451415)) (lf 3252619)) (node (node (lf 7748434236364146507923) (lf 954868679756480564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953567416) (lf 1130496974353940492) (lf 12953567416) (lf 12953567416)) (node (lf 61030076833871) (lf 7969732107153134878732) (lf 61030076833871) (lf 61030076833871)) (lf 9329164346)) (node (node (lf 86321998758028) (lf 7896071254737473241142) (lf 86321998758028) (lf 86321998758028)) (node (lf 99740291233317385855918090) (lf 138002265882656) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3219847) (lf 8191102048734865047574) (lf 3219847) (lf 3219847)) (lf 85767947239452)) (node (node (lf 88859811120685952419553286) (lf 1008911876090298432) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 103367511432038939215151174) (lf 1130514569895690302) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195205) (lf 972878685722574886) (lf 3195205) (lf 3195205)) (lf 6040223784)))) (node (node (node (node (lf 548899) (lf 7114014760) (lf 548899) (lf 548899)) (node (lf 90068884532267570048622602) (lf 116555346772040) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5973401685) (lf 1130522267282505802) (lf 5973401685) (lf 5973401685)) (node (lf 3457357) (lf 909834889216999492) (lf 3457357) (lf 3457357))) (node (node (lf 112711552966797) (lf 7527136367765052981292) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651925158) (lf 136347898544218) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305049) (lf 101166478606344) (lf 15101305049) (lf 15101305049)) (lf 85770362912775)) (node (node (lf 118209782210711) (lf 112156226453556) (lf 118209782210711) (lf 118209782210711)) (node (lf 55530505183301) (lf 1130514567077117972) (lf 55530505183301) (lf 55530505183301)) (node (lf 2056419) (lf 6125057704176870785044) (lf 2056419) (lf 2056419)) (lf 774704900767809564)) (node (node (lf 14966579351) (lf 1026926274868150330) (lf 14966579351) (lf 14966579351)) (node (lf 5302214727) (lf 134702523793446) (lf 5302214727) (lf 5302214727)) (node (lf 3293455) (lf 891813891624452122) (lf 3293455) (lf 3293455)) (lf 7896125283639350624284))) (node (node (node (lf 1089541) (lf 954875276826345512) (lf 1089541) (lf 1089541)) (node (lf 11611226276) (lf 8456585288) (lf 11611226276) (lf 11611226276)) (node (lf 8120901705) (lf 675621309442588680) (lf 8120901705) (lf 8120901705)) (node (lf 3342687) (lf 8191327257303536304202) (lf 3342687) (lf 3342687))) (node (node (lf 1302667) (lf 1008900880974168108) (lf 1302667) (lf 1302667)) (node (lf 483373) (lf 16441933832) (lf 483373) (lf 483373)) (node (lf 1603336999258325028) (lf 999907975236206600) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3892740107)) (node (node (lf 1261056276323024916) (lf 117654858416180) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1026937276495052932) (lf 1103500666028621846) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8523800631) (lf 855785094202769428) (lf 8523800631) (lf 8523800631)) (lf 774704901707366428)) (node (node (lf 15235063971) (lf 112158642372666) (lf 15235063971) (lf 15235063971)) (node (lf 14295916691) (lf 1130514568553513002) (lf 14295916691) (lf 14295916691)) (node (lf 3211559) (lf 972885277557686304) (lf 3211559) (lf 3211559)) (lf 85769021243420))) (node (node (node (lf 882795696851353733) (lf 1026943867054456872) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12819226795) (lf 9150548947436481200212) (lf 12819226795) (lf 12819226795)) (node (lf 15101305037) (lf 738672804676943880) (lf 15101305037) (lf 15101305037)) (lf 3391851)) (node (node (lf 1812111379) (lf 112155286782004) (lf 1812111379) (lf 1812111379)) (node (lf 96114251522628260181950494) (lf 134704670638088) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1108012517094375590) (lf 7969660049559096819724) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 117653516009483)) (node (node (lf 1286173) (lf 125352782102580) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 1130525562596212762) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130745) (lf 882787994900365334) (lf 16712130745) (lf 16712130745)) (lf 1026906483658752028)) (node (node (lf 94569074278532) (lf 1035951066443415610) (lf 94569074278532) (lf 94569074278532)) (node (lf 9003002018649834406084) (lf 16845226032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309873) (lf 972878685588357156) (lf 3309873) (lf 3309873)) (lf 94564040146984))) (node (node (node (lf 221195) (lf 1008900880973856812) (lf 221195) (lf 221195)) (node (lf 1387137825643986964) (lf 1008923971389489238) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105785658228184424664121374) (lf 111055640723464) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3449251)) (node (node (lf 5704687637) (lf 1026926274868150324) (lf 5704687637) (lf 5704687637)) (node (lf 1581240) (lf 1130512367516958732) (lf 1581240) (lf 1581240)) (node (lf 13503584176538181550126) (lf 7969885229540465754124) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 117656804573256)) (node (node (lf 120956816359564) (lf 100061598515254) (lf 120956816359564) (lf 120956816359564)) (node (lf 112163810721930) (lf 138003608223776) (lf 112163810721930) (lf 112163810721930)) (node (lf 3318163) (lf 855785094336987158) (lf 3318163) (lf 3318163)) (lf 1116978477548388380)) (node (node (lf 819750800901554310) (lf 8265105220901695832128) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 122610110881943) (lf 138001460871230) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211591) (lf 7969876236634862157862) (lf 3211591) (lf 3211591)) (lf 7113965608)))) (node (node (node (node (lf 1204357) (lf 918839882200645672) (lf 1204357) (lf 1204357)) (node (lf 94569476931722) (lf 1008923970718318664) (lf 94569476931722) (lf 94569476931722)) (node (lf 66526426882121) (lf 1130525566756962392) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424597) (lf 909835988728627270) (lf 3424597) (lf 3424597))) (node (node (lf 7527046286980976582794) (lf 8486367059599694495788) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653868811560468630) (lf 1035951068054077536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181475939) (lf 104465953177608) (lf 7181475939) (lf 7181475939)) (lf 116557292929064)) (node (node (lf 963870386419851398) (lf 1117004865827602484) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 55531042086981) (lf 137998775877654) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859763) (lf 747678905225494548) (lf 1859763) (lf 1859763)) (lf 864776894657396764)) (node (node (lf 6509830173) (lf 105561572507706) (lf 6509830173) (lf 6509830173)) (node (lf 7449731143) (lf 1130511269750145062) (lf 7449731143) (lf 7449731143)) (node (lf 3277079) (lf 101166075904032) (lf 3277079) (lf 3277079)) (lf 918820094346887196))) (node (node (node (lf 4630585349) (lf 1117004865827602472) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 8486466156383682871372) (lf 1433647) (lf 1433647)) (node (lf 136904298930389) (lf 747678904554258440) (lf 136904298930389) (lf 136904298930389)) (lf 3473761)) (node (node (lf 1433759) (lf 8412724198492798189612) (lf 1433759) (lf 1433759)) (node (lf 532509) (lf 137999849668616) (lf 532509) (lf 532509)) (node (lf 125909316706469) (lf 5534689831825006821388) (lf 125909316706469) (lf 125909316706469)) (lf 116553870114827)) (node (node (lf 1269787) (lf 125351037190196) (lf 1269787) (lf 1269787)) (node (lf 56630687899719) (lf 137998776516630) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712130791) (lf 972878684514615316) (lf 16712130791) (lf 16712130791)) (lf 8264916049926136627228)) (node (node (lf 12013887651) (lf 116556688949306) (lf 12013887651) (lf 12013887651)) (node (lf 1744981) (lf 138000118693930) (lf 1744981) (lf 1744981)) (node (lf 3326247) (lf 972886377069330464) (lf 3326247) (lf 3326247)) (lf 8486511165991677591580))) (node (node (node (lf 319495) (lf 125352782102568) (lf 319495) (lf 319495)) (node (lf 11215841098488869093392) (lf 9150593983432754987092) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832738461) (lf 882787994900283400) (lf 14832738461) (lf 14832738461)) (lf 3285391)) (node (node (lf 10134659219) (lf 123151745237044) (lf 10134659219) (lf 10134659219)) (node (lf 105565935550622) (lf 16442572808) (lf 105565935550622) (lf 105565935550622)) (node (lf 2040037) (lf 6272568601973985820684) (lf 2040037) (lf 2040037)) (lf 125351036928011)) (node (node (lf 15944730714125) (lf 8456585268) (lf 15944730714125) (lf 15944730714125)) (node (lf 1477229061188665352) (lf 138000118136864) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2007261) (lf 6125057705276382412822) (lf 2007261) (lf 2007261)) (lf 85770363109404)) (node (node (lf 1026915284114751620) (lf 1117018059967332410) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9003002018649834291348) (lf 138001998348358) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3359031) (lf 828755801064947750) (lf 3359031) (lf 3359031)) (lf 94566456066088))) (node (node (node (lf 1269899) (lf 1116987273641361452) (lf 1269899) (lf 1269899)) (node (lf 11437512784544503578646) (lf 1035945570495938646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15034212566) (lf 765702099425329160) (lf 15034212566) (lf 15034212566)) (lf 3219847)) (node (node (lf 85771907383428) (lf 105561572507700) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033746499) (lf 137998105427980) (lf 5033746499) (lf 5033746499)) (node (lf 811091) (lf 7231799298206673846292) (lf 811091) (lf 811091)) (lf 117656804606038)) (node (node (lf 4228128799) (lf 8265105215404137693238) (lf 4228128799) (lf 4228128799)) (node (lf 182524098199620) (lf 137999715532836) (lf 182524098199620) (lf 182524098199620)) (node (lf 3178761) (lf 999900282413105174) (lf 3178761) (lf 3178761)) (lf 8412580074508629049372)) (node (node (lf 8486322024707295297670) (lf 105561572720704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 122609976533143) (lf 1130522266879852612) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408201) (lf 104465953177648) (lf 3408201) (lf 3408201)) (lf 864791188308672552))))) (node (node (node (node (node (lf 548869) (lf 4832313384) (lf 548869) (lf 548869)) (node (lf 1333088032240467976) (lf 1116998268758081600) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 9076770979996205891734) (lf 1130514570432561222) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195211) (lf 891820483057057840) (lf 3195211) (lf 3195211))) (node (node (lf 80999653353768227677749252) (lf 94564040261676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091735) (lf 1035951066443415642) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843297) (lf 101166210138120) (lf 1843297) (lf 1843297)) (lf 3441023)) (node (node (lf 116558702747780) (lf 123151745351732) (lf 116558702747780) (lf 116558702747780)) (node (lf 13624729795) (lf 1130494775867523092) (lf 13624729795) (lf 13624729795)) (node (lf 2056437) (lf 7231817312605183361044) (lf 2056437) (lf 2056437)) (lf 1026943869403299936)) (node (node (lf 4228112407) (lf 100064014712886) (lf 4228112407) (lf 4228112407)) (node (lf 13758980237) (lf 1130512369127571492) (lf 13758980237) (lf 13758980237)) (node (lf 3244301) (lf 8191246163922941165590) (lf 3244301) (lf 3244301)) (lf 954848888547246108))) (node (node (node (lf 1597575) (lf 105560230330408) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 136347495645256) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510288981) (lf 675616911396012040) (lf 6510288981) (lf 6510288981)) (node (lf 3424599) (lf 7969885260326791331908) (lf 3424599) (lf 3424599))) (node (node (lf 647199) (lf 1008900880974020652) (lf 647199) (lf 647199)) (node (lf 16644571321) (lf 134699569741832) (lf 16644571321) (lf 16644571321)) (node (lf 15504007363) (lf 122058139484168) (lf 15504007363) (lf 15504007363)) (lf 126450682626059)) (node (node (lf 2214780937) (lf 1035944469373550644) (lf 2214780937) (lf 2214780937)) (node (lf 125908377182403) (lf 134702523662358) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007253) (lf 8191102047635353419796) (lf 2007253) (lf 2007253)) (lf 1008892084880736284)) (node (node (lf 2617548835) (lf 7114129466) (lf 2617548835) (lf 2617548835)) (node (lf 15034056848) (lf 1130525563401519142) (lf 15034056848) (lf 15034056848)) (node (lf 3277083) (lf 104465953177632) (lf 3277083) (lf 3277083)) (lf 954848890023739420))) (node (node (node (lf 4630814725) (lf 1117009263874179112) (lf 4630814725) (lf 4630814725)) (node (lf 3154468903) (lf 9150593979034708475980) (lf 3154468903) (lf 3154468903)) (node (lf 136354476007636) (lf 891794094777597960) (lf 136354476007636) (lf 136354476007636)) (lf 3424613)) (node (node (lf 3288473613) (lf 864791188308672564) (lf 3288473613) (lf 3288473613)) (node (lf 35738356244535) (lf 16845832200) (lf 35738356244535) (lf 35738356244535)) (node (lf 65427854647335) (lf 6272559594774731063308) (lf 65427854647335) (lf 65427854647335)) (lf 136347495333899)) (node (node (lf 85232590957989897477251082) (lf 1026943867054456884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 127008023044291) (lf 137999044444186) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577650871) (lf 882786898207604756) (lf 16577650871) (lf 16577650871)) (lf 85765799706652)) (node (node (lf 55528894308389) (lf 117656200593466) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510599237843) (lf 138001863180336) (lf 121510599237843) (lf 121510599237843)) (node (lf 3244331) (lf 7969741127546529169444) (lf 3244331) (lf 3244331)) (lf 1116978477548781596))) (node (node (node (lf 4899020805) (lf 136347898544168) (lf 4899020805) (lf 4899020805)) (node (lf 3959857203) (lf 1117009264277127252) (lf 3959857203) (lf 3959857203)) (node (lf 53332690034719) (lf 101165404733448) (lf 53332690034719) (lf 53332690034719)) (lf 3391859)) (node (node (lf 12013723795) (lf 8456192052) (lf 12013723795) (lf 12013723795)) (node (lf 4362592305) (lf 137998104789004) (lf 4362592305) (lf 4362592305)) (node (lf 1630361895557480490) (lf 101164465258508) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 136347495383051)) (node (node (lf 1946329101) (lf 1008906378532044854) (lf 1946329101) (lf 1946329101)) (node (lf 58829979607107) (lf 134703328296992) (lf 58829979607107) (lf 58829979607107)) (node (lf 1720444884563509310) (lf 828753600967917590) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 85766739279900)) (node (node (lf 56628540153895) (lf 8456585274) (lf 56628540153895) (lf 56628540153895)) (node (lf 52232641470535) (lf 1103489673596534846) (lf 52232641470535) (lf 52232641470535)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935)) (lf 112155286732840)))) (node (node (node (node (lf 548875) (lf 6040272936) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 963886874261880904) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332287348821) (lf 1130525565549002822) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375437) (lf 891817192172601406) (lf 3375437) (lf 3375437))) (node (node (lf 112711552868493) (lf 94565114003500) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015642841239) (lf 126450951569498) (lf 105015642841239) (lf 105015642841239)) (node (lf 193520556769312) (lf 972868784883023880) (lf 193520556769312) (lf 193520556769312)) (lf 954848888546885643)) (node (node (lf 5838921751) (lf 136347495497780) (lf 5838921751) (lf 5838921751)) (node (lf 1613893) (lf 1103489670777962516) (lf 1613893) (lf 1613893)) (node (lf 2023651) (lf 891794094777696276) (lf 2023651) (lf 2023651)) (lf 123154363039840)) (node (node (lf 12819095707) (lf 963875879145439290) (lf 12819095707) (lf 12819095707)) (node (lf 14832738445) (lf 137999716040740) (lf 14832738445) (lf 14832738445)) (node (lf 3211535) (lf 972862187813208090) (lf 3211535) (lf 3211535)) (lf 1116978477548503068))) (node (node (node (lf 1597587) (lf 125351037042728) (lf 1597587) (lf 1597587)) (node (lf 3020201997) (lf 1117018059967332424) (lf 3020201997) (lf 3020201997)) (node (lf 66526963769417) (lf 76969035268104) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473755) (lf 7969903275824812474438) (lf 3473755) (lf 3473755))) (node (node (lf 1187975) (lf 8265096202707324796972) (lf 1187975) (lf 1187975)) (node (lf 34638576050203) (lf 134700240912392) (lf 34638576050203) (lf 34638576050203)) (node (lf 55531981545509) (lf 999906875724562440) (lf 55531981545509) (lf 55531981545509)) (lf 94567328596012)) (node (node (lf 5972959253) (lf 117653784674356) (lf 5972959253) (lf 5972959253)) (node (lf 1026937276964839618) (lf 1130511268676403222) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8121147479) (lf 882786895388868628) (lf 8121147479) (lf 8121147479)) (lf 85770363011100)) (node (node (lf 11208532131) (lf 1008918473160097850) (lf 11208532131) (lf 11208532131)) (node (lf 6107619411) (lf 1130507971483648042) (lf 6107619411) (lf 6107619411)) (node (lf 3195173) (lf 118759604551712) (lf 3195173) (lf 3195173)) (lf 8486466129995403804700))) (node (node (node (lf 11074183301) (lf 7114276904) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1117004866230616140) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224209946) (lf 81371242594312) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3359079)) (node (node (lf 1187981) (lf 100062672109620) (lf 1187981) (lf 1187981)) (node (lf 96111964126363120197550110) (lf 134703462531080) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16577781959) (lf 7231790286609372577804) (lf 16577781959) (lf 16577781959)) (lf 105557411708939)) (node (node (lf 86871888846986) (lf 123153758814260) (lf 86871888846986) (lf 86871888846986)) (node (lf 1035945575395639430) (lf 1130512368456482842) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 206716307161176) (lf 7231817313704694988822) (lf 206716307161176) (lf 206716307161176)) (lf 954848888547082268)) (node (node (lf 88255274414894044026257412) (lf 136347495645242) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 121510599237781) (lf 134704670638128) (lf 121510599237781) (lf 121510599237781)) (node (lf 3211569) (lf 972867685371478052) (lf 3211569) (lf 3211569)) (lf 94561892663336))) (node (node (node (lf 79791760605864921497911300) (lf 918828887084269612) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100067571941522) (lf 117656200626262) (lf 100067571941522) (lf 100067571941522)) (node (lf 69825364451359) (lf 12348293128) (lf 69825364451359) (lf 69825364451359)) (lf 3375481)) (node (node (lf 1220629) (lf 963875879145439284) (lf 1220629) (lf 1220629)) (node (lf 12953567416) (lf 137998104920076) (lf 12953567416) (lf 12953567416)) (node (lf 61030076833839) (lf 828753600296828940) (lf 61030076833839) (lf 61030076833839)) (lf 105562176553024)) (node (node (lf 120956816408724) (lf 864791190053584950) (lf 120956816408724) (lf 120956816408724)) (node (lf 99740291233317385788735498) (lf 134704670638112) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3227907) (lf 765694403246637078) (lf 3227907) (lf 3227907)) (lf 1008892084880883740)) (node (node (lf 88859811120685952352403462) (lf 1116998268757803072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103367511432038939215151126) (lf 1103500668712976446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227973) (lf 999900283486847014) (lf 3227973) (lf 3227973)) (lf 123151745187880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495383080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532267569981440010) (lf 1117009263874179144) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 53332287348809) (lf 1130525565817438282) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490125) (lf 972885284000301124) (lf 3490125) (lf 3490125))) (node (node (lf 6346382602072256233604) (lf 864785692495446060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651925142) (lf 9150612004428334268512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709958095064) (lf 12348424200) (lf 123709958095064) (lf 123709958095064)) (lf 85770362912779)) (node (node (lf 819742003734659206) (lf 1008918473160097844) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 42336097181701) (lf 1103500665894404116) (lf 42336097181701) (lf 42336097181701)) (node (lf 2056403) (lf 6272631656766815633428) (lf 2056403) (lf 2056403)) (lf 85765396955164)) (node (node (lf 14966841503) (lf 1035933474257109050) (lf 14966841503) (lf 14966841503)) (node (lf 6375989323) (lf 138001058676774) (lf 6375989323) (lf 6375989323)) (node (lf 3326223) (lf 7969885237237047148570) (lf 3326223) (lf 3326223)) (lf 918820091930968092))) (node (node (node (lf 872488965) (lf 112156226453544) (lf 872488965) (lf 872488965)) (node (lf 11611226252) (lf 136347898544200) (lf 11611226252) (lf 11611226252)) (node (lf 123709622509781) (lf 693635708220506120) (lf 123709622509781) (lf 123709622509781)) (node (lf 3375457) (lf 972888577569128522) (lf 3375457) (lf 3375457))) (node (node (lf 1433739) (lf 1035922479141044268) (lf 1433739) (lf 1433739)) (node (lf 483357) (lf 16844587016) (lf 483357) (lf 483357)) (node (lf 195719848296484) (lf 108859033698312) (lf 195719848296484) (lf 195719848296484)) (lf 9328607284)) (node (node (lf 1261056275651919880) (lf 1117010363385823284) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1026937276964839556) (lf 1130522263792844822) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7986798679) (lf 882806691967041556) (lf 7986798679) (lf 7986798679)) (lf 774704902646890524)) (node (node (lf 11476983971) (lf 1008922871206674490) (lf 11476983971) (lf 11476983971)) (node (lf 14430134467) (lf 1103500667370799146) (lf 14430134467) (lf 14430134467)) (node (lf 3227943) (lf 999906875724562464) (lf 3227943) (lf 3227943)) (lf 1116978477548650524))) (node (node (node (lf 1105927) (lf 123153758814248) (lf 1105927) (lf 1105927)) (node (lf 12819226791) (lf 116555346821204) (lf 12819226791) (lf 12819226791)) (node (lf 15101304989) (lf 747680004065902600) (lf 15101304989) (lf 15101304989)) (lf 3441003)) (node (node (lf 3422724115) (lf 116553870164020) (lf 3422724115) (lf 3422724115)) (node (lf 106115691372719) (lf 138003205521416) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892581) (lf 8191020978444014092300) (lf 1892581) (lf 1892581)) (lf 9060433978)) (node (node (lf 18143888236565) (lf 126450951569460) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166948361) (lf 137999044952090) (lf 48933166948361) (lf 48933166948361)) (node (lf 16711884985) (lf 891795194289324054) (lf 16711884985) (lf 16711884985)) (lf 1035913683047710748)) (node (node (lf 125355869642914) (lf 123152416636986) (lf 125355869642914) (lf 125355869642914)) (node (lf 9003002018649834406036) (lf 138001461477438) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3391797) (lf 7969885242734605287460) (lf 3391797) (lf 3391797)) (lf 1008900880973791272))) (node (node (node (lf 352267) (lf 1026915279751774252) (lf 352267) (lf 352267)) (node (lf 1499191) (lf 9150593984532266614870) (lf 1499191) (lf 1499191)) (node (lf 105785658228184424395685918) (lf 118753161641992) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3473785)) (node (node (lf 46732801187861) (lf 1035933474257109044) (lf 46732801187861) (lf 46732801187861)) (node (lf 1597507) (lf 1130514566540247052) (lf 1597507) (lf 1597507)) (node (lf 974947) (lf 972854492708667404) (lf 974947) (lf 974947)) (lf 123154362794056)) (node (node (lf 1302559) (lf 1008906378532159542) (lf 1302559) (lf 1302559)) (node (lf 13624688778) (lf 16845226016) (lf 13624688778) (lf 13624688778)) (node (lf 3350935) (lf 882806692101259286) (lf 3350935) (lf 3350935)) (lf 85770363158556)) (node (node (lf 1035923583015338118) (lf 9150548936441364922432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311441649815) (lf 1103490773510832196) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227975) (lf 7969885243834116915238) (lf 3227975) (lf 3227975)) (lf 136347495333928)))) (node (node (node (node (lf 1335429) (lf 963875879145439272) (lf 1335429) (lf 1335429)) (node (lf 95668988559498) (lf 1117010363385823304) (lf 95668988559498) (lf 95668988559498)) (node (lf 5973401673) (lf 134704670818392) (lf 5973401673) (lf 5973401673)) (node (lf 3473749) (lf 972886383511928902) (lf 3473749) (lf 3473749))) (node (node (lf 7527046286980775231620) (lf 864785693569187884) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 136902151184567) (lf 1117015860944126048) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181492323) (lf 107764488110088) (lf 7181492323) (lf 7181492323)) (lf 117656804573224)) (node (node (lf 7896026205551422750854) (lf 112158642372660) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926090784102505085681668) (lf 1130493676490096662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1728691) (lf 828753600833699860) (lf 1728691) (lf 1728691)) (lf 85766739132444)) (node (node (lf 4362346513) (lf 117653516124218) (lf 4362346513) (lf 4362346513)) (node (lf 7449862223) (lf 1130512369261789222) (lf 7449862223) (lf 7449862223)) (node (lf 3293463) (lf 972867685371379744) (lf 3293463) (lf 3293463)) (lf 7896161312436369653788))) (node (node (node (lf 1409392645) (lf 116554273030184) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 9150548943038434689100) (lf 3288719403) (lf 3288719403)) (node (lf 1117015867454570708) (lf 81367081844744) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3490145)) (node (node (lf 783713206245867654) (lf 9150593961442522431532) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 434221) (lf 138000118136840) (lf 434221) (lf 434221)) (node (lf 15369543845) (lf 5682263784414951669772) (lf 15369543845) (lf 15369543845)) (lf 117653515960331)) (node (node (lf 50031738724379) (lf 126450683035700) (lf 50031738724379) (lf 50031738724379)) (node (lf 98530627489893313900199942) (lf 137999044313114) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712130775) (lf 999900282278887444) (lf 16712130775) (lf 16712130775)) (lf 8412490002516081475612)) (node (node (lf 15235113123) (lf 117653784674362) (lf 15235113123) (lf 15235113123)) (node (lf 1531272257522516036) (lf 16443179056) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3408169) (lf 999907975236206624) (lf 3408169) (lf 3408169)) (lf 9150593952646429409308))) (node (node (node (lf 581639) (lf 126450951569448) (lf 581639) (lf 581639)) (node (lf 11215908654132681342992) (lf 1008922873220038740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1826911) (lf 891795194289242120) (lf 1826911) (lf 1826911)) (lf 3309935)) (node (node (lf 10403094675) (lf 125351036928052) (lf 10403094675) (lf 10403094675)) (node (lf 105565935485086) (lf 16845225992) (lf 105565935485086) (lf 105565935485086)) (node (lf 16644882660) (lf 675616913140924428) (lf 16644882660) (lf 16644882660)) (lf 126450682773515)) (node (node (lf 1946378261) (lf 136347898544180) (lf 1946378261) (lf 1946378261)) (node (lf 1477229061188648968) (lf 16844718112) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16779215068) (lf 6272631657866327261206) (lf 16779215068) (lf 16779215068)) (lf 7527091322972686172188)) (node (node (lf 125355869642884) (lf 125352782102586) (lf 125355869642884) (lf 125355869642884)) (node (lf 1761367) (lf 138002266783818) (lf 1761367) (lf 1761367)) (node (lf 3211583) (lf 101166210220070) (lf 3211583) (lf 3211583)) (lf 100059182432296))) (node (node (node (lf 1400971) (lf 94566456131628) (lf 1400971) (lf 1400971)) (node (lf 105015777091763) (lf 1117010363385987158) (lf 105015777091763) (lf 105015777091763)) (node (lf 123160269340830) (lf 90163174998024) (lf 123160269340830) (lf 123160269340830)) (lf 3416479)) (node (node (lf 954848892909928580) (lf 112155286896692) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 13356277955) (lf 1130485979774369812) (lf 13356277955) (lf 13356277955)) (node (lf 811059) (lf 7305586274501646270484) (lf 811059) (lf 811059)) (lf 1008923973335646294)) (node (node (lf 6375612447) (lf 8412679167994082541622) (lf 6375612447) (lf 6375612447)) (node (lf 182524098199564) (lf 138001058660388) (lf 182524098199564) (lf 182524098199564)) (node (lf 3211529) (lf 7453367393773962166294) (lf 3211529) (lf 3211529)) (lf 8486367050803601473564)) (node (node (lf 26940786663461) (lf 8486511185782886891584) (lf 26940786663461) (lf 26940786663461)) (node (lf 135804116066455) (lf 1103503967650562116) (lf 135804116066455) (lf 135804116066455)) (node (lf 3424585) (lf 108863999754288) (lf 3424585) (lf 3424585)) (lf 918834384642424872))))) (node (node (node (node (node (lf 548871) (lf 112155286781992) (lf 548871) (lf 548871)) (node (lf 1333091880732508168) (lf 105561572851776) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 9076798002144061472918) (lf 1103500669249847366) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3260747) (lf 972885277557686320) (lf 3260747) (lf 3260747))) (node (node (lf 81000833945388945089052676) (lf 1008900880973905964) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802505339063) (lf 1117015860944044122) (lf 135802505339063) (lf 135802505339063)) (node (lf 193520556818520) (lf 855775192826560520) (lf 193520556818520) (lf 193520556818520)) (lf 85765396856843)) (node (node (lf 1237015) (lf 125351037042740) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 1130496974890811412) (lf 14161600707) (lf 14161600707)) (node (lf 2007251) (lf 7969687075554907602964) (lf 2007251) (lf 2007251)) (lf 1035951068658057312)) (node (node (lf 6375596055) (lf 105557948629050) (lf 6375596055) (lf 6375596055)) (node (lf 112713566560397) (lf 1130514568150859812) (lf 112713566560397) (lf 112713566560397)) (node (lf 3293453) (lf 7969903249436533407766) (lf 3293453) (lf 3293453)) (lf 85767947354140))) (node (node (node (lf 1335435) (lf 105561572507688) (lf 1335435) (lf 1335435)) (node (lf 3020251149) (lf 8456454216) (lf 3020251149) (lf 3020251149)) (node (lf 66526426865737) (lf 76967961526280) (lf 66526426865737) (lf 66526426865737)) (node (lf 3359067) (lf 8191246189211708604484) (lf 3359067) (lf 3359067))) (node (node (lf 647215) (lf 1116987273641525292) (lf 647215) (lf 647215)) (node (lf 4228341803) (lf 137998104625160) (lf 4228341803) (lf 4228341803)) (node (lf 15504007331) (lf 12348932104) (lf 15504007331) (lf 15504007331)) (lf 9329000488)) (node (node (lf 5972959255) (lf 116555346772020) (lf 5972959255) (lf 5972959255)) (node (lf 125908377247941) (lf 138001058545686) (lf 125908377247941) (lf 125908377247941)) (node (lf 2023543) (lf 765693303735009300) (lf 2023543) (lf 2023543)) (lf 1026906483658653724)) (node (node (lf 2885984291) (lf 136347495497786) (lf 2885984291) (lf 2885984291)) (node (lf 1728595) (lf 137999850258470) (lf 1728595) (lf 1728595)) (node (lf 3178785) (lf 107764488110112) (lf 3178785) (lf 3178785)) (lf 9150539909450900865052))) (node (node (node (lf 10000375941) (lf 116556688949288) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 1008918475173527628) (lf 4228243499) (lf 4228243499)) (node (lf 52232909840411) (lf 909808493555515400) (lf 52232909840411) (lf 52232909840411)) (lf 3457381)) (node (node (lf 2214731785) (lf 954863182198259764) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956091) (lf 138001460477960) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400242012121219110) (lf 666609713886167052) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 8456142859)) (node (node (lf 85232590957989897410068490) (lf 1035951066443415604) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117661100425350) (lf 138001058578458) (lf 117661100425350) (lf 117661100425350)) (node (lf 2039929) (lf 7969885233938512265236) (lf 2039929) (lf 2039929)) (lf 864776894657495068)) (node (node (lf 55528894341157) (lf 125351037190202) (lf 55528894341157) (lf 55528894341157)) (node (lf 119311307530437) (lf 134703462531120) (lf 119311307530437) (lf 119311307530437)) (node (lf 3309867) (lf 7969759141945038684196) (lf 3309867) (lf 3309867)) (lf 85770363551772))) (node (node (node (lf 40134925950981) (lf 94561892728876) (lf 40134925950981) (lf 40134925950981)) (node (lf 3959873587) (lf 1026938369496268886) (lf 3959873587) (lf 3959873587)) (node (lf 69825498701911) (lf 90162369658888) (lf 69825498701911) (lf 69825498701911)) (lf 3424627)) (node (node (lf 14161207443) (lf 105557948629044) (lf 14161207443) (lf 14161207443)) (node (lf 4362592289) (lf 1130493675819008012) (lf 4362592289) (lf 4362592289)) (node (lf 13355938164155175485482) (lf 891789696731185164) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 9060728890)) (node (node (lf 86322065875085) (lf 1035927976698921014) (lf 86322065875085) (lf 86322065875085)) (node (lf 99739700883462732043010058) (lf 138001863180320) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3187075) (lf 7231871356900223533078) (lf 3187075) (lf 3187075)) (lf 918820090991296540)) (node (node (lf 88858040197222780681601030) (lf 954868679756546112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 52232641372183) (lf 1130511271360757822) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 891813892429758502) (lf 3547567) (lf 3547567)) (lf 116553870114856)))) (node (node (node (node (lf 286739) (lf 123151745237032) (lf 286739) (lf 286739)) (node (lf 90067113590792198824411146) (lf 116554273030216) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48934106603593) (lf 138001997742150) (lf 48934106603593) (lf 48934106603593)) (node (lf 3391821) (lf 972881985465417790) (lf 3391821) (lf 3391821))) (node (node (lf 112710479093893) (lf 1116987273641410604) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642742935) (lf 126452293746778) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321437) (lf 999890383049900040) (lf 15101321437) (lf 15101321437)) (lf 85767946993675)) (node (node (lf 84023517546408279781031942) (lf 8456306740) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 42336097181763) (lf 1103490770289606676) (lf 42336097181763) (lf 42336097181763)) (node (lf 2023635) (lf 972858889278324756) (lf 2023635) (lf 2023635)) (lf 1117019160485757030)) (node (node (lf 14966579355) (lf 105559156588602) (lf 14966579355) (lf 14966579355)) (node (lf 121509793800333) (lf 1130496976098770982) (lf 121509793800333) (lf 121509793800333)) (node (lf 3244303) (lf 828753601236353050) (lf 3244303) (lf 3244303)) (lf 85770363273244))) (node (node (node (lf 1597603) (lf 7114129448) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 126452293746760) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510288969) (lf 101164465094664) (lf 6510288969) (lf 6510288969)) (node (lf 3277151) (lf 8191327255104513048646) (lf 3277151) (lf 3277151))) (node (node (lf 1302673) (lf 9150539918246993887276) (lf 1302673) (lf 1302673)) (node (lf 532539) (lf 137998775795720) (lf 532539) (lf 532539)) (node (lf 195719848542276) (lf 909835981346619400) (lf 195719848542276) (lf 195719848542276)) (lf 94567060275244)) (node (node (lf 5972860937) (lf 1008923970718318644) (lf 5972860937) (lf 5972860937)) (node (lf 954875284410613892) (lf 1130512368188047382) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121147447) (lf 891794094777827348) (lf 8121147447) (lf 8121147447)) (lf 774704901304713244)) (node (node (lf 11476967587) (lf 112157300195386) (lf 11476967587) (lf 11476967587)) (node (lf 14430150867) (lf 1130511270018580522) (lf 14430150867) (lf 14430150867)) (node (lf 3227941) (lf 122058139484192) (lf 3227941) (lf 3227941)) (lf 963856090620674076))) (node (node (node (lf 13221666949) (lf 136347495645224) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 8265105231896812109908) (lf 7449600047) (lf 7449600047)) (node (lf 1558295504352788506) (lf 693636807732150280) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3408231)) (node (node (lf 1204243) (lf 105557411708980) (lf 1204243) (lf 1204243)) (node (lf 96114251527134608856825886) (lf 138001997414408) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 16577781927) (lf 7305577262904345001996) (lf 16577781927) (lf 16577781927)) (lf 9060286522)) (node (node (lf 85772310036618) (lf 125351439925300) (lf 85772310036618) (lf 85772310036618)) (node (lf 48933166964805) (lf 1130514567479771162) (lf 48933166964805) (lf 48933166964805)) (node (lf 25233924184) (lf 738672804677025814) (lf 25233924184) (lf 25233924184)) (lf 85767947190300)) (node (node (lf 125905692565667) (lf 8456454202) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311307415701) (lf 138003205521456) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244337) (lf 882806693040783396) (lf 3244337) (lf 3244337)) (lf 864785690750451752))) (node (node (node (lf 1138699) (lf 954857684640104492) (lf 1138699) (lf 1138699)) (node (lf 3557187621) (lf 8412724221582542372950) (lf 3557187621) (lf 3557187621)) (node (lf 69825364418639) (lf 107756703186952) (lf 69825364418639) (lf 69825364418639)) (lf 3408249)) (node (node (lf 3557007381) (lf 105559156588596) (lf 3557007381) (lf 3557007381)) (node (lf 12953567416) (lf 1130507969470382092) (lf 12953567416) (lf 12953567416)) (node (lf 69826438324303) (lf 7969759128750899150860) (lf 69826438324303) (lf 69826438324303)) (lf 105561572507659)) (node (node (lf 120956816408716) (lf 8486367065097252634678) (lf 120956816408716) (lf 120956816408716)) (node (lf 112163810721930) (lf 138003205521440) (lf 112163810721930) (lf 112163810721930)) (node (lf 3252619) (lf 882787994900496406) (lf 3252619) (lf 3252619)) (lf 1026906483658801180)) (node (node (lf 127005338427555) (lf 8265096213702441074752) (lf 127005338427555) (lf 127005338427555)) (node (lf 119311441748119) (lf 1130522266477199422) (lf 119311441748119) (lf 119311441748119)) (node (lf 3342661) (lf 101166210727974) (lf 3342661) (lf 3342661)) (lf 125351036878888)))) (node (node (node (node (lf 1106053) (lf 8456192040) (lf 1106053) (lf 1106053)) (node (lf 783720904639398026) (lf 116556688949320) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526963769431) (lf 138002266177610) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375445) (lf 999906881764573252) (lf 3375445) (lf 3375445))) (node (node (lf 7526974222789667537028) (lf 8265006130714777223212) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076626847213796245654) (lf 1026943868799320160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1859683) (lf 108856349163528) (lf 1859683) (lf 1859683)) (lf 105562176487464)) (node (node (lf 963857191810515078) (lf 1026932871938015284) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 55531042054213) (lf 137998642298900) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056371) (lf 738671705970737172) (lf 2056371) (lf 2056371)) (lf 819740897712603164)) (node (node (lf 999903581552459926) (lf 105560230330426) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7449731147) (lf 1130507971215212582) (lf 7449731147) (lf 7449731147)) (node (lf 3211543) (lf 747687700647411744) (lf 3211543) (lf 3211543)) (lf 8486421093999130017820))) (node (node (node (lf 1409359877) (lf 1026932871938015272) (lf 1409359877) (lf 1409359877)) (node (lf 95119165653132) (lf 7896161338824648720460) (lf 95119165653132) (lf 95119165653132)) (node (lf 136903762043093) (lf 81366008102920) (lf 136903762043093) (lf 136903762043093)) (lf 3408225)) (node (node (lf 1302663) (lf 94565114265644) (lf 1302663) (lf 1302663)) (node (lf 532533) (lf 134701180551176) (lf 532533) (lf 532533)) (node (lf 15369789637) (lf 999917870841004040) (lf 15369789637) (lf 15369789637)) (lf 105557411659787)) (node (node (lf 1261056276323024904) (lf 117656200593460) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1630279) (lf 1103503964563554326) (lf 1630279) (lf 1630279)) (node (lf 7986798647) (lf 891813891221798932) (lf 7986798647) (lf 7986798647)) (lf 7822194192156302082076)) (node (node (lf 12013854883) (lf 116555346772026) (lf 12013854883) (lf 12013854883)) (node (lf 14430134419) (lf 1130522265135022122) (lf 14430134419) (lf 14430134419)) (node (lf 3260711) (lf 107759522054176) (lf 3260711) (lf 3260711)) (lf 85770363420700))) (node (node (node (lf 73735) (lf 125351439925288) (lf 73735) (lf 73735)) (node (lf 104465350082726) (lf 1117009263874228308) (lf 104465350082726) (lf 104465350082726)) (node (lf 14832804045) (lf 82466593488904) (lf 14832804045) (lf 14832804045)) (lf 3457387)) (node (node (lf 1812127763) (lf 117653516009524) (lf 1812127763) (lf 1812127763)) (node (lf 106115691372703) (lf 134705073340424) (lf 106115691372703) (lf 106115691372703)) (node (lf 16711999717) (lf 666609718046916620) (lf 16711999717) (lf 16711999717)) (lf 6040272907)) (node (node (lf 18143888236557) (lf 1117019159478976564) (lf 18143888236557) (lf 18143888236557)) (node (lf 1477229061188665412) (lf 137999715434528) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1121531563521802424) (lf 972859988789952534) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 85769020932124)) (node (node (lf 1026915284114751620) (lf 1117015860944044090) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9002984002601856041108) (lf 134703329247300) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3473717) (lf 8191327236412815376420) (lf 3473717) (lf 3473717)) (lf 1035922479140667432))) (node (node (node (lf 614411) (lf 1035922479140732972) (lf 614411) (lf 614411)) (node (lf 34638307581975) (lf 1008923972731666518) (lf 34638307581975) (lf 34638307581975)) (node (lf 105785658223678075989245982) (lf 122052099178504) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3506553)) (node (node (lf 117108525670547) (lf 105560230330420) (lf 117108525670547) (lf 117108525670547)) (node (lf 4765294659) (lf 1103500665357533196) (lf 4765294659) (lf 4765294659)) (node (lf 974931) (lf 675621310113693716) (lf 974931) (lf 974931)) (lf 1008922873824018516)) (node (node (lf 2214846491) (lf 100062672257078) (lf 2214846491) (lf 2214846491)) (node (lf 1679437) (lf 1130496975964553252) (lf 1679437) (lf 1679437)) (node (lf 3514795) (lf 891813891356016662) (lf 3514795) (lf 3514795)) (lf 7527136358968959959068)) (node (node (lf 1035927981061849222) (lf 963875881829974080) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 135804250415255) (lf 1130512371275055172) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293511) (lf 8191327237512327004198) (lf 3293511) (lf 3293511)) (lf 8456142888)))) (node (node (node (node (lf 1597573) (lf 105559156588584) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 117656200593480) (lf 1417261) (lf 1417261)) (node (lf 8120901719) (lf 138003205701720) (lf 8120901719) (lf 8120901719)) (node (lf 3490133) (lf 999907981276201030) (lf 3490133) (lf 3490133))) (node (node (lf 253969) (lf 9150449846254446313516) (lf 253969) (lf 253969)) (node (lf 12886417590) (lf 123153758896224) (lf 12886417590) (lf 12886417590)) (node (lf 15504023779) (lf 108863999754248) (lf 15504023779) (lf 15504023779)) (lf 123154362794024)) (node (node (lf 2214780949) (lf 116554273030196) (lf 2214780949) (lf 2214780949)) (node (lf 97926681079912863791333380) (lf 1130494776001740822) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9224480056518695862450) (lf 7231871355800711905300) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 918820090991149084)) (node (node (lf 6510092321) (lf 123151745351738) (lf 6510092321) (lf 6510092321)) (node (lf 1843405) (lf 1130514568285077542) (lf 1843405) (lf 1843405)) (node (lf 3490073) (lf 91262686642208) (lf 3490073) (lf 3490073)) (lf 954848888949997596))) (node (node (node (lf 2483134469) (lf 1008922871206674472) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 963882478899740748) (lf 3288719399) (lf 3288719399)) (node (lf 123159866687700) (lf 101165002031112) (lf 123159866687700) (lf 123159866687700)) (lf 3514795)) (node (node (lf 1187857) (lf 1026915281496997932) (lf 1187857) (lf 1187857)) (node (lf 434205) (lf 16442064904) (lf 434205) (lf 434205)) (node (lf 1099004218327990436) (lf 666609712812425228) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 6040223755)) (node (node (lf 50031738740763) (lf 7114276916) (lf 50031738740763) (lf 50031738740763)) (node (lf 98531217785703672605851654) (lf 1130493676758532122) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712130743) (lf 7305793440084505690132) (lf 16712130743) (lf 16712130743)) (lf 8486276978811053899804)) (node (node (lf 1351717) (lf 1008923970718318650) (lf 1351717) (lf 1351717)) (node (lf 1531272257522515988) (lf 16845832240) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3457321) (lf 999917870841004064) (lf 3457321) (lf 3457321)) (lf 1008892086894460956))) (node (node (node (lf 1237127) (lf 126452293746728) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681310224) (lf 9150611997831264501844) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332690034775) (lf 909809593067159560) (lf 53332690034775) (lf 53332690034775)) (lf 3342703)) (node (node (lf 12013707411) (lf 126450682773556) (lf 12013707411) (lf 12013707411)) (node (lf 864796144030826654) (lf 1103463281961631756) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 61030076604459) (lf 7231799293808627335180) (lf 61030076604459) (lf 61030076604459)) (lf 9060565050)) (node (node (lf 1946378253) (lf 864791188308705334) (lf 1946378253) (lf 1946378253)) (node (lf 1663051) (lf 16443179040) (lf 1663051) (lf 1663051)) (node (lf 69826438225983) (lf 738672805482364950) (lf 69826438225983) (lf 69826438225983)) (lf 7822239228152575868956)) (node (node (lf 1368103) (lf 1117019159478976570) (lf 1368103) (lf 1368103)) (node (lf 52232775721031) (lf 134704671424600) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244351) (lf 891803990382477350) (lf 3244351) (lf 3244351)) (lf 3892740136))) (node (node (node (lf 1663115) (lf 864785690750566444) (lf 1663115) (lf 1663115)) (node (lf 101717107957927) (lf 117656200757334) (lf 101717107957927) (lf 101717107957927)) (node (lf 15034212510) (lf 101166075904008) (lf 15034212510) (lf 15034212510)) (lf 3359103)) (node (node (lf 116558702747794) (lf 116553870278708) (lf 116558702747794) (lf 116558702747794)) (node (lf 13624713411) (lf 1130488178797658132) (lf 13624713411) (lf 13624713411)) (node (lf 679987) (lf 7969669061156398088212) (lf 679987) (lf 679987)) (lf 1035945568885194763)) (node (node (lf 2080595991) (lf 963870384271835190) (lf 2080595991) (lf 2080595991)) (node (lf 182524098150412) (lf 1130507971080994852) (lf 182524098150412) (lf 182524098150412)) (node (lf 3227913) (lf 7969876227838769135638) (lf 3227913) (lf 3227913)) (lf 864776897476165660)) (node (node (lf 22542605918217) (lf 9150593972437638709312) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076798002144061571270) (lf 1130525565414785092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3457353) (lf 118759604551728) (lf 3457353) (lf 3457353)) (lf 1035927976698888232))))))
set_option maxRecDepth 524288 in
private def p23456 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb840a18367016a054c1bb808301362baa782c67b0b853b8677085b49e07016c7754f01973e2b4477580c91cb53bfe0bb81570152021c77ec58b0cf2160277dc397073630122bac5f9015215d42ca4ed38b6216e42b385730af617dc7694ef98ade3bde2c780a89deb02a42c5858f0ace15bc2bd85f51da73b4c0364ef38cd617d2778c5b90c6217da777c05b00ba2e72776c1a304393bae0d581e89dd3130c17d83429d6701e47594ee785f60f9c1a14ee59d0e094c015821c9dc7094c10e4edf87f6120a76ec39707363b5e5e58e6117911ac67308c0c800f16dc00386b105e60b641478ede9d1b3b740544bbf8b062e0e33d85cc90af01fc05e46b19d86077412a80610ab20a0c16c82e103e60b8c0598175032a063401781a3035a05bc1ba86b110ae2d745a28aed16f62ea45e88bcb02ae111c112873890af016442b8b83177e08841118ae6970701645c38e8d1dad215e2ac816f15d62ddc5a18b5b17662ee41148157088e1ce2358c191016607745c18b20800f09540308007035a1ac442b81911dbd16662cc8ee18cd6163a76fcb27158a04945b0485784aa215c03c806101793b762c9825d0ba715cc2e94edb9db62d4c0c38b189db705fc0c18b389da7001419f4ebd80e601d45a14bdd835a01240e9400784aa01e4030800705c20a0c42b80bc970b13a443b4505968605fc59040078322001c58e8b57024a2ae2003c191000e2d7459181251581001e2db825500f23b440038505034e06340c8819502ea08cc03082210d6201e45938059177e3acc5ee4b7d84aa0184358c28303e5141612a806103e60a0c5d5400784aa01e476882330b6e0074015802f1d6e14145be80af02ea065404c809506ea0ddc0a9800703221ac2003c02b1d6e068c12a8ed1046601d41248b8500b2001c7468b4517a22f2c06b839d088e137c1b58ebd0285169632d85a49d1b080c1108ad1177f092403a839709be22dc10885c30ad6163405480cb167a111c5b9400796f62cfc5ab8b8b170e035c065800696fb0954170828316fa2efc1018ac4970b0954768823317060b84141828f164d2e0e0158eb7005e06540c8837516462c7458c8b311672088426f8447116d1ac67698b208a0b095403c8ed1046601842db86b1050607c476a85051db22eaa42bc0af1d19141676a802f003a01e428985050fe6033404c838b069220bc25f8b83038e215a5c1cb8315720d445c24ed9841a205c27488109dab1f643ed84e90fad1ac60158eb7005e007412a80791da208cc16c8e9705c20b8c04c809502ea06540c8837702a60dd476a8b2316422c6c59c8b1d16322cc4121807501960e7422382210d623a9276ac23300b23b4c76a8ed7849201d45e58b8716d6305411080cb073a3a9276ac4df0fb20acc4094ed396b62ea45a18bb91766032c121807301ae001e1ce8447000d3b460da821c9d9f07145374ec984ea0b8c7644e599cb20962766c23f00b602a4752858f05c615bc16c85b504ea079a765c25505c20b7414182f29d93096472c81e69d8f19e42d84ec58cf6168a761c235047201f41298ebe9d8308e475fc1af043917c633c85f08c0f168c2b8c67b0b19001e0a185a30b4a15ac2b8858d0c0e02a400383668b6f16dc5f14ebd8b4a196c303414d80f60532750cea102ae01e457d4ebb85e60b622dbc5b701723aea2dbc5b71d772dd456e8ebb03223ae275dc2e1050a3ae60928b3a9d6f063474345b7817616dc5ba8add0256049458b8b3b1d33036c08a45b7850a3a622cdc59b0cb616da75ac6810cc5077603e81dc9d670e141b84eb18ae616e2757c6830ca719f43294ead850a0452755c5b9015215cc2c941dd84a608620eac1d5003a0772753c07b1d4d3aa60d581e69d4f038c0a84ea584b23a8e05485cb0cf2162a750c15302aa055c58b8afb008e025274fc399072a3a766078e61182d3a6e05b80b905c13a6659d8b75024a2b7274bc0af01620b8274ac0611d270954748c1ad03e53a3e1e781009d1b0bcc16e4e8b8a5215e42b14e89803e00bc0e94e8780f6054271fce4d08090b6e2948e3e85b30b6c05d82d89d0b10b47354e838a4a10dc2ab41b9836e06e428f45798af219fa740c19b091139fe29585488acb14a42b24e7d8cde175633e85d48af315e4336854c87d714d419d83ea9cf706542404e798a7e148414e85569cef14a42a64e758b3e0efa2edc6810bb539ce24386190cfa18da333c3ab077d09ee086827a8c37199c280459f8ce6186a2bbc5770b3d189e34086269ce3189c340866c9cdf185c311c6810c4512a6015802d095139b629c8419021a0fb2735c5491cd3121c733c6710ce618e2732c40f07520ef2731c01b005a0cba730c07f060a0dd272fc0db01f5397607d802b03b1396e12d8e598b62395e33c85ca899b018c1a484c98992133428f41b1836206cc28f4e5580c60d221a3c063068d394e03f837486df01fc1b744078a16100c4e14401880e143c2004e51891e1572727cad1088e2b62725c07f05fe392a726c06305fa0d22725c38106dd392628a85071c8f116c2ae4e458a9612c4721c66f0c8719f43214e4186c2113a71fc54b0ac638f63368e3b8d0219fa0a5c0e9029538e6216854e9c6f14bc2a649f387620ecc01849e9836a09440fd441b88be0eb4224441793d2105c20d89ea93d327a421689f293eb27d44ff841513d9) (q (ReplayFast.packedGroup 6 0x91c0a782d102a6178c31885930b5602a423081a09e7f015c753807b16362d8c5b98b5b0242091c58082d101ba178c0a7863102a6161e2c9858701520e541cc8f1d16d53cf60c6818f1e7a2d8c5b9855f16e93cf6753818d031e04947998b391e6f157c59d4f31968e3c8674380dd1d4e3c8457e8f2982562c6a75dcb471d4e028428b850b1d760a5414b818d04aa0b7275dcb471d4e233475d86e2968f028472b8b45167a2ac41008b4716820a247944ebb8aaa0a923b8c2b10ee13a6e0da825104393a4e0958b3c8f4b1e9449380f10ead1e9607780f30f4916fe33085be96df05cc0a749c38cb61642466c8cd163604c455748cd8252049c55a46e3966a2dbc0928ad48dbf155415040a1814225c44c2840785860bc2177c2a105dd028646680a11e662d245ea8107080e3cdc58544079396279428a80dd1d0e063c5f8846b08c6270c20389d508720a82050cebb119a25a44708e570dc61b7c0508f310ab22bfc0b680ef0ee102867808b47168a3a4c59f81c103fa02845a0823304aa3b42749cf01168a3a4c79f8b40919b3a6c15888cc9e7714a42a54e9b9d363aec5ea4e9b9cae3cec74d8f3d05c209540378f411e023cc27a0cb451e7f08045584f3d9e7606340c88b3d163204945584f3b9e662d8c0928ac680df01bc5c846298cfa18a279cc43909293cc67538f3102123c842b58ac09e632c6c798812b155d3cde08f8b629ccf399c2a646718ce619c279ac59301513cce5a48ea716513cc679881911d4e0a1408a80db15fd3cc658c8f0115f9186633e86189caf204c15887f2940f08745d6497185c625c479889e48b83170472b82589183223446082c7113926164cb897192e20b141658a0692e3261416389709e630b244b44f2f97d60e5c5f94f2d80f6086c10c802b01763a1a753c18b1d4d3cae03d80dd02ce053a790c12502422c0233fc6810cfe159276acf211da93c965a184df169d3c8600380a1172a08045624e4f9c9e2ac2236c13f08da2d4a050c0a100dd3c7e0c8828505c13c0606e8eb69dab1f3415887ca8e670ac43994ecd823e2aaa756c05f03223ab22e2cf1f16b515b644682b110f102862b580a102ea08fc02d81dd1d9a22dc3ec888d04021ecc09f8abd156206ac74382110056006c01680cf01ba17140eb8e53155619ac25e8ad10ada2b2c17c804300293b362b581750b6e08fc0ef805b03ba144c2858f0109be3b547868e870056006c0e987b31d993c367868b1902ee2c6a76ac5b703ba15ac78084df02ea077c289850b1d4e3c840c1817716e62ad424183fb04023b52790c1df0a26142c5588b4f0402398476ac4d31da93c060ba8b5b02ee05e45a18ea716413b3676a84c115cf134c7308f0090bb084405485710b851a46158887c8ae71a445738aea8adf120c23f8491080915ae42e85b700de02d4790856b072e0e6c2d3456b8b6e01bc05a885d1e42032c02d82431d9a2af403a80a90ace16342c9856b0ae6170c302865d1e4a15bc1118aa700f23caa2b7c05b0b6e090c03a80a90b1e15bc2da858d0ad6170c0d5821109be169c26181ed04ea3a3417182d89e571ecc03a824300923acc56884df09e213042618acf00c6033404c834906ee0bd41b44f25835601d4121821f1d86084426f8eb315a13b3603e82530432087410f8ec3045e00ac0d187b31d6e3b340398ab09e43032c1008f2100fa094c10c821d1d86008c015802f1d6e3c9479180731e53049458c4f25872e0e741ba8c15019a065405e4f219e4a3c841cb839b1e5204945984f299cc204945974f27976639845d84f2580ea3c7a790c2010196159c78fc1251641159e02d82430152163c2b785b50b16159c2e58f1e90bb01bc02d85b70486001c289850b1e1e2ad41008f2116d639842698b690736130c352885d1e462d6c76c8ea29e43016c1218077072e02a42c5858f0ace15bc2e585b51e422d6c791c07d04a6086410e821f03463b32790c05b04863c7e754827505b20b8c12f4f1d86e23c441bb8035010d3c6e02d8ea903d6130c5d84f178cd616d2772c0c9018a2a9a3d9c1fd04022ae2348c22904462dda05ac191050a0b8405a825300be1a445ad811501b62c1c0958abc8aff19ac2bf46919d4e1a4459e8ea700be045406d8aff02562ac2348cea700be156408a811b005a036c1ba816d1dca1a4455587b316253b9655a8b6b0f67080426f8813109a04f4394469182aa04ac0968ad115aa137c1f98e4f0f65169e5688e61159d01be2db8243000e3c6c0378f1700be064414282d905c20b8c05a8253171e04547538b4116b205dc78a8559005a036c1ba8b0502da2e7c0aa84df0d221ecc05484470b162e942b3847f0b4e12140d0406f80de01cc03a8b41171e06347724f1b81922aea78bc007163e3c5c5ac4f1989be2e7a78bc12515753c561cb839b173e39845ce459980b202a42cc810e9e2703240628eb3154d3c4603f8e6106e20e145794f0f8196032455a4f0d82f205fc59e4ae784422b9a785cb9f098630125dfcbbf0111160e33d85829d473a8c12d4f0996822d3c2618e6116993ad62808eb50c813c1e03b8f0700b6064476f8bb903063c240548ea50b1e0b8c2b782d90b6a09d40f54f0983223b7c5dc8447030601dc02d808301523c1e0648abc8107087c03b805b0b1a163c2b5856f0b4618142da81eb03d209d400780131d2e) (ReplayFast.packedGroup 6 0x3bfc12dceb315f5019e7ae84eb03220b340fd8067174a2fc45a9825b17720ab42ce839707361ac63588c148b3b096c5dc81ab03f62d4c03981750166015c054858d0b1e19ec33585c30bea085426f8c151cc20dd460682f505fe130c79b8bfe84b707ec5a9807302ea02ec05b80b300ae087401781a3035e0dd45c58c1503fe0e5c59684c109860d2460640679eba13ac0c8817500ae0e7417880670d9601cc054858f0cd617d42ce825b16b22e5c5cf8b910ddf157c3774a0785d227ea12dc0bb140e096c10081ff16f5281e0c882f1017602cc0d181a5140e08745bd855f16b62ecc377c2e9088e27ea12dc39d02ea015c03980a90b1e19ac2da858b0cf2172c0c882f103ce09d412d855f0dde2ba45b5844712c5096e05d80b3175a2f0410c821f04b51bbe2af8ae905d21bbc4b14ae980e60e744fd8f610ddf111c5e546cb89d60644178839d03f605d45a08b49167a2d142af820105d21bbc7b0406789d606441ce81fb02ea01d40338b4116922cf45a2820105d23d822cec0bb0166015c1af8375005e0bd417f821d175e2e3c2ef8f2680cf0e747ae817500ae01cc05485910cb617842c7866b0b6a17d42c586790b0213ac0c880b30b3a39841b8837506ee0bd417f8eb30d962ba40338af302ae3c72574c07317362ba401d8157010d019e039805709863bac19f806706a23bfc57846cb80ae2d645b48b670bbf130c79b459d82ea16742ef86cb17d5177e2af82ad05ce0b3a2cec59d16c516c626f89ca8b3b2dac15684df088e272a275c2cd0b3a07ec0ba80bb0166015c58c8b1f167201cc2d88f5f0bbe2c8410e802f035e2c740ff8b3b049a3aac2758b2c9d5702dc26084c306922cba596ceab03d1177e2ce8b3b0b3a2c7c12282cd16723d7c0fd8b190bbe2cc4365c4470557137c15589ca8bbf07ec58c807302ea02cc02b8e6106ea2cbc17a82ff09862cb41a8833f0bea19ac2c780a909d7031c58d42cd8b3a064c58f82cd04022c8a166c59d032606545948b1b059a0ba459142cd8b3a064c58f85b1032a2ca412585170a160a6c02b82cd03d22c8c0fd8b1900e62ca40ba82f1130a2cec2758f608b6302ec05981a30356087459042cd80ae16740c98195165207ec58c8b1f1636031c166824b0b6219e42e5825f1d7d0b361258175017602cc36585b10b6a19e433585cb0bbe0b341568b210432087c12c8b228b3b04947b68f770586041c0fd819702ea09dc1258f291ef6035c08380571ed61b8c2dc86310b3a043c1ee85869ecf0e5c1cd8f669ecb3d940544f7b83f62cf27bbc1251eee2d8a7bcc4df17593d86126805701923d827bbc1251eee2dcc7b68f2903f62cf4039817516ba03245ba8b5d073a3c8c2b38b5a9eef06545b146658cfa19942804f7590023dce16387f89ed308045e84f2984022d724b1c96316df0b1416489ce92db25b44fd82cb131d2b9615682cc940f02ec05981a30356281a2c3c49108f507ee2c381fb1eda3d247b48b6f1dc22b925b7c07500e201dc5758b019d662eca572cf4903f62b940928b5a95cb07ec0c68ea702ea02cc02b8f5d1e5204945b18ae51602091c01a80dd0152053c2c581530cf21604042821f044a2dbc5ab4f71848e3dbe11e8bc095cb2b947958b0096df06b45b781d29ed307ec0c78f689edb04945ac4f63849e2eea7adc2e904bd3a460928b6a85a302ec05b8e9083f7161c09d8069031e0634753817500ae2c7c58d8b2916723d240638f5f164201d412380a90b1e19ac2fa82d104ea07ec59884df167507ee05d80b70166015c7308375165e00bc17a82ff03f62cb42608f3786a20cfa776c4c103e90b46753818f16723d7c0c68b290b0e2c7c7a48b21048e2c6c063817500ae01d405485910cb6178459182e91e6e0b42365c0bb01663aa40f38eed1641161e753818d0b0e2ca41258b1b018e3d6c28b850b03be0a6c02b82f11646080417486cb1ec5161e2c38f5d818e3c3c5ae45878b0e08040928b5c8b0f3d6c0c78ea702ea02cc02b8f5d04963ca40928b0116e63cac06e8ae5029e01c40a98f6b0b7218c42c34f6b817602cc75481e71dda2d6a7b4c12516e53b861ce8e9e93033b840f5496393020b1c4b14f6796d639845b44f658b22196c2f04f5b9eb60634753805716362ca4063824b05e23afc10082e91ec61b3416586ee9ec73a9c58d818d16520ba40c78b391ebe05d47b0c0a90b1619e42e5825e9ebf0e541cc8b311cc22cba7adc18d04ee3d6a7aec18d1eb704945b14ebf978209dc591497192e2265a2b8c015015215c42b445c78c62171a5bdcb7b175201f475f4f59960e2edc5dc80db00be064c1f981168bdb19ac2f64f5783b206bc11a4f5581b63ab27a9c2f1054917e62f285f89ea30ac43b24efd9dfa02a27a7c049045e06bc0e94f4d8b1a02a2303c2ad0152181c0a04f4b97520ab45e04f4980fa3a6a794c1211e512df60d68b7c8dc723343714f4781b6017c0c881149e8b15fc2c24f43855a083a7a0c90f056226a279fc3ad08be112a79ec45f152d3cc61d583bc9da301d41074ebb9d0e03740b94b6f80f6156400d804d00922dba72bc2b113c9178e2f188e08e230acc47045e3855e23da050c2b1056e265a034c057168e3a9c03d80a104ea395c28b850b1d760b8c79880bb02ea06340c7829b1da201a479e8a910e223cfc095812515fa3ccc59c8b2101ba))) (q (ReplayFast.packedGroup 6 0x13cc13a8061098207da2e2cee1048e015c054858b0cf216045e9807f04b615ce1118b770dcd095e1678aed059e07ec2b982570b3a01fc1ba82ff05ea08ec7308ee1030601cc02b80a90b1e19ac2fa85df0b8a2f14261806e8bbf167402b8be1172e177c5f3425784160b0c12b406f80de2e522e2c59d17d22e747b18bc88ae70b3c0338f1c851f3cdc1ba41fb80ce07ec2b98f49175a0954170828f0b8915ce0fd859d059e01fc770818300e615cc575823b04a60dd45f08b9717820bfc26180c904023d7c5f34aeb8ae60b3c2f4c07f1df516762db8bf28ae72eec5c7824d059e01fc1ba82ff1ec107ee167807f1dc2060c039805703f608ec1b8837506ee00bc00f82f505fe16747a48bdd175e2ea401d835101922bac05480810b1608d433c85810bd2022418f85730956075a2cec2cf03f608ec05c859d15db3acc576459d8a160b3c730807f06ea0bfc01683711dc2060c039806700ae1454054858b0b2219e432d857b0bc20dcc2af82a905a609d41cf89d908be271408a840886e7015c5d38c0f17a6300c100803b06a201b20fdc2cf00fe3b840c1807300ae16741b980611e922f7457980a91c962ebc0fd83748b3b01fc03380bf01822bac10e802301790dce16182cd059e01fc770818300e6015c054858b0cf216041b98efb0b391b9e01a80888b3b157c28582cf1cc2144c2698bdd171e130c15489e086e701fc0398bbb0432087410f802f035e0dcc5c68377070a00e40448afa859f111c770818300e6305c2ce86e717660b3c5f582551eda3daa167c4470dce2ecc2ce823b182e3b840c1807300ae0ab42af8bcb019202a42c8865b0bc20b9416746eb87ba046a373c59d0476111c60b8ee1030601cc02b825317d62f2c2af80c90152164432d85e10dce0b3c1748b6a8dcf1674223825305522faa2cec447182e3b840c1807300ce015c5c38bb3049216745f582e11eda02a42c6858f0b2219ec335865b0b8616d42f08eab1df116765d982ad0abe1bac373859d01792e1e2238c171dc2060c0398b871edb03245e54f6b973e2f2c7b1c2010acd3aae1478e911d553be61248067173e3d8c5f582e104ea3be27b1cb9f035609240c18073055a157c10782b9059d2e1e02b807d1d3608745cf8023005e068c0d7824d170e07fc59684c106923c2a77cc0571d5208045e54bc580ae0e6477c8bc495db03240608aec978b015c2fa85b5067e0d445cd8bc5035608040f44f61888e060c039805715d62ea47938b8f175e030401a839904020d442bfc57f01513d7e1a882d09e4b08045964f1d80fe0dd40128f2495eb01f410e80231e3916765e58bb3058603345b582f115ea08d4111859c9e4b01fc79283709e3b01f410c821d017a06bc78e4f5b867a3d661ee81169e6f009405e4f2984423b52792c3a101793c7606682389df7087401783748aff163c2bf806c9deb13441a54eed8a2a142c19b8409175a2c845dc8bbb07ce157c5364b019d662be2571cbf115de111c5714aeb97722bac2238b0080cf3d740334edd96762fcc06b82ad028d2f8e5b48be311813ae65948b3106ca2c722cac5950151084e15684df0582084a755cb39088e2cc2750cb3b072e2cc274fcf27072e2eea5eacaf317a92f8e0ab8f1097c32fa45f88e61088e2faa5eecf27088e2ee25eacf6f17592dfe1e7844496ef0ddc1b84b6780d22cfe7928b54963b137c1b64af3848e3d8a0fdc58f0cd617d417a802f00ae0d44776833e832f3ae45ba406780ce065c0fd8007178107ee0cb81fb15e33b745e94ae989be0854109800f058205021b2c247055a0044009814706ca08520fdc1fb00ce3d2475e81971752091c0ba80570152164432d85e103f6065c5a2806702ea02ec05b80b317a62d745748bd1032604945914ae99e922ea412382ad0abe273c169844704ea2f2c1ba802f03e50b4602b8ef4832f065c033800716c62ba40338f49000e1b2c0cb81fb1d7a05d402b8b751ece02a42c78b3d16b60bc433582ad1336265c2fa84df05a12ba60338197000e0b945b142d19ece02cc02b84e916d639841ba8b6905ea0bfc19f835116cd065e0fd80671e923af40ba80bb016e015c0cb800705e21b2c168821f046608d40d68eb303ea13444608e8d05d2049457448c19df6303c1c98c1685a307ec0338f491d7a05d402b8125025604c45748af311822bc411082d095e73d645904af184462302574cbf103262ca2460c2e90b3a230474688a109de2d5236fc58b01510b4603386df03262e2c1688be095c73acc5f546df824a2b8c5ee8b1c8b3b0ba4156887e832f3b8422e81fb00ce3d2475e8175017602dc02b8007032e1b2c05485910cb617842ce82030dbe0ba4746821f15d22e3459f8b770abe0ab41674ae9835a07d426a81d48dbf1b7c5bf459d8152162c33c85cb1e9216747ad81ad03e60a245ea46df97aa0b4614482d08d973dc41208bac8b3b02a4751858b0cf2172c7ad8bad04422dfa275cebd168606ac596406789d6064403382cd859a09341278b96859b2e9c1258bf280cf3d742758191059a07ec0ba80bb0166015c0338ba716aa2dd45f98c211d3e01cc054858f0cd616d42ce8bbb043a068c0d78b8d03fe079c098827517c61b7c60f459d83f62d54039817500ae3a7c054858d0cf6170c2d180af01660ab40d5820f043e3a840a081450002111c60b837106ee) (q (ReplayFast.packedGroup 6 0x2a42c6867b0c0a168c05a8033000a0004001803506ce050c5b48afb06ee054c10f809c96d301cc02b80a90b1e19ac2da80b504023a945b781e69653019c24183fb07e22da2580c6650c9d2be619b850b0a26134c5e08b9117a62f442af84c3151d2bce03980571ee202a42c7866b0bea163433d85a3041602d40338f4b0daa051c067801101ae0cf47ac8b2295d72f441f38b2295d32f044c08bd286cb0b341b285b693030ab42af89ce85a32ec41fd83f105a116c66068bb91842398415685b118290b3e05a807318422ee41678c1512d30bec58e4703930202a2375c07d1ef21c0a2b3c06708fe02d409d855911823acc725849102de2fdc5f18c0906aa1e1a23bc55f027e2a3c19d8a2686e317cc33d8604830701fc1b8414180ae02a42c586790af601b40018b2c827f157c23b40b59eba019c05a8ecb0acd02d609f818300ce11fc24181410ace124405a8edf0dc502d62858515173a2f2420280b517b505060a0859c8acf04fc0c18067090605045f48edf07e22ca40948bee827f060c033847f028204fc003856702622d8a09fc3370282060c03980570a26142c2ce84d30736096c1b285f50cd6163c0548177027e2d745ac84c3040220422b3c49117dd096e1cd833700ce120c1ee847f00ae159c17a82fb1ca63c2c12d83408acf0e6c033848307ba11fc02b833d06860d4c2618aea86cb090c1268b9082833d740a0434989be25a20a0c1410306019c23f821380fe0e7c1b8419786a60d445fd41418306019c0a08483032e084c6028edf07e20d945984213830605040cb83970425095e1748996832f019c23f839309222dac0988c128283065c1238181030601cc03380570152163433d85a30b8605041a48257180a3b7c598848307e20d960948c12869305040c1821380ce120c607821307e204a460f4213981e3b7c59d41fb830201cc0fd4141832e091c039818100ae02a42c7866b0bea163433d85c30b460ab40c180670426095c241847f07ba096c0a0833c84b70d4c2488c128283170c2d180730022004c0a082c1041d095e1568247030201cc5744213982e065c12380730302015c054858f0cd617d42c6867b0b86168c0c1836500ce159a0cbc181030601cc0cb835f00fe39841b8837506ee00bc17f821304ae3a6c10d821f04b63a745ce8bc917ee080401d8f11177e2be212dce610736300c12d837300763d14044425786be3c9c1cd8bba8427019c24183dd00fe0dd417f82f5004a3984161805704263a6c16680a90b16163c33c866b0af617d41b9825716022e7212bc057067a0d0c1a884c31735084e03f837505ea0d7c02b8f27042617d4335858f15e602a20cbc18300ce065c12b88c1072e3b7c7488ea084af065c1278181030601cc03380570152163c33585f504ae3d245d9834917623b7c590848307e204a45db43499e920bec109c06700ae120c23f83dd067a0d4c1094257832e060c43186eb03060604039825705cb019c5ce8edf163e120c1f881291745095e03e824f00ae02a42c586790b96019c12b80b909062c0476f83f116d208041a4821b043e0b9412c43498b1e19ac2da8057005e068c0f484c106912da65e7812916452c0603e858f0cd616d42c586790b96093c03380571792080457c821f043600ac0d181e704ea09dc08a8b2e95f3093c12c82e916d12bb60e482b704b11bae03e824f00e6060402b80a90b1e19ac2da85f500ce0cdc5768b9f1e162f2c10081e903d6068c009827504ee08741a18b3101721baa576c07300ae02a42c7866b0bea019c17d8ae3090611fc1ee833d06a62bae2488ba295c70bec02b80a90b1e19ac2fa806715c5218e12780730302015c054858f0cd617d40338bb3171e2bac5d88edf10c62c82575c06700ae0bec571c4c30b8b11b41a141978306019c60b85c511823b7c0cb45c5977601f474d8ba705860b340c0807300ce015c054858f0cd617d42e28c0f1dbe2cec431c48301ae09dc2efc3dd0b31171603382fb0acf159c1a98c1f0b73124423f456780ce015c19e846d87ba120a168cbb702522c8210ac24104962e42109c491176d07ee06b82770b31060e0c181fb1cc2303410a82d1059e2fc41098c2108da09241cd807300ae06ac2618f6916590b3e168807303020b3a168c0c116010b3e61082491cc230341cd807f00ae02a42c586790b022f44759857315f108560c18c2103f63984606839b00fe01cc5dc8e9b174a093426182cf042a2fc40c082d0859f060c16742d180fe3a6c5d285671cc230347b482d08acf398460683511c962ffa0fdc18303f60b3e0638b7283f7060c6108c15072e07ec5f882151772137c167846d800e2e92167c183184208545dc807302762f4410088630ace11b4409421580e6019c02b807d1d36094c5d2821d05c209340d181af04ea2e2c0ff81e70b7218c42c980a9042705dc5b941fb830630841cb807300ae060412780a90b1a19ec2d185c303f63d245dc84df055a084c10a800f028107ee0c18ba518420e5c039818100ae2f4410081fa84af019c57a41fb849e02a42c586790b960b9412f4183859e07ec12b85c5030603040038ae2830707ec16782570b8a1674124807f1dc2060c03980570152162c33c8581000e2f042b98ae28b8b060c03982ad15da01fc1ba802f048e3b8402b80a90b8a16442c9855f0cb618c42f0865d05a6) (ReplayFast.packedGroup 6 0xb960908b06827704ec59d414797962ea426f8bd2816b0b341728ea706d60b3417280670a163a9c19b85150ade0b34172807b1d4e019c0a880dd06e60b341728ea709de01ec0338151019e145c285829b1eba0cdc46080b5028e3cb4107c21f041d13be28a850b066e102428984d300ee305c5988c151e160f9c37f420f8402015c751414797963afc5918aeb00ee166205ac2e51d4e3d7419b88c100ae083c05a8147179601d40d58f0b1e490b9619b850b0a26134c460800116aa2d3c5a082e5098601dc0008b45040203245718b530abe217a238cb2f02422c421b5c18502f62c6a107c2fb072601dc10a807b00ce054406e8ea700ae02a42c6858f0cf619ac2b485b5041e0dac1b9cb1f02422c121b5c07b00ce054406e80cf1d4e015c0d58015006e2c2457e820104ee3aa2107c07b00ce054406e8ea7041d0b960bd8b3c85a30dd45a6802d02a10b3e03d806702a20374753814704be0aae59881211625097e03d806702a20374753800100d2137c107cb0702422c820a3c07b00ce054406e8ea70285034e0008b66816b142c289833709a62ee406980b482872cec09fc121162d04ee26f8b2081a72eec2618b8e816b2eec5c78b210abe09dc4c140a7867a020e2f8857a806706140c48b391d4e2d4a000cf5d016a019c00080a7006616dc0038af107363c545798e9f0402020a019c001016a00cc57880d3055a272c4e784ef05e22dd4174898e81a700047708f2f0b3a2fc4730839b0acd01be4b1896c8067000405a80670a2e142c7708af1000a0e6c1cb8e9f00fa3a6c358856705e23d9c7308edf05362fac174896c800b16745dd807d1d362e9c1788b7504020ba440f4001816a01bc00085b7000e0d9400280330107015c289850b101a214442684e9041a137c573884a800b000400383650b6e01bc05a80730276019c02b85130a162bcc5c7820110a22134274884b09a60cdc7938f070a0a02a40418ea2800301bc05a807300ce015c57480011e921b2c054858d0cf6168c2e18605000a097c069859d17d239845f586eb09be2c741b5801100260ddc0a1821102a6087c1118aef019a026a069c6cb15d201cc15689cb0db2051c0a2800f01a6035c0a9820f043e088c1108f11027e3ae44c084df0b623b7c602425f800a2ba4039805700de00047a486cb0152163433d86050b1619e42c080b504be16744b48beb00fe3acc2b98aee84bf0014574807300ae01bc0008f490d9602a42c7866b0bea163433d86050b86168c05a8067055a272c4e786d9028e0514008800f01a6054c107821f0446088409f898109d21714167413f962e2bec5c6804d16510016574807300ae01bc0008f490d9602a42c8865b0c5e2eb45d58005176204fc12dc0611de904fe5dd80b507ba0b4409f85b0800b00047a48bad15d201bc36580b500ce00144b182f112d900167a4807304ea0a247768b210906035c2ef400195d201bc05a807300ae0b34054858b0b1a163c33c867b0cd6172c2d185c30c0a16d412d8001000a2fa45cb859d1cc208045f58eeb163a130417c8e4d17cd001605a82cd15d201cc15689cb028e003c10782231e22001478c8ba6800b2ba403980b5055a051c06786d5139e019c02b82011d523bac13a8005022a3b72000c25b15d201cc02b82cd0152164432d862f0b1a19ec302858b0cf215ec03780b500ce00045f48b97175a018c7308af504022fac058825f1c9a2f9c01d82f900da0d9c1aa837706962fbc1d283dd07e212142388bf084bf01f42608af88003096c574807300ae0b3405485930c6219742c8865b0c5e02d40008ba7173a0b9403185b91749000612d8ae900e6015c16680a90b1619e42e5806f016a0804431807d05560dcc05c84c100022144002c4e913960b1c12f400180de080403980570152162c33c857b1d3a303c0008e4d00da300c1aa834b000a307a431c25b00de02d45dd8f2706be218c2d8855f05e2281c5ad437380fa02a42c586790b961c0c59682750346258c10d821f04b10aae03e82ab00dd096e574807300ae0b34054858f0cd616d42c6867b0b86168c2c586790af601bc19b825b06e60ab45cb859d0402130c77543738a16144c26980b500e6272c4e786d9028e05144e4800f01a6054c274820f162e0dcc10f8223009e2bec594c0cd0129096e1668ae900de01cc02b825b172e2eb42ce820100fa130c57ccb2d08ef068c10d821f1d45096e05a850b0a260cdc2698ae900e6015c16680a90b22196c317858f0cd617d457c8ba704b611dc5d24af9816a142c289833709a62ba40398057059a02a42c7866b0b6a162c33c85cb00de080457c807d1d46097c10f8963043609d40d181e695f30cdc5dd8f1b098627241658a8e85570874155821895d306040bb8b628557068c10f8b6880df02d4033806f17a62ba476b8af305562ea2579c25315e92ba60038b9117a6144c28583370986134c54689c9109607fc574820b09be08345e588b51d6608d2574cba904a62dea037c07300ae2f040c08bd3049e02a42c885930cb618c4317865d00de2f240318bc117a6093c0c080b516522f442dcc13f0abe0f7427984c1069501be5e0818100e6015c5e9824f0152163c33585f50b1a19ec30280b500ce01bc7a48ba915e62ba41a982cf0b722f3a037cbd304b62be2019c20100dd00161ee83f503f62cea000c07300ae)))) (q (q (ReplayFast.packedGroup 6 0x16c59645f180b61c0a2f7c0c31dfd17ae02e8ed28bcf01d47a145e5872a3b9a2f0c04d1cb9105e20b89f48bbf01c437345d98002393a2e2c04d03a501b602b806c83cf016c0f3408980e20222108c07504210cfe02e833e810b01c4042436980ee0da219ec05d06790d0e02e8342868301741a0414580e605120f6c05b03d907a602d81e883d7016c0f5410f80b2043a1b3c07706cd021e038808686db01dc1b645c38ce6186a2e0c6730c4916e633985fc8b6f19cc32245b58cfa183a2d7c66b0b5d16c633c86de8b5b19e430145a98bce17622d0c5e70b41169e31f863c8b4718fc30f459d8c7e18522c9c63f0c01164633086568b1f1984328458d8cc2184a2c5c6610bfd15ce330864688e31a04238456f8d0219322b4c5e50cbd159e2f286328aaf17942f745058c621972280c65b0c5d13be32d85a8802b19ec00a44eb8cf617aa25fc67b0b5911de334850088e3198c28040158ad20052234c53d1d05027603c809c813301e404c41f380c207ca0fbc06103ed07d603081f483f301840fc421d80fa087210bc07d042d086e03e821a87ab14941ea411580be045208dc05f0235047602f811c812f01e404b409580f2025204dc0790135046602f8118822f017c08b43db8a4612fa1ecc52507b50f5e29283d687a714941e943758a4a0f621b9c5210aad052e03d814a829301ec0a4414f80f6053a1a5c063069500ce0c0803286d700042d3434d860a0d1a1a4c06113d10b960008ad885bb000456a42d180022b3a167c00115950aae0008aba84af000455c424180022aba10cc001155508560008aa6841f170410841fb80be3a620cec24101960ba412c41979706170a0a8c46b08d23d94169414780c60d3209dc467116102ce2f2860a80cf019c04f40a980e20314114803f0109019e0008ac701523d2417880671d4e00045608aaf156a0ba47668001157a2b047958aa7046a088c153887e8153019c75385170a160a6c178829e813f0004562406f838a3912033c06f1e92019c0008ac700022b4403782f11e9200040a88ac080df034c05380b503f602ec05982f10a2e142c0cb81930536027c10c819d045e01bc5ac8b5d16362d5c13b81fd1eea095a037c21f0a2e142c14d806f042a060403980a905d2032c4c2836302762c7c02c8e8c8277016c74640a98a2e142c14d8b911d7e0b9c12b409f8a2e142c14d82f1042a051c0548b5916b62dd458d8277013d02a6037818100e60ba4065898506c604ec02c80a90b22196c2f0820f09be2e3c13b8256841f06045d38bbb04ee2b920a3c1471e9625c20cbc2f1041e2e445ae8af117a62f4402d819683f700045688143041e07ec12fc0011569095e154895e83f708540008abb0146060403980cb00b60e5c054858f0cd617d4000848307ba07ec5578edf1dd22b3a107c2f100022b7455a8e4f15b20ba42af89fa833b01f47608218832f08540c08073088e157c4fd819f033a11cc05489c30c5d05460008add157a2ad426f82ad04ad050e0008ac0827f164405440d380022ac205ac00115a1029e0008ac68147000456e409f855a0d22034cefd0111019e59f8b46800b2af4000c001016a0012000c067013e01fc09f809f00fe001400080691686094c77d406980022d145a08201013e39841af800500d2144c28585b709a63c2476c87d71d663b0a04fc00500ce027c03d815100563b8c167809f814e027c05180050002019c02b8b41168a0804069807d03ba094c10e821f05ba0b840d18ec8814f00147ae8007014e01fc033813f014e3984002800100ae144c2858b41169a2d14100823f0b6e134c1cd84c309d61a9479140a7800a029c05ac0671d95029e7ae84ef000a0b0c0008b45169e2d0405383970b39029e1008001169e01dc0028f2301a5001600080051e662d2403d806702a203740908b0a800b000400280a700c23d245ea80b502f60dac7538b3c816b398403f800100ce0b4403f8067016a04fc000806700ae2d1458c8ebd16aa03241cd80a90b1e19ac2fa8e5305ea0bfc5a58351067a0f741f3848316a502d6000806700ae3a9c5a28ebd16aa03241cd80a90b1e19ac2fa8e53005a0bd417f8b4b06a23d6a053c0051cc200040338057016a027c05280330906394c1b583dd05ea0bfc75383f316962d145a68b41032e00ec10080a700d902d60028e6100fe000403380b5169a3a9c0a880dd08e102d6002807f00ce02d409fc151005a0dd205ac21506be000402b8b55168a2d04784839b0192080472982ff16960d440a08ed3001607a2002c0051e92034c03d806702a2037475382ab000a3d24069807b00ce054406e8ea7000201a47a4813e800b02d416682e51d4e0dac05a82cd05ca01ec033815101ba3a9c15582cd016a0b9400080690286082c1078af1072e0d8c002420f9e5a01ec033815101ba3d74753825f06e601dc107425f96460484584414380f6019c0a880dd1d4e097c0a142e58002019c5aa80d3168a2d3c5a68b4100ee0e5c172818500663b7c58c42e58402032403e800100ae02a42c5858f0b2219e4335865b0af616d431782e5163209dc23b81e685cb0804064800100ce3b7c5a9855f05ca036c7498afe85cb00040338edf16a6018c02b8115022e09d41ee83f503ce11d45a88003085e01b205ac0b51e920b92277c0671e410b9616780d2827f04ec17284df027d) (q (ReplayFast.packedGroup 6 0x2dce217869700c601846fa8b731c112d262a08b4897072c841d24b778c1e11125bac697015a2dd41d28b77081610b421084150df21c045bdc45710992dde03080631a4234bc5b9c20116e52dd65a9835116d62da25b9c6a916df39a42a74b6b804a005c292852306662c325b4c0ad074a01845908d1f1a8a34b4064820116d62da46a04b6b80c2347c261824d0736017c67d80ad074a0ddc05c80b700aa0084011807705f6141426f8d29042e087c751855d02fe116c0a48d0496d30e0c2ae4b67997e05e465d469b9aea04946d3460b804a005c30546398d5218e434d4b63897a2c725aec06300be35540908d0c91630ebc22b88b096b714a42b04b598d2e11121e3c3c708792d5e05b80211c8e05225a9c0b708fe0b92001c0130006020a5a8c499095d2ce602f8b388d9f0ac436746a58d4a021a5a5c0f307851bc613186f0968b0f8c6ad4b3b9b86080c6ef4b2d83fa07fc64c46f580c632e42618cb08de312644c085371d691a5e34b8b2d168a2cec3788b490de71bd437e842f0de51bd620c841d0de92d26031805f075e1012378c6f10852109437a46f18dee10bc3784b45816e14f42404b3b965a1a5c05b8b3b0902017c63080630042005c29e8405075e04046248b3f823e31d259dcb2d0d2e02dc59d847d00c6017c01080170a7a10141d7810119fe017c59ec12b1aad2cee031805f0042005c0908125167614f420283af0202343a59dc0b708f92cb634b8b3d00be36245968b3b024a36fa59ec697165a2cf459d805f0262356259ec697165a04a459dc06300be32dc63183e319652cb634b8b2d196e017c631812718ed2cb634b805f00c6100434e806b0de51a5e596869696732cc459c8c3f00be047c62c4b3980be31b4598cb31024a04ac67c4b319a1204846a8459b83da166c0874b2f8042005c0804b2d816e11fa351c3cd0ab91a5e34b82e50d452c8e0928dae8d2f10fc29e855500be018c20480610a322c8c26984db05e61a5c65282011c012ca609081251a212c8e030805f0042005c6478d6b0242040469246238c4639b2590c3890ab91a8e29080ad0c1e0e92350cc5918da047c61f4699840207fc6e44697804a005c199806300c21a7c34c869b0d421a8c34b8317033e36dc6d184c31b612c7e1008dfc963b005c01181d88c47188c31a4971875225c47378e6c92e303cc4b84b1b847e17d22f5c5eb03d12c6612681e8962f11641e946098486031477b450586d213c428286089627013c198410582ce0412588c5910c591e8658880ef01e61e82588c75301e2248a585c3af0a8a147a259c3170786187431085730b5212cc27ec4fd04e52c2618b8b07893612ba582c313095d13d65828573096213d427e854b1cfa09ca582c5d70cea09cc27c854a96030c5c4b14aff86f62bf62ce864895f7118c2244af9812608d235ace19194e0d4471046ad990a37941a88de68d571aac35a86ac95eb10e456746ab85661aaa579cd091a06055c66446ab85621aaa578c5730bad2bbe03c807d04692b8e03c807b15c51ad615e86b495d7114421a884c89e713cc2828f3495cf070c572c49b09612b8e22a816e95bb0d842244ad9884a199a56ac4370a420ebc426853d080a1564266427b8a7209ea1f6c3a908260efa013c539021a104c07883ed1cde0efa00cc019004e0762568c46308952b3e29e83729597056c67445758aea0cf2420c251036a07d2415c84110660c4c41541bd837606f428f4ac78c5218dc2444371835a07d21b6c39305f60d0c1b8836c958b0e5c17d84c306852b062618340957b03140658c268cff19fc3364abb9c86152a558c05f15612ae62cf8654956b334c0948cba9563018c2004367888e0d9a557c04d02012aae26f8368954f01f412980bc940f09540f949fb80a212f40ec4197847a09640cb8ed08c73121c31b86390c3219c41df84f70a9127d622d809302e527a671d85609393239415e88909387236c15e8886930b1da415d898a930312642584971875210341df496d88a215724b4c45107a5041606e814881ff041400d80fe866b0c1472a432d865a007c19a4099819a02621c3c04b070e0bfc19749638c32190c25784fb07792306291855c91630c9c1ba48638a8a102242fc3af07ad21361d783d490970c9c1ed480d8c6e121a226c46308991f5e03980770dce0eac73a862a8e07067c24646dd8946128401846c38d860ac436e46ff80ee01d4375c49b09c91b9e1d5844e8bef016c2fb8ef31d623bdc00581e88dbf006c0e946d985fa0d1a36acb01098d1b2e025809685a70ab416946b1809a0762352c5830be5020e19f808300d91a060b080848cfb148c0ec467b88aa05ca33cc6731c120d54702467386a20d4c703466b83160452334c2fd0cc70fec1a346618926157231ec3f50c79197e22b865d8a4a157232dc4590ab9195e18483070a3d181e03a82470c0d194678b81e68c9b013472f464783260452322c2f7067918fe1ee81168c7b045c01683468c6738d41ce8e328c63115c1ea462f83620762312c0cd02d20e3404b461f805e0cc230dc5210ab918561f9811a8c2709d42cc460f88ae1572305c4bd0665181625e81d48c0703341c580988c030bf4199420f80ea08840d3820e86030c0c180851e8bff0eac18883bc8bfb0fd41a542998a8a0a4a148c2910a220a62107c23d041d01a603880688beb) (ReplayFast.packedGroup 6 0x2cbe1268121165d1bce2d3848c8c731bcc05b806300be18e2597c24d02462cfc126470d849a03b459c4017815a0e2c1d280170ab9131612684c50e1a03b45ae4b0f858e1c1a386c4c50256093237bc38d0ab91a8e0ff8dca8c4b0584312469780ea06ac00a46258186021a00bc025002e114437b44c5849a018c02f8c5d023e31c21f4c51906e90936031824d07d21a5c2628b2f0c4a2c3c3868c4500c60b44351470d8df602b41d285550e1a111422186b588ae0ebc1ba4625898a1a5c126806300c2017c02a8017013e2b0c61f8c9f190a316464e8399030e0f9c17b86b5192a130c1a185f916a630bc312855c96a701c411f80c50b292cbe26283e9161e124c597806305a21572597c3e909262cba4f4c23f13d12cbe12686fb098a2c3c2ae46fb88ba02dc031805f004a008428a850b0482394c743840907ce176437d4b0f8042005c2928101155127a61228c908d53017c1208aad0cc1131635483e9098a124c000806313d22c3c2ae44c58d5200041f484c5165e018c3868d0c965f1aa40318da8898b1aa41f4806300be13140928cfc898b000426286a38042005c3518100965308a404446fd8cea153a354c6a9073e1bf2590c23f0bdd1aa61a880010d2e0fa459086a90e1b13142aa86a308891bf61f4869706a21c3437e8b290aaa11041e689e9898a27a2594c3510d2e2c8602f869a8dfb0d4434b86fd0e1b017c67d81251a151bf61f480ad074a10d4597469787d2005c0128697065e0f3c10c83cb0e191a5e1f48021002e3a3c10c869683cf06940f3469787121c32339c09f0ab910562238d0287d30fa40128021002e1054229845508a20cbc34b81030ce51a5e01080170206018c34b8c4506aa34fa34bc353069e310a20ac3e9049a117455880ad074a0e2420a86f30ce7018c6248d4706a2350a20ac3e9015a2dd41d243e987d2093420a845d09291056000845d1562018c3798415180e157220ac45d15621bcc0008351164215721f4c05f07d2093420a845d016e017c0128021098a15747298e871db6019c2b58142882b0864554855c87d33164651812718d9093612683e9082a19cc34b835106a62ca437e848f1c512ca63398697082a2ca25a4c1ab0be92ca61a8835313d22c8634f8bf893d300042ae470f848a3c0a34bc673082a017c03186971b0604946dd46978ce60d541f4824d082a1a5c247800100c61c3c5fa855c8e1f0004386c69f0ab91a5e00080631c5e302c1aa8e270d2e1572383c67f1e751bf6012801707a21bde229832e8ce70fa412684150ce61bdc37e87068e1312fc2e6470780be1c1c62d812718dd1c1e031805f069e31740938c708def1bdc2478ad30ab91c0611f81a5045201a404483390b0a3c5c0f446fd8dee1a7c72846f7816e018c02f85150a161014241469f804a005c2928523066519ce0318cb719660d3c65686730d2f009400b838907a20cba20ac3e9082a1244249867385ca2b5c2ae460f9e520012262c021002e1494080441587d210541a8806300be12446c281251b7910561f4824d0042005c747805f092236040928db487d30fa45c1824c87d31c3c20a824d07d20d4c34f860e87d319cc38784150d2e1c24030805f0e02318464686f7098a1c1c5a486fd07d215241868b968e0b162c1ae44c58d2e1c2426284c30a9219b44f4870c8def02b45c686f588ae0e92339c4150d2e1c2403086f7084e19cc6468b2119560c5c37a87049643105434b87090dee109c3398025002e0ccc0308c8d0deb135437a87068ce7105434b87090dee109c3878b53004a005c3078333065e148c590460f86a201846f9860f0ce51c3e20a86970e12018c030870f0dee109c5ac8cb11bea183c704470f849a2dbc38780b7015a018c3808e2f074a115c1e983af08f91c3e20a86970e12093438786f7084e11140318cb10d3f01840118b8f17161a7a387c60b07121c3a380c4150d2e1c02305c0ad07490936031824d188a352402f8cfd0c1612440948d468c1710541268063188a0184690860f1a5d093612683510c161aa65b5821916d1183e100869e8c1709341a9805f0c162ca4680460b80be124467f81251a1d093630786a90d2e10e4624834f049a182c62146a98c1e312c20a86a9069e310c126860b0e0310cc384460b9552086402a8025002e2bac725860b065e30dc6238c3906ee0e2c5ab80770726308c5cd8c348d5331242488c4904321c02307cc4b0c1e1a5c37984431891183e02f8c33186e049c2488c48849b018461d824d1899105624286a90d2e2d4c20a860f18921c0605683a515522dda307c4850c1d10562428697016e018c02f840b085a1054380863988fe1002307c42f0c1d175e2eb85bf0409183e31c86a916a61a5c5b980ad00422b4c64183a50c1e2aba5cdc03f0bdd2dd6010801708ae116c08146f98a321434202463996a61a5c31c84450a4a1a8a31cc6a90d2e2dd431c842d08421be231cc061191a32640fe8638972f0d745c8c5930ced2e3605b83d3075e11f465b834f19592dd605683a508ae1c3a354cb750d522e0e34b8b73888a2dbe1e6870f8a4a2d4c2ae46a996e60d4c5b78b7306a60d445ba869700c2008c5c6870f170638ac3548b8f897a1ac25c6c0610046135435886a98d522e2e5c581ff040637825c5cdc5170f08046e64b8386a60d445a980ad00c2130c5d08b831be5))) (q (ReplayFast.packedGroup 6 0x98c2978278815b02b44f7440f950e0eac52d440d881a24344a58421125110362068425085a23fa206c905084e2482056c42d13cd015602a840d086202b4529405580aa1044207497188ce25c202ac055149d104620884271435103e514840f14e923ee1b088fa97df256c231893e926b2fbc4a58419126924b6496894308be24da496c46708c624b25f8c44307a52fbe218841f125d2fae0868d8697d3107c2198a1a97cf394c1c84be388be2e2c20d4be1875e10dc1e94bdd85fe0dba5edc2bd116d2d8e1d78b6297ab17043154ba7856e2e9a533c46314cd1f560e381c50fa92d8e21b8b62976f2edc47c44a78a86129c28f4bd388d6118c53a413980d604e25e8c5190a1e2f423e9c1c70fa52f460f884d294df11ac5374bcf83861fda5e5ce430a91195632a8baa949714a42958a4a9793150428f48538382214a5e2c051009a0dd255dcabb160d2f065d58eaf0ac123de47b88788f9f071c0e287ce977f23d415c8876913f0adc44f4bbb80a20cca2b0c4e90a6215825dcc31b12c5227e15e889e976f0ae443d48fb91de0ae443848a191f60adc15e88a091f721f415c88fa8e9b21bc160874c976710a425947db838a1f6a2b7c56f0cd92ec62a182968ea70adc3a94baf857a226247bc2b911ed2e165c2887c975b14ac2a54b53805e007c5a94bab893a13a42704ba9857a1cda5d3c2bd11392d4e18582ff16a52e9619783da9747012404b44ff89fe0f025cfc0cd012d2ca64b18b28973b1d2c15d88e8972f071438d468d857e1a325aac625057e3d424c2cb551309299e2338a668cd72e5c3354b9b81ba03ea5cbc2b70562261a4d2c2b113491bb600b86ec971b00b472945e9817617a25c5c62910192e0e15788de96f7236c15788f093330ac44cc4b77856e2dd6158898e96e70ac44e74b6f91b20abc47749cb8562272a0b8caaf1d0e05c22b1c423084e28aa299c5330592158a5b5c02d003e04025b4c2b50e9d2d8e29e83fe8b87127429885c2965f168c3244685965e1a125aec18b01c605225abc4ff077d2d5615f82b70f0126163ac82bb11f1195629489850ca92d3e337854e963b1554636477f8efe2c7259dc8ef11d623c447c88fb15f70eac57d8529167529c62358a70969b118c3834b43857e1dea31ac6270c692d0600f81d8967739c42a54b39855e23724f1c2b113c51dc63b882b1056e262a3b8c8d5055e23aa2e1c5c309cd19fe33f854c89cf127427484e68d2f1dc434b4b2f8ce23cea2e1c5c30ca92ca63378e768d73005c35c4b218842108c51647798ec61de258ec757057623da206c4210846103450e4b1993a613a44ec4acb95962c2e15f82b10ed92b2e46d82b50ea12b0655e876985620afc3b44abd8e9a0ad446a4771857e1dc23b1c2b7057e0ac43b1477f856e0afc3bf49db91ba0ad43a947798d021bee15d82af0e891a5e47082b50ead1a063a382b5119d19ae47382af11a118963a482b511a114161cb85048c0f0604303460980e21822169c24705a5184e02d86968bcf149458545e587362b02013c3a9004d00f601e86808bbf091c2f341b780ba17920bfc1b70ef102e601e8624816f038c335405f8182177a012c07300ee2d3c7308b4d00ea2d0c7a48b4116aa144c28589da8047053c016814d1ca606340334021804602e410e8021016e3a1c75e805f0482034c06b806305a2009472980b50726050c03082ab047e1bec172848307ba05fc0338f0f0c260b8234fc18f0d3d052e0c7814a9563130c00149db8986134c36146cd856e0ac436649858ce2152a4a8c1ad03e50fb607983ec90cb00ac00d81d890530ccc5bd83308ef309fc0fb473d835a07da2f5c51d052d026e066809a8007000c2f54727832a11fa386c985055e0ad43bc46a996722b2c6c646a386360c5c414469f81d23a1a34ec06b10c918e625380308c17254415889da8af314a42bc45ef9676080435144c581c63ab2249c493098a1cbc0e2873c898b07040e1875289271c4c39381c70e290f7e22a855c849b036c1408114815b104c20c8055883e296a01bc4c31631005e01b8017098a093402f805506a62cf202ac05f00c2318462a834f18b6315c31c80551562318c1ef8b6318a607f434e405580be2ab41208e50806f017c00b84c5092600dc62880ad074a0d4434f805f0482157402f83891aa500de2498017098a09342f7803706a21a7c30586a9157a0ddc34f805f0482018402a8b5707120e0c6b38cdf1a9a35f40388393164235ba354c60b071a0d4434f8abc8bdf124c05683a5049a005c02f86a9184a00f4038806118aa2ab412084c50172015401183770e1a0e0c5ab8c5f189e0e4c2f7821d13d11c3602f8aad0e191aa600b849300be2ab412080ad0dee0e92249c017098a1aa41a8869f09262af602f870c8d3f017c34f8b2a8d53005c354470d84821572380c5250deb14842224017849a048400b410988ae0dd200bc017165e0934386811f04be04242498ab30ab919462838503081104262aa844301da02b42aa8445075e1bd41ba4017849a047c597870d098a093412f85550d3e02b40308055024231a400b8c2718d600f455e8701088a0e941bb832702121942380c25f0cc115e62bc85608ca32c746334109834a08fc0fe8b290e021614084865096b30a1c13e851e96a7074c1ed4b3f8926230200bc69f002d2ce60b0815519c5) (q (ReplayFast.packedGroup 6 0x21c2106ce770cde186415988ad115222942ff88b2831b0dbc25082ff07b5026604c820d153a275c45e818d129508363428e8a8133026473b8e8b0cda38ec2b28463104e0af444b40cf8086033c208840d0472116c26a822d0b8506362078a4515322a1c10682650319170e15e889c845b10341c38098819f010c116823908b6170c2a7866f0c32033c348c2b30d21170e53285c3154108b622280430472116c26a86ed0d0a376467a822d110e0ac443946ed8132101c38386ed05b526a600e802f1749026604c898b92820ac44e648d59172343c624812519fd22e62e98b3d18c1174e08f812118e9170e5518a35149a2b44549418d86c2170a0b3c2a105e5010e0c68523008611642ae851302ce212c0c1806705e6095c0a1860f046622ac129899b1e3e3c342b541678a46010c22c855d013e174c0a188b90a2a11640b384bd06e922e612f80d302ee15aa2e9c52308b2157475980668133174c23182b31371010e0c68043013211544c548ab84662236178880d84a60872376c387104d1a164ea82b1056621ca2e9c8ab117222bc65986ec8b57235446c88d1101a234a1c3c2b1057a0d96446888508c61a1204cc4d505c6054c291855d0a26027c12b83db070e019c0a1825f1e1e02640b680d31eaa05dc4d48485034216ac2e9860f043e08cc12e884106c9183e0ee860e9353142c28a8b7f05ba38fc02a4099870e019c75b899b1cc6024c10d860e80870634291809908aa0f7c25e825f013e010c0b380d302ee050c309c56b05e1084626f8210813312f429184d5013205a42ae85150a16111455782dd005a036c02a81d39caa101204cc18d0a460264021855905e60bc425c8b590541033e4dd89cf135217fc4d940439e9e012417185230aba0b3c04f80050432010c4fc81d3043e024c0c1814300ce02d411e8b7d05f20aac0b68f0f1d6e097406786130b9927e60b6899b805e00ac75b89979ca6019a04cce4914b6012404c498f852e0a4c0c88116831b2fec0c648e7875e110a453c5150ab91bb65f988a68d5f1abc15c86ec916f0c441bf48b5994637fc1008dea912f22dc27488b4831b0634197c52319c5063644b832f11ce148c0c64987930e266c59d418d88b60e144c7804903a600ac0c68e87181106360c68c08931f019c2ae4897865e01244738098912b225444b432f865e0f6c4c585131181262e22d80cd0749261e4fc8a0517822802473c52319c62c62413cbef08c613a449e481791ce0ac44c589871322263c4cb8ad1131120064008817058a209a3fdcce91ee61fea34cccad18fe1a646e04be988622fa24dac921056226d2681c2971a03039c28f4cfd88b62302197c32f0c05226e44d857899f309a467c46038096180a587c2810a3d108645388bd084222ba44dc89b161e223644584e9111933ee1fb83ef0a3d227615888869137226c44e4cb3917a118c45c4cad995a32ca67cc26b00610cbe25e832e99d30b241658802936310ac2188a10923726c4158891a865f024c5ee832e99c70f7c66fc2a5013d0cbe1978bfb88b2148c1528672964732945918d7a865f012c0498523065e00bc1198b19043a0f7c12980669633024c52dc08b0749279e2338a6a8913279c5fd8a5a85cf3cec2bc87070cee0b1c2d389d505ce1222544ca4706c22a224eacb1913a90b9e173870699732764158894c995b080c0fe8c8498df11644f9803101ee0f524f5c9eb055e0adc3ef49f18562205a4f5cc6f0fc1258665688268ac7269c158890c882332e42b18410815b02b415b840c88470b1c1648960815b02b44f689f1084227fa056c0ad084e108c4f54cb9946a29942108aa0980710946014cb39bba1a6464a4cad855e205a4ccc04f020123e647c82b7055e238a47cc99911f1323e0898862937326e44e689b113ae2fcc4d349f993f2118c4ff4c7788aa186a06fc0df01c2147a57dc45b072123c6132826312c9239e47888e711de23a4475846317e5266e1588991131e262c57d899a98e30ac440a4c6f8562200a342c68516b5318e045823494a7294c21484131439228e21584331145317e21584331425294e529841d14293176202864707fd313e4738c4d89362c12357c0170d5d312e105835f09c9311617e8146947b0d8451e4c35863630d2259c0f30965310e22a8f38986b0c5c5054c2f88b20f5231cc5410a3e12962528638984f0c8c1ba4c258386308233fc5290cfd15ce2b984b0965f2cbc79846fd8b5a16022b9c5730df930862a48e4315c9307e0358208976703cc5d9428f80fe0a3a3e9c1c50fa52f3e2c9864890fb10dc42647db8fb60af45e747db8fb621f260bc45b0c352b1e20c841b958e106a60ac45917c1304e0908d708277118c09d489b89d2226a607c49b09c52ebe0f284c696231b9c58884e0877300bc1dc4ba786c20dea4b1cbaf11e517ee4b185fb06b923de5d388f69127224c15e88e8981b11fc2014c0982da05bc602c0470201300e217841914192ffe214841314352fee2178a1497ab039c08c46238c46121a5c5cbd5083511265c5844897ef0ed428f480d884220325f9c311084239cc7984bb7875a117c7364ad98622399252ec0f315b120361d5831114ba3cc41b0861917de2032568c3ab06c2108452ec311077a0dec2c6861c93df0eac568489588c6225244fc89f176d279e2128429145110462188a5c84f3) (ReplayFast.packedGroup 6 0x1214239844719a2394c0c182ff07620422183c3f50db20d1c2218441060e2d4e2288374956b130426185fd199d166e1ce859b19aa064c55a459b87360e741cb8ccf19aa273466841ed83e600ac08c400b9caa0bf46664009830a016413b80091dee166478b800f03d90026004800b0b352c6e03a81ab119e2c6a5a4c2310442080c3e84b3d81ca340259dc11519752ca61a9849119a52c860a98148963301d41238ef695fb08fc6634af38cae0d1a52cccc9051232ea4f0c193022d26c61448cc893070a0c664496780ea2d22467c201184522f6261839b1de63c5c19f8013006d220e26182f707360d0a0d0c2b11da106760ce82e902f60682244c489086626c2437c42b0862296215cc87f05660ae4467415582aa2bca164c8bd13c20b144c142c7917a0b241638966825f04a4097813119ed089615888828447088c112822119b9088e66c82231abd1cde437873701e61cba437c0ef01e221ba43fc2b7057a0ac443f4afb865a0e7c2224aed8f4603cc3aa49f7831e0532410c0cd071a0e9238dc821033e066c38d482190420664392497f938a25fc16289f690471f843e788228d530aec157876483b70ccc01781da877f0eac07883be89df1aa4277407d80f201f411b4add844a088c68b4ad19b4a04946b94a9d953a2b44614822118592b46111822518f92b162318ca495630f3c1994a9d985631ec1148c908baf175c139426d805e00b413643e988ae0c9c1f4884a95332f2c5834a95812622ee76182f090a71fb44a281c310e51f563ea885311752a1e767884894fb0dfc57e84b494d704b40978ab2948b070c43749218a46149452c883f038a248251ec05103b200bc19941e9847e07a2502c01303d10236046823894070e2c3654421832a1252206c5210a4a10342918421038e297c5908a949403148c292860093f31e9c079875893cf395420445378a6e2eba4eac08b0471273e292865a939b0fc41a6461f803a187a4e1c457064e0f4a4dcc31116511c2611985fe8393032411e81a70072088410182590e1207224d9c1ad0d6126a62318b5a930f222443381c50f9926064cb82ff00cd25be2948aba926b2c242138bca91f72bac228843502c3013c1e9415b875a2b720aac16102b605522d9c5b31e2e12fc2e78aec91ef11641ba416182c2055245eca03132a0b2c4b745d187362ac2277ccd31a0e055c687415599ca0554670415b82b6362a0d0c1a109de1742459c8b3026204946b848b3917a315a35cc8b302621ae245ec127193122ce641812718a522b601580fa915306c4358465d88a21972452c4cb0a3d228601180d28b13006c2c447bb8326046a0cbc1a70442065a107ccc71982083c6624589805a0cc22abc5570b111df63dd819f0ef9227e0c9847e836b06d412881f2913b224c0fc80e7017604522fac1f90176046a067c0e3019d003600680130be9226e06d8118912f064408d41db80a2076a44ac51d0a22100a237c46f027d0f061db840484e3190c30c84b504e20f022bfc0570afd224e0dc81f6911b01f412880bc8d9f0e4c17d833c8d7304946b045ed819201b218fc5ed063d005e35c80170d9d221e64284c3193d209e32186531302303c0df820b04650b860ca82e0837b06f410e42d383020b4a40bc09315f51bee15b86fa807b030c01e41eb89862b1477881ea8e0f398c4cc46738c8612d2225c13d089501fe03c807f0721105e08881d280f70eac1e0404385621fe2019c033054a010c04f8cfc808700cc15285230ce601ec02184550472073c20b46ed97a6279c54346af8306019a350c4a31351105e11a856504390cbe2a28bf680f7135403d8033065d05c63f583610fc902b6157886681331f8c21687ec80f700cc04c840b02e201ec05683d3075e105c15b893480f700cc04c8171008602b444f816f06560c9403d840b0d5e31bc0158e870316063c726840117d11a1659886a08c1f01ac1ac422d828608b410a40998a4602640198ce2813302643074365856226ca04cc4d5013205c40218365064e0e445a98be686cb00cc44f803306ca0ae447b82bd177e1bb432a436586ca225444d436591360d941638e8b112e118c34246ed91ee224c15e88fa8dbf01ac1ae40998132183a208c4111bf233c41128dcc8c1f00cc4504411882208841148cee882333ac1118dc686cb0d944434099882205c4021803301321354291898706be0e4425e855d0bff050c033860f04ad026601980988b8b0ac44c64411856e0abc15c886685cf3aec0b7420d96a60dba0b8c45908aa05c401980ac82e300cc22c845508b6026626a88a1102e026444f82e70abe0832067c18b022d00ce021803308aa05bc0b98f0105e100ce17180430a46033c22c855d02e2087c11c8ec3046a073c0338f49043a2e341af8e610bd23bbc11d80a31d0e050c053836b08fe0e6c0128ee500663a320b8c45902e108b60ee8ed5044600120b8c5230aba144c010822d07b5033e0218523019e10442ae822d1d8608d403385e9171a05c2116c16f02e6266c2e2420d845a0832208c0cf008610440e785ab911a08d22b2c0b1074910460678387155e033c1c3845b008605ac743840f815e0e921c3c02b0dbd03765358a3d14f9033e0218523019e157428983db004300840b7817300f6266c06e8f01009e019c17f8030841b08344e1422d8af2118c1c385ab0566))))) (q (q (q (ReplayFast.packedGroup 6 0x2a44551843714fe066c22f848b0c6e18a479f813d13c9039e06180e7056a2792073c0c301ce05641b0815e81cf030c073815988ae0afc48e40e782b2039c0afc2bf1285056622882bf1299039e20580e706fa056427b85490cee058c379415982c6057c24686351c81039e308860d0b1a19c4313863b0a9212340ac84f71c81030e22b879b0f8e1edc1b080c30f82126c3c78313036d030e3c781eb0f92114422b879b0f6e0d8434986950f7e0f2c2058be30e5a039c232846100d6153c33786750cee16d432985bf0b16169c1bd837d06b6123418783150186067c0f687c30686127c2f983db0b0606b404241ed893a138427284ed0986089c746820683d7115c3cd87b706c211443df840b086e2f8c3d741b795fe2c120d6c4570f3611443db83610e5a06fc3db87bf035a1f2421b847b0f5e01ac22f8555194906b63df8e390cde19d42da85bf06fa08ac60f418f884625aa0c2c6ed154105ee0bd818518d607fc6cf4185840607f4634417b9b32319c1008d9682eb0c2c1b741418c86175427e84b0827f0c6c257410b86520422073c449090e13dc73340a5805a007c07d408f811e1e7c077891e811f03c4079874e810729a42338a8480c7063c74340618a1e147414a403788b22fc2014c2b311b5004e22c808f06520e42006c0cb0cc5002e17c8aaa800711cc30a8003199e0fd42678cd28007308c663800b198618541ee800319aa0fcc0f64003847e308c10083990bee000c05f80e70019002e009813f13620452001c003199e00a4260834b001600dc2fb8cd4806f0fec5b340298106334466b8003199e04fc031800b014a2a9c66284df0052330c0308cc7047e308c100870f0b7615a4278400b8106334403b8003199e01840318cc70052330c11f8c230402166c09f800b12ce042c01b400b998e00a4661823f0b36020c6688077184601840018ccf0402002c260834b0a02334c1fa8306821701846638029198608fc61182010b36004c09f85f104ea22f2052cccb02f632fa041c003199e0cd426080831996000c667834d00c2331c2cd8029198608fc1ee800919760fe41828ae115be1334009813f022a0a0466440838006333c182806100c6308c6638029198608042cd813f154e33141a383350982392c3878b1b199a3b1c01d857b0bda0d5466983f5139a32ec0c38cd480c311cc0018ccf002604fc08b83fb0bca3352001c013027e000c05280608007004c09f800304ea2cec0a080828007020c6118cc70b3600a4661823f0402039c66b800306a2333408581eb0491042e009813f07ba042c5024083802604fc030c0830c7e0182073c4c319ad01860738393073233440308cd481cf331c0148cc3047e166c0738cd680c3308c0ba8351165201820baccc70052330c11f8c230402166c2e88cd68107335c6118cc70052330c65d823f0402166c09f85d10736039c1a983dd07ce334c66a8491090101866668381074900a60148251198a335c6638ae115be018466784d104b6395419a830919a2137c041873d065e05fc6644083998a308c6608231040605d2030c061049200a41288cc519ae137c03082551996331c2cd81850106083c1748cbe830b308c1018cc1010706b44fd4061984633341a88061005209446628cc701061cf45a48cc08107308c2bf8cbe80c300a466b839b04a2331403a8255199608ec663859b1846130426581ef030a33447258ccd00760bdc1a880610105061666b8cc500ea308c26f82fb00c220bc1a88ccd13f63304118817584421f62030c4c10736166c6118057002604fc5708adf0406330466489fb199a0d440ba833f19a63bcc2a08ef7030a32ea014c061198e166c6118057027e2b8456f885719a201dc0148ccf0d4e0e4c17d82031982332466b837116fa2544144827f0516090c26084cb199632ec28f81851dee3bcc19f8343036e0d4c1a883dd19aa334c6668b290aaa0f1a014c061027e02f401484d11ca91a9e030813f111a02f46628cd709be1a9a45ec277167522960dc81f48cc7090c77b461580262ad22fbc17d197d15fe0928a588a030d4c1aa85008a83045c08a83ef07ee2c3a267c175184505060bc8cbe81cf130c467800d8bee00341a1403799962a9c662401398460c1c66b8cc70026330c66480e501ce00ac144854103ed004e467859b0c2a33541ce88a500b6038c65e8073099e3bdc7798f351d6204fc0a08ccf098600dc2f8801304ea0d0c1ee811a8283039c072802d15c22b7c266400b828215fc260803b0015185601686150736198c66746158b36308c452805b01c632f403984cf1dee00b409f8663199e130c45e85f106a609d430a8cd2914b038c65e8177197d150656f8ae1027e046c2a088a4899f2bf411d802b03e62bf466b824f099d2bf657e8cc2956b04fc08b4a05822e32ea4c1c26917a2129a2f6c2010bd909267258cd08423092410845e5873a335a183c307197d166e0658cbe8a0333347268cce827f308c09f8cd6899f260c6654473997e308c183c125197504fe09f81ed99a605d60988cbe827f32fc05d8ae115be049465d8cc9027e330c14481f903da07cc26783ef037104fe2cd8125197633242aa8307199e031c0ba80570322332c127818b197a01cc09f85011dee3c5c779819319aa157c55a85e507ba11ca2f2c5e5068601ac502447399aa32f40ba84430882) (q (ReplayFast.packedGroup 6 0xb043e646f38a4a147c2ac83d4814302840ae46f181de0664684457b846615ec11a416182c20f5232bc5290cad123622484350662123236fc433143d1b7620f843114ed1ae64a986a785622772351c2bb057e23ca34ec0db09dd0fe61fc898e8d2b0b5c05e469381da23da331c4510cc519c621a848c8cc710d424a465788c639aa32ac1670cd5193e1be846308d6286a31fc09308b605ba31dc235036215ea31cc6b90c7236740948d4e8c731ae4633463786ea239c1ec45fb8bf6201231ac0b702d903de07b82bf058221aa07bc749057a1cd200bc01701ed189e00b86388c2f005c36e4615802e33e2308c017154d02f600b80bc8063005c018460f802e27ca306c64f0a6d1806142889689f713ec09f45ed885617b22fbc1c50de117ce2fb85f28bf70ac43f145f785660ac443545f391020af44684237812608da2f8c2b102b90ee601583b88bdb2ee45a745eb93420ac448344f1942a30d451644ed89e213b22f2c0db022d178e59e8116863b0bdc18e45dd9bae32dc0ff8df68ba7346c61e81ff1a2d17466098d308b8305ec4598131024e1ae40fe8c548b7707fc6b145b9879e26622dbc203191916ce129846487b311641ec459b8b1e14da13cc1e504f115fe1b086548a831f5442942d3925a150449c400b86ee002a0c0c18105a60ab42ee8ec5028915ee02481d888e72e7415b84728ad30ad415887588aaf0f3c07f4541929a11ac497453394de2a5a298c46308be287a284ce371c7a14ca280c2bf057a1cca27ecadd000513de753816a89e73adc0b544f187ba2fa420c8a288183031c0608ce689db2fa450e842f14e9139624c8b04829f270c28c884a81d3053c5ae80e9005a279a09cc42f027113861008162899f10ac2198784899b049c61944c78f52109c3c74103805a007c08144b18a361464075c11101d512be72a86f8894f018412a8366894b014425e8600891b0ebc4b4448b93f203c4077892880d303140344473857e1dda123c24b048e376a232c5110a12145c28e81bc88c31bb454943078a620c1a061c45901850fae22883ea889f123c41042b9843e0ae2225c457184d08b6761822c88930ebc47d441b819a280a1fcc26b1a05048e09185d286070c0c529437f84d2129a1beca19144e119c51043678a1e17aa18ac1890abe13ca07bc0f901ee1292162c25503f105760ae85e284cf10dc1248468849b0b14133415d849a0c54485815d124e0d9c0c18697139e019c52d8ec282cb083c11c415d87f205744ac87f306fa01ac18b85fa82bb0fe40ae894f16022d3a0aec3f902ba19bc73f84d512a905762a383f902ca057448c41658c3216d4188837f07860594019875682bb18a430c83f906ce249c580894f12b609344a480330eae24fc4f7815d0ccd0d9e18a852508ae2a541b343f9849a10bc4a4414b82961012173c45b05cd09ee07f868484cf099c13d43eb88760f521e3c3130dbd0ef605283308727115424a4367877a1572126c95b07260f1c4ac88e106ce0934228843b092909363ab83c712b20e7c48c890b124e03fc078831108520f0c30b8627049a24cc21c84db065a350a126c7570752093449f4393878e25641cf891912160d9c22a84950fe6102c21c843b00d624cc493831107262b621e3c3c708aa1a5a1e3c69712b60d9c24a840b1cee19d42c58547121600cc4a7839f12320c4c4dc835d124e000432e43bd8eae008c5a388e1027a24fa1b3c93f073e246448583c7124e0c441de836712b23cc42d186771cee256a1e3c525077a124416e896c877b242c1b3843312b10d9e1b38af50a7a10e426d83bd124e11441cf8248877b136c4a787f3121624fc1d5831700d610a41de83938e0a18721b3c90b06ce0df626d894e86cf24cc1b3839f12310d9e26c8955067612641898b050c92164c3f9841d0c1d0ca621389b8862b1c4443c41b3836612e435840f581ea0f0a187cad119350c2e0fe81a50452031401f85b2860f127427484c6860710cc20f842b14190bfe6018bff14221074527429588ae0f4a0f7c3cf03dd0a2e03a885c8447013c55841ed83da088c66d4289893e2f22136c26d0cad0a0620280db18b909fe14a829704aa2292128cda11aca0494642424d88d6112a124c3af109a0f4c0278331005a0c0c17f82fd07fe10140c98ead022a093403385e684570ac4447422780820c742ab808684430c3447b420f9eae0752103c3f3019d06b61f987ba80170e5c005416382c606b441b41ef809e2dac19941ed8102088c6ae82291ad907ae48381b791fa0c6c47f41ad9056058c188882c82c71a8c415415f95da03c4077892482b70e541b34159808e2e7a073c047012d030e22b80e702b2056c0af80c306c22a4c21b8a6c8187115c07380c308a2058c0c18aa1033628d434e8c7282c7056c0618437057e24da0afca4d086e28fa0adc0c3079a115c22883dd08f6056c5218a4708be291c0cd891d01de34420adc45102b2030c0ad8a2706c228ac22f819b158d056e0ac80c308a2102c0b1815f06c20eb40ad845f153606b4227813d13b106b619d862b0b722154035835a82b70eb40ad862b0c52170431b83eb1d022a6a0b1c1590186115c22883dd0816110c26b816315122a5c189837b093618442db8b0482c7066c0b18a8b09360c4c428806b06ba2f3c257416386c2117c20d415981ce030c228840b153e) (ReplayFast.packedGroup 6 0xa601488728133026407a86a1031a135438e8720831b0afc04c80f50d421cbc3f340f588e6026407a84d50d4207dc2a382bf031a1c5a239c0f50e621f7207ac47301ea1c5426a875503ca14bc0ae856f0a9219d42c783070eb503d6239852f0ade152433786190e621f943f1831101e91cc604c86a10e5f135438ec1f70a8e06322b7c15d09aa109c3f1890903ca243c79d856f060d1c6620d823888e7026423980990a5e152433782bf0c32135435081f70a8e063438f871d0622222a239c4d5084e0afc3c4871d0f1611cc26346f9856226aa13cc74d057e0af413c45db8e2a0ad43ef42799e621ce204cc09904f2151c11981b5031b0a8434c409981320634160c2b10e31063615f8099831a02643f687eb0cae1fda13cc18d058222343bc86f90e5e153c33685db09aa0afc17887310e7e0b0c13c472f90561cba446c2bd0e891d4e2ff88c08ea3374c65182031bfd03de21980f6831b148c280896d031a144c03383db1d2e1b2c11c45018a021d123a6c7530e991cee48a842d11f90b0607b842d05821cec15e875085830b0415f88728f6f3cc43db40f59e6203d43f5488b8e463cc439048898a8a147c202828500cd039e11980e70162087243fc4330856285a41bc4271e611d063a088370ee91d0615982b50e81209e2f78c8b03fa325a3d5c7ab0f3a0eb43cf460d8936209c3064879912e0bc23d5c3ab07521eaa43bc41f14e513c643c84f0823f047c62d47bd89fa34523c0c8770f02067c3de46838ac213a441386828f0321dc3c048759462282c1b08a2483db07b40908a9c88c331b443a8da68847298c53084e914c9063e4bf818f0596108c4c640838106118243cc87914be0c4418b8a4890f30c4c18b8a3890ef066c0cc89fe90eb0d446d446ed9e7a2a2a041c083151e117c53d446181062a6a0c2c6ed030a118422f8a80907b20fc231883c90d305dc0bc80d31d4e0902433ce61171a3172340c68110c12176406870890af30e40fe8c3a90a7228c21488ae90a300b419944f389e60bc240cc45908b60cb23b1c7b305551d6625183da8d53014419844ed89da2fa4354474799160d3c644470d940e0bc22dbc5b7165a2e1c64145b79bc216dc6e24703809e0cca2e8c70304021742381cd23024235a237dc383074919e61c4832c83b712f40ed45318a623232327c679040214c66f983511be90df6327837d0a6228aa354c42f083a29d2340c83b06c2213a2cdc06b02c514de58e8c7489f7185c30a85e684e313ec138449f89362aec24f8ae48a131274274853688e72eb424e84e90b3619d21dfc2b113110aee5ba88ee817b01f44ea80bc8547145432e40a1814210cc3354139857a0572050c0a102720a8c15b82af11850a8e09c88c50562257a09cc47302721a042a382a3077e0adc15d850909aa1d52284c5090eb50efe29785490cde18643b187470d5223ac1df88ee8d0314bc2a486770b4e1a0415b82bb0e061d42340c7630d0112be2b281f888e7151c019813888cb0d1426e424d840237ea0f5c0b108ca08ca09cc13910322ce415b8818827320642a382a3049a04e40f5852f0a9219bc32182b705761c34584874883d714bc2a4866f0c862c1c1868671056e21445b0865f08e504e6056881902720adc29781ea8273093429785490cde190c583830d1032194c1d78671056e23dc05680ed095e0abc37d87590cee15dc0cf813911a11d664828c4d12291bee3f28c4d0fc5093640c86fb103214bc2a4866d0bb6215c15b8759049a07ae2a4866f0c862c1c32984af10a607aa126c24d10ce30943ef485790320adc22c854705460abc31a88d7021a2c9c4e74819903214bc2a4866f0c86215c5728681057e2e5a40dc09f139d2066388852f0a9219bc321885d0ca6126c5728b07037e0c3411b852f093620640378c4f11d1206640d8c4d103121764b18ae50f9f1f3c41181c310d11aa604f865c88e7190c3548c4d08e5215e5a188f290ab03c40798748895f308424d8a99093f06fc18682368897127c25740e187920382010c55900410c2e1d8844a84cf08fc185424b8a7a099a004c24b00110676065819c90a7126c5838ae5189a24d418681bf046e244231ac89b0c6908de11b8c4b102d214615d819f0ea1212e18b831312f2043451b482d862e0c4c4d5477b8596235a388c71113260ac4479450989d214223a2c82d0e5e0acc3a24753857e2ea2351c6a30ea61dea299ca670a651c4e5c188f485930ac415b8994858f0b1c16440838106118c53846f98df21c4c15e8714906f0b0444846918d222722417c02d076a3172402c2f1032a064420042b9900a23741598874815b21fc15c80ad10d10c561ce8314905b0b04415c2b510cd1f0615889a28e9f1d3c11945d58baa1f02410c361120520260668ba28e53204c15a8728900b0ac415e88888fe7036c4f047d5908208ca07ec0df01f91f36024804d02e51f1e1db84168f8321dc15988de8bab0af4158888a8a9b153433786190baa2d5c13947bf85622022070c0e113311ebe20b80fa8eef08b4033469d819e1a723acc8ed055e235a2e2c5c511d9105e2a284168eaf06643be474f974608d239acca31a7604ac6d6473388be2a6a257c4a1095d1c4615782b711b9075e017801f03ad018603088a48a6714cc541470f8e1e0ac415e87cc8e1f1f7c15987ca8e0b1f4c3f546f9856a))) (q (ReplayFast.packedGroup 6 0x5722a0c1950c2114ce22c824a8a570ebc21b853d182a30bc1928e55050112360df808087b32404158899c818b0314338887e8793152c79d852b145d099e019850083a307440e7803084b331c43fa41fd8f8224220f3c23f03fa079a0ccc51f09722192054c0cb045202a40cc825883d3069413381fd03d108962a0819f06da208c47981c11131086e3be8225033627f20f8c3f5023103e605085430025012e0288017809608e2009c0170026116429280f90a9e19bc32181f1061a229c1ba41f1896a2c1c0df815d01020adc0e2882481f31164292840b185e0f644268515061a0f7c36e896f0435006628a89ce802f02842a384ab00260f2407c80810032075419581d9035e005c0f884d318c60d1c24683a487930a9440d40138026151c26084ab139e0e7c1bb81530146050c1e4835f1c963acc7298f1306d600dc167821505ea0e6c1ee80410d4a0d0a1e4c067045a024c0ea85fe80270ec41d7851d0a2a11642928af31ca6004c299860f00fe0f244fa86aa8a6714944c180a08a5f3284652844718c91336266853314f1133629986ec898b1314266852f03fa209c1f18c548a5f32041f18c52899b17bc1018201168904be46a812f099a048c0968c50899b04bc2668c368a33104c20c883e898b13141f18d5f0b76315a286c5c10b6d13f63fd880089f704645ea801b005a0f0a27ccdb31b760d4463a4231836a08c2272c01b10a113164138dca896327b43c686f11219121e02b805d193d0fa61f4803e87f3143c1fc428b9bce0e646f6424580b606ac122828a81eb151430a80f50061119e25181cf07b503ae13580ea886b266c60443b983ea0ee4452437b8a860dea218c72b056a2052216c1c51489070e38287d3038621c220bc83d108d018629f852100c20a42001c00309fa08a4693430b814a0c2a1fcc5190a3a0fe2208c31712210f1e2148b4a878718c419883d6877b15a447182bf0ee508ae115887b0566238a115c2bd045504f609e89a686f72ec406d898e86db12ac3e740eb876e03aa050c20d01410b26164871286cb11142448bde839b0734603432b805e2d02194cf55098a05b218ac20d0ef10bb618b883681cf039c11c428781021de213cc4c109b909c63dc82bf128909961ea8161077a0f4a014c5c30051097601687c6847b093c18a422585c61d5a047c153011d07361a88bf8823f08944ed40bd857e0b0204ec26304ca1fe2040c11f007e02f404086a713e20714158809d13b2126c2188572810302f408f89f10102047c0e680bd038a0ac404e849b09ea15cc0768aeb083e2712040c0bd023e27c411e81cd017a047c1b281c5056226ec18d8197096a19bc325854b0b5213e41398a7d01da020433d423d817a047c15f82b10ee9073605e811f007e1a9a0d0c2b1100d02f60d080bd0399068611e811f007e089479d86770b4e19d42c5866f0b6a190c15f82b115961d9c0d08764832f190c0cb423d823e073411e827104f2197412e88a1100e20d409e871e84f314a437c842b01e60ac42a681c5100d09c611e81cd023e09c432e825d03061ca405a82bf06c21c8a138c5ed0ed108f608f803f044b0ac415f876e823f047c01f8953123a08944a684310a9e19bc321815d189a243a112c225023e00fc4a9891d08aa05742f6892b047a149c2968937086a09241794225823e08943ad425d8466197412acf490ec6050a11ecabb0626243a112c2b511c9086e2188876823f073408f821b017b08cc10682f104a60b5c05e421b8436057479d866f0ca6190c119820b0dd6089448a89130e76195a112cc4d1041086e119821b0cba3d240a18257055607f42ed421b83ba2af4194862483bb1d2c15a88d2823f00fc1068917023e07740ae89cf1276060c1b080b4823f3cec3378619007e245c49187ef05e20bcc196890708560a14141831100d605ec08f83c2841b151c0b341dd807e276a0e6c691039a077415e8225057a3cec3378643041a1f4462687d8841b0af479d866f0c860ac40e284b5062622020eec1cd03ba1c3c79d866f0c862b9c0ae41a189ca06820eec86d0f963cec33a858b10d610cc1e341cd807e0ae20e4c2bd056623920d0c42d090e0c4c626846308ce0dec1b68356832f0c6c138414d8a8e137209dc1f904aa0bb207ac11104fd00fe07a803e81ef0abc47440c5883e1b7a01fc03f0ef1030e1d78325082e0266195832509f500fe2a38033013203dc01f409d9cae057201fc4d50a8e00cc01f8099847222ac20d8758807f00fc1794053875e21340b08052807f0bc404c809d018a00fc04d820d0a8e0b0c061844308222b2c3a0813b0cfd030e16b8285050e0b0c29183af181a05341ed851309421574061867f08ba3954431414d87961d4a062c1dd05e1027601f820d0bfe1972029c0a50f5d00fe07a852f0a8e014c22286a104360b8c04d80ff0956104439b80031a3234ac698803f034e08f4062825d0b9e17342d78f0503420732029c547006607241ed84a31156072404c83db0946086c07f8053003602740cb850d0962053423c80e880a7072407f83db0942128c04d80530d5600c20cbc2e30a8e11040cb41c98a8e00cc1d186cb0472151c019830d0d2239dc337861904f21d120cbc4110e6e34c46248d191a56032410181c90562065a297c6a1115511ce1588884831b21c415988d88133026407ac5470065) (q (ReplayFast.packedGroup 6 0x5bc7128cf31c5e36ec7188e0900760be41bc817d06820c7c006416f8856317c5078361141105666578cb1195230c4219842b06f228220abc157195e32c465a88750852108a0abc13110ea01ac34041319b7204c4716415185a22cfa053c0a702a20a8c5a941518426136c1cf8523006605643bb896c814f026c22884d50cc60d2c26d839f097a00fc0538434828b0afc4a041058f8a1ed41b0879882031e3421487a681370e7c24781830746230426d852300ce00cc0ca822d013611fc308874e81fb3954726830907b503761268c9a81b3148c14440bf8fb6216c45f81c112a502e607880ef118d02a655d815c814f23045ee854b05a202d419d80dc8113329c1008e02810f221c653407187120e94228832c8083055c043403d8656395201ac4b701bd003e0078da08023036c2dc400f990a04ac09882511a3a37ac06d8011001e0fd40f8837b0695003e00881311bd6029c6f6812b1a3a094406d80c71bce01c46c78035001e03fc1dd83cf1bca1ab401d82f701f602940238ced02ae021c1138de906ee0dba007c19102a602ec6f6817d01b6031c2dc8de50d5a003c08c82750526149c29f84411b1e0a2c6f683cd02de0eec0a981911bc602ec6f3817d018e015c1ec83e5028a05e417b803b0322378c039817d018e015c0d780bf067e00f42be869900d900f60d78dc1034600bc17b8de300e613ac00a831d064203641bb84ad06de1b546f48ddd05d61bba007c6ad1bca378c6c7828b1bce015c5c98b9507ba0fbc1fb804119da06f4007403580e204c46f580a7002204ac68e825101b62e4c5ca811707de33ec01a8ced00f2011c3138617180a2d8c26e40359b1e0a2c6f38ded02fa031c0ab803501b6045c1ee807300ae00f42dc80fd1bca19140438ef3011237a2038c1311bd6029c1458ded02fa04ac68e825101b6031c0c5810519da2c8406783dd1bce036c01a80711bd216e407e8de50d9e0de4352407180e2033c1ee818b01b6015c01e85b901fa37943228ef301133bdc11d828e802304c46f580a71bda05f40958d1d04a2036c063805717262e54288851b002233b40388035011209d414682690b72379407e80a91bce0a2c08080b91d4e363a05ccded02fa031c0ab80b8820302ec11d85e31dee0f7477986448173378c01a8ded00ae02e408081459bb6091c0a2410180e2085c10f8def010a093c77e40a987ea033c6c78157010e02a207ec0db0b72379401a86ad07ea0d341a380cf1bd202946c78153010d02260088ced026237ac0538ded02fa04ac68e825101b6031c7a3889b03e20f746f3828b011202e605c80419bc601c402b80bf0c89004628d8511026237ac0538ded02fa04ac68e825101b6031c02b8b93172a011c02081910316363c080889b03e2004407e83cf16c61ab432a40118516379c1ee80731bc6011c03c8153001e06ec01882f502ee00f45c98b950d5a0e2c0d5400f9bce01cc6ed82470c0e2c6479a8011001e3bcc2e385df067a087c30186ac8203062c6c780730322378c05d804700f237b40be80db04ea09a430a811301f6040417a8153079e05e46ed8247055a05144de84471bd20c146f3828b0d5a15d20a2c2ad00e605441568073028a06042d2846e82f3378c10b821f045e3774175869905d2067440f845f1039010602380790a361444053825101b62e4c5ca82150bc60a3402083dd07ea378c082810105ea379c1458d8f079e01cc3568177867a02fe7798ef7049e37ba053cda1014e321205cc5b91bc902a61a68de8807b00f46f740898b721ab201ecc851b4202246f5803d1bda029e128812b07e61fcc68e403d811237ac01e8ddd190a015c0668ced1b4202bc1ce817d0c123bcc05386ad015e18f412840a7990a3684128812b1a3a17941ee83f5014e379a044cda10262321201ecc851b42087412f8de7073637741218c8500ae033467680711b4202fc0bb8f4d0b0602a40288035097a02e40eb821f011200f41bb8d1d079e07ca054c071190a015c2d885cb1e9a160c6ee8699015237020bbcda102fa05dc0bc8ded1b1e081c6b240b98662088c1bb80b91a39097e36c825f07ea094212fcc851b4208760988dea842b36846428251025607ec68e41cf83261202051c02d06dd01a639080ef0fcd010630a8298800f156410e8377043e001c7a4825f039e12f4117880d07220b341af8e6106d63bbc16788a102860854051839b00822ba4034425f8a260f6c1c58238800f08d410e821f000d0916434825e800f3acc03388a1000a050c12f80b502ee032c051800709be0e5c12282aa843b148c049863f1c8e0b9c4cd80bb043a2be22a6c4db006513162f48e8688ff1abc2ae4435886a277a0b2c45504721f340b244358562255a1a0c45d072a18ca108c8650f9a157421a81d883e712f419641ed83da1d2407888fe83db2154077878482b713142db408785f20de40ad86fd010d06ae1ef83a4800707b400187bc8167007445640a78c8a0d0470c84c31bc9002e01781f30556029c03380b51d2e2034002870903560cac744821f000a028c10884bd09b6172416780330166002c3a740a78556144c285835f1cc20dac759822d0146134c05384c305e20b1a0f9cf4903ee281c0f980050982029c0338143017601d41af81831e26028c1b5839f00ba11fc11e82e48a97136c51280330f1a04f44504549934a) (ReplayFast.packedGroup 6 0x6720e9c53d1cf2040c0ee838703a5077673c823505e2094c17041d38c8e04ba0cec5210a7a39e41798103043206241db81999d5a0bc20c4c19918b9053e0b4814f02df029472a414f806a14f473c82190a4204fe1368e54820705bc07f40ef8de612dc1e1403587b206240b48e7900d600d407781e501da39e408181f7005604b608c812e820732340968c6881df23240778760806b0f64035818902d20bcc73c8103027e02940a380b303ee00d40f2819d119100d605980ff07b214840c58c8d0556154c5c7842f006a31e406a814f150d04fe035852118920864217855312f6079461d889d025d040e0c482f31cf204fc46481e507b201ac08181d318821dec49b41d39cf205a444d80ff08a204da09fc3d900d605a415f81d301fe04fc32e41d398920864214865d0f390626498818902d3077c26c816903b60f640ee806b139e074a0edc4d903b5074e1ec8a3b126229440798429062231243838caa82d313640ef81db09b2175426d85330a7a13640f08e5503a6186c10283c1080207cc0b48aaf047107c62db812d02ed078e15889c083a714542ac81d283bf13040ed81df03c239540f184c10a7a07c420282078a2a186a0f8c52109b614f473c8805022a0edc07284a903a6147a0f1c1e303e2081673c853d100a07ec08a83b707fe113c27b41f183c6136c299853d08020f040f98aaf03e107ce22784f283e3130473c82f1058a14320f1c4c11caa078629e8e790a42002c136882e83bf13040ef81dd0a42157473c802f03ee116422a82ff09b60cac2db41df89b60bcc26081db07b207740a3861b08b2115417f8e790a4220642a9856510f20ee40c5864f03ca32ac630884b12f9077673c855905ba18d446641db9cf2305c22d8e4900160b740e983d9028e0b441a782cf0702075e1c5877683a70bcc73c800b0a16219c033832903a506ee179852108aa05b4178855d1eaa1b8a0b6ce7908aa05b405b812e835f0b1417841a38bf6043419d841d0696360c44d8d46833b0afc3b0418b8a621d1c1aa83531be1062615f87ac83030afc3f3417182e205720bcc433083e0f620bbc5d310ae080c1008d1282df0ebc14041598832188a0abcae502b90556572839f0919054614e809e828b203414d4069885e10a44da404f80d203c40798714806b013c05280fb006a2c4a09fc43b08a214541f581611cbe1b8a09ec73d046103a64fb80e8827701440ed41378dc6186a098c425027e0c6c597410781aa0406158809a81ab03544a38101129a13a40ae410196f601ec4a5894d080e0b6a06ac4d500f6252c5bd894d1e7619bc32185290fda00a44a280d502ba2b9448281bf126a08e4119892104aa1bda03dc4d900522dec0808e7900f6041639e8349046501ee5bd84d9120a1fb403581011cf2251c46581e500f6040c4a68c870596026a081c2c518d23234096812718763d5462a410196f603f62aa82f281ab252c4a68f3b0cde190c48a894b120a0c4c24684b4814f071425a8af104e5026e56580a70066026a053c4db0137029c4eb899f0866274404d88db0a9e19bc321861901fa115c40781c5096a13d4585830d01da18da053c0a701a903f64da8317078d029e4e88101053a0bca04dc80f014e03f44eb809b13a1029e07e89d7133e27444d6831311b6203c0e284b50c92164c26c89d3014e39e414e840b096601ac4da835908d20cec4df40fd933e26b446d89d1062610cc2a7866f0c8603f425a4101901e02844eb809b813613644e940fd838a203a06ac8db014f0adc4c8409b933e25940f288db11e207142fb83a700d6175c10280ed01e603bc2de89b50eda0884339407b8276003a032c315091501065c58bb6807f06d474a82328077153434b854d073e010405384d500760ad415f803f11be19bc5d6403f8b6a2b0431281dd11b20c445d3403b8082029c26a84db073e00cc01d87910f461e7c2bf87a88077136c019839f008200ec05384d5007e168c33b8f3b0f86131c73f403f807e06fc032807b06221e3c3c3857f0f1101ee17b805d0d161e6c52587950f061c7c3cb84e90756109c19d83391cfe0c641a8849d0cce3a2c2bc87930cde19d433b82c3031219942df858f0aee098406a8509060e1d740ef81e303c2151414d85710412041c065813680cb01ec04d80650f2a20dc3c1409b898e1eda03dc789106e1ec2032c49d09d201943c384271cfe3a2c337865309c60a9c3b5406586c201ea020c0a709aa136c1cf843500ca00cc02087c50f321e343d387b5020a0c4403dcbab0cb216745d340418136019405384db09aa10d402088451062213c430831101e201ea020c09b09b600cc053839f0306030407e8a57142a0d8424580ff008103f626d84d5086a01941cf80c109d2127407e8a2510ea04f458840fd89b61354053843500ca026c060831109b600cc245814500f70d8403d8ab9175503064f1815c8137136c1cf891a80cb136c01987c9057e2572020c06b188d00ee01d84d5066a029c26d809b073e148c1d1834b01fa395425c801f0066025c3bb8661066a1ddc1da810300820cbc28f82a107fa1a12020c103112a01045ae81550e6a133c0804041854209f47a9403b814e135426d809b073e12ac0a88495042611540ab803f097a20240ac8131018200ec219806509f238946798e2f008204946ca8b5d1b0500ee098807700ae)))) (q (q (ReplayFast.packedGroup 6 0x4441e08a0100720e1c20d8ec280730edc135802d0a8a265c06c88a8806b00b401580350e0616241118039132e394c406857b0bfd00e629281110a8a0f0422b8053076e09ac26440358a46006c088802d0a8a155c1e0844b0069009e05583a48007136426d8043010600e400183dd1cf2013c0138865155e04ba013ce7900060f7401c8083009e0d2c2b281f902b6009a027c40f0235010e290804308b2013c4538b16809f010c73c800307ba116431a806d09ae311402789ce80db39e403680390c3e1c32036c4d900da010c73c800307ba116431a8027188a056a036c04308b201b404284bd07a5021600c804280db01b40218019162d01b619580390d51010e26d8e7900060f7402185e109f604ba021c06d00060f7473c808500860f5a042c4db00060f7473c889b004e02140478639012a071404184cd0bba10641384095816639e4386408f8106000c1ee8e7901aa0b4c20c8d89021a1d0c0cd8dbe80db0bcc04280b9011e154c26c8e79000601b4290889301c204ba047c0b9004e000c1ee86d902b5020e0418451092a0216042819505e1021623680028107009c00183dd1cf2148404284550106136401d81af069608440ad408580060f7417980850c020bc2042c0ff025d00e604a845b08ae03fc042803900060f7473c808f0f7604ba047c0031cf203fc06a841907ba0b4c6a580b1011e056204ac0030072021406a841907ba186c169847b1835021600183dd1cf2021201cc00307ba39e401c808588a6020c30d804f00160d1a041c7bb0929013e16e824107c60b4201cc08300720214027802700060f7417f809509b2027468c815f03da0cec1a58dd4813b070439b8d310406312204ac00307ba3a240ea84d7028e39e439e83870232009c09d80948107136c041409585fe02543278c4902463182041c0850106000c1ee8e7910ca04b204ac1ed0ba23122041c039010a013c00183dd08f6000c1ee8e79012a135c17f8083036a08ca041c02700060f742ee808306fa0cec035834b1961023e1ee83ad011e1eaa04ac02700060f7473c8095013a071426682ff1a9502760018d19082610644da409587ba1e8405887a5038a14e4131849b15ca0afc32087ab08e101b617282dd07c2090201cc08513ea009c027806d1cf2000c042845b07ba18d401c80f3136a106445c403983aa0f7401c82ff1a31021602780ff08b6000c1ee82ff05ba186a036c00307ba0bfc04a404f809e000c1ee8e791136115c09b404f88ae0f5400183dd1cf2010e5ea812e8073071415c40278006010c013803900060f7473c804f00da226c052808506de0afc3ee817117d5021616e865e80db02e4097404f80720b0438a40278072000c73c8027009e1c5c38a87250e4225c4396404f804e000c28c8039009e03fc15f80d50336343a013c039009e03fc00183dd1cf2021403680bd0fba1c54086802719fe117408c809d023502f601c80bc8173000c1ee8e7910f1027634e8495003602bc2298096810b00e4001841300db06043904039800600e4021c41d0bf500e601c82dd139d00e602184d70172000c73c80e500721f743f887e7021a0f742fd831106960cec7128d831cc6046201cc7bf0006039473c804309ae01b404e803880db14d429c87fe807303cc1f686210b5209cc2d182b1075212ac0a98477035200e408687f880730af407983ed0c4216a413985a10c3a16340998135018e00e40e585af097e16142be8085116e01b2072c04309ae02e400183dd1cf21f943fe8839106603cc0d140438172039419680431cf2000c1ee8879166a273a072c0431cf2000c1ee80b910f22cd42908d7f0cb6058a021c003021a39e402187dc812b0b7467e4003800600743f482b110150076001801d017a007404a81bb0201025600e80031cf2025407280ef09ae14ac3df40ef8bf610bc2428e790a660cb40b1856509b2078471581f9108639546f984c31c49039600185fb085e02e616e8c16812b000c2fd842f05ba00742908e4703420eec2fd842f06ee0c445a5861d0b160d5c1588095016f136c19640958bf60c441bb842f090a39e42b284d91c5607e440884c31be50076001801d012a1f9405b807b09b2136c3f885330fde1f9c24c81310fd502de00e8e790a420e4c0b6847903f61b8c1ef40958006076c00ec53d1cf2007408184d902dd007605b841b0bf61c5429e8e790172007404a87e7085213ba04ac3af18ba025420240b989b2393205bc5fb10be1f9c02784291a860c5c26d87ee806b02cc07d80df1cc221744cb400389b2000a00bc0170665007605b814b0801000e0b48e790a4200d429e814f01da000c00e80b901ca217c0af81ed01620794155813f0315039625e8051041d02e600e80ed009202e425e832b105102e600e800301da39e442f815f0162079415580cd17460e3430d40b181721d7c0798742812b039404a401d800603b400e4095876e00b400d80ef10bd00760f8817a800703b41798e79069205fc0fb873d03f20074015802f016202ec04a8115027a2b540018736829f05a473c814f069207dc39e81f9003a02c404a813d0a0102561198094829f00d429e81691cf214840a78103043206740bb819918ba1014072818883330edc73c82f30a7a040c10c861b0332113c20041779cf214f40818176833b39e429e810302ee074c20083ff0a3a) (q (ReplayFast.packedGroup 6 0x20c023839f065a2f5c1a88bd907ea096c270800e808f148402340838ab6148424a804680bb0d441cf832d17f900362818507001a017456984030105017629085250882102c00685230a421494328833700261c041cf832d15922b0c27882a100922e441ad400d95ae1484292808515a611041ee83f5088a2b341cc805d157e148c2908525073e0cb45598ac902fa0bdc56d800d1de609e41a14085957e14842928a6b1552036c6028aaf154a08e455b822910a6004a041c5210a4a0c0a03fc5210a4a122203ec5210a4a111422084910ca101ee290852507ea1102039cabf06aa2f0a037c01308661032031c5210142061201bcb25158604945af4013806e1364009403783fa2d5401b806305e619aa031c013053a19aa01bcf410026018c4b9803708ba118c235897518860f6201bc0130be63d0401b84db0d0617aa031cf41006e13a400985f30bf6136c30685ea806f004c26085f30bf6136c2f5810512ee288c0f282ab139e284c1d585f702b9004e01b801316a900de2b1807b014201243378643121e28cc0398ae4802701bc03d85630142012433786430a922c1c18685290ca617cc24f80630062004c00c803680df01ec2b18549093614a403785fa80f717cc2f580070cd501de03b82b7077d005e5dd801680771de4003c03b00f6119c29180070dee16aa01dc03b074a0bc40668ec280f7153425e871880f3078c498407781ee234a024c04900ee009c79d869080ef3cec43f854e800b001411e400d800a003200ac005002901d600285948037001474640138036004c03a890f0a5202a41cf828701f2018a009c01300f201cc03b4079879219b471d866f0c8601d4487815d12122c1c2b0830d0ce20f64235890280eb004c039c1c50bf5004e039801300e901de47f85ed073e23f203ac66f0791006e00d84ab0299006e0df80138a8601cc3378f3b0a9e05e443f80c500262bac224801a80e7190c0ab8ae5134901b622180270889018e0db805386261042028c46308d625ea027c9cb02b90106020818c80972ddc5b74041857a11ca012cb731285001600280411e760092024c1790a9d0106025866f00920102025c66f0c5201cc03b804b007619bc15880d50c5201cc03b86c7089a1afa025c6e90076026c22686d68093194c37f804a800b0014024404b8be21b82024c6cd0d6e0abc35940418db60ac4360402580961ba2002c0410092013c03b807518ee009400280b5171a1312027c0490006102c02780510d0e03c43eb86be80a3000c20580f30fae0afc347404f80820124001843b0d1a1aea020c04f009201440298063057e0ac400180410da610dc3684041800601dc1ee8041087e1b243448151139d018e001840b00ee1aec21b8be30d79014e039807700ea1b9c316859100a6057437f86c70d82139c26b86c280a701dc03986e70c56167c52e40518d7e0ac436b404f8e16040403d404b85621b1a024c6c505621b92014c1c9057a087c01482b311b2118c2948e8511a1011e292836480870b5434a40318062009c150881a8063116401383af07ba10dc29e887d003a0a0401882d91cc2019a018c459006100d631d82328063197c460824a804f009c01a8047037e009c0218031075e012c2f3804f00a20134024885f11ee22ec2058497130a15cc351404f875e149402580270a8a18bc023404b808e0ebc2ac8027013e012c4d9828313020dd2025c04b0a261514269404b800215640238275075e0f7419b83451cc2265c025867106ea0f4c3938f0107ea009476d824106d6027c17280d305060e5406b8777055608bc4f481431e1e1662025c3af008e15645e28027066239840eb4047808609d40238cdf043e0b8c1198f490556095c0a181e7047e1ecc7878e58808f08cc02380310bce132c1d7852506fe010c40685451ea60a4a023c027006b010c26e4027804e044401a8ead00863d4a013c031075e012c06c85e7004e128c2a287d5028a08ca013c0310096179c25d867109420ebc06c89cf008e22c4027802703a1013e2a280e901d5011e018804b0bce193422583cd118100d6018804b0bce128425183af01b2010c2a2852504fe0444027845108ae11640ba802701ea02640e887d500a6011c179803480a700c402585e7075e036402184a10a4a151413f8111009e114422b802703a2026422c885f07d20fd417984b10f021182027c8c10097027c0258067028609142b5404b800e060a021c031075e149421b804300960c9c192804f0a2611a426b8bdd1caa2222027c04b008610dc01883af0bce036425d807d0185012e025887d086e0ebc0b080430036013c234805301260082029c5450491013e025861a8037006c07d404b808610dc0188545075e14942ac83d10602012c1e14043886e00c41d78be1182a0a5442f85590bce02cc0d980e6806300c402182f304fa0bc2021c54d0ef100c6027805304d609a40188042809f014c33882690a2e15141d785250af615940de403188ae01fc02786b5006203ec18288168087014c13583af009e1ad407d80430c7d014e025826904d6014c03c80310a2e0264195832303d6273c04b4053847212f4134823900960762027c3af0122042c0268238808709ac0318c8f1d0d00e6064823f1cb6079a01ac287054a1e040078da71b3631b46d58ce503fe0de441d401b8aae00d412e85450036) (ReplayFast.packedGroup 6 0x1974011801b05ae120c10985d880170214005865c8037019c0c1830b132d002e01782ef00160034171821f007e394c0a182ab016a08fc02d83631e1e091400d408580f60bbc0068e970e4e0e9432f80231d863acc2ec40298052182a041c02908610206014825880ff00a447c407d805208aa03bc029077901ce01484f080a700a40c240498052122a01dc0290fe900ce0148844805f0304014c0330052001c01740338a8e00a40198029007602b2014c0490052047a024c0290e2200a4024807305710126024802900f6041c006886f0cae1ae2024c711005301dc05080490cde190c014805300fa0a1a029c07f0a2a273c029407f8142020403f80490cde190c03b808302ba31340094083838a27aa040c0490cde190c25a830d00a62b9403f815702821a4c3bf407f8052020403b80490cde190c03ec1bf096a0c4c009407780ee0834024866f0c8600a404081bf15ca01f203dc07b139d014e050807f0bda014c03bc02900ed01fe029877080fb17c44d74053802601243378029010206fc3398053056220b2014c07d056201f405080490cde020c0768141038a00a40428027101601fc04180ed014201f4024866f09360504006866d0a5a0eb4046407f80fa0284024866f010603b403f814081070284024866f00fa190c04181c5011601f404181c5010a0424409849b00fa07140508029004e202c1d3807d01420124336852d011b09bc238408380520284024866f00fa021404686430105023622b809302e6024c0768141037e08e2045c30d160e204a042c0a1009219bc30c8013001a0bb403e86530c8600a44db89bb0a52127c3b4408395ca1a5a03fc1c5102501f605080490cde194c321802902ba055c0df807d00fe08cc11c808d04161bac1af838d0072010c033407f81420124337864302ae06fc329815d0052126c583830d046e1de203ecaef005300a409c856d005302b410680490cde190c2558ae5017e02b410680490cde190c57281bf010201f41cf802880fb0034056820d009219bc3218ae50cda38ec31484ab130e0ad4249807d020e0ac44d48b4d0f962e1415480f913de10b203ec0ad041a0124337864302a9018e28a806280f7050c04f82450c2501ce003802502ca0bcc0458ae30542010c178406f80d6004a01ace171c26111c6c8400380061de2002c005006901a6002826c80cb00140d54063800a0fe202fc0051149017600286f680af001444e4055800a391a027c00501bd01360028660809700140dc4047800a06c2020c5e5022e0ecc1ba4039800a157201bcf31001900be2a38266805b13f4187400d80960034012c0fd0005007e2178012801b007c00682ba803f0abc15b88d8801b007c00684c109561372006c02f1316007c10680490cde190c0068025010206fc5728a8d148203e40cb8a54804b00b44c5801f041a012433786530c860094294800d093e013a017c02d1316007c10680490cde194c32180250a52003449e80f9123e17b4489849f02b900b64c5801f041a0124337864303862b945ed8156803f007c0038040803f271c158893a802f0c5c009400d801a0ac45b4400d8ed60afc46c4009936a03cc06a4005800a148c29080130012005c1aa800d008e064c1fd8669068e096c039802f005a007c5cc867d02f204741008b810fea216413a81c7007100360068017073e00da023c0090026005c1aa85230a4a00341cf832d02522caa00bc009002e021455640178012049c559400d80fe0026004805515a5002600285230a4a0034004801717f20bf433487031666048458a4017808e0012004c00d000a14842928009179a0fc4248843c801300340028523002e0e7c02b805d07f6002419a83850982134457b8ba103d22e24107804d025d0026002800d002e0e7c02b805d07f62ccc1ee8c1d04860e841bb80c90a46148460882f909ba0e5c00284c109a214145d084df00122ed42a08bec80bb00141cf847a80af148429283f10879005e002800d008e005c5b683fb024a2cca023c3f10b0d003600680378026148c292832d008e00da02ac525008f00142908491088900361cf85250dea00142818507073e11ec44f8404800b148c28185210a4a141c0068013008e017400283ff006e0c34196838107160ddc1cf8055180e304457b839905f6018c26681850052012402f866f0b02190c2d68b0706d100de0e6835506a62fd2002c05d0ab6125400240178a4614941968bf904b613845d0400580ca01740238013001a148c292801700fe2fe4002825b099a2e8418b8201082d0016032800d00ba00dc02380050a46148423240058a0614842928507068e395420184c10912032402b8521183a00145f682850541005e02e800d0a46149417e87031776005c034806f162a04ac5b64069971229ac581406580ba004c00685230a4a2f341a98073178e0cb417e84a516f20e7c00b806e80bb1494291805d0a422bea02ec037008e003402e87010026148c292839f0b3501762908525088a2d94242805d00f60494595405d96ca05f45e180c900ae2fd41cc8c01048601d42b3807d16ca05f42ad85210a4a11041ee84750abe2f947aa82850652019458640478026003429185210a4a011c59b8069183201ec222805d181501a6009800d0a4614941aa8bfd065a0e7c0344047824a2dc201bcbbd006e003429185250026))) (q (ReplayFast.packedGroup 6 0x241e9800f0022020408340119c96000c00e863f002201b423e805300710046001801d005e103c03d8066801f0004001800907a6392c302805a8013006404840078002000c004869f092a001a004c00100060f4c1ea81611e562e6c0108038800f041c002c001003a007c006848508f60014049806f18ea32dc0cf80e5017500162318cb71b7e01bc0cf8004800302c40004005813a02a2000c0330002027c026400180160004019800707ba006c012800507ea0fc401e8c7f001209d404a8e5505ea327462c8ca5187e011402c818701a2043c2cb8015034a069c007884119250016012800900360004019800707ba030401381d5013e121c64f8c9d194e32540088c6d0736032c12183f307de3294002817d108201d400785f91105009e012801b0002001c00e8027193a31fc0b1869918da210411980e2804f000400d809f18fe31b4071805d04710096003801d0036027c33c8038800301bc00040118012030401281d5008e009c2bd4001800200cc0038e55003a2dac1fa8b308003001c00e8009005601240148125025600046ba803102222abc6028dcf003608e4071400180660074004808307160e0400083f302260444008802d001a34e469e814908290006000803e805b0024060803307e6044c008807702d500a60008033003a0024060802901060e040278dab0d0a0fcc0898daf001a111c03b8d8a8057006c003801d1b5200ac7088163003a04ac03280ff00020152015cda9006607bc0958d36804f00240608f49052e16cc14840258012129c1b88366800f001c019843f013e0f2c01c400780660d2c21f8007019e073c0068035004a045c0208383014500961a58007039e033c0068035013e02bc37d8038800f002404f802500fa39ec0034025801a009400480330696027c21f80c1004e017c0148b2300e60394021802c804f027c32f8564804b009c0048033069610fc1d8800d00c611ec0fa8025094d009e0048033013e10fc060802b04d2263c02583c5007100960678e53006900260198025001617f400d809f00c202fc02b8009022a0644028806903de009a028c00b00a1002603080bf004a00cc04f800b00ae031400e81ad0bfa006c06d886509ca1a640188029012604ac0048ac500190186012800b0036226c44b81190bea219434c8068804f0184013406980c2326c699812b1b490096005806900d6009400d809f139e0cb40b1869b19390096012806b003612bc038832b004a15942078e5501720142038c02500d612bc34c406b80d2116c05e4069801600cc13d8025003a006c34280b3014a0f3c2f081f7028e00a4046800f019a03840ff8086804f009c64d4025804a00cc05580c9092201ac03480d700de1a145918c5916d60f9c1a38c9e80d3025c04f80c90066326c70580491c1a0d1c061806880d7027c01fc685009e00ca012c097004900ce063803f015a142c04c80c70696006c1d1803300e200e2028c00f01ba010c0694033806601fa021c00f0112021c2618b1e807f00fc00d800b015a143c060834b0066039c25785650106103c30f8589001e02e40018161090204740ec8085001a01ac03c869904ee010c04980511c3d039e005803f069600cc1c480bd813e00e201fc03f013302f4056403f815a030401f809308f6388c04c800c807f22d439e8750806700cc64f803f1c2100ce01980431939039622f846b197100b6424819f01750096012802c81c7009411240e1804a086a06fc0250591018601284fc800f018400340d9804a0db206bc025031d0356012871081a7009416340cd804a1c6a064caf5000d031e5678006818b10e400340c38aa2001a060c53f000d02fe29e8006817b14ec00340bb804a171205cc02505bd02de01287e0816b009447940b18aaa001a056c373000d02ae21d80068153009440140a1804a264a04ec02505621f8204dc02513d5026623584631091004e01d80170025025e01282d8812b0d2c72a801d16d5013e2dc81ef000e154425b804e8053001c2058555005214dc0248da6812700944b04091804a1de2047c0250ee102361a58dd11b9e012463f40779d0e0edc0718408804b0094003403580ee00d2045c4d7000d01e662c8c9f010e0f8c03c40859936383c021803f1c1a31147054083816e001a03bc52f009201da001c00708b2000a040c00708a210ec040820712d1020600384db000e10ec228865d0a2a0fac13280b307161ac411c407f994638540248e1c80fb02ec240407b884201b203bce1f1b26111c70d407380f211ac399403180ca34d2013ce0b0092383200ec01d00ee0074018807c803b10dc00e8027053e11a2013c02700e610dc00e80ac80e7009c03e406d89061252035cc591af2010c6bb4065987e012469b405b8bfe00e2029ce4b0bb1004e1ae801280930d44009404386a6004a01fc355002500ee214801280670d3c009401d87ba0072017c0af00c900a66d485551b75006e26d800780fe001c03e400b8016136403e400b80161364003400b89b201fa003c2f1000e2bbc1d1804302cd001e0058013000e00a4222848905ba00e400d804901fe3124035803b00662ecc18b81bf1a86008e11c838f0659006e0058489088a0b7401c8013000e015440c8073195601ac040400b80f6002c013801b08f6014c009806d09da020c0358cb6803701ec0058027001a) (q (ReplayFast.packedGroup 2 0x6c15880a080130adc00040078116037a000c01b000e2ce400040078016037c002c005002e00ec5a886490b4600da000c001003602d2000c003016e023c00b800101b212d4324859300de004a000c01b000602d405b808f0002005c037803b05ba32ac01c8a3d004500160478003801a00140008003000e) (ReplayFast.packedGroup 1 0x14003800301aa023c00b80010136071425a86490b46002427f80a68013000c00080f3011d001600080050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23456 : (runProg 6 (evenMask 217) (s23456,get4 s23456 0) p23456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h64 h68 h76 h80 h84 h90 h93 h100 h103 h104 h109 h116 h117 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s23456 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5101 u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,Z5645,Z976,Z976⟩,⟨Z2237,(R Z6626 u119 119),Z2237,Z2237⟩,⟨Z3658,(R (R Z7694 u28 28) u88 88),Z3658,Z3658⟩⟩,⟨⟨Z247,(R (R Z5223 u93 93) u100 100),Z247,Z247⟩,⟨Z1370,(R Z5816 u127 127),Z1370,Z1370⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z6799 u68 68),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3881⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5354 u90 90) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1694 65),(R Z6112 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7050,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4614⟩,⟨⟨(R u7 Z719 7),(R (R Z5487 u109 109) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1951 104),Z6370,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3372,Z7269,Z3372,Z3372⟩,Z4989⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5120 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,(R (R Z5680 u100 100) u109 109),Z1077,Z1077⟩,⟨Z2253,(R Z6708 u119 119),Z2253,Z2253⟩,⟨Z3715,(R (R Z7753 u28 28) u119 119),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z308 7),(R Z5246 u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5852 u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R (R Z6842 u28 28) u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4166 u84 84)⟩,⟨⟨(R u12 Z548 12),(R Z5375 u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1736,Z6188,Z1736,Z1736⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7100,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4911 u84 84)⟩,⟨⟨Z782,(R (R Z5526 u93 93) u100 100),Z782,Z782⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6434,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3439,(R (R Z7413 u28 28) u80 80),Z3439,Z3439⟩,Z5015⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5151 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R (R Z5728 u109 109) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6739 u68 68),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3775⟩,⟨⟨(R u7 Z335 7),(R (R Z5309 u117 117) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5988 u68 68) u88 88),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2613,Z6887,Z2613,Z2613⟩,(R Z4291 u90 90)⟩,⟨⟨Z620,(R (R Z5395 u90 90) u109 109),Z620,Z620⟩,⟨Z1790,Z6244,Z1790,Z1790⟩,⟨(R u121 Z3058 121),Z7146,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4936 u127 127)⟩,⟨⟨Z875,(R Z5554 u93 93),Z875,Z875⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6500 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3517,(R Z7491 u28 28),Z3517,Z3517⟩,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5188 u84 84) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,Z5781,Z1235,Z1235⟩,⟨Z2403,(R Z6760 u68 68),Z2403,Z2403⟩,Z3830⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6032,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6922 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨Z663,(R Z5422 u93 93),Z663,Z663⟩,⟨Z1879,(R (R Z6312 u28 28) u80 80),Z1879,Z1879⟩,⟨(R (R Z3232 u61 61) u64 64),Z7211,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4957⟩,⟨⟨Z921,(R (R Z5580 u93 93) u127 127),Z921,Z921⟩,⟨Z2196,(R Z6560 u28 28),Z2196,Z2196⟩,⟨Z3610,(R Z7584 u88 88),Z3610,Z3610⟩,(R (R Z5075 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5105 u84 84) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5653 u100 100),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2241,Z6640,Z2241,Z2241⟩,⟨Z3668,(R Z7714 u88 88),Z3668,Z3668⟩⟩,⟨⟨Z270,(R Z5229 u93 93),Z270,Z270⟩,⟨Z1375,(R (R Z5822 u109 109) u127 127),Z1375,Z1375⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6810 u68 68),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u12 Z499 12),(R (R Z5358 u90 90) u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u65 Z1701 65),(R Z6128 u88 88),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2953 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4666⟩,⟨⟨(R u7 Z725 7),(R Z5510 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1961 104),Z6386,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3380,Z7287,Z3380,Z3380⟩,(R Z4997 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5127 u84 84) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R Z5691 u100 100),Z1088,Z1088⟩,⟨(R u12 Z2257 12),(R Z6717 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3735,Z7812,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z317 7),Z5261,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u30 Z1450 30),(R Z5958 u68 68),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2556 u117 117),(R Z6856 u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4182 u84 84)⟩,⟨⟨(R u12 Z555 12),(R Z5380 u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1756,Z6200,Z1756,Z1756⟩,⟨(R u57 Z3019 57),Z7110,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u57 Z2086 57),(R Z6452 u88 88),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3472,(R (R Z7446 u28 28) u80 80),Z3472,Z3472⟩,(R Z5020 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5158 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),Z5741,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6744 u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3782⟩,⟨⟨(R u7 Z340 7),(R Z5318 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1560,(R Z5998 u68 68),Z1560,Z1560⟩,⟨(R u116 Z2642 116),(R Z6891 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4315 u93 93)⟩,⟨⟨(R Z646 u93 93),(R (R Z5399 u90 90) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6260,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7155,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4940 u90 90) u100 100)⟩,⟨⟨Z885,(R (R Z5561 u93 93) u109 109),Z885,Z885⟩,⟨Z2171,(R Z6508 u88 88),Z2171,Z2171⟩,⟨Z3525,(R (R Z7512 u28 28) u88 88),Z3525,Z3525⟩,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z5195 u90 90),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u121 Z1276 121),(R Z5791 u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2412,(R (R Z6780 u68 68) u80 80),Z2412,Z2412⟩,Z3840⟩,⟨⟨(R u65 Z431 65),(R Z5341 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1614,Z6052,Z1614,Z1614⟩,⟨Z2836,(R Z6942 u80 80),Z2836,Z2836⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z696,(R (R Z5427 u93 93) u117 117),Z696,Z696⟩,⟨Z1894,(R Z6324 u80 80),Z1894,Z1894⟩,⟨Z3319,Z7223,Z3319,Z3319⟩,(R Z4969 u93 93)⟩,⟨⟨Z940,(R Z5589 u100 100),Z940,Z940⟩,⟨Z2209,Z6576,Z2209,Z2209⟩,⟨Z3632,(R Z7591 u28 28),Z3632,Z3632⟩,(R (R Z5079 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5110 u84 84) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1046,(R Z5665 u100 100),Z1046,Z1046⟩,⟨Z2245,Z6658,Z2245,Z2245⟩,⟨Z3674,(R Z7741 u28 28),Z3674,Z3674⟩⟩,⟨⟨Z292,(R (R Z5234 u93 93) u127 127),Z292,Z292⟩,⟨Z1388,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1388,Z1388⟩,⟨(R u104 Z2485 104),(R (R Z6818 u68 68) u88 88),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R Z4105 u117 117)⟩,⟨⟨Z535,(R Z5363 u90 90),Z535,Z535⟩,⟨Z1723,Z6144,Z1723,Z1723⟩,⟨(R u121 Z2957 121),(R Z7079 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4719 u117 117) u127 127)⟩,⟨⟨(R u71 Z748 71),(R Z5514 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1975 u118 118),(R Z6408 u88 88),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3386,(R Z7354 u28 28),Z3386,Z3386⟩,Z5002⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5136 u84 84) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5703 u100 100) u117 117),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u12 Z2261 12),(R Z6724 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3756,(R Z7829 u119 119),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z321 71),(R Z5277 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5968 u68 68),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6865 u68 68),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4221 u109 109)⟩,⟨⟨(R u12 Z564 12),(R Z5385 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1761 u100 100),Z6212,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u57 Z3029 57),(R Z7124 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4922⟩,⟨⟨(R u65 Z845 65),(R Z5540 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2117 121),Z6468,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3498,(R Z7461 u80 80),Z3498,Z3498⟩,(R Z5031 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1167 71),Z5756,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2386 126),(R (R Z6749 u68 68) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3789⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1578,(R Z6008 u68 68),Z1578,Z1578⟩,⟨(R u116 Z2649 116),Z6895,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4383 u93 93)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5406 u90 90),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨Z1822,Z6280,Z1822,Z1822⟩,⟨(R u116 Z3105 116),(R (R Z7192 u28 28) u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩,(R Z4945 u90 90)⟩,⟨⟨Z909,(R Z5566 u93 93),Z909,Z909⟩,⟨Z2180,(R Z6524 u88 88),Z2180,Z2180⟩,⟨Z3548,(R Z7524 u28 28),Z3548,Z3548⟩,(R (R Z5061 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5200 u90 90) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1305 30),Z5797,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2423,(R (R Z6786 u68 68) u80 80),Z2423,Z2423⟩,Z3860⟩,⟨⟨(R u12 Z453 12),(R Z5345 u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),Z6072,(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R Z2848 u56 56),(R Z6988 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4474 u100 100)⟩,⟨⟨(R Z703 u94 94),(R Z5439 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z6338 u80 80),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z3324,(R Z7244 u88 88),Z3324,Z3324⟩,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨Z958,Z5615,Z958,Z958⟩,⟨Z2220,Z6592,Z2220,Z2220⟩,⟨Z3642,Z7605,Z3642,Z3642⟩,(R (R Z5083 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5115 u84 84) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5672 u100 100) u109 109),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u12 Z2249 12),Z6690,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3708,(R (R Z7747 u28 28) u119 119),Z3708,Z3708⟩⟩,⟨⟨Z296,Z5241,Z296,Z296⟩,⟨Z1392,Z5845,Z1392,Z1392⟩,⟨(R u57 Z2509 57),(R (R Z6835 u68 68) u88 88),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R Z543 u76 76),(R (R Z5369 u90 90) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1727,Z6172,Z1727,Z1727⟩,⟨(R u121 Z2961 121),Z7091,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u12 Z770 12),(R Z5519 u93 93),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u7 Z1995 7),Z6418,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3425,(R (R Z7400 u80 80) u88 88),Z3425,Z3425⟩,Z5010⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5143 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),Z5715,(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,⟨Z2274,(R Z6734 u68 68),Z2274,Z2274⟩,Z3760⟩,⟨⟨(R u71 Z328 71),(R Z5290 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5976 u68 68),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u116 Z2590 116),(R (R Z6880 u68 68) u119 119),(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5390 u90 90) u109 109),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1771,Z6224,Z1771,Z1771⟩,⟨(R u57 Z3034 57),(R Z7131 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4929 u109 109)⟩,⟨⟨(R u65 Z853 65),(R Z5549 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2131 u109 109),Z6484,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3505,(R Z7468 u80 80),Z3505,Z3505⟩,Z5036⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5181 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1203,Z5768,Z1203,Z1203⟩,⟨(R u126 Z2393 126),(R (R Z6754 u28 28) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3808⟩,⟨⟨(R u1 Z404 1),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6020 u68 68),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6903,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R u30 Z655 30),(R (R Z5413 u90 90) u117 117),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1842 u52 52),(R Z6300 u80 80),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 Z3198 126),(R Z7199 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4950 u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5571 u93 93) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2187,(R Z6542 u28 28),Z2187,Z2187⟩,⟨Z3570,(R Z7563 u119 119),Z3570,Z3570⟩,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5204 u90 90) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1363 u28 28),(R Z5806 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2434,(R Z6793 u68 68),Z2434,Z2434⟩,Z3866⟩,⟨⟨Z484,(R Z5350 u90 90),Z484,Z484⟩,⟨(R u1 Z1666 1),Z6092,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2941 57),(R Z7043 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4582⟩,⟨⟨(R u7 Z710 7),Z5454,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1931,(R Z6358 u88 88),Z1931,Z1931⟩,⟨Z3341,(R Z7253 u28 28),Z3341,Z3341⟩,Z4981⟩,⟨⟨(R Z968 u84 84),(R Z5630 u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2230,Z6614,Z2230,Z2230⟩,⟨Z3651,(R Z7639 u88 88),Z3651,Z3651⟩,(R (R Z5088 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5102 u84 84) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R Z5646 u127 127),Z982,Z982⟩,⟨Z2238,(R Z6628 u119 119),Z2238,Z2238⟩,⟨Z3661,(R (R (R Z7696 u28 28) u88 88) u119 119),Z3661,Z3661⟩⟩,⟨⟨Z267,(R Z5224 u93 93),Z267,Z267⟩,⟨Z1372,(R Z5817 u109 109),Z1372,Z1372⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z6802 u68 68),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,Z3882⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5355 u90 90) u100 100) u109 109),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1695 65),Z6114,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2949 121),(R Z7058 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z5502 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1952 104),Z6372,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3373,Z7274,Z3373,Z3373⟩,(R Z4991 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5121 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,(R (R (R Z5683 u100 100) u109 109) u117 117),Z1079,Z1079⟩,⟨Z2254,(R Z6713 u68 68),Z2254,Z2254⟩,⟨Z3716,(R Z7763 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u7 Z314 7),(R Z5248 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5871 u117 117) u127 127),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2542 121),(R (R Z6844 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u12 Z550 12),(R Z5376 u90 90),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1743,(R Z6192 u88 88),Z1743,Z1743⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7103,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4913 u84 84) u109 109)⟩,⟨⟨Z811,(R (R Z5527 u93 93) u100 100),Z811,Z811⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6436,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3443,(R Z7415 u80 80),Z3443,Z3443⟩,Z5016⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5152 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R (R Z5731 u109 109) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6740 u68 68),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3776⟩,⟨⟨(R u7 Z336 7),(R (R Z5313 u90 90) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1553,(R (R Z5990 u28 28) u68 68),Z1553,Z1553⟩,⟨Z2632,Z6888,Z2632,Z2632⟩,(R Z4295 u90 90)⟩,⟨⟨Z621,(R (R (R Z5396 u90 90) u109 109) u127 127),Z621,Z621⟩,⟨Z1791,Z6248,Z1791,Z1791⟩,⟨(R u121 Z3059 121),Z7148,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4937 u90 90)⟩,⟨⟨Z877,(R (R Z5555 u93 93) u117 117),Z877,Z877⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6502 u88 88),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3519,Z7494,Z3519,Z3519⟩,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5784 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2404,(R Z6761 u68 68),Z2404,Z2404⟩,Z3833⟩,⟨⟨(R u65 Z424 65),(R (R Z5338 u90 90) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,Z6036,Z1606,Z1606⟩,⟨(R (R Z2741 u54 54) u61 61),Z6928,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R u30 Z666 30),(R (R Z5423 u93 93) u109 109),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1885,(R Z6316 u80 80),Z1885,Z1885⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7216 u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4966 u93 93)⟩,⟨⟨Z924,(R (R Z5582 u93 93) u117 117),Z924,Z924⟩,⟨Z2198,(R (R Z6568 u28 28) u119 119),Z2198,Z2198⟩,⟨Z3611,(R Z7588 u28 28),Z3611,Z3611⟩,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5106 u84 84) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R Z5661 u100 100),Z1023,Z1023⟩,⟨Z2242,Z6642,Z2242,Z2242⟩,⟨Z3670,(R Z7733 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z287,(R Z5230 u93 93),Z287,Z287⟩,⟨Z1376,(R (R Z5827 u109 109) u127 127),Z1376,Z1376⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z6811 u68 68),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,Z4079⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u65 Z1704 65),Z6136,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2954 121),(R Z7074 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4667⟩,⟨⟨(R u71 Z742 71),(R Z5511 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z1963 104),Z6392,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3382,(R (R Z7297 u28 28) u80 80),Z3382,Z3382⟩,(R (R Z4998 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5128 u84 84) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u30 Z1090 30),(R (R Z5692 u100 100) u127 127),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u12 Z2258 12),(R Z6719 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3737,(R Z7814 u119 119),Z3737,Z3737⟩⟩,⟨⟨(R u71 Z318 71),Z5266,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u30 Z1455 30),(R Z5960 u68 68),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2560,(R Z6859 u68 68),Z2560,Z2560⟩,(R Z4192 u90 90)⟩,⟨⟨(R u12 Z557 12),(R (R Z5381 u90 90) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1758,Z6202,Z1758,Z1758⟩,⟨(R u57 Z3020 57),Z7114,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4919 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5532 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u57 Z2089 57),(R Z6456 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3473,(R (R Z7447 u28 28) u80 80),Z3473,Z3473⟩,(R Z5021 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5167 u84 84) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5746 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6745 u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3783⟩,⟨⟨(R u7 Z342 7),(R Z5320 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1566,(R Z6000 u68 68),Z1566,Z1566⟩,⟨(R u116 Z2643 116),Z6892,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4319⟩,⟨⟨(R Z647 u109 109),(R Z5401 u90 90),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1816 u100 100) u103 103),Z6264,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7167,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4941 u90 90)⟩,⟨⟨Z887,(R (R (R Z5562 u93 93) u109 109) u117 117),Z887,Z887⟩,⟨Z2173,(R Z6512 u88 88),Z2173,Z2173⟩,⟨Z3545,(R Z7515 u88 88),Z3545,Z3545⟩,(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z5196 u90 90) u100 100),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u121 Z1277 121),(R Z5794 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2413,(R (R (R Z6782 u68 68) u80 80) u88 88),Z2413,Z2413⟩,Z3854⟩,⟨⟨Z436,(R Z5342 u90 90),Z436,Z436⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z6056,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨Z2837,Z6955,Z2837,Z2837⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5434,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1895,(R Z6328 u80 80),Z1895,Z1895⟩,⟨Z3320,Z7224,Z3320,Z3320⟩,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨Z942,(R Z5591 u100 100),Z942,Z942⟩,⟨Z2210,Z6580,Z2210,Z2210⟩,⟨Z3633,(R Z7593 u28 28),Z3633,Z3633⟩,(R (R (R Z5080 u84 84) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1047,(R (R Z5668 u100 100) u117 117),Z1047,Z1047⟩,⟨(R u12 Z2246 12),Z6660,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3675,(R Z7742 u28 28),Z3675,Z3675⟩⟩,⟨⟨Z293,Z5236,Z293,Z293⟩,⟨Z1389,(R (R Z5837 u109 109) u127 127),Z1389,Z1389⟩,⟨(R u104 Z2491 104),(R (R Z6819 u28 28) u68 68),(R u104 Z2491 104),(R u104 Z2491 104)⟩,(R Z4117 u127 127)⟩,⟨⟨Z538,(R (R Z5365 u90 90) u109 109),Z538,Z538⟩,⟨Z1724,Z6148,Z1724,Z1724⟩,⟨(R u121 Z2958 121),Z7082,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4904 u84 84)⟩,⟨⟨(R u71 Z749 71),(R Z5515 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1990 7),(R Z6410 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3388,(R Z7355 u28 28),Z3388,Z3388⟩,Z5003⟩⟩,⟨⟨⟨Z35,(R Z5138 u84 84),Z35,Z35⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z5704 u100 100) u117 117) u127 127),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,⟨(R u12 Z2262 12),(R Z6731 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3757,Z7837,Z3757,Z3757⟩⟩,⟨⟨(R u71 Z324 71),(R Z5285 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5970 u68 68) u80 80),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6866 u68 68),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R (R Z5386 u90 90) u117 117),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1762 u100 100),Z6218,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z3031 57),(R Z7128 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4923 u93 93)⟩,⟨⟨(R u65 Z847 65),(R (R Z5541 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2119 121),Z6472,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3500,(R Z7464 u80 80),Z3500,Z3500⟩,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z5172 u84 84),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u71 Z1169 71),Z5759,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2388 126),(R Z6750 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3803⟩,⟨⟨(R u1 Z392 1),(R (R Z5329 u90 90) u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1579,(R Z6014 u68 68),Z1579,Z1579⟩,⟨(R Z2665 u119 119),Z6897,(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R Z4387 u93 93)⟩,⟨⟨Z652,(R (R Z5407 u90 90) u127 127),Z652,Z652⟩,⟨Z1827,Z6284,Z1827,Z1827⟩,⟨(R u116 Z3106 116),(R Z7194 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩,(R Z4946 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5567 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2183,(R (R Z6532 u88 88) u119 119),Z2183,Z2183⟩,⟨Z3550,(R Z7527 u28 28),Z3550,Z3550⟩,(R (R Z5065 u84 84) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5201 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5798 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2425,(R (R Z6787 u68 68) u80 80),Z2425,Z2425⟩,Z3861⟩,⟨⟨(R u12 Z456 12),(R Z5346 u90 90),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),Z6076,(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R Z2850 u56 56),Z7018,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R Z4478 u100 100)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5446 u100 100) u109 109),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6340 u80 80),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z3326,(R Z7248 u28 28),Z3326,Z3326⟩,(R Z4977 u93 93)⟩,⟨⟨(R Z964 u84 84),Z5618,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2222,(R Z6600 u119 119),Z2222,Z2222⟩,⟨Z3644,Z7608,Z3644,Z3644⟩,(R (R (R Z5084 u84 84) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5116 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5673 u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2250,Z6692,Z2250,Z2250⟩,⟨Z3710,(R Z7748 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z297,Z5242,Z297,Z297⟩,⟨Z1393,(R Z5846 u127 127),Z1393,Z1393⟩,⟨(R u57 Z2512 57),(R (R Z6839 u28 28) u68 68),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4150 u84 84)⟩,⟨⟨(R Z544 u76 76),(R Z5371 u90 90),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1729,(R Z6176 u80 80),Z1729,Z1729⟩,⟨(R u121 Z2962 121),(R Z7096 u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4908 u84 84)⟩,⟨⟨(R u12 Z771 12),(R (R Z5520 u93 93) u127 127),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u7 Z1996 7),Z6420,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3427,(R (R Z7401 u28 28) u80 80),Z3427,Z3427⟩,(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5146 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,Z5720,Z1129,Z1129⟩,⟨Z2280,(R Z6735 u68 68),Z2280,Z2280⟩,Z3761⟩,⟨⟨(R u71 Z330 71),Z5292,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5980 u68 68),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2596,Z6884,Z2596,Z2596⟩,(R Z4275 u90 90)⟩,⟨⟨Z599,(R (R Z5391 u90 90) u109 109),Z599,Z599⟩,⟨Z1773,(R Z6232 u119 119),Z1773,Z1773⟩,⟨(R u121 Z3046 121),(R Z7133 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4930⟩,⟨⟨(R u65 Z854 65),(R (R Z5550 u93 93) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2136,(R Z6492 u119 119),Z2136,Z2136⟩,⟨Z3506,(R Z7470 u80 80),Z3506,Z3506⟩,Z5037⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5182 u84 84) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1205 u56 56),Z5772,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u126 Z2394 126),(R Z6756 u68 68),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3823⟩,⟨⟨(R u65 Z415 65),(R (R Z5333 u90 90) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z6026 u68 68) u119 119),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6905,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R Z4399 u93 93)⟩,⟨⟨Z657,(R (R (R Z5414 u90 90) u117 117) u127 127),Z657,Z657⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z6304 u80 80),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 Z3205 126),Z7202,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨(R Z915 u90 90),(R Z5575 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2188,(R Z6544 u28 28),Z2188,Z2188⟩,⟨Z3572,(R Z7568 u28 28),Z3572,Z3572⟩,(R (R Z5072 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5206 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1364 u28 28),(R Z5810 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),(R Z6794 u68 68),(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,Z3868⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5351 u90 90) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u1 Z1672 1),(R Z6100 u119 119),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2945 57),Z7045,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4590 u109 109)⟩,⟨⟨(R u7 Z713 7),Z5474,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6360 u88 88),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z3351,(R Z7254 u28 28),Z3351,Z3351⟩,Z4985⟩,⟨⟨Z969,(R (R Z5631 u109 109) u127 127),Z969,Z969⟩,⟨Z2233,Z6616,Z2233,Z2233⟩,⟨Z3653,(R (R Z7688 u28 28) u88 88),Z3653,Z3653⟩,(R Z5089 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5103 u84 84) u93 93) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5648 u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2239,Z6632,Z2239,Z2239⟩,⟨Z3663,(R Z7705 u88 88),Z3663,Z3663⟩⟩,⟨⟨Z268,(R (R Z5227 u93 93) u109 109),Z268,Z268⟩,⟨Z1373,(R Z5818 u109 109),Z1373,Z1373⟩,⟨Z2454,(R (R Z6808 u28 28) u68 68),Z2454,Z2454⟩,Z3883⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5356 u90 90) u100 100),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u65 Z1698 65),Z6120,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2950 121),Z7060,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4650⟩,⟨⟨(R u7 Z722 7),(R (R Z5505 u117 117) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u104 Z1954 104),Z6376,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3375,Z7275,Z3375,Z3375⟩,(R Z4992 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5123 u84 84) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R (R Z5685 u100 100) u109 109),Z1082,Z1082⟩,⟨(R u12 Z2255 12),(R Z6714 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3719,Z7799,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z315 7),(R Z5251 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5954 u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R (R Z6845 u28 28) u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4171 u84 84)⟩,⟨⟨(R u12 Z551 12),(R Z5377 u90 90),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1746,(R Z6194 u28 28),Z1746,Z1746⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7104,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4914 u84 84)⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6440,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z3446,(R (R Z7444 u28 28) u80 80),Z3446,Z3446⟩,(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5155 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1141 7),Z5736,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6741 u68 68),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3778⟩,⟨⟨(R u7 Z337 7),(R Z5314 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1554,(R (R Z5992 u28 28) u68 68),Z1554,Z1554⟩,⟨Z2633,Z6889,Z2633,Z2633⟩,(R Z4307 u90 90)⟩,⟨⟨Z623,(R Z5397 u90 90),Z623,Z623⟩,⟨Z1805,(R Z6252 u88 88),Z1805,Z1805⟩,⟨(R u121 Z3060 121),(R Z7151 u119 119),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨Z879,(R (R Z5558 u93 93) u127 127),Z879,Z879⟩,⟨Z2163,(R Z6504 u88 88),Z2163,Z2163⟩,⟨Z3521,Z7497,Z3521,Z3521⟩,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5192 u84 84) u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u57 Z1242 57),(R Z5788 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2405,(R (R Z6769 u28 28) u68 68),Z2405,Z2405⟩,Z3835⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u30 Z1608 30),(R Z6044 u80 80),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6936 u28 28) u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4415 u93 93)⟩,⟨⟨(R u30 Z669 30),(R Z5424 u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1888,(R Z6318 u80 80),Z1888,Z1888⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7217 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4967 u93 93) u100 100)⟩,⟨⟨Z926,(R (R (R Z5583 u93 93) u117 117) u127 127),Z926,Z926⟩,⟨Z2200,Z6570,Z2200,Z2200⟩,⟨Z3613,(R Z7589 u28 28),Z3613,Z3613⟩,(R (R Z5077 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,(R Z5663 u100 100),Z1032,Z1032⟩,⟨Z2243,Z6644,Z2243,Z2243⟩,⟨Z3671,(R Z7734 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z289,(R (R Z5231 u93 93) u117 117),Z289,Z289⟩,⟨Z1379,(R (R Z5828 u109 109) u117 117),Z1379,Z1379⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6814 u68 68),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z4083⟩,⟨⟨(R u12 Z503 12),(R (R Z5361 u90 90) u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R u121 Z2955 121),(R Z7075 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4670 u127 127)⟩,⟨⟨(R u71 Z745 71),(R Z5512 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u104 Z1965 104),(R Z6400 u119 119),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3384,(R Z7303 u80 80),Z3384,Z3384⟩,(R Z5000 u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5132 u84 84) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1093 30),(R Z5696 u100 100),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2259,(R (R Z6720 u68 68) u88 88),Z2259,Z2259⟩,⟨Z3738,Z7819,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z319 71),Z5270,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1461,(R Z5962 u68 68),Z1461,Z1461⟩,⟨Z2570,(R Z6860 u68 68),Z2570,Z2570⟩,(R Z4200 u93 93)⟩,⟨⟨(R u12 Z559 12),(R (R Z5382 u90 90) u109 109),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1759 u100 100),Z6204,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z3021 57),(R Z7120 u88 88),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨(R u65 Z840 65),(R Z5535 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2095 57),Z6460,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3489,(R (R Z7449 u28 28) u80 80),Z3489,Z3489⟩,Z5024⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5752 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6747 u68 68) u119 119),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3784⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5323 u90 90) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1574,(R Z6002 u68 68),Z1574,Z1574⟩,⟨(R u116 Z2647 116),Z6893,(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R Z4371 u93 93)⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5402 u90 90) u127 127),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1817 u103 103),Z6268,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7180,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4942 u90 90)⟩,⟨⟨Z889,(R (R Z5564 u93 93) u109 109),Z889,Z889⟩,⟨Z2175,(R Z6518 u88 88),Z2175,Z2175⟩,⟨Z3546,(R Z7518 u88 88),Z3546,Z3546⟩,(R (R Z5059 u84 84) u93 93)⟩⟩,⟨⟨⟨Z164,(R Z5197 u90 90),Z164,Z164⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5795 u109 109) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2417,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2417,Z2417⟩,Z3858⟩,⟨⟨Z440,(R Z5343 u90 90),Z440,Z440⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z6060 u88 88),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2838,(R Z6961 u28 28),Z2838,Z2838⟩,(R Z4422 u100 100)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5435 u109 109),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1897,(R Z6334 u80 80),Z1897,Z1897⟩,⟨Z3321,(R Z7227 u88 88),Z3321,Z3321⟩,(R Z4972 u93 93)⟩,⟨⟨Z943,(R Z5596 u100 100),Z943,Z943⟩,⟨Z2212,Z6586,Z2212,Z2212⟩,⟨Z3635,(R Z7594 u28 28),Z3635,Z3635⟩,(R (R Z5081 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5113 u84 84) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1049,(R Z5670 u100 100),Z1049,Z1049⟩,⟨Z2247,Z6664,Z2247,Z2247⟩,⟨Z3677,(R Z7744 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z294,(R Z5239 u109 109),Z294,Z294⟩,⟨Z1390,Z5841,Z1390,Z1390⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R (R Z6829 u28 28) u68 68) u88 88),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,(R Z4119 u127 127)⟩,⟨⟨(R Z540 u76 76),(R Z5366 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1725,Z6154,Z1725,Z1725⟩,⟨(R u121 Z2959 121),Z7083,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z5516 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1992 7),(R Z6412 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3390,Z7379,Z3390,Z3390⟩,(R Z5004 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5140 u84 84) u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z5707 u100 100) u127 127),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2269,(R Z6732 u68 68),Z2269,Z2269⟩,⟨Z3758,(R Z7839 u119 119),Z3758,Z3758⟩⟩,⟨⟨(R u71 Z325 71),(R Z5287 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5972 u68 68) u80 80),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6868 u68 68) u119 119),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5388 u90 90),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1764 u100 100),Z6220,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u57 Z3032 57),(R Z7129 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4925 u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z5544 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2123 121),Z6478,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3501,(R Z7465 u80 80),Z3501,Z3501⟩,(R Z5034 u109 109)⟩⟩,⟨⟨⟨Z88,(R (R Z5177 u84 84) u127 127),Z88,Z88⟩,⟨(R u71 Z1172 71),(R (R Z5764 u109 109) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2390 126),(R Z6751 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3805⟩,⟨⟨(R u1 Z395 1),(R (R Z5330 u90 90) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1584,(R Z6016 u68 68),Z1584,Z1584⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6898,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,(R (R Z4390 u93 93) u109 109)⟩,⟨⟨Z653,(R (R Z5408 u90 90) u117 117),Z653,Z653⟩,⟨Z1833,(R Z6292 u119 119),Z1833,Z1833⟩,⟨(R u116 Z3117 116),(R Z7195 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4947 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5568 u93 93) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2185,(R Z6536 u28 28),Z2185,Z2185⟩,⟨Z3564,Z7548,Z3564,Z3564⟩,(R Z5066 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5202 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,Z5800,Z1341,Z1341⟩,⟨Z2426,(R (R Z6789 u68 68) u80 80),Z2426,Z2426⟩,Z3862⟩,⟨⟨Z459,(R Z5347 u90 90),Z459,Z459⟩,⟨Z1659,Z6080,Z1659,Z1659⟩,⟨(R u57 Z2939 57),(R Z7033 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4486 u100 100)⟩,⟨⟨Z705,(R Z5447 u100 100),Z705,Z705⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z6348 u80 80) u119 119),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨Z3328,(R Z7249 u28 28),Z3328,Z3328⟩,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R Z966 u84 84),Z5623,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2224,Z6602,Z2224,Z2224⟩,⟨Z3645,Z7614,Z3645,Z3645⟩,(R (R Z5086 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5118 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5678 u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u12 Z2251 12),(R Z6698 u119 119),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3712,(R Z7750 u28 28),Z3712,Z3712⟩⟩,⟨⟨Z298,(R Z5243 u117 117),Z298,Z298⟩,⟨Z1427,(R Z5848 u117 117),Z1427,Z1427⟩,⟨(R u57 Z2518 57),(R (R Z6840 u28 28) u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4154 u84 84)⟩,⟨⟨Z545,(R (R Z5372 u90 90) u127 127),Z545,Z545⟩,⟨Z1734,Z6180,Z1734,Z1734⟩,⟨(R u121 Z2963 121),(R Z7097 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4909 u84 84) u100 100)⟩,⟨⟨(R u12 Z775 12),(R (R Z5523 u93 93) u100 100),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u7 Z1997 7),Z6424,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3428,(R Z7407 u80 80),Z3428,Z3428⟩,Z5012⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5149 u84 84) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),Z5723,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2289 u100 100),(R (R Z6737 u68 68) u88 88),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3762⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z5296,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5984 u68 68),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u116 Z2602 116),Z6885,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4279 u90 90)⟩,⟨⟨Z609,(R (R Z5392 u90 90) u109 109),Z609,Z609⟩,⟨Z1787,(R Z6236 u80 80),Z1787,Z1787⟩,⟨(R u121 Z3047 121),(R Z7134 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4931⟩,⟨⟨(R u65 Z856 65),(R (R Z5551 u93 93) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6494 u28 28) u88 88),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3509,(R Z7471 u80 80),Z3509,Z3509⟩,Z5040⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5183 u84 84) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5773 u127 127),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2401,(R Z6757 u68 68),Z2401,Z2401⟩,Z3824⟩,⟨⟨(R u65 Z418 65),(R (R Z5334 u90 90) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z6028 u68 68) u119 119),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6906 u88 88),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u30 Z658 30),(R (R Z5417 u90 90) u127 127),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z6308 u80 80) u88 88),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z7203,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩,Z4955⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5576 u93 93) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2189,(R Z6548 u28 28),Z2189,Z2189⟩,⟨Z3608,(R (R Z7578 u28 28) u88 88),Z3608,Z3608⟩,(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5207 u90 90) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1368,(R Z5812 u117 117),Z1368,Z1368⟩,⟨(R (R Z2449 u103 103) u109 109),(R (R Z6795 u68 68) u88 88),(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,Z3875⟩,⟨⟨(R Z488 u76 76),(R (R Z5352 u90 90) u100 100),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u65 Z1689 65),Z6104,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2946 57),Z7046,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4594⟩,⟨⟨(R u7 Z714 7),Z5475,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z6364 u28 28),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z3352,Z7266,Z3352,Z3352⟩,Z4986⟩,⟨⟨Z971,Z5633,Z971,Z971⟩,⟨Z2235,Z6618,Z2235,Z2235⟩,⟨Z3654,(R (R Z7690 u28 28) u88 88),Z3654,Z3654⟩,(R Z5091 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5104 u84 84) u93 93),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5649 u117 117) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2240,Z6638,Z2240,Z2240⟩,⟨Z3666,(R Z7708 u88 88),Z3666,Z3666⟩⟩,⟨⟨Z269,(R Z5228 u93 93),Z269,Z269⟩,⟨Z1374,(R Z5821 u109 109),Z1374,Z1374⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6809 u68 68),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,(R Z4059 u90 90)⟩,⟨⟨Z493,(R (R Z5357 u90 90) u100 100),Z493,Z493⟩,⟨(R u65 Z1700 65),Z6124,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2952 121),Z7064,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4654⟩,⟨⟨(R u7 Z723 7),(R (R Z5509 u93 93) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1957,Z6380,Z1957,Z1957⟩,⟨Z3378,Z7279,Z3378,Z3378⟩,(R (R Z4994 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5126 u84 84) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u30 Z1084 30),(R (R (R Z5686 u100 100) u109 109) u127 127),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2256,(R (R Z6716 u68 68) u80 80),Z2256,Z2256⟩,⟨Z3733,Z7800,Z3733,Z3733⟩⟩,⟨⟨(R u7 Z316 7),(R Z5256 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u30 Z1449 30),(R Z5956 u68 68),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u121 Z2548 121),(R (R (R Z6847 u28 28) u68 68) u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R u12 Z553 12),(R (R Z5378 u90 90) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1755,(R Z6196 u28 28),Z1755,Z1755⟩,⟨Z3018,(R Z7107 u88 88),Z3018,Z3018⟩,(R Z4915 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5530 u93 93) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2083,(R Z6448 u119 119),Z2083,Z2083⟩,⟨Z3469,(R (R Z7445 u28 28) u80 80),Z3469,Z3469⟩,Z5019⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5156 u84 84) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z5737 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2310,(R Z6742 u68 68),Z2310,Z2310⟩,Z3780⟩,⟨⟨(R u7 Z339 7),(R Z5317 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1557,(R Z5996 u68 68),Z1557,Z1557⟩,⟨(R Z2635 u52 52),(R Z6890 u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨Z625,(R Z5398 u90 90),Z625,Z625⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6256 u28 28),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z3071,Z7154,Z3071,Z3071⟩,(R Z4939 u90 90)⟩,⟨⟨Z882,(R (R Z5560 u93 93) u109 109),Z882,Z882⟩,⟨Z2164,(R Z6506 u88 88),Z2164,Z2164⟩,⟨Z3524,Z7508,Z3524,Z3524⟩,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨Z157,(R (R Z5194 u90 90) u93 93),Z157,Z157⟩,⟨(R u57 Z1248 57),(R Z5790 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2407,(R (R Z6779 u68 68) u80 80),Z2407,Z2407⟩,Z3837⟩,⟨⟨(R u65 Z428 65),(R (R Z5340 u90 90) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1609 30),Z6048,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R Z2745 u61 61),(R Z6939 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨Z683,(R Z5426 u93 93),Z683,Z683⟩,⟨Z1893,(R Z6320 u80 80),Z1893,Z1893⟩,⟨Z3318,Z7219,Z3318,Z3318⟩,(R Z4968 u93 93)⟩,⟨⟨Z938,(R Z5588 u100 100),Z938,Z938⟩,⟨Z2207,Z6572,Z2207,Z2207⟩,⟨Z3620,(R Z7590 u28 28),Z3620,Z3620⟩,(R (R Z5078 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5108 u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1044,(R (R Z5664 u100 100) u109 109),Z1044,Z1044⟩,⟨Z2244,(R Z6652 u119 119),Z2244,Z2244⟩,⟨Z3672,(R Z7737 u28 28),Z3672,Z3672⟩⟩,⟨⟨Z291,(R Z5233 u93 93),Z291,Z291⟩,⟨Z1384,(R (R Z5831 u109 109) u127 127),Z1384,Z1384⟩,⟨(R u104 Z2482 104),(R Z6815 u68 68),(R u104 Z2482 104),(R u104 Z2482 104)⟩,(R Z4091 u109 109)⟩,⟨⟨Z519,(R (R (R Z5362 u90 90) u100 100) u127 127),Z519,Z519⟩,⟨Z1713,Z6142,Z1713,Z1713⟩,⟨(R u121 Z2956 121),(R Z7078 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4702⟩,⟨⟨(R u71 Z746 71),(R (R Z5513 u93 93) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1968,Z6404,Z1968,Z1968⟩,⟨Z3385,(R Z7322 u28 28),Z3385,Z3385⟩,(R (R Z5001 u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R (R Z5701 u100 100) u127 127),Z1108,Z1108⟩,⟨(R u12 Z2260 12),(R (R Z6721 u28 28) u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3754,Z7827,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z320 71),Z5275,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5964 u68 68),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6863 u68 68),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4206 u100 100)⟩,⟨⟨(R u12 Z561 12),(R Z5383 u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1760 u100 100),Z6208,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u57 Z3022 57),(R Z7121 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4921 u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z5538 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2112 121),Z6464,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3491,(R (R Z7450 u28 28) u80 80),Z3491,Z3491⟩,(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5170 u84 84) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z5754,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6748 u68 68),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3786⟩,⟨⟨Z387,(R (R Z5327 u90 90) u93 93),Z387,Z387⟩,⟨Z1577,(R Z6004 u68 68),Z1577,Z1577⟩,⟨(R u116 Z2648 116),Z6894,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5404 u90 90) u117 117),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1820,Z6272,Z1820,Z1820⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7188 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4944 u90 90) u109 109)⟩,⟨⟨Z897,(R (R (R Z5565 u93 93) u109 109) u127 127),Z897,Z897⟩,⟨Z2177,(R Z6520 u88 88),Z2177,Z2177⟩,⟨Z3547,(R Z7523 u28 28),Z3547,Z3547⟩,(R Z5060 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5198 u90 90),Z194,Z194⟩,⟨(R u30 Z1293 30),Z5796,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2418,(R (R Z6785 u68 68) u80 80),Z2418,Z2418⟩,Z3859⟩,⟨⟨(R u12 Z452 12),(R (R Z5344 u90 90) u109 109),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6068,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2839,Z6978,Z2839,Z2839⟩,(R Z4467 u127 127)⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5438,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1919 u103 103) u109 109),(R Z6336 u80 80),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z3322,(R Z7240 u88 88),Z3322,Z3322⟩,(R Z4973 u93 93)⟩,⟨⟨Z956,Z5610,Z956,Z956⟩,⟨Z2219,Z6588,Z2219,Z2219⟩,⟨Z3641,(R (R Z7596 u28 28) u119 119),Z3641,Z3641⟩,(R (R Z5082 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1072 u117 117),(R (R Z5671 u100 100) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2248,(R Z6672 u119 119),Z2248,Z2248⟩,⟨Z3707,(R Z7745 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z295,Z5240,Z295,Z295⟩,⟨Z1391,(R Z5842 u127 127),Z1391,Z1391⟩,⟨Z2507,(R (R Z6832 u68 68) u88 88),Z2507,Z2507⟩,(R Z4138 u84 84)⟩,⟨⟨(R Z541 u76 76),(R Z5367 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1726,(R Z6168 u119 119),Z1726,Z1726⟩,⟨(R u121 Z2960 121),(R Z7084 u88 88),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4906 u84 84)⟩,⟨⟨(R Z754 u80 80),(R (R Z5517 u93 93) u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u7 Z1993 7),Z6416,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3424,(R Z7398 u80 80),Z3424,Z3424⟩,Z5007⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5142 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5708,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2271,(R (R Z6733 u68 68) u80 80),Z2271,Z2271⟩,Z3759⟩,⟨⟨(R u71 Z327 71),(R (R Z5288 u109 109) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5974 u68 68),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u116 Z2589 116),(R Z6878 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4263 u90 90)⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5389 u90 90) u127 127),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1765,Z6222,Z1765,Z1765⟩,⟨(R u57 Z3033 57),(R Z7130 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4927⟩,⟨⟨(R u65 Z851 65),(R (R Z5547 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2125 121),Z6480,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3503,(R (R Z7467 u80 80) u119 119),Z3503,Z3503⟩,(R (R Z5035 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5179 u84 84) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5766 u109 109),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u126 Z2391 126),(R (R Z6753 u68 68) u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3806⟩,⟨⟨(R u1 Z398 1),(R (R Z5331 u90 90) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1585,(R Z6018 u68 68),Z1585,Z1585⟩,⟨(R u116 Z2694 116),(R Z6900 u119 119),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨Z654,(R Z5410 u90 90),Z654,Z654⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6296 u80 80),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R Z3120 u128 128),(R Z7198 u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R Z913 u84 84),(R Z5570 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2186,(R Z6538 u28 28),Z2186,Z2186⟩,⟨Z3568,Z7561,Z3568,Z3568⟩,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5203 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1358,(R Z5801 u127 127),Z1358,Z1358⟩,⟨Z2427,(R (R Z6790 u68 68) u80 80),Z2427,Z2427⟩,Z3863⟩,⟨⟨Z473,(R (R Z5348 u90 90) u117 117),Z473,Z473⟩,⟨(R u1 Z1663 1),Z6086,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2940 57),(R Z7038 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4562⟩,⟨⟨(R u7 Z707 7),(R (R Z5450 u100 100) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1924,Z6356,Z1924,Z1924⟩,⟨Z3337,(R Z7250 u28 28),Z3337,Z3337⟩,Z4980⟩,⟨⟨(R Z967 u84 84),(R Z5624 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2225,Z6604,Z2225,Z2225⟩,⟨Z3649,Z7627,Z3649,Z3649⟩,(R (R (R Z5087 u84 84) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5119 u84 84) u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z5679 u100 100) u127 127),Z1076,Z1076⟩,⟨(R u12 Z2252 12),(R Z6700 u119 119),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3713,(R Z7751 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u7 Z304 7),Z5245,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5849 u117 117) u127 127),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R (R Z6841 u28 28) u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4162 u84 84)⟩,⟨⟨(R u12 Z547 12),(R (R Z5374 u90 90) u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1735,Z6184,Z1735,Z1735⟩,⟨(R u121 Z2964 121),Z7099,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4910 u84 84)⟩,⟨⟨(R u12 Z777 12),(R (R Z5525 u93 93) u100 100),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6428,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3437,(R (R Z7412 u80 80) u88 88),Z3437,Z3437⟩,(R Z5013 u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5150 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z5724 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z6738 u28 28) u68 68),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3763⟩,⟨⟨Z334,(R Z5302 u127 127),Z334,Z334⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5986 u68 68) u88 88),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2611 u118 118),(R Z6886 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,(R (R Z4283 u90 90) u109 109)⟩,⟨⟨Z615,(R (R (R Z5393 u90 90) u109 109) u117 117),Z615,Z615⟩,⟨Z1788,Z6240,Z1788,Z1788⟩,⟨(R u121 Z3048 121),Z7145,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4932⟩,⟨⟨Z864,(R Z5552 u93 93),Z864,Z864⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6496 u28 28) u88 88),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3512,(R Z7483 u80 80),Z3512,Z3512⟩,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5186 u84 84) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1207 u56 56),Z5777,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2402,(R Z6758 u68 68),Z2402,Z2402⟩,Z3825⟩,⟨⟨(R u65 Z421 65),(R (R Z5335 u90 90) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1604 u127 127),Z6030,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2735,Z6909,Z2735,Z2735⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u30 Z660 30),(R Z5418 u93 93),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1871,(R (R Z6310 u28 28) u80 80),Z1871,Z1871⟩,⟨Z3231,(R Z7204 u88 88),Z3231,Z3231⟩,Z4956⟩,⟨⟨Z917,(R Z5579 u93 93),Z917,Z917⟩,⟨Z2194,(R Z6554 u28 28),Z2194,Z2194⟩,⟨Z3609,(R Z7581 u88 88),Z3609,Z3609⟩,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5222 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1369,(R (R Z5813 u117 117) u127 127),Z1369,Z1369⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R Z6796 u28 28) u68 68),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,Z3880⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5353 u90 90) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u65 Z1692 65),Z6108,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2947 57),Z7049,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4603⟩,⟨⟨(R u7 Z716 7),(R Z5480 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z6368,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z3353,Z7268,Z3353,Z3353⟩,(R Z4987 u117 117)⟩,⟨⟨Z973,Z5636,Z973,Z973⟩,⟨Z2236,Z6620,Z2236,Z2236⟩,⟨Z3656,(R (R Z7693 u28 28) u88 88),Z3656,Z3656⟩,(R Z5097 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23456 ok23456)
