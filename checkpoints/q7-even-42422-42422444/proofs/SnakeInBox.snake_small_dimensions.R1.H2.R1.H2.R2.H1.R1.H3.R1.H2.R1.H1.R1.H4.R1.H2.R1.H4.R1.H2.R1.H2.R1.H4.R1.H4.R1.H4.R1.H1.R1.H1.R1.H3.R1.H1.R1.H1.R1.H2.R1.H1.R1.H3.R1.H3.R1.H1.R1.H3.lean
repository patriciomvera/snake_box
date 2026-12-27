import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s36241 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080962874132037643) (lf 999900283486847014) (lf 57349)) (node (lf 12013854883) (lf 954857686116761644) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150469) (lf 14227947604) (lf 55530505150469) (lf 55530505150469)) (node (lf 62129856929839) (lf 1130534359494672422) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1155085) (lf 954875280248963148) (lf 1155085) (lf 1155085)) (node (lf 26391299260428) (lf 8486457135990288580660) (lf 26391299260428) (lf 26391299260428)) (node (lf 15906480325) (lf 1117024657037197418) (lf 15906480325) (lf 15906480325)) (node (lf 66528440295513) (lf 1103492972668338246) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14161191059) (lf 123152416636939) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 119858981978166) (lf 12282388627) (lf 12282388627)) (node (lf 1777877) (lf 1130493676355878932) (lf 1777877) (lf 1777877)) (node (lf 3195157) (lf 12348375048) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236557) (lf 9150503880653881835548) (lf 18143888236557) (lf 18143888236557)) (node (lf 16778772667) (lf 9150666026733141884986) (lf 16778772667) (lf 16778772667)) (node (lf 1035953273856082082) (lf 16442523674) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 85771235328007) (lf 8191210129628363997196) (lf 85771235328007) (lf 85771235328007)))) (node (node (node (lf 1335429) (lf 1008906381418037302) (lf 111063023042602) (lf 1335429)) (node (lf 15369412773) (lf 8855446056262632734764) (lf 15369412773) (lf 15369412773)) (node (lf 125907840311429) (lf 1080980466318524500) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407076245678) (lf 138001058758704) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7527046286980976582794) (lf 14228185172) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 9150566944242804670516) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 134701985955848) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 134704670769240) (lf 2105581) (lf 2105581))) (node (node (lf 117108525670547) (lf 131950724382826) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680295) (lf 9150593966940080570422) (lf 34638307680295) (lf 34638307680295)) (node (lf 1126021967399051466) (lf 134700107366420) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3178789) (lf 999907975236206600) (lf 3178789) (lf 3178789))) (node (node (lf 4228128799) (lf 9150593952646429409308) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 126456722931776) (lf 106115691372719) (lf 106115691372719)) (node (lf 1892455) (lf 1130511269347491872) (lf 1892455) (lf 1892455)) (node (lf 10470121500) (lf 999881586956779542) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 2483101701) (lf 981886982677020730) (lf 1071961177267748926) (lf 2483101701)) (node (lf 15503581351) (lf 8412535051706494795828) (lf 15503581351) (lf 15503581351)) (node (lf 14497136836) (lf 131956697071716) (lf 14497136836) (lf 14497136836)) (node (lf 2023669) (lf 138001461477438) (lf 2023669) (lf 2023669))) (node (node (lf 1302667) (lf 14630838362) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 7084387493895012302902) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1974417) (lf 16845176840) (lf 1974417) (lf 1974417)) (node (lf 17249018049) (lf 101164465094664) (lf 17249018049) (lf 17249018049))) (node (node (lf 1252030385236402182) (lf 7527082315773431414812) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 9076653869361651925158) (lf 8412580091001303466042) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 1130507970141470742) (lf 6510338079) (lf 6510338079)) (node (lf 3244337) (lf 8191020978444014092300) (lf 3244337) (lf 3244337))) (node (node (lf 35736342749213) (lf 9150395803058917769260) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362469408) (lf 1035933474525855808) (lf 4362469408) (lf 4362469408)) (node (lf 131407143297191) (lf 1103486373316771876) (lf 131407143297191) (lf 131407143297191)) (node (lf 819749699509993516) (lf 96760244813850) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 581639) (lf 12885426187) (lf 972881980096708670) (lf 581639)) (node (lf 58827831877675) (lf 8265006135112823734324) (lf 58827831877675) (lf 58827831877675)) (node (lf 8043708269824413548682) (lf 9150666044325327929434) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 1130512370872401982) (lf 2040053) (lf 2040053))) (node (node (lf 3288604689) (lf 16643981323) (lf 3288604689) (lf 3288604689)) (node (lf 16174686353) (lf 864791191127326774) (lf 16174686353) (lf 16174686353)) (node (lf 48384216547348) (lf 134702523580428) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178761) (lf 104457765601288) (lf 3178761) (lf 3178761))) (node (node (lf 118757994446996) (lf 819740901202378780) (lf 118757994446996) (lf 118757994446996)) (node (lf 1515701) (lf 131953878499386) (lf 1515701) (lf 1515701)) (node (lf 15101321433) (lf 16844668954) (lf 15101321433) (lf 15101321433)) (node (lf 3342667) (lf 7969732107153134878732) (lf 3342667) (lf 3342667))) (node (node (lf 123705863938193) (lf 105564659515436) (lf 123705863938193) (lf 123705863938193)) (node (lf 5570650179) (lf 131955086458956) (lf 5570650179) (lf 5570650179)) (node (lf 58830516477995) (lf 1103478676869480486) (lf 58830516477995) (lf 58830516477995)) (node (lf 1116987274916986924) (lf 855774093314965540) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 548869) (lf 1116991672963498036) (lf 855775195645329446) (lf 548869)) (node (lf 55528894275619) (lf 123156845821996) (lf 55528894275619) (lf 55528894275619)) (node (lf 14295802051) (lf 8412724220483030745172) (lf 14295802051) (lf 14295802051)) (node (lf 7449960527) (lf 134702925594666) (lf 7449960527) (lf 7449960527))) (node (node (lf 42334217805837) (lf 981896878281670732) (lf 42334217805837) (lf 42334217805837)) (node (lf 129754184654988) (lf 119858847760436) (lf 129754184654988) (lf 129754184654988)) (node (lf 1695823) (lf 134700240912392) (lf 1695823) (lf 1695823)) (node (lf 8121024600) (lf 1130525565549002822) (lf 8121024600) (lf 8121024600))) (node (node (lf 1220629) (lf 1035953267949748324) (lf 1220629) (lf 1220629)) (node (lf 3557179428) (lf 12214681654) (lf 3557179428) (lf 3557179428)) (node (lf 2040025) (lf 1103478675661520916) (lf 2040025) (lf 2040025)) (node (lf 3293463) (lf 122052099260424) (lf 3293463) (lf 3293463))) (node (node (lf 15944663597068) (lf 954848890023739420) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244527) (lf 8486421113790339317824) (lf 35738356244527) (lf 35738356244527)) (node (lf 55531981545509) (lf 1130493677161185312) (lf 55531981545509) (lf 55531981545509)) (node (lf 810733698323546123) (lf 855765297221812244) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1335431) (lf 1035927979182309430) (lf 909831583300042794) (lf 1335431)) (node (lf 125906229436549) (lf 8855464070661142249516) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468216364241534982) (lf 125358956118106) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 62129789796400) (lf 1103490772168654896) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 385041) (lf 981901276328181844) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 8855446060660679245876) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 134702925594632) (lf 16040845519) (lf 16040845519)) (node (lf 1941725) (lf 1103512765488545886) (lf 1941725) (lf 1941725))) (node (node (lf 14295474325) (lf 1117024658312331376) (lf 14295474325) (lf 14295474325)) (node (lf 531458844581576726) (lf 9150611981338590085174) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 14832853205) (lf 1103469879702585366) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 5534689831825006821388) (lf 3211559) (lf 3211559))) (node (node (lf 6375596059) (lf 9150620974244193681436) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 8265123235300205346880) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 65427989127239) (lf 1130514567882424352) (lf 65427989127239) (lf 65427989127239)) (node (lf 1008892087766876188) (lf 855785094336987158) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 2483200005) (lf 102261695397895) (lf 111063023288394) (lf 2483200005)) (node (lf 11879637157) (lf 9150404814656219037748) (lf 11879637157) (lf 11879637157)) (node (lf 50032947060803) (lf 136354877866086) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007219) (lf 134703731900490) (lf 2007219) (lf 2007219))) (node (node (lf 1433735) (lf 15033171979) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 8264979114614571089974) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933395) (lf 1130484879725854732) (lf 5704933395) (lf 5704933395)) (node (lf 1157561459784024256) (lf 999880487445102600) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 819742003734659206) (lf 8412526031313100505116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 9150449853951027707962) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269373646) (lf 1130512368188047382) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277119) (lf 101164465209356) (lf 3277119) (lf 3277119))) (node (node (lf 10625756950164884652048) (lf 8043600165833586163756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197744817) (lf 1116998268758081600) (lf 141300197744817) (lf 141300197744817)) (node (lf 1071983720075411622) (lf 1130512369127571492) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 11543863340) (lf 855780690384781338) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1188959098322862084) (lf 981890281211904064) (lf 8781560015069509140550) (lf 1188959098322862084)) (node (lf 90067113590792198824411146) (lf 9150449850652492824628) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 981897982089117834) (lf 9150612004428334268512) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 1130525565012131902) (lf 2023543) (lf 2023543))) (node (node (lf 11879587985) (lf 1026940568519524363) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 8265060179407863906358) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 1103490769752735756) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3293449) (lf 87963749056520) (lf 3293449) (lf 3293449))) (node (node (lf 32437673631771) (lf 8264979100320919928860) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 981886980462428218) (lf 16711688377) (lf 16711688377)) (node (lf 9445746397716005191840) (lf 16845832218) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211625) (lf 909804095509184524) (lf 3211625) (lf 3211625))) (node (node (lf 8265006124671624773776) (lf 864785693569187884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161584323) (lf 8486529206778466173004) (lf 14161584323) (lf 14161584323)) (node (lf 58830449360938) (lf 1130507971215212582) (lf 58830449360938) (lf 58830449360938)) (node (lf 954862086377865268) (lf 7969786163542802956324) (lf 954862086377865268) (lf 954862086377865268))))) (node (node (node (node (lf 548875) (lf 954863182198259719) (lf 8781559997477323096102) (lf 548875)) (node (lf 11611185315) (lf 136350985551916) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 9150593983432754987092) (lf 125908377182403) (lf 125908377182403)) (node (lf 110620845065368920025317422) (lf 138002265882666) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81000834017453136398098442) (lf 1026932874555457612) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 12080463924) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 134700912082952) (lf 6375989319) (lf 6375989319)) (node (lf 1121531563521802424) (lf 1130534361642156102) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 46732801187861) (lf 1080989264223535204) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 8486484158687564480566) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 1130507970007253012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 104465953177608) (lf 3244315) (lf 3244315))) (node (node (lf 87971467526284) (lf 125354795368476) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362592303) (lf 8412670166292385923136) (lf 4362592303) (lf 4362592303)) (node (lf 55531914428452) (lf 137999447048224) (lf 55531914428452) (lf 55531914428452)) (node (lf 837755301926486044) (lf 7010483405318030360596) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1597579) (lf 1116992772475125814) (lf 1071957878195994672) (lf 1597579)) (node (lf 10846928735012479320070) (lf 9150620983040286703660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13893165251) (lf 136354072559706) (lf 13893165251) (lf 13893165251)) (node (lf 1153054011731837104) (lf 1103500667773452336) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 647199) (lf 1026937269984591883) (lf 647199) (lf 647199)) (node (lf 1071961176731410598) (lf 8855464075059188760628) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1974479) (lf 134703462531080) (lf 1974479) (lf 1974479)) (node (lf 7986733119) (lf 666609712007053320) (lf 7986733119) (lf 7986733119))) (node (node (lf 99516339626117) (lf 7822194192156302082076) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 1080963973644107830) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 1130494776001740822) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 6124985642184786214924) (lf 3326247) (lf 3326247))) (node (node (lf 10805829783) (lf 7084360466799689891884) (lf 10805829783) (lf 10805829783)) (node (lf 864796144030826654) (lf 8855419045659984740416) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 65428391780423) (lf 134700912672800) (lf 65428391780423) (lf 65428391780423)) (node (lf 85769020735499) (lf 8191327228716233981974) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 11074117765) (lf 1080966174479351866) (lf 1071978769453793374) (lf 11074117765)) (node (lf 101166882275492) (lf 8264979113515059462196) (lf 101166882275492) (lf 101166882275492)) (node (lf 99739700883462732043010058) (lf 1008926170412744794) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 138003608961118) (lf 2023603) (lf 2023603))) (node (node (lf 1695919) (lf 15436144742) (lf 1695919) (lf 1695919)) (node (lf 132504104607919) (lf 9150422830154240180278) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916691) (lf 1103469879031496716) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 882787994900283400) (lf 3219847) (lf 3219847))) (node (node (lf 12416458903) (lf 6863008536317934354460) (lf 12416458903) (lf 12416458903)) (node (lf 12953526455) (lf 116560715481146) (lf 12953526455) (lf 12953526455)) (node (lf 123160269275294) (lf 1130525562327777302) (lf 123160269275294) (lf 123160269275294)) (node (lf 3211591) (lf 1071933684510310412) (lf 3211591) (lf 3211591))) (node (node (lf 106113677910173) (lf 819749697295401004) (lf 106113677910173) (lf 106113677910173)) (node (lf 1153027620231119024) (lf 8412670172889455689804) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 62129454243941) (lf 1103503965503078436) (lf 62129454243941) (lf 62129454243941)) (node (lf 1008900883859898412) (lf 891817184522125338) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 145136608681990) (lf 1026926277485690944) (lf 145136608681990) (lf 145136608681990)) (node (lf 1417261) (lf 8412634130898297126964) (lf 1417261) (lf 1417261)) (node (lf 5167988748) (lf 1117015860944126048) (lf 5167988748) (lf 5167988748)) (node (lf 974951) (lf 1130534361105285182) (lf 974951) (lf 974951))) (node (node (lf 1543675923) (lf 119853881704455) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 9150503894947532996662) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834291348) (lf 1103500665357533196) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244301) (lf 855774093314916360) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 8265006121918684200988) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115739) (lf 8486511182484352008250) (lf 34638576115739) (lf 34638576115739)) (node (lf 6778806339) (lf 138001863180314) (lf 6778806339) (lf 6778806339)) (node (lf 3211631) (lf 7969786150348663422988) (lf 3211631) (lf 3211631))) (node (node (lf 2886000675) (lf 8412634126500250615852) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 8855473095452583051340) (lf 15235342531) (lf 15235342531)) (node (lf 15906676941) (lf 1130512369261789222) (lf 15906676941) (lf 15906676941)) (node (lf 981883684142137396) (lf 8781505953182282924068) (lf 981883684142137396) (lf 981883684142137396))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214951990) (lf 972874282441244714) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 8855419034664868462636) (lf 12148121765) (lf 12148121765)) (node (lf 14295801989) (lf 9150611997831264501844) (lf 14295801989) (lf 14295801989)) (node (lf 131957436235950) (lf 16845176874) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 112711552966797) (lf 1080976068271767563) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 8412697181293080428596) (lf 3154468903) (lf 3154468903)) (node (lf 1695943) (lf 134701314785288) (lf 1695943) (lf 1695943)) (node (lf 2105595) (lf 138002266128458) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 1080990363735162982) (lf 10537312403) (lf 10537312403)) (node (lf 9002839869819446395028) (lf 8412724203990356328502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51683154018330) (lf 1103492969312894996) (lf 51683154018330) (lf 51683154018330)) (node (lf 3211553) (lf 909831583300042760) (lf 3211553) (lf 3211553))) (node (node (lf 990879889489035404) (lf 136349911810076) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 96111964126363120197550110) (lf 9150539929242110165056) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099008066820260004) (lf 138001058627616) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 918820095219302428) (lf 7453277320681902964756) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 7158066364012550996100) (lf 12482723851) (lf 8781560002974881234992) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 7527091336166825705524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630405) (lf 131956428636256) (lf 1630405) (lf 1630405)) (node (lf 811091) (lf 138000521297968) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 1080980466318344203) (lf 1187975) (lf 1187975)) (node (lf 62126769446957) (lf 9150620987438333214772) (lf 62126769446957) (lf 62126769446957)) (node (lf 16175079629) (lf 134704670638088) (lf 16175079629) (lf 16175079629)) (node (lf 7919616062) (lf 738667307118723080) (lf 7919616062) (lf 7919616062))) (node (node (lf 7822230220957683957892) (lf 8412490002516081475612) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 7822284280641524072506) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832738461) (lf 1130500273559961622) (lf 14832738461) (lf 14832738461)) (node (lf 3260715) (lf 7010429357724455305228) (lf 3260715) (lf 3260715))) (node (node (lf 14966579351) (lf 8412526040109193527340) (lf 14966579351) (lf 14966579351)) (node (lf 35738289045536) (lf 8486529200181396406336) (lf 35738289045536) (lf 35738289045536)) (node (lf 131407143526567) (lf 137999715483684) (lf 131407143526567) (lf 131407143526567)) (node (lf 1116978478555529244) (lf 882793492458504218) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 13221798021) (lf 1116994971498381370) (lf 8191246185913173721150) (lf 13221798021)) (node (lf 12349472932) (lf 8855274923874838855732) (lf 12349472932) (lf 12349472932)) (node (lf 113813212455107) (lf 8855473103149164445786) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 138004682702958) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 16107233392) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 8043645207327418089526) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972369429) (lf 1130494775330652172) (lf 48933972369429) (lf 48933972369429)) (node (lf 3285391) (lf 87963077918728) (lf 3285391) (lf 3285391))) (node (node (lf 14563942549) (lf 100066027552796) (lf 14563942549) (lf 14563942549)) (node (lf 16711622839) (lf 123157785346106) (lf 16711622839) (lf 16711622839)) (node (lf 6510329944) (lf 134700912082970) (lf 6510329944) (lf 6510329944)) (node (lf 3342663) (lf 7231844329804901122060) (lf 3342663) (lf 3342663))) (node (node (lf 10805813393) (lf 8043618180232095678508) (lf 10805813393) (lf 10805813393)) (node (lf 1597507) (lf 9150539935839179931724) (lf 1597507) (lf 1597507)) (node (lf 1621357445551800420) (lf 1103512761596231716) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 94567328989228) (lf 1071967769371164698) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 352267) (lf 1080969471201902603) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 9150503893848021368884) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980237) (lf 9150666049822886068324) (lf 13758980237) (lf 13758980237)) (node (lf 16712130743) (lf 1130525565414785092) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422773267) (lf 1080983766665396314) (lf 3422773267) (lf 3422773267)) (node (lf 12148170915) (lf 8486457137089800208438) (lf 12148170915) (lf 12148170915)) (node (lf 15101272277) (lf 1103512759985618956) (lf 15101272277) (lf 15101272277)) (node (lf 3244303) (lf 891803990382395400) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 9150449837458353291292) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34088820293658) (lf 8855473085556978401338) (lf 34088820293658) (lf 34088820293658)) (node (lf 15369789635) (lf 138002265882650) (lf 15369789635) (lf 15369789635)) (node (lf 3342703) (lf 1071957875780075532) (lf 3342703) (lf 3342703))) (node (node (lf 6644129827) (lf 116559775957036) (lf 6644129827) (lf 6644129827)) (node (lf 1613893) (lf 119860995244116) (lf 1613893) (lf 1613893)) (node (lf 1957999) (lf 1130525563401519142) (lf 1957999) (lf 1957999)) (node (lf 1026919680415924276) (lf 1071947978161602598) (lf 1026919680415924276) (lf 1026919680415924276)))))) (node (node (node (node (node (lf 90117) (lf 1080962875944468532) (lf 7305766428382346068006) (lf 90117)) (node (lf 1017911383462019235) (lf 8855392013067104190508) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953868503918561476612) (lf 131955623329876) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7584211047) (lf 138000520839210) (lf 7584211047) (lf 7584211047))) (node (node (lf 24740957921293) (lf 954875280517398604) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318390243469) (lf 954862084163272756) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758931085) (lf 134699569741832) (lf 13758931085) (lf 13758931085)) (node (lf 66528373178456) (lf 1130514570432561222) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 12013723795) (lf 123154631311456) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 123157516910646) (lf 12550824099) (lf 12550824099)) (node (lf 16711885013) (lf 1103473178103300116) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 104457765732360) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 116558702215196) (lf 15944730714125) (lf 15944730714125)) (node (lf 16778748082) (lf 112163071557696) (lf 16778748082) (lf 16778748082)) (node (lf 1876069) (lf 16845176858) (lf 1876069) (lf 1876069)) (node (lf 136348770959367) (lf 855760901994168332) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1597573) (lf 1026920777309929479) (lf 130854232637482) (lf 1597573)) (node (lf 15369281669) (lf 9150593961442522431532) (lf 15369281669) (lf 15369281669)) (node (lf 125908377182341) (lf 1117009263874359380) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974385) (lf 1103486374122078256) (lf 1974385) (lf 1974385))) (node (node (lf 7527046286980775231620) (lf 14227767307) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 8412724202890844700724) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 138000520839176) (lf 16040714443) (lf 16040714443)) (node (lf 2105565) (lf 1103512765085892696) (lf 2105565) (lf 2105565))) (node (node (lf 117110136283283) (lf 136347495776267) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680279) (lf 8486529194683838267446) (lf 34638307680279) (lf 34638307680279)) (node (lf 1126020867820241098) (lf 137998642249748) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3195173) (lf 1071965570347876360) (lf 3195173) (lf 3195173))) (node (node (lf 6375612447) (lf 8486529180390187106332) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 12885770304) (lf 106115691372703) (lf 106115691372703)) (node (lf 57731273482279) (lf 1103490771094913056) (lf 57731273482279) (lf 57731273482279)) (node (lf 981870486713761803) (lf 792716001010860054) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 4630585349) (lf 1008908580441292858) (lf 107764488405060) (lf 4630585349)) (node (lf 15503646887) (lf 8486322028001467220020) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 136354743648356) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 134703329247300) (lf 2056437) (lf 2056437))) (node (node (lf 1433739) (lf 14630469643) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 7822257256844736544822) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1080987069697327248) (lf 134706147213320) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17248952545) (lf 855760899175186440) (lf 17248952545) (lf 17248952545))) (node (node (lf 10256632915856606773254) (lf 7822230220953321111580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653869361651925142) (lf 8486367067296275890234) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087631) (lf 1103489670912180246) (lf 6376087631) (lf 6376087631)) (node (lf 3260721) (lf 666609717644263436) (lf 3260721) (lf 3260721))) (node (node (lf 53330676293661) (lf 6863008545114027376684) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691389105) (lf 8855473088855513284672) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 1130507971080994852) (lf 135805189808295) (lf 135805189808295)) (node (lf 837764098019508268) (lf 12348375066) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 1237127) (lf 12886040640) (lf 8781650082664010203198) (lf 1237127)) (node (lf 32438747488291) (lf 8412580087702768582708) (lf 32438747488291) (lf 32438747488291)) (node (lf 927853687049044106) (lf 8486529217773582450784) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 1130514569895690302) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 16644137080) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607889) (lf 9150449851752004452406) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734747664404) (lf 138001058463756) (lf 46734747664404) (lf 46734747664404)) (node (lf 3211529) (lf 108856348983304) (lf 3211529) (lf 3211529))) (node (node (lf 118759605059732) (lf 8855256896282189807644) (lf 118759605059732) (lf 118759605059732)) (node (lf 16711622837) (lf 136351925076026) (lf 16711622837) (lf 16711622837)) (node (lf 15101321377) (lf 134701985955866) (lf 15101321377) (lf 15101321377)) (node (lf 3277145) (lf 792710503452721164) (lf 3277145) (lf 3277145))) (node (node (lf 123708011454621) (lf 8043645201829859950636) (lf 123708011454621) (lf 123708011454621)) (node (lf 6644392003) (lf 136353133035596) (lf 6644392003) (lf 6644392003)) (node (lf 60480320979018) (lf 1130500274633703462) (lf 60480320979018) (lf 60480320979018)) (node (lf 837768496066019380) (lf 972867685371428900) (lf 837768496066019380) (lf 837768496066019380))))) (node (node (node (node (lf 286727) (lf 837769595577647158) (lf 8781505954281794551846) (lf 286727)) (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 8486511196778003169364) (lf 15369543875) (lf 15369543875)) (node (lf 7449960495) (lf 138001460477994) (lf 7449960495) (lf 7449960495))) (node (node (lf 80999653353768227677749252) (lf 1008918473160097803) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129753983254668) (lf 123157382692916) (lf 129753983254668) (lf 129753983254668)) (node (lf 5302214727) (lf 137998775795720) (lf 5302214727) (lf 5302214727)) (node (lf 1153058410315284696) (lf 134703462809670) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 29139004465171) (lf 125351439925259) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557179412) (lf 131953610063926) (lf 3557179412) (lf 3557179412)) (node (lf 1794139) (lf 134702523645972) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 130849266024456) (lf 3326231) (lf 3326231))) (node (node (lf 17594132365324) (lf 8855392004271011168284) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362592315) (lf 9150503900445091135552) (lf 4362592315) (lf 4362592315)) (node (lf 57731139018789) (lf 1103473178908606496) (lf 57731139018789) (lf 57731139018789)) (node (lf 810733704162213916) (lf 909808493555564564) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1597575) (lf 100064887128118) (lf 104460584468522) (lf 1597575)) (node (lf 8412526040113556504708) (lf 9150611975841031946284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 126458467762266) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584202800) (lf 1130512369932877872) (lf 7584202800) (lf 7584202800))) (node (node (lf 647185) (lf 1008922871206674439) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 9150593965840568942644) (lf 12819226791) (lf 12819226791)) (node (lf 1695949) (lf 138001460477960) (lf 1695949) (lf 1695949)) (node (lf 1153058959936815324) (lf 1130534363252768862) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 12147925125) (lf 6641602571436743295004) (lf 12147925125) (lf 12147925125)) (node (lf 531454995955236886) (lf 1035927976967716918) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 14832853197) (lf 1130491477466808342) (lf 14832853197) (lf 14832853197)) (node (lf 3227943) (lf 666609712409772044) (lf 3227943) (lf 3227943))) (node (node (lf 4228112407) (lf 1116978477548781596) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327662) (lf 8412697187890150195264) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 65427989127207) (lf 1103500666699710496) (lf 65427989127207) (lf 65427989127207)) (node (lf 1026906483658555403) (lf 909828289865531414) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 4630683653) (lf 102263641948218) (lf 999917876880851032) (lf 4630683653)) (node (lf 12416508069) (lf 7084387492795500675124) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 16107044970) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 138002266783818) (lf 2056439) (lf 2056439))) (node (node (lf 1695879) (lf 15033524320) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 8412553067204515938358) (lf 132503030849709) (lf 132503030849709)) (node (lf 6107586627) (lf 1130485979237498892) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 82465117093896) (lf 3162371) (lf 3162371))) (node (node (lf 10805764245) (lf 810733701947621404) (lf 10805764245) (lf 10805764245)) (node (lf 106115288719541) (lf 8043699252721969889338) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008928926708908190) (lf 1130514567211335702) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3350935) (lf 855760899175301132) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 8264961094718503436332) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115288670369) (lf 9150666030031676768320) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108012517094375590) (lf 1103492970386636836) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 981879286095626284) (lf 1071953475719790618) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1188959098322862084) (lf 1008911876090232843) (lf 1071967769371410506) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 7822338320538517733428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 1035951066711900256) (lf 1679437) (lf 1679437)) (node (lf 991351) (lf 134702925938750) (lf 991351) (lf 991351))) (node (node (lf 1319057) (lf 1026940571136852058) (lf 1319057) (lf 1319057)) (node (lf 3959857203) (lf 8412634131997808754742) (lf 3959857203) (lf 3959857203)) (node (lf 9003002018649834406036) (lf 1130512367516958732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326217) (lf 999887084514967560) (lf 3326217) (lf 3326217))) (node (node (lf 32437539397651) (lf 9150422815860589019164) (lf 32437539397651) (lf 32437539397651)) (node (lf 16711688377) (lf 8855419042361449857082) (lf 16711688377) (lf 16711688377)) (node (lf 1859683) (lf 134702925594650) (lf 1859683) (lf 1859683)) (node (lf 3228009) (lf 972854491231895564) (lf 3228009) (lf 3228009))) (node (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 1026932872340865100) (lf 15235326147) (lf 15235326147)) (node (lf 16175177957) (lf 1103489671985922086) (lf 16175177957) (lf 16175177957)) (node (lf 12080701492) (lf 7231979450987862016036) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 286739) (lf 954863182198259723) (lf 101166881308714) (lf 286739)) (node (lf 12148056227) (lf 8265123224305089069100) (lf 12148056227) (lf 12148056227)) (node (lf 14295867589) (lf 8486529211176512684116) (lf 14295867589) (lf 14295867589)) (node (lf 132507192058063) (lf 134704670638122) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 95118293082253) (lf 1035940073810214988) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 131953475846196) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 137999446966280) (lf 7449731143) (lf 7449731143)) (node (lf 1153058410180837560) (lf 1103500669518282826) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 46732801122309) (lf 1117018059967332363) (lf 46732801122309) (lf 46732801122309)) (node (lf 101716973625493) (lf 981884781439172662) (lf 101716973625493) (lf 101716973625493)) (node (lf 50033349713947) (lf 1103489670777962516) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277083) (lf 108863999754248) (lf 3277083) (lf 3277083))) (node (node (lf 120957017759892) (lf 126454307012636) (lf 120957017759892) (lf 120957017759892)) (node (lf 4362592287) (lf 8486457142587358347328) (lf 4362592287) (lf 4362592287)) (node (lf 57181383196708) (lf 1103478676466827296) (lf 57181383196708) (lf 57181383196708)) (node (lf 864776894657298443) (lf 7453205263087864905748) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 1335443) (lf 864793392365174842) (lf 8191210149419573297200) (lf 1335443)) (node (lf 10847144907794593103878) (lf 1080958476085968940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503777987) (lf 125359358771296) (lf 15503777987) (lf 15503777987)) (node (lf 974947) (lf 1103503966308384816) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 1026937272601968724) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 9150611980239078457396) (lf 1450033) (lf 1450033)) (node (lf 1843405) (lf 138001997414408) (lf 1843405) (lf 1843405)) (node (lf 7449862207) (lf 675616911396012040) (lf 7449862207) (lf 7449862207))) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642841255) (lf 1116992771199942710) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101304989) (lf 134700241076246) (lf 15101304989) (lf 15101304989)) (node (lf 3162411) (lf 666609713483513868) (lf 3162411) (lf 3162411))) (node (node (lf 12819112095) (lf 7822230229749414133804) (lf 12819112095) (lf 12819112095)) (node (lf 860289795624386718) (lf 8412724209487914467392) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 65428391780391) (lf 137999447556128) (lf 65428391780391) (lf 65428391780391)) (node (lf 85771235967004) (lf 87963749056538) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 13221601413) (lf 1116994970222804999) (lf 8781532989073698357310) (lf 13221601413)) (node (lf 11812520100) (lf 8412553066105004310580) (lf 11812520100) (lf 11812520100)) (node (lf 99740291179273090748661770) (lf 8486529214475047567450) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056419) (lf 16443179112) (lf 2056419) (lf 2056419))) (node (node (lf 7600842271574581133446) (lf 15435874315) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 7527136373262611120182) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 1130491476795719692) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 909809593067159560) (lf 3227907) (lf 3227907))) (node (node (lf 14563942551) (lf 7084369465202851627036) (lf 14563942551) (lf 14563942551)) (node (lf 12953526455) (lf 8855392020763685584954) (lf 12953526455) (lf 12953526455)) (node (lf 122610177917086) (lf 134700241584150) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227975) (lf 720652909012058124) (lf 3227975) (lf 3227975))) (node (node (lf 123705863954589) (lf 8855256905078282829868) (lf 123705863954589) (lf 123705863954589)) (node (lf 1153027620231119008) (lf 8486457149184428113996) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66527500755045) (lf 1130525563267301412) (lf 66527500755045) (lf 66527500755045)) (node (lf 1026915282369413164) (lf 999903577189629978) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1138699) (lf 1035933476740448320) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 8486421107193269551156) (lf 26941055131685) (lf 26941055131685)) (node (lf 42336164282380) (lf 1035953265735155812) (lf 42336164282380) (lf 42336164282380)) (node (lf 974903) (lf 1103490773510832196) (lf 974903) (lf 974903))) (node (node (lf 1812111379) (lf 119855827992666) (lf 1812111379) (lf 1812111379)) (node (lf 3959840787) (lf 116560447045686) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 1103503963892465676) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 909817289648668680) (lf 3260685) (lf 3260685))) (node (node (lf 50031738707987) (lf 8412580074508629049372) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 1026922976736215098) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181492323) (lf 134703462531098) (lf 7181492323) (lf 7181492323)) (node (lf 3244399) (lf 8781442889593360089100) (lf 3244399) (lf 3244399))) (node (node (lf 3422871587) (lf 8486421102795223040044) (lf 3422871587) (lf 3422871587)) (node (lf 14161633475) (lf 9150621000632472748108) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 1130514568285077542) (lf 15906676909) (lf 15906676909)) (node (lf 1008905281637974068) (lf 101166210170918) (lf 1008905281637974068) (lf 1008905281637974068))))) (node (node (node (node (lf 1106053) (lf 981884783653765174) (lf 1071953475719790634) (lf 1106053)) (node (lf 11611185285) (lf 9150566939844758159404) (lf 11611185285) (lf 11611185285)) (node (lf 15369543813) (lf 1035944469642133588) (lf 15369543813) (lf 15369543813)) (node (lf 1080995317645164718) (lf 134706147213354) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 6346382602072256233604) (lf 1080976070084001868) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 8486484157588052852788) (lf 4228243499) (lf 4228243499)) (node (lf 1827023) (lf 137999849668616) (lf 1827023) (lf 1827023)) (node (lf 2056429) (lf 1103512764146368586) (lf 2056429) (lf 2056429))) (node (node (lf 12147925139) (lf 1117019160754192486) (lf 12147925139) (lf 12147925139)) (node (lf 1098977826827436180) (lf 8486511180285328752694) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 50033282596890) (lf 1130514567077117972) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244321) (lf 999903577189629960) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 8412724189696705167388) (lf 1302559) (lf 1302559)) (node (lf 106115691405495) (lf 119859653066816) (lf 106115691405495) (lf 106115691405495)) (node (lf 1099004218327990436) (lf 1103486373048336416) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 954848892238331932) (lf 8781442893991406600212) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1089541) (lf 12483387450) (lf 891817192172601406) (lf 1089541)) (node (lf 12282290339) (lf 7822239241346715402292) (lf 12282290339) (lf 12282290339)) (node (lf 14564253893) (lf 136354475212896) (lf 14564253893) (lf 14564253893)) (node (lf 811059) (lf 1103512762401538096) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 1080980468130512980) (lf 1302673) (lf 1302673)) (node (lf 62125695672337) (lf 1080962874132480052) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174915729) (lf 134705073340424) (lf 16174915729) (lf 16174915729)) (node (lf 7382745150) (lf 747674506507681800) (lf 7382745150) (lf 7382745150))) (node (node (lf 1237015) (lf 8855211860285916020764) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 105565599039546) (lf 135802505322647) (lf 135802505322647)) (node (lf 1826911) (lf 134702523662358) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 7231790286609372577804) (lf 3309867) (lf 3309867))) (node (node (lf 14966841503) (lf 8486313016404165951532) (lf 14966841503) (lf 14966841503)) (node (lf 4362584112) (lf 1026926275271098432) (lf 4362584112) (lf 4362584112)) (node (lf 127008828350631) (lf 1103478676735262756) (lf 127008828350631) (lf 127008828350631)) (node (lf 1116978477548142603) (lf 909815090625380378) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 73735) (lf 918839886428602432) (lf 891817186803892286) (lf 73735)) (node (lf 32438747504683) (lf 9150422829054728552500) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410416455883) (lf 9150621008329054142554) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 1103489673596534846) (lf 1859763) (lf 1859763))) (node (node (lf 3288473613) (lf 16107266160) (lf 3288473613) (lf 3288473613)) (node (lf 132504104607917) (lf 8265006136212335362102) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734814781461) (lf 137998104870924) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 91262015455240) (lf 3293443) (lf 3293443))) (node (node (lf 14564139157) (lf 8264961085922410414108) (lf 14564139157) (lf 14564139157)) (node (lf 16711622839) (lf 125356808634426) (lf 16711622839) (lf 16711622839)) (node (lf 53332622901280) (lf 137999446966298) (lf 53332622901280) (lf 53332622901280)) (node (lf 3195211) (lf 7453205258689818394636) (lf 3195211) (lf 3195211))) (node (node (lf 12953329821) (lf 837764095804915756) (lf 12953329821) (lf 12953329821)) (node (lf 4765294659) (lf 119860458373196) (lf 4765294659) (lf 4765294659)) (node (lf 1621361843598311524) (lf 1130534359360454692) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 1080958477897957420) (lf 999917870841004058) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 614411) (lf 1080969473014235200) (lf 614411) (lf 614411)) (node (lf 26391299309604) (lf 116560312827956) (lf 26391299309604) (lf 26391299309604)) (node (lf 112713566560397) (lf 1080990361923174502) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 134703328591940) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570256915) (lf 1117012563684425818) (lf 5570256915) (lf 5570256915)) (node (lf 12148170899) (lf 954863183674900534) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930389) (lf 1130534357749841932) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260687) (lf 909818389160312840) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 112160655638556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34088820228122) (lf 9150620990736868098106) (lf 34088820228122) (lf 34088820228122)) (node (lf 15369789603) (lf 134704670638106) (lf 15369789603) (lf 15369789603)) (node (lf 3252619) (lf 7231979437793722482700) (lf 3252619) (lf 3252619))) (node (node (lf 11208532131) (lf 8265096202707324796972) (lf 11208532131) (lf 11208532131)) (node (lf 46734412128323) (lf 123159530176596) (lf 46734412128323) (lf 46734412128323)) (node (lf 62129856929895) (lf 134701315325990) (lf 62129856929895) (lf 62129856929895)) (node (lf 1035926879670681652) (lf 8781442903887011250214) (lf 1035926879670681652) (lf 1035926879670681652)))))) (node (node (node (node (node (lf 155653) (lf 1116991672695062580) (lf 7969849215037097885734) (lf 155653)) (node (lf 1351717) (lf 9150539918246993887276) (lf 1351717) (lf 1351717)) (node (lf 11953940561512599404548) (lf 136353669906516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584211023) (lf 16443179050) (lf 7584211023) (lf 7584211023))) (node (node (lf 42334217707533) (lf 13691347020) (lf 42334217707533) (lf 42334217707533)) (node (lf 96768634421388) (lf 8855392017465150701620) (lf 96768634421388) (lf 96768634421388)) (node (lf 130305886822541) (lf 137998104625160) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121139304) (lf 1103500669249847366) (lf 8121139304) (lf 8121139304))) (node (node (lf 14161207443) (lf 1080987063388209163) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 125356540198966) (lf 12550824083) (lf 12550824083)) (node (lf 1843417) (lf 1130494775867523092) (lf 1843417) (lf 1843417)) (node (lf 3227927) (lf 108856349114376) (lf 3227927) (lf 3227927))) (node (node (lf 18143888187405) (lf 8412670146501176623132) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 8265060184905422045248) (lf 1564735) (lf 1564735)) (node (lf 57731139264581) (lf 138004682096666) (lf 57731139264581) (lf 57731139264581)) (node (lf 774704900767711243) (lf 8191327223218675843084) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1138823) (lf 1026920777309929483) (lf 882809985133166634) (lf 1138823)) (node (lf 125906229502117) (lf 8486529189186280128556) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 9150666041026793046100) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856913457) (lf 1130507971886301232) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 139271) (lf 14228217940) (lf 139271) (lf 139271)) (node (lf 11879702695) (lf 8486511179185817124916) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 16443179016) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 134705073422430) (lf 2007277) (lf 2007277))) (node (node (lf 10537312389) (lf 136348770959466) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 1026920777712959542) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126021967331868874) (lf 1130534358286712852) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227941) (lf 999910174259494920) (lf 3227941) (lf 3227941))) (node (node (lf 2080595991) (lf 8855464061865049227292) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 131954281152576) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029942616135) (lf 1130512368859136032) (lf 61029942616135) (lf 61029942616135)) (node (lf 981870490002604060) (lf 909809593067323414) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 2483134469) (lf 1026922978950807610) (lf 999907981276201030) (lf 2483134469)) (node (lf 127005875298467) (lf 819754095341912116) (lf 127005875298467) (lf 127005875298467)) (node (lf 50033081294923) (lf 15435907174) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007267) (lf 134703463465030) (lf 2007267) (lf 2007267))) (node (node (lf 1695883) (lf 14630871130) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333678096) (lf 102266795671606) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1728595) (lf 138004682096648) (lf 1728595) (lf 1728595)) (node (lf 17248952513) (lf 909804095508938760) (lf 17248952513) (lf 17248952513))) (node (node (lf 12282159251) (lf 98966515908636) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 864793390150582330) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087583) (lf 1130511268676403222) (lf 6376087583) (lf 6376087583)) (node (lf 3309873) (lf 8781316788803793485836) (lf 3309873) (lf 3309873))) (node (node (lf 53330676293649) (lf 7822239236948668891180) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691389089) (lf 9150620994035402981440) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108016365720846534) (lf 1103489671851704356) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 864785695783780396) (lf 111055640805402) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 1368199) (lf 981890277923356679) (lf 1071961172301643838) (lf 1368199)) (node (lf 58827831894059) (lf 8486367063997741006900) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982156300426) (lf 1026943867457142880) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 1103500668712976446) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 1008926169741606923) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 7822338321638029361206) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48384216432660) (lf 1130507969470382092) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227913) (lf 111055640674312) (lf 3227913) (lf 3227913))) (node (node (lf 118759605141654) (lf 9150404801462079504412) (lf 118759605141654) (lf 118759605141654)) (node (lf 16711622837) (lf 8412697184591615311930) (lf 16711622837) (lf 16711622837)) (node (lf 15101304993) (lf 138000520839194) (lf 15101304993) (lf 15101304993)) (node (lf 3277151) (lf 101164465340428) (lf 3277151) (lf 3277151))) (node (node (lf 12953329809) (lf 8265006130714777223212) (lf 12953329809) (lf 12953329809)) (node (lf 13356277955) (lf 8412724216084984234060) (lf 13356277955) (lf 13356277955)) (node (lf 60480320978986) (lf 138001058676774) (lf 60480320978986) (lf 60480320978986)) (node (lf 864790093830291508) (lf 999889283538305060) (lf 864790093830291508) (lf 864790093830291508))))) (node (node (node (node (lf 548871) (lf 864791193341919286) (lf 7453376409769309945894) (lf 548871)) (node (lf 10773132750418740527108) (lf 126455380754476) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289283) (lf 1008922871877861460) (lf 117111747289283) (lf 117111747289283)) (node (lf 7449927759) (lf 138001863180330) (lf 7449927759) (lf 7449927759))) (node (node (lf 81000833945388945089052676) (lf 1008918476045942860) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 125356405981236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6375989323) (lf 16441884680) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315284664) (lf 138001997692998) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 46732801122323) (lf 125353654567012) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140413874196) (lf 136351656640566) (lf 29140413874196) (lf 29140413874196)) (node (lf 52232909905995) (lf 138001058529300) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162395) (lf 855780690384781320) (lf 3162395) (lf 3162395))) (node (node (lf 88521223348365) (lf 9150539909450900865052) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356211759) (lf 116561118134336) (lf 35738356211759) (lf 35738356211759)) (node (lf 57181383442500) (lf 1130494776672829472) (lf 57181383442500) (lf 57181383442500)) (node (lf 819740897712504843) (lf 1071938082556821524) (lf 819740897712504843) (lf 819740897712504843)))) (node (node (node (lf 1204363) (lf 1080963975456096310) (lf 1071961172301299754) (lf 1204363)) (node (lf 1368103) (lf 1035922479409578028) (lf 1368103) (lf 1368103)) (node (lf 1468229558850871302) (lf 14630600794) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 17248952559) (lf 1103492971191943216) (lf 17248952559) (lf 17248952559))) (node (node (lf 647175) (lf 1008922873824018516) (lf 647175) (lf 647175)) (node (lf 16040452263) (lf 8486529193584326639668) (lf 16040452263) (lf 16040452263)) (node (lf 16174932173) (lf 134703328296968) (lf 16174932173) (lf 16174932173)) (node (lf 7986864223) (lf 134706147213416) (lf 7986864223) (lf 7986864223))) (node (node (lf 14295408773) (lf 7084324429206577840156) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 8855473083357955145782) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853149) (lf 1130493676490096662) (lf 14832853149) (lf 14832853149)) (node (lf 3260711) (lf 5903624713299868942348) (lf 3260711) (lf 3260711))) (node (node (lf 6375596055) (lf 9150666010240467468316) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327646) (lf 8486484164185122619456) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 57731273252903) (lf 1103503965234642976) (lf 57731273252903) (lf 57731273252903)) (node (lf 1026906486276390940) (lf 999900282413105174) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 4630814725) (lf 102261695397899) (lf 118759604682840) (lf 4630814725)) (node (lf 12416589991) (lf 7527109350565335220276) (lf 12416589991) (lf 12416589991)) (node (lf 58829979639883) (lf 16643981418) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023651) (lf 134704671424600) (lf 2023651) (lf 2023651))) (node (node (lf 1433759) (lf 15301927012) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 8486340043499488362550) (lf 12953460911) (lf 12953460911)) (node (lf 14698586323) (lf 134699569856524) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 82466190835720) (lf 3187075) (lf 3187075))) (node (node (lf 12416376981) (lf 8855247889082935050268) (lf 12416376981) (lf 12416376981)) (node (lf 12416639157) (lf 918836585679126586) (lf 12416639157) (lf 12416639157)) (node (lf 123160269373598) (lf 1103500666028621846) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195205) (lf 882782497342177292) (lf 3195205) (lf 3195205))) (node (node (lf 10625756967207516225552) (lf 8412535047308448284716) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197630113) (lf 116561923440716) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720617126) (lf 1130514568150859812) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1008900880973791239) (lf 104465953177626) (lf 1008900880973791239) (lf 1008900880973791239)))) (node (node (node (lf 1188959098322862084) (lf 1008911878976176192) (lf 8781650096957661364312) (lf 1188959098322862084)) (node (lf 90068884532267570048622602) (lf 112162266251316) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336231399437) (lf 8855473106447699329120) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 138001460822078) (lf 8121147495) (lf 8121147495))) (node (node (lf 1450129) (lf 1035947770123173978) (lf 1450129) (lf 1450129)) (node (lf 3557187619) (lf 8486421108292781178934) (lf 3557187619) (lf 3557187619)) (node (lf 9002984002601856041108) (lf 1103492968776024076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178765) (lf 90162772344840) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 7822284264148849655836) (lf 50029725442067) (lf 50029725442067)) (node (lf 2039993) (lf 9150566947541339553850) (lf 2039993) (lf 2039993)) (node (lf 6913040483) (lf 138001460477978) (lf 6913040483) (lf 6913040483)) (node (lf 3309929) (lf 7010555458514021908492) (lf 3309929) (lf 3309929))) (node (node (lf 2617548835) (lf 112161729380396) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 8855464088253328293964) (lf 13624729795) (lf 13624729795)) (node (lf 16175177933) (lf 1130511269750145062) (lf 16175177933) (lf 16175177933)) (node (lf 12080021515) (lf 7305766427282834440228) (lf 12080021515) (lf 12080021515))))) (node (node (node (node (lf 548883) (lf 954863185889493046) (lf 855780690384781354) (lf 548883)) (node (lf 15369281699) (lf 8486484153190006341676) (lf 15369281699) (lf 15369281699)) (node (lf 15369609413) (lf 1026937270387376212) (lf 15369609413) (lf 15369609413)) (node (lf 132507192058031) (lf 138003608223786) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95118293049477) (lf 112157300195339) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228259887) (lf 136351522422836) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 134701180551176) (lf 7449862223) (lf 7449862223)) (node (lf 2056411) (lf 1130525565817438282) (lf 2056411) (lf 2056411))) (node (node (lf 10182836931262867980292) (lf 1117018061242564708) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098979476296319140) (lf 8855419040162426601526) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 51683154083914) (lf 1103490770289606676) (lf 51683154083914) (lf 51683154083914)) (node (lf 3293467) (lf 12348882952) (lf 3293467) (lf 3293467))) (node (node (lf 120957017759884) (lf 10469851164) (lf 120957017759884) (lf 120957017759884)) (node (lf 4228341815) (lf 954868681233039424) (lf 4228341815) (lf 4228341815)) (node (lf 130307497435301) (lf 1130500274231050272) (lf 130307497435301) (lf 130307497435301)) (node (lf 864776899690758172) (lf 8781370836397368541204) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 1597587) (lf 918836587893719098) (lf 855780693203468336) (lf 1597587)) (node (lf 10847144912192639614982) (lf 1116987273641803820) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503843527) (lf 126458870415456) (lf 15503843527) (lf 15503843527)) (node (lf 974931) (lf 1130525564072607792) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 1035944471856726100) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 1035926877456089140) (lf 35737416622125) (lf 35737416622125)) (node (lf 1974477) (lf 134703730999304) (lf 1974477) (lf 1974477)) (node (lf 7919747166) (lf 76967558873096) (lf 7919747166) (lf 7919747166))) (node (node (lf 117110136348821) (lf 8043555121041219354652) (lf 117110136348821) (lf 117110136348821)) (node (lf 100617327796375) (lf 9150666024534118629430) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 137998775959574) (lf 14832804045) (lf 14832804045)) (node (lf 3195179) (lf 6493920523659648335884) (lf 3195179) (lf 3195179))) (node (node (lf 14966595743) (lf 98967589650476) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 8486511185782886891584) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 1130534359092019232) (lf 61029808136231) (lf 61029808136231)) (node (lf 1080949679992307723) (lf 101165807435802) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 11074183301) (lf 1116994971229945914) (lf 7453376422963449479230) (lf 11074183301)) (node (lf 12349391012) (lf 8486340042399976734772) (lf 12349391012) (lf 12349391012)) (node (lf 99740291233317385855918090) (lf 9150612001129799385178) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 16845832296) (lf 2056403) (lf 2056403))) (node (node (lf 1187857) (lf 868363) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 7822284278442500816950) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1103472078054785036) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 999881586956746760) (lf 3252619) (lf 3252619))) (node (node (lf 14564139159) (lf 7527091322972686172188) (lf 14564139159) (lf 14564139159)) (node (lf 136902151184567) (lf 9150539925943575281722) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 137998776467478) (lf 1843297) (lf 1843297)) (node (lf 3260743) (lf 828750301761896460) (lf 3260743) (lf 3260743))) (node (node (lf 12953329823) (lf 9150404810258172526636) (lf 12953329823) (lf 12953329823)) (node (lf 1153027620231053472) (lf 954875278302806092) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66528037642343) (lf 134701181108260) (lf 66528037642343) (lf 66528037642343)) (node (lf 1035922481624170540) (lf 1071961172301299738) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 106507) (lf 105560230330379) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 918833287144243252) (lf 26941055131661) (lf 26941055131661)) (node (lf 5167939596) (lf 9150621013826612281444) (lf 5167939596) (lf 5167939596)) (node (lf 7986798647) (lf 1130514570298343492) (lf 7986798647) (lf 7986798647))) (node (node (lf 5570207763) (lf 119856096428122) (lf 5570207763) (lf 5570207763)) (node (lf 12282405043) (lf 8265096208204882935862) (lf 12282405043) (lf 12282405043)) (node (lf 66526963769429) (lf 1130525561656688652) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162383) (lf 91262283989000) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 8486367050803601473564) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32439015923739) (lf 9150611983537613340730) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181459523) (lf 138001997414426) (lf 7181459523) (lf 7181459523)) (node (lf 3285391) (lf 855785093665898508) (lf 3285391) (lf 3285391))) (node (node (lf 6644097059) (lf 8855355984270085161004) (lf 6644097059) (lf 6644097059)) (node (lf 15235375299) (lf 1117004865827848268) (lf 15235375299) (lf 15235375299)) (node (lf 15906480301) (lf 1103500667102363686) (lf 15906480301) (lf 15906480301)) (node (lf 1008905281906409524) (lf 891803990382428198) (lf 1008905281906409524) (lf 1008905281906409524))))) (node (node (node (node (lf 1138821) (lf 1008906378532012039) (lf 104465953177642) (lf 1138821)) (node (lf 15369347237) (lf 8412724198492798189612) (lf 15369347237) (lf 15369347237)) (node (lf 125908377247941) (lf 8855473099850629562452) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436039342) (lf 138004682096682) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 7526974222789667537028) (lf 1117004865827602443) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 981883681927544884) (lf 7449468971) (lf 7449468971)) (node (lf 1958095) (lf 16442015752) (lf 1958095) (lf 1958095)) (node (lf 2056413) (lf 1130534361910591562) (lf 2056413) (lf 2056413))) (node (node (lf 14295408787) (lf 131948912394247) (lf 14295408787) (lf 14295408787)) (node (lf 1098979476296204436) (lf 1008906379203444790) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9224371956933029675210) (lf 1103503964429336596) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277089) (lf 1071961172301299720) (lf 3277089) (lf 3277089))) (node (node (lf 2214846491) (lf 1008892085552283676) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405487) (lf 123158187999296) (lf 106115691405487) (lf 106115691405487)) (node (lf 9003074083391570215076) (lf 1130507970812559392) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 10470088732) (lf 8191210134026410508308) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 872488965) (lf 981886982408585274) (lf 909831590682116158) (lf 872488965)) (node (lf 15503515811) (lf 100067638165556) (lf 15503515811) (lf 15503515811)) (node (lf 1777863) (lf 126459138850916) (lf 1777863) (lf 1777863)) (node (lf 679987) (lf 1130534360165761072) (lf 679987) (lf 679987))) (node (node (lf 1433745) (lf 1117009263874179083) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 1116991671688314932) (lf 62126769446929) (lf 62126769446929)) (node (lf 1974497) (lf 138003608223752) (lf 1974497) (lf 1974497)) (node (lf 17249018097) (lf 76968632614920) (lf 17249018097) (lf 17249018097))) (node (node (lf 10256632915856606773254) (lf 9150359765465805717532) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135801968320663) (lf 8043645209526441345082) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338139) (lf 138001058545686) (lf 6510338139) (lf 6510338139)) (node (lf 3178801) (lf 7305577262904345001996) (lf 3178801) (lf 3178801))) (node (node (lf 999903581619609750) (lf 810742498040643628) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 4362584096) (lf 8855464081656258527296) (lf 4362584096) (lf 4362584096)) (node (lf 135805726941383) (lf 1130500274499485732) (lf 135805726941383) (lf 135805726941383)) (node (lf 1116978478823964700) (lf 909817289648668698) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 188423) (lf 954868683447631936) (lf 8781541996272953114686) (lf 188423)) (node (lf 58827026571307) (lf 7822284277342989189172) (lf 58827026571307) (lf 58827026571307)) (node (lf 120410282221763) (lf 1080983764853407834) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 1130511271360757822) (lf 1728691) (lf 1728691))) (node (node (lf 2214731785) (lf 16643981319) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 8412580088802280210486) (lf 12953460881) (lf 12953460881)) (node (lf 48933972254741) (lf 1103478675124649996) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 2818785288) (lf 3318163) (lf 3318163))) (node (node (lf 14564139169) (lf 8412535038512355262492) (lf 14564139169) (lf 14564139169)) (node (lf 12953526453) (lf 126456320278586) (lf 12953526453) (lf 12953526453)) (node (lf 6510329888) (lf 137999715434522) (lf 6510329888) (lf 6510329888)) (node (lf 3260747) (lf 7010501415318493364236) (lf 3260747) (lf 3260747))) (node (node (lf 15100813469) (lf 9150422824656682041388) (lf 15100813469) (lf 15100813469)) (node (lf 5033730115) (lf 123158993305676) (lf 5033730115) (lf 5033730115)) (node (lf 1621361844068098150) (lf 134701314818086) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 1116987273641295879) (lf 1071978764487606298) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 1155211) (lf 1116998269764829248) (lf 1155211) (lf 1155211)) (node (lf 26391299309580) (lf 8265096207105371308084) (lf 26391299309580) (lf 26391299309580)) (node (lf 130305886871693) (lf 1117019159479009382) (lf 130305886871693) (lf 130305886871693)) (node (lf 136356019617974) (lf 1103512763743715396) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 10134659219) (lf 1026943867054456843) (lf 10134659219) (lf 10134659219)) (node (lf 12550856883) (lf 8855392018564662329398) (lf 12550856883) (lf 12550856883)) (node (lf 15101272277) (lf 1130485979774369812) (lf 15101272277) (lf 15101272277)) (node (lf 3293455) (lf 1071947978161569800) (lf 3293455) (lf 3293455))) (node (node (lf 1286173) (lf 8412634117704157593628) (lf 1286173) (lf 1286173)) (node (lf 32438948806682) (lf 1080966172667363386) (lf 32438948806682) (lf 32438948806682)) (node (lf 15504007363) (lf 134705073340442) (lf 15504007363) (lf 15504007363)) (node (lf 3187075) (lf 7305766414088694906892) (lf 3187075) (lf 3187075))) (node (node (lf 12013838499) (lf 8412670155297269645356) (lf 12013838499) (lf 12013838499)) (node (lf 55530505150531) (lf 125358553464916) (lf 55530505150531) (lf 55530505150531)) (node (lf 7584211051) (lf 137999850209318) (lf 7584211051) (lf 7584211051)) (node (lf 98963160465419) (lf 855785095410728998) (lf 98963160465419) (lf 98963160465419)))))) (node (node (node (node (node (lf 286725) (lf 1116991671687872523) (lf 8191210143922015158310) (lf 286725)) (node (lf 29140078338083) (lf 119858310889516) (lf 29140078338083) (lf 29140078338083)) (node (lf 13758931139) (lf 981901274113589332) (lf 13758931139) (lf 13758931139)) (node (lf 7449960551) (lf 16845832234) (lf 7449960551) (lf 7449960551))) (node (node (lf 42333143932933) (lf 981896874993221643) (lf 42333143932933) (lf 42333143932933)) (node (lf 129754184655012) (lf 9150539922645040398388) (lf 129754184655012) (lf 129754184655012)) (node (lf 8707854107422429315212) (lf 134700106678280) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121139288) (lf 1103503967784779846) (lf 8121139288) (lf 8121139288))) (node (node (lf 945853788350218387) (lf 1080987065200279648) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1482805) (lf 126456051843126) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 134700106858516) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 111055640805384) (lf 3277079) (lf 3277079))) (node (node (lf 17594132414476) (lf 8486457122796149047324) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356244535) (lf 8412634137495366893632) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139264549) (lf 1103472079396962336) (lf 57731139264549) (lf 57731139264549)) (node (lf 774704907143184412) (lf 81366679240724) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1204359) (lf 1035927976698888199) (lf 891817184522125354) (lf 1204359)) (node (lf 125905692565637) (lf 1026915280154820652) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 123159932829786) (lf 1630279) (lf 1630279)) (node (lf 7584202856) (lf 1103489672657010736) (lf 7584202856) (lf 7584202856))) (node (node (lf 253969) (lf 981901273039798283) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1008905279691817012) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 16845832200) (lf 16040714439) (lf 16040714439)) (node (lf 2007261) (lf 138003608305758) (lf 2007261) (lf 2007261))) (node (node (lf 12147990677) (lf 1117024657037197323) (lf 12147990677) (lf 12147990677)) (node (lf 531458844581576742) (lf 8855464076158700388406) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 15101305051) (lf 137998775828502) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 999917870841004040) (lf 3162407) (lf 3162407))) (node (node (lf 4228112411) (lf 9150611967044938924060) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 136352327729216) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029942616103) (lf 1103492970118201376) (lf 61029942616103) (lf 61029942616103)) (node (lf 1008892084880637963) (lf 8781442895090918227990) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 4630618117) (lf 1035930178205564986) (lf 999910180299456586) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 8855256909476329340980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829174317131) (lf 131956831289446) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007251) (lf 138001998348358) (lf 2007251) (lf 2007251))) (node (node (lf 1302663) (lf 15033491552) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 8043618185729653817398) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1103463281961631756) (lf 6107603027) (lf 6107603027)) (node (lf 17248821441) (lf 999876089398525960) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282224791) (lf 8264952078723155656732) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 8855301948771138011194) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393756454942) (lf 1103490770423824406) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244351) (lf 76968632729612) (lf 3244351) (lf 3244351))) (node (node (lf 10625612834976808796176) (lf 100067101294636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691323553) (lf 1080969471202246720) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108016365720846502) (lf 1103490771363348516) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 954857688331354156) (lf 130849266024474) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 1630343) (lf 981890277923356683) (lf 909835983359918150) (lf 1630343)) (node (lf 58827831861283) (lf 864790091615698996) (lf 58827831861283) (lf 58827831861283)) (node (lf 981896882577490058) (lf 8855464099248444571744) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 1103503967247908926) (lf 2007221) (lf 2007221))) (node (node (lf 1187981) (lf 1008926172627337306) (lf 1187981) (lf 1187981)) (node (lf 1466419) (lf 112162400469046) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1103489670241091596) (lf 119311307530437) (lf 119311307530437)) (node (lf 3260681) (lf 122052099129352) (lf 3260681) (lf 3260681))) (node (node (lf 118759605141652) (lf 7084387479601361141788) (lf 118759605141652) (lf 118759605141652)) (node (lf 1581241) (lf 8486484160886587736122) (lf 1581241) (lf 1581241)) (node (lf 17248821409) (lf 16443179034) (lf 17248821409) (lf 17248821409)) (node (lf 3318163) (lf 855760899175432204) (lf 3318163) (lf 3318163))) (node (node (lf 15101075617) (lf 8412580083304722071596) (lf 15101075617) (lf 15101075617)) (node (lf 13624713411) (lf 9150593979034708475980) (lf 13624713411) (lf 13624713411)) (node (lf 60480320782378) (lf 1103486373450989606) (lf 60480320782378) (lf 60480320782378)) (node (lf 918833289358835764) (lf 7010555471708161441828) (lf 918833289358835764) (lf 918833289358835764))))) (node (node (node (node (lf 286731) (lf 918834388870463542) (lf 909818391173873702) (lf 286731)) (node (lf 10773348923200854310916) (lf 11543593004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 8855446078252865290324) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927727) (lf 138001997414442) (lf 7449927727) (lf 7449927727))) (node (node (lf 81000834017446539126980612) (lf 1026932871938015243) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 126455917625396) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 16844537864) (lf 7449731147) (lf 7449731147)) (node (lf 9445854497302812229816) (lf 1103512763877933126) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 29139004465157) (lf 1080989262411497483) (lf 29139004465157) (lf 29139004465157)) (node (lf 3557064724) (lf 8265123229802647207990) (lf 3557064724) (lf 3557064724)) (node (lf 52232909905947) (lf 1103486372243030036) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 909823886718533640) (lf 3195163) (lf 3195163))) (node (node (lf 121506840682645) (lf 123155772080156) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362592311) (lf 8265096213702441074752) (lf 4362592311) (lf 4362592311)) (node (lf 57181383442468) (lf 134700912164896) (lf 57181383442468) (lf 57181383442468)) (node (lf 819740903416971292) (lf 720657307058569236) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1335435) (lf 1116992772206690358) (lf 1071965570347876394) (lf 1335435)) (node (lf 56628540203047) (lf 8855473077860397006892) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106338197510) (lf 131956025983066) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194289) (lf 1130514568956166192) (lf 16175194289) (lf 16175194289))) (node (node (lf 385055) (lf 1008922874092453972) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 1026919678201331764) (lf 16040583343) (lf 16040583343)) (node (lf 1843407) (lf 138001863180296) (lf 1843407) (lf 1843407)) (node (lf 7986864191) (lf 138004682096744) (lf 7986864191) (lf 7986864191))) (node (node (lf 14295670933) (lf 7527046286976412385308) (lf 14295670933) (lf 14295670933)) (node (lf 105015777091735) (lf 9150620988537844842550) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 1103473178237517846) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 6051198665889813790732) (lf 3309863) (lf 3309863))) (node (node (lf 6375858207) (lf 6715425585324827770924) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299262110) (lf 981890278997311552) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 56631493189671) (lf 1130525562998865952) (lf 56631493189671) (lf 56631493189671)) (node (lf 1035913685531148316) (lf 8191210135125922136086) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 10000375941) (lf 102263910383674) (lf 122058139566174) (lf 10000375941)) (node (lf 12416589989) (lf 7822257255745224917044) (lf 12416589989) (lf 12416589989)) (node (lf 58829979607107) (lf 136355548954736) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023635) (lf 134705074077790) (lf 2023635) (lf 2023635))) (node (node (lf 1695903) (lf 15301959780) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 837769593363054646) (lf 16174686383) (lf 16174686383)) (node (lf 14295916739) (lf 137998104739852) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 855766396733407240) (lf 3195139) (lf 3195139))) (node (node (lf 14563860629) (lf 9150395794262824747036) (lf 14563860629) (lf 14563860629)) (node (lf 12416639157) (lf 9150503897146556252218) (lf 12416639157) (lf 12416639157)) (node (lf 1008928926708908190) (lf 1103503964563554326) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162439) (lf 909804095509053452) (lf 3162439) (lf 3162439))) (node (node (lf 10805829789) (lf 8486322023603420708908) (lf 10805829789) (lf 10805829789)) (node (lf 869299194036617376) (lf 8265096220299510841420) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870067985174806694) (lf 1103500666968145956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1008900880973791243) (lf 122058139484186) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 145136138895364) (lf 1026926274868150283) (lf 1071978764487688286) (lf 145136138895364)) (node (lf 90068884532267569981440010) (lf 8265060178308352278580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167988804) (lf 9150621011627589025888) (lf 5167988804) (lf 5167988804)) (node (lf 8121147447) (lf 1103512763341062206) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1035947770391609434) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 8855355989767643299894) (lf 3557187603) (lf 3557187603)) (node (lf 9003002017000365523092) (lf 1130514566540247052) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195149) (lf 792723697592205320) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 105563585773596) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 8412724206189379584058) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 134703328296986) (lf 7181475939) (lf 7181475939)) (node (lf 3342697) (lf 7453277316283856453644) (lf 3342697) (lf 3342697))) (node (node (lf 2885984291) (lf 8265060173910305767468) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 9150611993433217990732) (lf 14161600707) (lf 14161600707)) (node (lf 16175177901) (lf 1103490771497566246) (lf 16175177901) (lf 16175177901)) (node (lf 12080734260) (lf 7453340379872779288612) (lf 12080734260) (lf 12080734260))))) (node (node (node (node (lf 548899) (lf 12214919222) (lf 909823886718533674) (lf 548899)) (node (lf 125905692565667) (lf 981879283881033772) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369674949) (lf 8855464092651374805076) (lf 15369674949) (lf 15369674949)) (node (lf 131957436235982) (lf 16442523690) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 112710479093893) (lf 112159515033676) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 8265123228703135580212) (lf 7449485359) (lf 7449485359)) (node (lf 1695947) (lf 137999715434504) (lf 1695947) (lf 1695947)) (node (lf 2056379) (lf 134703731245130) (lf 2056379) (lf 2056379))) (node (node (lf 10182981046450943836164) (lf 126453166194790) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1098979476296319124) (lf 9150566945342316298294) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 51683154083866) (lf 1130512368053829652) (lf 51683154083866) (lf 51683154083866)) (node (lf 3178785) (lf 891817184522125320) (lf 3178785) (lf 3178785))) (node (node (lf 120956816359564) (lf 131951865233436) (lf 120956816359564) (lf 120956816359564)) (node (lf 4228309039) (lf 8855392024062220468288) (lf 4228309039) (lf 4228309039)) (node (lf 1099008066820260036) (lf 134702523744288) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 918820090991050763) (lf 792714901499232276) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1597603) (lf 12483354682) (lf 8781541988576371720240) (lf 1597603)) (node (lf 10847144912193109417990) (lf 9150666019036560490540) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177349128326) (lf 15033253984) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974899) (lf 134701986414640) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 116557561544788) (lf 1187979) (lf 1187979)) (node (lf 35737416605713) (lf 8855473082258443518004) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679505) (lf 138002265882632) (lf 1679505) (lf 1679505)) (node (lf 7919747134) (lf 720652908340805640) (lf 7919747134) (lf 7919747134))) (node (node (lf 117110136283269) (lf 8264916049926136627228) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642742935) (lf 7527136375461634375738) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 1103478675795738646) (lf 14832803997) (lf 14832803997)) (node (lf 3244331) (lf 828743704692031500) (lf 3244331) (lf 3244331))) (node (node (lf 12819095703) (lf 8264952087519248678956) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 8855446067257749012544) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407143526599) (lf 1130494776941264932) (lf 131407143526599) (lf 131407143526599)) (node (lf 1080949681804935196) (lf 855771894291628058) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 13221666949) (lf 1116994970222805003) (lf 7969885257028256448574) (lf 13221666949)) (node (lf 12349472934) (lf 837768493851426868) (lf 12349472934) (lf 12349472934)) (node (lf 99740291233317385788735498) (lf 1035947768177016922) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 134706147819630) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 1138794) (lf 1140957193) (lf 1140957193)) (node (lf 16174686381) (lf 105565330604086) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 1130493675819008012) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 1071939182068416520) (lf 3260675) (lf 3260675))) (node (node (lf 12416458901) (lf 7822239228152575868956) (lf 12416458901) (lf 12416458901)) (node (lf 1515703) (lf 119859250413626) (lf 1515703) (lf 1515703)) (node (lf 53332690018337) (lf 1130534358420930582) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293511) (lf 7010483400919983849484) (lf 3293511) (lf 3293511))) (node (node (lf 15100813471) (lf 7084387488397454164012) (lf 15100813471) (lf 15100813471)) (node (lf 1153027619828400288) (lf 8855392030659290234956) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66528037642341) (lf 137999715991588) (lf 66528037642341) (lf 66528037642341)) (node (lf 94565113888779) (lf 1071965570347876378) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 221195) (lf 105562445267008) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 8855355988668131672116) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980293) (lf 1117018059967381604) (lf 13758980293) (lf 13758980293)) (node (lf 16712130791) (lf 1103503967650562116) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812127763) (lf 1080983764853276683) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 8412670160794827784246) (lf 12550840499) (lf 12550840499)) (node (lf 189122443157588) (lf 134699570495500) (lf 189122443157588) (lf 189122443157588)) (node (lf 3211535) (lf 855775192826560520) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 864776897476165660) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34088820293674) (lf 1035930175990972474) (lf 34088820293674) (lf 34088820293674)) (node (lf 15504023779) (lf 134703730999322) (lf 15504023779) (lf 15504023779)) (node (lf 3309935) (lf 101164465848332) (lf 3309935) (lf 3309935))) (node (node (lf 3422904355) (lf 9150503889449974857772) (lf 3422904355) (lf 3422904355)) (node (lf 8338874188302428700867) (lf 9150666036628746534988) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1080994217999302828) (lf 1103503965637296166) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 1026919677798285323) (lf 909818389160345638) (lf 1026919677798285323) (lf 1026919677798285323))))) (node (node (node (node (lf 1204357) (lf 1008906378532012043) (lf 108863999754282) (lf 1204357)) (node (lf 12148056197) (lf 1008900881645305900) (lf 12148056197) (lf 12148056197)) (node (lf 117111747289221) (lf 9150621005030519259220) (lf 117111747289221) (lf 117111747289221)) (node (lf 1080995317645164718) (lf 134702523875376) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7527046280383705464964) (lf 1117004867103031372) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 8855419039062914973748) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 16844668936) (lf 13893198023) (lf 13893198023)) (node (lf 2105589) (lf 1103503968992739416) (lf 2105589) (lf 2105589))) (node (node (lf 99516339626131) (lf 131948912394251) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499191) (lf 8855446061760190873654) (lf 1499191) (lf 1499191)) (node (lf 1126021967399051474) (lf 1130525562193559572) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293473) (lf 909835981346619400) (lf 3293473) (lf 3293473))) (node (node (lf 2214846487) (lf 8855446047466539712540) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405471) (lf 125357211287616) (lf 106115691405471) (lf 106115691405471)) (node (lf 1099008066820014244) (lf 1103489671583268896) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 10469212171) (lf 855766396733440022) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1409359877) (lf 981886979388424203) (lf 999903583229689918) (lf 1409359877)) (node (lf 12282355879) (lf 8264961099116549947444) (lf 12282355879) (lf 12282355879)) (node (lf 1777861) (lf 15301689444) (lf 1777861) (lf 1777861)) (node (lf 64877763379250) (lf 134702926594110) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1695889) (lf 1117009265149542484) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 9150666023434607001652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1843345) (lf 16442523656) (lf 1843345) (lf 1843345)) (node (lf 17249018081) (lf 792710503452475400) (lf 17249018081) (lf 17249018081))) (node (node (lf 1252017190627065862) (lf 6715425576528734748700) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 7010591510958326464662) (lf 8265006138411358617658) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338127) (lf 1103486372377247766) (lf 6510338127) (lf 6510338127)) (node (lf 3211569) (lf 7453151215494289850380) (lf 3211569) (lf 3211569))) (node (node (lf 1318945) (lf 8855247897879028072492) (lf 1318945) (lf 1318945)) (node (lf 35738289045536) (lf 9150611986836148224064) (lf 35738289045536) (lf 35738289045536)) (node (lf 135805726941351) (lf 138001058660388) (lf 135805726941351) (lf 135805726941351)) (node (lf 810742500255236140) (lf 855775192826560538) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 319495) (lf 12886007872) (lf 909831585313407038) (lf 319495)) (node (lf 58826892337187) (lf 105565196386356) (lf 58826892337187) (lf 58826892337187)) (node (lf 120410416439491) (lf 1117012562409242714) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224480056518695862450) (lf 1103490773108179006) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288473609) (lf 16644104312) (lf 3288473609) (lf 3288473609)) (node (lf 16174817457) (lf 8486367065097252634678) (lf 16174817457) (lf 16174817457)) (node (lf 48384216547396) (lf 1130500272888872972) (lf 48384216547396) (lf 48384216547396)) (node (lf 3350935) (lf 96760244682760) (lf 3350935) (lf 3350935))) (node (node (lf 101165808402580) (lf 8486322014807327686684) (lf 101165808402580) (lf 101165808402580)) (node (lf 12953526453) (lf 12483117114) (lf 12953526453) (lf 12953526453)) (node (lf 6510280736) (lf 137999849668634) (lf 6510280736) (lf 6510280736)) (node (lf 3293515) (lf 7453223273088327909388) (lf 3293515) (lf 3293515))) (node (node (lf 106113677893777) (lf 7822284272944942678060) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 125358016593996) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 137999849701414) (lf 61030076604459) (lf 61030076604459)) (node (lf 1116987273641295883) (lf 101166075953188) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 1663115) (lf 1116998270033264704) (lf 1663115) (lf 1663115)) (node (lf 24741830492172) (lf 8412670159695316156468) (lf 24741830492172) (lf 24741830492172)) (node (lf 14832738501) (lf 9150666050922397696102) (lf 14832738501) (lf 14832738501)) (node (lf 2039929) (lf 1130534361507938372) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1026943869671735392) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 9150539923744552026166) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 1103472078591655956) (lf 16711885013) (lf 16711885013)) (node (lf 3326223) (lf 96760244813832) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236565) (lf 8486421093999130017820) (lf 18143888236565) (lf 18143888236565)) (node (lf 137451705688242) (lf 1116994970223198266) (lf 137451705688242) (lf 137451705688242)) (node (lf 15504007331) (lf 138003608223770) (lf 15504007331) (lf 15504007331)) (node (lf 3219847) (lf 7453340366678639755276) (lf 3219847) (lf 3219847))) (node (node (lf 15235063971) (lf 8486457131592242069548) (lf 15235063971) (lf 15235063971)) (node (lf 55531042086981) (lf 126458065109076) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929871) (lf 1103512761730449446) (lf 62129856929871) (lf 62129856929871)) (node (lf 98965375500340) (lf 909828290939273254) (lf 98965375500340) (lf 98965375500340)))))))
set_option maxRecDepth 524288 in
private def p36241 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0c34c869707660ebc1a883d6a25333ec0b49125223a36d406c80750d3638741459129037606dc7558d571b0a017486d90e121fe02d414c82491c0144a60b49125054e1a5c1d683aea24f1dfc38751258d360a22891c1690d361a5c05d80bd075e0b640738288a24312842a9511f8efa1d3a36cc77f0ded00360bb870f0e261b4436c86f70eba02d40068450a23b06cc34b82a722370f1c1d7416982d2396288ac0f700ba01e434b869521fe02d412d825d02ea2da4386853d0d9a444638b81c8a1ff03dc02e9114a1bf437c0c0807d19f5435e32b864b00c601941a290d682d3387434b90ff221236d40b48e3d07860eac18f832f065a355c700805d03e20a6412782311bb63314393804101ba1b343708068a2131a5c0d983c5075d05a670e816904e6376c13a8cfb00a201f414890ff1b6a4384662911102fa026c86a831f065e0cb46c28d571c0203dc0f89108a223016c07090e1052201e488881bb036e3aac6ab8d8521b6446607b9117816a445637c91138daa1c1409f51118d2e0ecc1d7832d076a443c70050ff82d2387434b80bd01860aac1538e011c7a09cc13a8ddb19f6014404d817d21fe0eac1da83c51b6a3314887c0e121c2017c0e3871b0daa1b9403850ff817a030c70e8169054e38f41398ddb04ea33ec028809b055638040f8828f063e0cbc6ab8cc5221a36d40c690fea21b017c11887270d9a1b8406f90e12212442e0028068a213017c09e8231220b1c1c3ba872ca1ff361407b81a500be3494662803f01be43de09e806921e31c0c876c77d0dc105a634a8a0702d23872871c3c51cb10eb61e18e5882d30eb41da816921ee43c434a807921fe3aac87680bd0186034414782ab054e380471e805f21c543b61da80630d2e0ecc18f83371c02017c0f8829904621c9c366873d220a38f487682bea20b0b741e39105220f126c06951059b6a1a7403e8cfb032a36140c08786a1ff01e41d683b502d2018c87b90f10d2e436c87f83b3063e0cdc700805f03e20a64118872b0daa1be405a80d521da0f1c6da80d919f601f40698d85092e144474e50eda1da38f287fd0db0d2a030c068828f05560a9c7008e3d1b0a017c875851101b643fc74e510388f211921d6c3ad02d143fe232847919f505a687b86970d2a05a475590ff075e03442a950fda1fa440607b8d84a1ff05a47558d5700ba43dc8788695076a43fc05e80c301a20a3c1538e3d1c3a01e4871d0e3210a36d287fd0f70d2e43fa0b4c1690a22361287fc3b306a2396287ec05d0d2e0eac1d7831f051e0aac0a18e010e1207c411890fb8dba1cba0b4c1691416283c87cc56f0bc543de34e86950176030406781bb03663aac6c28db50a22437c74e8465126611e40ca50f58e5e02d436e86fc875b1a5c1d683aaa1e7421475550f1a1c236d46c281a51aae3964877c697065e0f141d550e1833a3612865c1f1046124d61d68d5682d31a5c34a90cb07560ed486a90e101860334068828f05560a9c7008e3d1c3a017c0f8807921de029c15f873d0d9a1ccc13490f11d56153c6c28171033a05a46da81e3126943c60d48d84a1df0ed434a90e31b6a421475590db21d643b606f8cc4a1d70afc874c0b521cf1cf4872c77d0de9438e34a80e1057e1cf43a186cd0db21bd438e80b521b63aac2a785550396437c6c250e1a196435434b869b0d2a194c32183b30182033c0cd81bb036e06cc7558d571b0a03dc8708e9d08d20f9c2cb50e19b0a36d486f90db00ee1a7434a8511126a05dc0ca81930e26013c04f86d908d61d7422883dd090639fa86fc17d02fe06046928cfb21bb013c04d50db8d2a124424690d99d22428474e50d78d2e031c06483b2a1ab1a5c05d80bd0765432e86586990c96190c1ac868ca1a30f5c1d750cb870a432c32986430d36165c3f08695143628d420a840b21a1434e33886b6a1a327dc233844b1d39433e110909ea19b19ac34250cb8cd61ada864c32d1cb10eb61978e5887570eb406683aaa18f0e14862c6730d6d430e34b82af0c42033c1d750c18d361a641d082df0c62127431050bf8cca104c29a84e8a17b19ac35c50b78cce42da85dc2b3077542e607581e8a16f0bd418b50b58cc21af4346468b8cc21af434550b38cc20d6c34850b183fa00e2857c1270cc20bdc1b28316a15b070c1de50ab8ce61ae2854c66505ee04bc18b50a781d60f5a1c0c6610d150b8e34b838085a30b8c16880d2a14b198c2cb86a909d1428e339838f064d11861f68460a14301fc24f83ed08d1427e333835d06292fc684f8bf10ba2175c5f94bf197ee174c5f8509f97de2fb42ea8be88d271afc3494001800e0004149823305824276393877d0e790e0e34b8382a1371d5484cc7750e0d425e17b831483ff0314065803883fb07f40ff865ea12b12a406950938d821a4a848c6770d21423e28590852111423605c80c703d1422e33086928acf03340f4446180fe127c23045658ace15943555089996e144465e50878cce08842cf50838d2e2d7a2a6c07f07ce420a2a4c54d019e1522842c1b50ac6126c2a7508388ee125c23050818a721aaa83fc44b0a2941f622585e6a0f71974327835704860d1283cc44b0a3541de25784bf01a541d661c84f5180541ce3378686a0e3133c26880388c031a1c31b83088bff17fc30080b4a0c70bc41c38376a0b3418c82c85b5200d) (ReplayFast.packedGroup 6 0x1cac8acc2330b4e38e28abce550d2e0eac66f80d91b2a45561e28e209cab003472a8168a27b01d40cd81b3016a03646ca4e559bc6380c0f882a100be0c7c118872b0daa1be466f807522a6395405a80d9227a36528a9c695091e124c71790a11c5544f666f80750d2a421471a8495016a035c651510d8bbe0f7c28884569cab1a546b281a9033a38d46ded0851b2902b634a8552801b1a5c155800d03360ebc1d98351066e1a641eb8695227900360b4910d001a449415580650d2e02b40d99109075e0ecc19b82431c42338c1da8275126a12246de80eb01a536f63ec86070fa902b615586990d2e02b41eb83ab075e0cdc0dd8e21053a01e4671827501b6394469e849500ba02d437a86cd0e7a0b043128e54815b0a7403c82ab0d2e092c19683ab07660ed40dd81b7015a36f449a8cd31996335c8728c849b7b36546de8ca321ca34e249ac07904ea036c00540ad8d2a02b42478495092624d48a8d0a11d11443615581690d2e381c196910d0765453e07b8d60a29b35d48508d78a29701a4002813c85870b0c05a514981160afc377912b8efe1cfa891c07f092e034a006c00d049605a434c86972256066c0dd81b703660f5c1d5831f1a7a38848989122a283450405a51478ef61c128a2cbc70c0e2f0a8a1c77b0df1448e653805d052e037c6b4912301ee450637d9135a13204f2895c2ab21a2003403e806502d21a6434b83af0766034c1da83d7066e44ac138913485871bf4161913f8dba1d1289ac695226a44f6842913ba27235fc0d68d26a27306940d48d50a26b44d47105137801210aa89ad1310912002c24c80df0d361a6434a8243191e32cc3188cc1092e423c31285a518b1002e14b8695057e43ac39e800b00ba01843668d351a921ccc850826b2267177c6a5513180ee01e46b0512b83f6014403e869b0cae19543298643013e44bc18b8107045607fc2078596801b0aac03e806502d21a5c00683af07660ed4196833721a2034c8958e071a7a38846b4829d034a01dc244805d21d6037c653512b9c4244ac6df512f80fa063486e512b84e6381a894c75b08a544663be8702801b05a40cd81bb036e06cc8868079053a00346de8d2d1aba36246e980e1092a4452680c07d02fa05fc04d804f1a0100360b4910d053a01e40d981b70376066c0068d951a7238d424a90e51945445602e9118a1cb017402080dd1baf01a405a90e50dc100360b482ab001a44340f7829d00f206cc0db81bb0336033c34d828700ca1a5c34a86530c9609cc6eb9115065a0eac12383b5057e171439e90a10d9a1ccc13585df1a96017449a4dd780fa1a5405280e11bae440c6d451239a7a394402e84950169445603e86951a7a01746eb91031c9544360d981b70376066c7018d611a6a38546c8829700ee017424a80e1016a1bd4366873d1c0e0a5c34b832d07560ed416286251c311c4e3ba87129baf0a7403c8695091e177c50b826b0e6a1b4437b80b501c2356c2888dae801b00dc010869b055601f414381690d321a5c34a823b047a0eac86a83b3076a027c04d80cf033606ec0db81b308d605f42348631001a375c69c8d2d1a4e352c6a882730bbe144450b4dd780ba24d42ef8dd71466180c5164dd78bbe123c34a910d04e635746e98dd70a22189462e510d9b2a35946518e3501ba4452006c00d1a69434634c86970176038c8684935853a01e47178dcd1b523a5413980e1092a43aa006cd911c06358470a8e1101c20a5c03b80f7092a144400641698d3605a449a8287075a438472c510183de01e424184791cfe3a7402683dd003143f62d0842ea1c31a5c1e1832d07550eb649a81690d360eb48708db5223a0a1a1d6c9351bb638040f6805f225201f4891869721fa38f41538e1d00f20a6488083ad07660ebc18f83c304621cac3bd90d70df2034c24480b4875b387414c807900be1a5c0dd8eab21b602d437c86d50e56432c18f83aca20343f471e911d1b6a037466243ad875a0eaa87ec93502d21a6c1598286a1930a4c02f8697016a43ac37c83b50daa0eac395831f046124d6894816904e21a5c1418e1d1c7a01e41488935033606ec0db81b31d56355c6da90db00ba038405a86f90daa1cac8648e0121d643ce86590e3876a0c7c1d550c9926a066c89481691c3a01e41418e3d052206ec75590db036e355c02e81b31b6a038405a86f50d9a1cf413882bf0d2e0ed486483aa926b44a40b482831c7a3874148807904e21a6434b8d85126a0aac1d983af065a0cdc1da83d71aae01740d28cc501be43ca49acd851c3a396449a8db5078a43bc6ab81a521f924d68948169050638f466280df1c3a38040f8805f21c605f46c28051224601f404e829100f209c434b893507560ed415f873d0d9a120c23c86cb0e6639fc74e826900860f740b58018a1db43b439350f38d2a43ac86d90f2a1c744a46c290e3063e331402d8169050638f470e8291221a1b3438187272196380419b8d572202443e0d2813ca21b438c8948169050638f466280df00b644346da8e1d052209c434b86570c961b8439e8069221e0afc01f83b51a4a0ebc0ab82ab0689438e8868db50d2e438c1d5510f80b6052c034803f1a494436662912902d244ac1558e01050638f434b893507560ed48874935a25205a41418e3d1c3a07c4148831f221a24d2896c77d0e4d44ae0df912902d2)) (q (ReplayFast.packedGroup 6 0x1ccc39a86cd0da21cf439490f3057d386634b836722d136ce34d86990ca6192c31885c722fe36ca36ac05f052e1a5c05a86f50df21b3436a873d0e56456489e90ca98a346148ba8169091e01ec72a829718a246246c88c9f00be067c05a86f90daa1cac37a86cd0dc201a40038e190b4e08ca8c4d17d0d2e0f148b45187833e06946ad5185a2ea05a40528e55001a34d42ef9180a3071cd489582c0a3031a6c34c86530c9618c42e38d5522ff18942d38c7aa2fb0034052915502d21a5470385df1ad24214728917b8a2230b28bac00d22ea37928bcc1a51abd45d60b4800d1caa0e148ba8d8d078a1a6c34c86530c9618c42e38dfd0c4a0ef48a2517582d2003472a80a51a620174247807b052e1a5c070819f016a1bd4366873d1bfa189416283b522d30d5c1d545b18d2e195c32581b322120d141d940a5814a00342d8916922ea37ca8bbc77f0ddd43a687482c0a2eb00340b48695214237c42d28dfca2e7036c8b8d10319b145a60b480a50b621a542d3916921423a628b4c1690b6a169c7465143863e432a894c6951abe35e42da90a11ae916c6052800d02d216c46af85b38b4e360a2d8c169225206dc052800d070a16cc2ef91431bf2459c6f885b10d7116ce0b480a5070a16cc35c80a502d244a42ef91438d361a6434a85110c0618c462e5129836e44c405281691caa0a5c00686970d2a377c6b0805f0b6a383c850916718a2384470a848f0352144405a86f50dee1be436686d10daa1cf43ad872b225208c489ec31f07560ed430182c4a2531a542da8e0f2142384424780170c0e115a86ac0e70a8b014404d40a5836e05a472a8297001a1a5405290a122ce15146ef8e151ac2384424a877380f6314402f81b722ce385434b81a90ee602d487586f9076a1b541d5872b063e08da3b9c1b722ce385428881a900f6017c3b980b518a3037c64f477384e201ec02f86970dee1be436886d50e1e1d6c395823704660c7c009801721aa0ecc0bb8451018605f423580890142336a2a2c1b7014a459c0b48e55052e00342a287730bbe44946af8c511bf1449603c805f03e24564135872921931dfc39a4c5182d2003472a80a5036e15143b985df0d2a194c3258511123b171c62b477380f206dc8b38695214235e46f98e95035207c424a90c901be32da2a2c07922ce1a54850829704e209cc13a87730c4a0ae415d85451af237cc74a81a900be456424a90f491e3450c39545458d2a123c2ef891d0a8a017c8b488f08a8b123c2ef891d00f244942a286d50e5645646fe454580fa1a5437c80b5035215040d185451aba31446ad8baf00a2039c0f1809a923b01e467a8dd31bf201f4028805f01ce027c8ac846b09061ca473c86d107ba44a23b9d167052e44f424785df0c221dcc36a872b123a37e48b6c05f22b1247634d86990c621a5448e8c5d22b245a62888d5ea27b09d4139827100f2459c34a90a1052e33bc6f98dcd1d2a017c8ac8051092a1ca439586d10daa1c3c37c87730c22098489e5167894a02b289ec07d0d2a42846bc829701ce126404d80ad02fa3a5424a81a9016a05d407080f31b5244bc68d512580f233646678cf522ce4562642c19d030202d40468a2f8dea1df4376474f8d2e17f45bb40a5801a44f40b48e55052e45a40528cdb1bbe383c06d8493193e00f48b5806d04661b8400b86cd0e9e10aa052d169224a44c4006864b0ca6173c0b48e55052e1a54052916d00fe125c23284b5190a09d451685fd145d321689e8cd919d632148ac849322d545a6006864b0ca6173c72a8169226245a48b69103892e440a8b6c2970d2a45bc8b680e101be324c6478cb7211e177c62b516f891e124c741516da27a1a5c34a916d1be235d474191590bbe1cac5bb8c570daa05c48b1516da2da4564397916b0dba32dc3ab90d0a2db1a5c34a8d5f1be6177c1ef8b7718ae10ac0b886df8eb202d436f86fea2d71c9c39786cd0dba1b843ab9136a2d3003403e913d02d2395414b8ddf1c1e327c24980df01ce45a406891031c220f7c215874f0eae1b3436e86e10e5e01b40038232a2d306dc6b0913100c61a5c1d980d3063e126c11b8e1522cf1cac0d491658daa458e37c80b4a2c302d437a86f90d9a1b543708753226f44dc036515f8ef61d4a8aec72f0ece1d5a89ec05f00c237c2877cdaf21de3942052c0e1014a0a5c89e91591b1a43bc6f2515983e208ca89ec0e10156029439786dd0eae10b46d290ef1c8d39560068e5522b244f28adc49b0159456665180dd1b2a43bc12b510380fa1a54881513d9caa029c0b4800d1bc60a8402f8d391c0607c465180dd1b2a44f46b29157846203dc89ad1350e59455634c86970cae192c1a283d7075543461ef842e9cab05a48a9800d1bc60a8402f8e550336359403b80b50df21b543958e390b4e08cc0f88e029cab00346f1816922aa380c72a80d103e20a8402f91591aca454c150805f0e561b5437c80b5035202b471a4e55801a378c0b48e551c0607c403e915522a60a8402f86970d2a194c32583af07660d4418f90d721a208c4069872b1aca1b5437c80b5035238d425284a10b9e38ac71785b50bbe2ddc0b88c56a2ab01dc6b2513d8d2e0c7c8aa83aa9cab05a48a9800d1bc60a8402f869719be01d47018e5522ae456c89e80b50766034434a8d650352154c71a515b83e20a8402f86f90daa) (q (ReplayFast.packedGroup 6 0x468e02d80dd033e071c09e91470e35468603e80e5050615128cfd11d1ac9466e39d80190ece1b6a8c7c62f0c39463634b83c30755449637e80b4a1870bac1854bc1978239c26aec4691cc52f063128e6c94af092c72049db876a1a5c5e0919a85631a5c861425ba31a0ac412d89db14ae357a4edcd6d0d321a5c6ae912513b60e2c4f4835107a1449634d91249abb35b434d8d5d224b0a1c1258d68a1872f045a24d5d8d2e467c4ed4a578562463434c822d05e646346b6869714ae2d141c7918f159d295e8c68d6d0cae192c5e08a2d86ae0d021d6c05f21963582158c25b05621a5c1d683ab144f0f0c6b443ad84b60ac48c586430c961a6451382d307860b7c5198d61075a090c3468d83145a175451a43ad9abe0a6489285a10c0618641d64a2784b60ac48c586570c961a5c1d781b7144e38641a24a278d2e462c1d781bb1afe06dc693819b223a356c12490c31aba323c0b48d612262125414e90e485630ac46b6838b056235b451382d317820b1c16b86570c964684121834114ae360a8d0c61921e63612513cd6d0562190c32b86530c961a6c1c5839513d2274416f835114660d0412482431b06166451685d1144d467e1ca89d097830e541c58ae094af194c321824f0d3616648cf824d0c9627a45dd82d7058e2f1c2e88a571781467e169836905be28cc51385d714690ac634b89db05ae0b4c5be8b45231a0ac252bc5c70b96129c30e42b18c86194c34d86971ada0e3c5678d69049e0d646c1859916fe175c5b9425ba31a0ac412d86430cae194c34d86971ada35a41278d5d0b322dcc1058a57213e0d345a2919b871e2b3a426c38f07750ac66b48d65056235741398d608563096c8c68d6d1aca466c1258c8f01be357c0688d6d1aca0a5434b884d1092358415881f10e7f09bc39b87350ef61dfc395873f219645641c785a1233b0b143118616a3370a5434b825b109a21246b082731aba323c12580df1abe360c0f8826f0e6e1cd43bd877f0e561cfc8659159071e16842d382c51b0a188c30c51999c82092c1268dc304e638928cbcc511cc54656731848f1ce1463670c8d6885e70d9c1e8425b85e63584138825b072a0e2c8c68d690496093c6478d5f1aca016c06f90cb04ea1cbc667876700fa014437480e7013e120c8c9cd712323010c036518d9aba35a432186530d3616648c88ae1164a082c8c6519186a20d34533820b1775463e1ab8d6885e70de41bd82f305e20bac12d8c8f1ada016c03c86972316463c1d780cf033606dc0dd81b31a4e35fc6ad80dd027a1c0c383877d0eea1b8437d80b5092212347468d78a31f35a48c6c35106ba29128c5c2af23130a9c00546d18da20f5a8c3c2f1072a0de2897c0e3225d1c06380877f0dc546161758378a30335842ef8d78a2ff131c31f5089a112323a860ce192182453a8bec6530c9645e62e58620a2eb1274069517385220a4c6ef514f8566095a860c2b300160abc34c869721860f5c0d983b30486430430c414380ba38548a781ad0285430e34b83ab0486430a8b8c05d00e2327a1e2c491091a0f128b4c697036e0cbc1d950dd8176030486e46d18d2e1b428a2c2eb061145068c38d27033a34aa399c77d0e653a36628803d00d1395634a8e112142383a6fec69508ca3144235803d011936ce02f90cb046e16d47074c7b8ef61caa36ec71b0dab1dec37246cd80ee357a2d9c695091e124c1e2cdf3214237c2052c05d2281002e00681690d2e1a5472a8297014a16cc36a8df31a6245cc850805d1be2124c6ef807900160eac18f8d5f034a03dc8a0400b8daa00342d98df302d2395405286dd1bbe01e434a90a11be2124c32586530b9e45cc69886cd0d361a6434b83b5078a36340cf800b0c6237f413086250b4a2de236ec695214237c42498d310d2e195c325834507560ed48bc8ddf126a45c236ac0a502d2395414b800d0d2e1a5432b864b00be38641a29155075616c406180d10daa428423483d918f6352469a84930b6a456439786dd0eae10aa63dc69521420ed47038e471ad2124c0d289352206338a36ace190b66392a368c3af06a20eca366c0a502d2395400686cd230234c2366c00d1caa16cc32581690d2a194c8a290a10b9e1b4434d86990c621b32368c00d0c96194c34a81691caa16cc34b86d507560c7c6d9805d228a42842e78079052e07c486587290da21cd4135869b0d3218c4879917f05723a342da8c7aa28b1a6c34c86530c9637cc31885c722fe3a6236ac6d50b6600346d9c1690d2a194c3258e112142173c6d98ddea27b033c1d94db38d2a428470785b518891b562d986d51c96003405286d522aa16c406883b502d2395434a90a12206421489d8db318a23a2424a89349b67124c49a8ce28dab01e42d980a51caa00340b4869b0d321a54329864b078a18c42e386cd230245fc6d9819f1d32038436a90a109263a32628c69500fe4284232847919d51b3634a8df31bfa42843128df10b4a31ea2d9ce55001a05a48ba917d18a2177c2d980e10d9a0f146d946cd8b6645d462881f102d2177c02f807b1caa0a5c34d86990d2e0eac18f90cb0e521b4439a826b056e0aec3188bc68b6705a462885df230a45f48ba848f00f6395414b800d0daa067c0d286cd1b660f1434d86990ca6192c31885c721e60ae42d98c7aa1e72f0430191448d9b07c402f869704d6) (ReplayFast.packedGroup 6 0x48166b6920700b61a54150920504661cbc3b38757241a398c2888baf126b177c70545459ada01dc903819b0176030402d81d10796470406f829323e239c424a90eb04e2382c49a827319ca15146e151f18526033c06686210c3a16843118233222742741624dbf819a04ec11a83b9064616c46ad911323e2033c066805b1b320f0c6ca80df1b7e36d4310861d0b42188c16287410ef61cac8ac8d909b7f17e400543b9846a04ec0668dbf24160ee46b685b11ab5482e0da81bb1b390ee6066813b046a36fc8e483b50646444c900920700b6482c119872f0ece1d5c9068e63091a0ee2906c0cf01821a5485084691cc20f64248842ea417033c06685a10c4239c4902c5a71cd90ee603b819b00b61bf405a80df0771455e903819b00b6455c900c2991c15444e19182350276033434b85b107560c7c88991f185323642889c05b0336444a8e4ce690b6236ba6dfc3230276195c3258385069236fa8dac19b019e033434a91b5046e1cbc3b386fd016a11343048e951d5642848be51b5819e03342d086070c423aaa8c6c3731c294556192829f0336016c0da9113a22646aa8a5c27104d1444e38387750e5a452a87fcd7f036a356a6dfc32507161c0e34b8ac4864708d409d80cd0cae192c34b8d5f1b1a16c41a48de90646377c1b986f3871e2b12366c38f23910c8e1918dde8b671a5434b8ad9072a2cf2191c2351b1a033409d85b11bd2357c34b83731676033409d82351b1a16c46f4829b019e0c8c700861d0c4606d46fc83c503a216cc6f183cb1bc916ce6af8077033602ec060805b01be0b0c138827504e633642a28db6864708d46c681b51bf2033409d85b10d6637a211ac5b3064608d437986cd063e46346f246cd8de616cc1918235037637e41e286cd1abe03740cd80cf019a016c8d587070eea1bec05a8ddf053a463c70046f3864606fc09d8e1922a908d634c8697046a0c7c1d581bf0de638641eb46f3846a0c7c0dd80dd0336016c8c68d691ca203dc3798dbf1a0a1b843be8703027d1bce6b4807701ba066c06780c100b646d470381c721fe0a6438e80b50eea123424886f31bfa392a682c05b23f10c8e2d980dd0336016c1918d0523ea444c6b68e2501ee46ac8d1870302fa06043be8ce50dc201ac8d080411b85444e0cd83231a0a03748e64d05864616cc0cd805b1abe37a48d587050ef61d1c6ef829b14970dcc1cc4323837e04ec0de85b30336016c8f88d5f1bd201dc07b8323240a3364900817d02fe341486e82711bbe0a6c1b98a4b234236dc0f7826922261cda525cd5f1bd2377c1b98d051bca1a6434d869707aa0a1c189830b1495482636a8740a403357c06e819b240148166af80dd03360604900d1f706e6377a8fbc0f700ee1c640ba51f181ba066c02d83251ada03dc8f8817d2402071a8f8c325240916ce34b83b50b660c7c1d591f1064a47dc902d2071ada03dc03b81bf027606f406e80cf0182016c34a920900d61b843be86cb00320f6423485491cc6155490252098176030401d803d008633949018e5ca40b35b403b80dd0336016c03586e10dca1df43bd86cb0e3600640e483dd240a3972903c1f11c15481605d80c102fe06046888ce5009e480e241809ca3ef1a5c18f83ab064a35b407b80dd0336016c0be91f703924806889871aa3ef06fc34b831f075604ec0de869523ed47fe06e91fd80b601c238cc6950e1e1dfc38c91fb839247de2aa8548a3e30ed434b85b3063e0eac1c78de88b67037409d819b00b647c411a8d5f00ee46ac38187070efa1dd437086fb0b6602d48fb8db723f3010403451f781ba016c034803d19b246848b98de28b67033c06686950cae194c32585b3078a38046fc862103760d246f491c913b611346f990a10b9547d606e829321ed47ce3108e3ca3e347c411ac05b033647cc8d587030efa1b8438387750e5a03740cd80cf019a016c87b806905320a8400382350b42188470e51f381ba066c87b82991ac147c634e81bf032a05f406e813b0336016c6af807701ee46ac38387050eea1dec37d871102ea05dc8f891031be547c603b819b0cae192c2888df903760d246f489db0712113405a51efa20638428f6d18f1c0547ae02d8dd6a3d30a6c1488e24a3cf033c066848b091e3a2475591e58b8218828f1ceab23c3177c74a51df80b646421e2c695078947761518e1ca3b71a6434d86230c6217047078e2b1b4a398414d80df23b30edc16251d7819e030402d86951b9a42842348dc923ab0f6421450fd819e033406380c10d2a398c85084691cc200dc1ec90fd048d474e8728db89cb3376c1258e58a3a3033c066805b0c4217042d091371a91473e8658d34a39b0a7c87b514ba196364287bc05b22961d9c39782310026001c87b514b80b61ba4384914aa397125486d48f191e208da8e4c6950d2e0e2c56351c79b5242846d251c5a31e355a8e1c695091a12446a590a11a91470671283251a71451e8a38710a37f276c5a246d9803202d436c86ce8e771d9c39d51bd9b0a0dcc70e51bb88d238ba3acc74b0eb11c563b38714945f28bc05a51b98dee02d208ac03f00b603740bf806b0e0204528dbce0306e638928dac17d0302468467151b38dba071a8d8c37302e946be02d80d7011601ac8d6c6d50de146ae07b813ca3530dcc1344c5398a6112c5f451a780f209a28d2c38b0775)))) (q (q (ReplayFast.packedGroup 6 0x123c2499196a2df44c40cd805b21d101c634c869b00e218c2889d16f1d22122c74e43239cd206e46a04071864608d4898819b00b601c4889829104ea47040dd8cf523fa440c3708e950efa479c8e1c6f5016947068fe8071222609d41488235019e03343108623037e44c40cd805b0dc21b943be877b0dea1d0405a91db23b2122c6729171a206398a889c3230c4638540dd81b921ce382c69a91d9241245c2860c00700d901c631190c121ce016c160874500e21d9c37449d7876e0dcc4eb4323846a033c06680c10d2a0c8c24a848d0922436c31085c11c333a0c52bc4b508c90c8e31186990d3618c411a91310336016c19190e7016a386437a877d0e7a476452b50e7a3d20a547054e19816a43a437a877d0e7a476470582731b850c8e70c83228797439c05a4323836e06fc34c869707ae0eac18f83230522381a191c2352262066c02d80b50dea1be43be877b0dc21d4c38291d1235635a211ac19b019e033402d8323046a06dc0d883cb0c3a188c88991c11abe36346f48df9078a01dc06e80b50dea1df439e91c323b2378a8e1c0cf019a463c1e551c1879608d40d8832300b647048e18daf01ba36fc71a83b723e207c470a51c3a226033c06683cb0c42168411a81b10336016c8e18d5b01ba45348988d6103e20eb28a6c695091a12448a651c3a226033c06683cb0c42168430e82350362066c02d869500ee470c8e291cf075a123424891c6a39f037c3178d94a38b07c46c851c380ee470488980cf019a0f2c31085a10c3a066c02d86950ca6192c06e85cb084e42848e1800703e239542468dd6a387188c1d68233091a1c9c3be862f0e7a476471750e7a1ce0b128e0d113019e03341e586210b4208d40d881b70646066c02d8d6d1b3a481c734807701ba0eb48aac695091a12447319151a1423982889c235036e444c14f9200a22708d40db8de90536377a1e5c235036e0f2c381c70305420a8c6f447039c020a7c73843cb879608d40d881b706461c0c7008db51ce23aac70e8d8500ee066c02d90db016a1bdc3bf87350e1e033c05d80c10d2a0dcc0f8826904e2437c0ba8179000a144474e846508d63214746d10319f51c0e1e58235036e0c8c34a87031bf239a46bf8e1506e63a34247849321eb454474a4e8d9c2a07c46bf80770336033c060805b0d2a02d437b86f90efe1dec39a875304de177c74a90a108d23a241ec87469bfb14447174703892a0f2c0cd80cf0182016c34a870304b644c46b09181016a177c85084690df244a46ba83d91bdb1dec6aac75308551c0e3818235036e276e3598e0a8e0712541e5819b00b601dc05a86f90ef61cac3a986f70efe1d6c37a877d0dda08d40d881b7019e030434a870321421194234846b07b20f9c88189db1bda355467581811bf937b603b8ded19b2010c0c0808c9aab016c698c5b522b1276e02d8d8d1b4a1d1e2da842a8e0701dc24a86950d2e1acc73185110bff177c5b4845706ea0ee635683b886430c8431f43998d2a1a5c1cc8d9c8a8b177c5b443cb846a06c40db83230d2a1a5c06e80d71ab636746d78db519a6440c6c883999b520dcc2ef851116d108d611a83991a690eb687a8232873308d41918d51238634c41cc8d2700ee066c06780cd00b60a641d68d570c4218742d082330e5e1d9c37e80b501be18bc69c43ad846a34c414c83231aa2470c69380770336033402d86950d2e0eb46a585110bbe2da435686b306ea35042d88d2b01ba02d437b877f0eb6115c1dcc3e107c618fa1d6c3991a4e01dc0cd80cf0182016c34a90a108d235241ec83e70b6a3514021842b0ea21d4c3bf877b0d9e1be400c80b501e6037467e8d2b02ae34f2191c235037234c40dd8d41036a34ac32b864b0692033c0668323076e276c3668d39238a0e646938077053e03740cd80cf00b60eb439787670dfa1ba405a844d09263a346a543ad853e08cc2d38d54864708d40dc8d310732349c03b81bb1a820a7c0da8d2b01ba066c06780cd00b61a5419182330b4218846ab85b51a9242846a5848f016a1bdc3bf87351a6a0dcc2ef826e873307c469a432380b608d40dc81bb1a82349c69881b51a5603741918077053e195c32583490336033c06686990e5e1c9c3b3877d0dfa1cf41cc91c107aa0b1415886230bfe18746ab4399837208d40da8d2b01ba349c03b8d310376350414f819b00b61cbc3b386fd016a1cac3bd8737019e033469a81f106e609bc30491c486470a7c0cd91cf0e561dec3a3839906e634d211ac6570c9604ec11a8323077215141c2832506920eb48899155064a04ec1e580f7064a0a7c06780cd00b61c0c1b991c9046e168431091cd8d6638728e4c19b226946d619291cca2af1a542478493238d0f2e1c28697037a394471a83cb231a2b02889c23506460ee42a283250276195c325838506920eb402d80df2226455c8aac32522aa0eb28abc077053e1a5434b8e1506e62b1c8da8acea227016c14f832501be43fc38186b3237943fe06780cd0c4218742d086231c83444c11b43ad853e033c06690ff075a1c9c3be873d0d66361430e86231b7e359406f82c49b7f033c066918e8a8b36fc6b682351b3a0c8c903813b019a482c8e483b900b6455c7208545240a39c490691c101be47c2906c0cf019a187431086950ca6192c34b85cb2142398c2888b3d175e0b5c4f182611c15) (ReplayFast.packedGroup 6 0x34e40cd805b1c1a02d437b877f0e1e031c060803901de05ec8b08a571a4e096c1b9819b226234e402d8e0d016a1bdc3bf870f018e10ac060803901de05d40be916f0eb61cd48dd8e9519ea0f7c8de442b94ae349c12d91311a72066c02d8e0d016a1bdc3bf87350e1e109c329865500460f641fb90fd06e646048dd842b036206d46a88e9501ee177c0fb817a88570dcc898819b00b602d437b877f0e6a1a5434b8ce3037210ac74a4ce386e644c40cd805b016a1bdc3bf8735070a1a5434b81bd19c610ac6a54ce386e644c40cd805b016a1bdc3bf875b0e6a1c3c07b817502fa45bc6718cd31b5246f62ef826d0112114a671c071046a066c67151bb86e601c411a819b1d5606d40dc8db51aae338c8fb817d22dd46061b986950d2e1acc74e851116ad096e12d91811b0946666778cfb0a22465e2ef8456a2df02ec0609202a2c314448abc6b31d3943f632984271a4e19541fb8023226234e40cd805b14ae383405a86f90ef61c1437a877d0e2e02ec0608e1d178e364486d8483013a05f4875c6ad1c7335840cd805b1c71436e6c88d610336016c66d81810d66385471cc1b91a6a46ac8fb8387038d383614d91dc9a4f34e452b91310336033c060805b0d2a119423b910308d6349c70e8e0d054638666df80b49a4f34e452b91310336016c14d80b51a4e36fc3598e7e9b7f1bd43be86e123bd349e8988d390336016c14d80b50dea1df43708d27036a35768c88e789a4f44c469c819b00b60a6c05a86f50efa1b8469391911b41349e14d8d392262016c69381b91afe39e46df8cf49a4f0a6c1c28d392262016c0de8d5d1a8a332c6938dbf808632126aec235226234e40cd805b053602d437a877d0dc201c48c98ce386e647dc0c0824d19c534e652b84270336124c24891131b0a38740b48eab220639c40da81b919f60dcc6da8d57030247da52bcdbf00e11b7e2348e108d5f482c73481b31b5d113e8708e5083f3438469e4071846a066c06780cd00b601c46b281f91c4a06dc0dd800d1a7238d431091e501ee16847158491027e426c21641f9846a01c406780cd01821a540fc91531c7a18748f28e2b0916295c71741f9846a01c4701829b1aca0dcc898819b019e033402d86950d2e02d437b877f0e6a07e471590a11c5e479471e842b8bbe2da40fbc26f0d5e144c0fb43e185360dcc00a801702f6113c13741f9a26201c4701829b0336016c05a86f90ef61d4c06780c10d2a38e40fc842b07b20f7c8dd41f9819e03342d085a523e501c611a91310336033c06681f90c4218742d085c10c460f8414a8071036206d436f83e322620a540cd805b016a1bdc3bf870f019e35d47448e0f1a920dcc07b817b21d2144413a8c511d051b7e06780c10d2a1b7c744848d1c311b7e06780c10d2a12442458a571d2901c61f08295019e03340fc861d046a18842e085a100e244c40cd80c10d2a36941f1848b14ae36a21f1c05b22c10f860fc8235019e033431085c10b4201c4898819b00b6482c1f18d911b4a36bc14883e087c701c490581f9046a033c06686210b821684898819b00b606cc8738e611cd20f8624886df085907e603882352262066c02d800d21ce0f840fc8235001a439c03891310336016c34c86971aba2f0405a83e30df2356c6c883d50ef60dcc5a287530bbe43aa5e0c48f17810f8e0da8071046a003487381f91aba44c40cd805b016a1bd43be873d0d663854728824b07c6374a6aec2352262066c02d8db51c3a06d475590db016a1bd43be873d1cb20f8e13982be83f308d400690e700e244c40cd80cf0182016c34a83e303f236146da91bd036206d46ab8eab01ee436c05a86f70df21dfc3bd870f0ea605ec2888e9d214211a48ea8e9083f3016c11a8071001a439c1f19131033607e46ae85df178202d437c877b0ea643ae5e080cf0182016c34a86b30c0e43f40da8da9214211a48758da4a1fb033c060805b0d2a3a5485084691d1243ae1ec842a97831a548ab8495178107e6898825b03f235766c88bc7836a1ab63598e1483f3066c34a83730d5e1acc0fc86ad0e6a1dfc37b80b522ae2f0624981b521e92d1e8508e948d5b1a6434d869704da0ae43188b7c83f31a5434b8b69091e144c05a86f70efe1cd413781f783f207dc31f43e3a262066c1f0d20b1b3a35b47388e0b1cd206c48aa8d41016a03dc37b877f0e1e1d6c30285df0a22115c1f0817b07c61ab41ba863e8c0b066c8aa80b50df21dec3a990fd063e0292161ce0b2262033c060805b0d2a01040f7801904d60f642ef8d5c80e308d406780cd00e2187400682c30c0a0edc5e0460580e208d406780cd0c3a003434c81bf07aa0b0c5a390e72262066c02d86950d361a5c5e386051b0a38748de89d7167a2d1414490eb089a440c74e4605a262066c02d8604978f44c40cd805b1ce2181630290ea968f033c066861d17820ae406780cd0c3a08d434b8b47168a0ac48de824321e52d1e06780cd0c3a08d42fe8e1d04e63962161c699037e08d406780cd00e2187400683d50d2a1a5c161916f17622d1c5e382611c3a358470586b302e605bc1ca8e150372468c69a516f876e466470542c3846a033c06680710c3a00348738699037e0f540cd805b0d3a1a6c16183b722de35b40408181032a0a2449d42c3a2621a5c1618b47178e18248de8e70a2df033c1db8e7122de)) (q (ReplayFast.packedGroup 6 0x47947064bc182da10ac0dc81bb02d608d4898819b019e033402d8695016a1bdc3bf870f0e6a114c85091e50dca2f040ba801301ee09bc8998d56978310ac0b686e50dea1df438b81bb03361a541b991fb1b391b9637c877b0e0a1bd43be87170376382c71c8d9088a735247078e6101ee46c20b6c45314ae05b4136cbc11b6905b60b58605016605bc0be80712262033c05d805b02fe06040b6848f18a2346c67791a121ba3734138804103de01ae13487370ef61b94035416d830202cc0b6816f0d2e0c8c86f8cfb089a11141388283169a09b46ed91010e6e1dec36946059caa123c70e4453885606e40dd860508a62f1e70690e288a710ac0dd81b90c0a05bc0be816b00e244c40cd80bb0182016c34a80b50dee1be43bf877b0e1e1cd43ad87050e0e338c8508bc71b6a482c6d483e10bbe114c136846b011209c40508cd2978f05b40b7817d037201c4898819b02fe06045e38cfd199646846804ce382fa36940bf81811a2e33ac8d090dd19c63722383d1310336016c05a86f90ef61c1437a877d0e2e01c47058d911a6a387486d91a123a518160be816b00e208d4898819b019e03348f28da51a92383c7308181053633ac8d090e51b9110ae0b58071046a44c40cd805b0d2e07e468f842b037a18140b4829d016a1bd437c877d0ef61c5c38287071a5a35446df8dae9a5b08d40b581f9085606f43028169053a01c468f913103361a542888d2d214244546a54d2d82d644c40cd91151a911c1e11a913100e205ac68f819b00b607e421581bd0c0a05a414e80b50dee1dfc39a869502fa05bc69687071d1134b60b7817d046a44c4038816b1a3e066c02d81f9085606f43028169053a02d437c877b0e0a1d4c37b877f0e6a1a542888d2d214236a40bf81811a3633bc8d090dd04e23862696c16d03362f1c6a4460580e208d40de90e102d6033c06691e51c8d10ae11a807102d6347c0fc91310336016c34a81b705860dcc14d80b50c0a1bdc3bf870f0e6a295c0ba801304de10ac7448eab21424782215c16b0855347e06780cd0d2a463c8e58e8923ce2d1a302c17d02d607e40db82c305360dcc898819b00b61a5405a86f70efe1cd452b86051d123aac383cdaf214205fc0c08e951a3e33d42ef90dd04e209b2302c2c30857144435983238d2a4362161c6951cc239a485085111cc507e672a85111c2905ae898819b00b6295c69c816b1b0a3584696829d016905ae2158a570d2a1a5c0fc816b05862da419181bb1c1639c430286af8bbe398a191c69503f205ac34b82c316d20c8c52b84270ca6192c0de81690c0e17145b342c383f205ac191842b03360b0c35781bb241647dc6a046af83f20c8c69c8a572262066c02d81bd02d21abc05a829d0e0e03dc69a46af858607e46a242c383f20c8c69c8a5702da0b0c0dd87071a7907e62158a570d2a06fc0d986af1c1639c43028e630bbe45ea0b5c16b064610ac69c8a572262066c02d90c103f202d48758695037a370c0b441f9864610ac03882352262066c37b877f0e1e05dc07b81f91a8143060b58323085634e452b91310336016c0b990c1016a1c1c875c1bb21c7382c14e8e708e0f066c06780c100b61a540de8169053a34d470a8511178e384438384690eea0f643aa8428a18310ac0cd86950dea1df438b8d4523f6482a6a2c6f90ef61c1437a877d0e2e0c8c03882350336016c34b81bd21c236646a28dbf838e438c8d54d458646033c06086951aa214446a584691b7e0f9c6a24323885634e452b91310336016c09d81b70646382c738829d016a1bdc3bf875b0c0a44347314605a26234e40cd805b0856295c7388e0b053a02d406780c10d2a11a46df83e71cb905ae2158a57046a44c402d869502de05ac86081bf036206cc3578d411c1639c414e8c2d0bbe1812860ca57058605a434a8d3d1b87182c6164d3d858606dc038823521c234e4898819b00b602d437c877b0e0a2f1c69e42c382fa10ac69c8a5700e244c40cd805b1c1639c46ce829d02fe060405a8d1119ca1bdc8d090dd0efe370c13886cf0e6a0b0a70cd13104d209b40f78ddb0bbe475a6dcc6ad1c3934b652b80cf01821a5412d84691b7e0f9c6b84d2788d61192680cd35199634b486e8ce383de452a5e3c05b027d10ae8988d390336016c52b8e0d016a1be43bd87050dea1df438b842b1c3a2f1c6c890db21d61bd43be86e100e2016c0be91a123f236e2215ca571a4e096c8988d390336016c70680b50dee1dfc39a837319c609a4138842a99c7295c8988d390336016c7068cd7816a1bd43be86e1218110ae2158a571a4e096c1b98235226234e40cd805b14ae383405a86f70efe1c3c37a877d0dc201c405d824900da001401e804102ea36246808cd68cab016c70c442b94ae349c12d8373226234e40cd805b1c1a02d437c877b0ea61bdc3bf875b0e6a1c3c05d80c1036206d421586551cf235447558e9507ba03dc2ef817504da114c0be827108d602240508cf48cab016c3598e7f1d3a0f74214442b836a06c452b8d2704b60dcc8988d390336016c70680b50dee1dfc38786cf085600ec02b805900a619543598e9d1aae376c1ef80f703de006232acd511a3e33d407b818302e910ae0da8a571a4e096c1b991311a72066c02d8e0d016a1bdc3bf8735085607ac137918123c510ae0da8a571a4e096c1b9842b2262) (q (ReplayFast.packedGroup 6 0xa441da82c50e821d143bd87670e561bf48ac80b51be612448f28e8282e71a540b941f98a2200940388695093a187431085a103f205c40b9c07f08d200ac0b5417180e2127430e862f02e205cc069806500ce45f20b9ce2f0d361a5c0b941f98a2206a403b8e5508a60dd424880d7052a0f8a0b9c07d19de0a2413a87c282e338bc70883850d321a6c34b80eb01ce36a41ea8cef051209d44eb416b8d2a01fc0fc8464804b05bc0b98235004a05ac157918d1cd105ae6a880710d2e463473483b3075e0c7c1da91a31b5e4424728402582de05c403b805b004a05ac14782a9055e1b9470591551c4a035c01e8275145e022a0b5c49d00e21a5430e816b00fe119423484bb04c700ac069416b893a18842d0861d0c5e0094288823502e605bc0b8807700e21a5c5e08e631c5e0ecc1d780df063e0ed48d18da90b6247947088e83052212441f140258a221a541b9816b004a00ac06586de846b08d48c68e69055e45a4728423580c601c402d86950d2e14440b5823505860abc1d983af063e0cdc1da849d0732187431090a10c4618bc2d08df31c5e037c1498e40846b018c0b5851102e605bc0b8807700e2016c34a8427092208d424e83990dca398c06b803d00fe1194234846b07b2023437886ef0ef61dfc36986f70032098c05a4399893a194c3258697055e0ecc31083370b9508d603180710d2a12747088e0b00fe1194157861d03f312ec069416b86e605ac0fc416d8b420eb20b5c3730a2205bc0b8807700e2016c34a849102d603ac24e8e1108a601fc23280d7007a034c235808d051e28ba0b5c4910a2201dc02d8695093a38446c8845300fe119406e803d08d63214147829523d901c606680cf00e2037c06b816b1aca333c881918f04b505ae1cc86970d2a2d5c21580cd019e08d403880df02da0ee41cc80d718a205ac0d9869506e61814738442b819a033c11a807101be05b41dc816b036a06cc37f43b98c3a47943178e2a873301c406b80cf02da31440b581b50366037c06682c3073210ac68b816d02d606d406680cf00e2037c06b8399085607e40d982c306e6177c8414399873218720b6c16b036a06cc03880d70d2a1a5c1dc816d0dfe1abc1b98b568d5f1a547388ce5220618163578c2c82db0ee40b581b5036601c406b80df0dca1c64302851102da38d238cce8d0d661c1e8818cf48c0b345c74e416d846a01c406b816b036a114c0d986e506e606c430280f7077202a489883df0a223aac2ef816d0492374a372ce6919ca14448b846059782440c66544539c2a336c28891ee877305ac0d9807101be033c06686950d2e18741dc862f236e2d5a1dcc07101be033c066861d02d606d406b83998c5e337c71a91031bf90dd63178e0282d701c406f80dd046a36540b590e11b3105ae03880dd01ae334c8818da91b2205ac6da85df0d2a1a5c6ce837506e60f745b48da10892120c5a6437580e2037406b8cd3220636a411a8d9102d636d42ef80df1b2a02a48988d9d07320dcc6d781b91a5603dc0b682491b1105b602d804103de466c137416b80e2037406780cd239e1872038c235019e033434a816b00e235d485091e504b501c60b58071046a44c40cd80cf019a016c0b68453036206cc0da8cfd1a3e02d437b877f0e1e1cd43ad86e523ca1a5437290a10dfe181469c80f702f60dcc1ba8e691cc60ee48cb46059aae181473846e59a92383c730860581ee0dcc0bd445382da05ac11a91310336033c066805b0d2a1a5c68881bb037233f452b870708a6428430286e50e1e1dfc37b80b50e3246541b98b6923ee18246da46e582ee05e407b83731a81181606680cf046a05ac0dd8cfd2262066c02d86050dca02d2383ca571a2206e40dd816d02d608d4898819b019e016c34a869702fa1c1c6718d1b21421c648ca80f706e62da40bd86090e2236d4191877b0302111c3698cfb1696440472c4d1b9b4a444c0c08c5099c705f43838a57019a033c11a816b1a2206ec67e81b902da01c4898819b0176016c34a80b50dea1bdc3be877f0dc21c3c39a875b1a36338c8508d3901ee05ec1b98e631a7a465a69ccd411a960f848cb4ce39cc20dcc671470794ae0334067823502d634440dd8cfd037218143834d11846a344452b80cd019e05ac67e8169053a01c48708e069a23295c11a807102d6347c0b691310336016c05a8d1121c205a469c8e070d2a4284898819b00b602d437b877f0eb61bd43be86e102da35148cb8e4a9a8b016c69ec00900d934e60b58e469a231bdc3bf875b0e6a1c3c898819b0d2a34440bc8177002a1bfc1b98e611ce242848cb8e629a23066c05d80c10d2a05f437f8d1b1a7239846ce90a102fe06047318d1119ca177c027845508d6027269cc6950d2e0dcc6718b69214234b635991e09a3736d473890df06e609c40bd801304d11bfe6dc8e0a84db1bfc05a416d82d601c411a91310336033c066805b0d2a05b40d981b5058633f40fc8d1f016a1bdc3bf873514ae09b4850842b1a02345e3598e949a030dcc0fbc5df03ed2f066a885111a9510ae7558511064509b61268e4682db05ac11a819b019e033434a842b037606e40b68cfd1782340422990a123ca46541b9871923ee09b238ccd57091e352a229c1b9037605ac898819b1b4a1c642294d019c1e47943024cfd99fa0a6c14e8e6123ca39c267ece0b1c1e) (ReplayFast.packedGroup 6 0x1ab41b98d2d16d10c8e0d3807700b602d437b877f0eb61cd4387800d0d2a1a5c70e832301da0dcc0f883e108a221040bc826908d602240be8271014233ea2d7c00d0d2a194c32586970b9e334c68b86f70efe1c3c0d3800d00ee1a5434b8eab1c3a0dcc0bd8b670d6203ec07c85af0c7d346e154918e9a2312743818d110932334a688c6530c96109c2e78cdf001a1a5434b8d111a2f16d45b383730d5934460d3807700b602d437b877f0e1e003434a86971d56387424b915706e62da40bd85e10d6203ec07c863e9a031d4467ec77f0eb5119603f846499eb442c0bd4ce380b602d437a877d0dc201b400383ac99bf37e43598e0099a73a243598e90999f05441a04ccb86ea3802368c6df055e01c434b83af0d2a1a6484286d096f31a545bc4c858ca6192c14791788ea702d437a86f90efa1dec37087531a7a10a25bcd0851b392dde34b819d2282367419b83b296bf1a548424b578d2a11a603f8468969b435c069474f8c46180c34b874f16f1295e1928a2f8bbe2b3a4ebc065054a034a425c6951b791d1e34a90851b211c66329864b0e3107de39a81f68e8b0ab48f2473f876e2d120b6c05b02d900960d38077004907de1b9829b00ee07da38cc2a922f11c1e03f8695094201c42a786fd89661192006c00d0dcb01c48ad46af8936154a229c32521ed0c862458e1083f30a5414f8de280d71a5403884a90aa5009607b83250149003634a802500d607e48508e890642114c2278e69001a44e40ce90ee801b3aac006829d092601dc02d81f10b6a0eb2227c45300ee069c227445381ae1c1a227ceab053a1a548508e89092601fc02d80b50dea1df4376844f1c6a440c24b86ef19e9113e34a90a11d563a24249829d00b602d437a877d0dc21be43bd87530d5e3aac744849300b637e42da9136864301ac70a41f9804a01ac755807700e2194c32586971d2a07e406a80dd01be035c6d78e3519ea447403e8e691c2a177c1b9884b06420a9406984991d12171475385a516ed0c8670a80a91d5637e40f8826f0e6e1dec39583210b4e3a9a190c0a900b64562161c5b516ed07e60358e9503f20b0c734400d9bf2113c00642c3804a01ac00580710d2e0a9c19083ae83f300940358eab091e01dc02d81a7054602d437b877f0e6a340470a406b804a01c403581f90586114c37e80d70dca0aac131800c8dfb07e4012806b0586114c36f829d00fe472c0d4807700b61a5405a86f50efa1bb438c800d1c4a1bf437246ef84ea1bba38cc06b05861abe03882a504c5114e0d4807708a60a943578453054a1cfa229c71908a61cfe35991cb0536016c05a86f50efa1bb471e807f0d2a3a3437ec275092e1bbe6938172858701ac01286ef0dfa0b0c06b86e5054e1aba161c02500d61bbc37e807f0d2a034423483d9051e472c0d4807700b602d437c877b0ea6462401286df00b60b0c3a38de88dfb01fc34a80d108d20f6414790a1239606a403b805b0dfa02d438cc0d70d663a3237ec6b30df21dec3a991cb00b610a474846ef80d601c437782630d5d1bbe0fc80250dde1a5403590a10dfa1c648e5807703521b7c14e805b016a1be43bd872b1a62002c6f447198016398237ec45300d5098e03f869504c51bbe012806b03f206a403b83730d661bbc06b8e8c8ddf38040f8829b0d2a01fc8e5805b016a1bd437b877d0efe1b8439a826908a638f42d5827507ce33ec23d846688a71a5403f807104c7125c076826308d10dd62d68eae83f300948e581a900ee01c434b81f90dbe0dd470582ab07660ebc0068453063e0cdc1da911d1a6a364407b91a3014a05bc3058b5e8dbf05a47384375804a38746ef82a106e91abe881842a8b57016c8c88e7e88a7035c22941f9804a47320b9c03d011d01ae288806b0b561444012915680d700942888e9d1c220a748e581a900ee016c03580b501ba037c6d48e2f223a05ca035c0250a223a74708829d035201c402d86970df21dec382872b22ae398c1d9831f00d607e46f945aba316398a0b9c6b31cc501ae02d90ca804b01dc038805b0d2a00940b985ab00fe128c2348e1507ce39e4021910319ea035c2d8828f05520ab471a8df904ea07c403546058daa1cda2d8c07f09461a54234802b02d705ac30e45ab82e6009403b805b1d2a12742d5828f05520ab41578e351bf239a470a80df03e2069c2d88e890c0a113439f460580b602d437a877d08721b846ae45b189160eb42d68ea68b5712740b98e95004a01dc03886970c3a18bc71a8e150b56069c89c8e6922d20ecc19b82568b570a4406f86210b42016c2878e8923ca37e40f89159075a1cac226877b0e6e09ba287c0df09160f8a1ccc2c5213a432a190c3c31ca107e619b91ab178105ce03b81a902e60a3c15482ad055e07e41618e251bd208d473641f982e60ab4154828f01a2030c2878511035201dc34a832121421194881846907b20dd421584b500b6185c2d0839903f237c21ccc05b092245941cc442b81be035c66f439980b635521bac511035201dc02d84531caa035c01e84911bad0c8615682a9051e016c7088e2f1be6037c0f88e99046a3a0c21c8e75008601b4370877d0e4e456411885ab0b460c8211ac0df092216b41f141f983e2185c2d08543075905ce28881a900ee01c402d869703f2127430e86210c4618bc2d081731cc6384471783af01be))))) (q (q (q (ReplayFast.packedGroup 6 0x113a0a1c3e100ee016c19180f90286439c05a86f70efe1cd438782ad077216ac24e86210e8a16841f18e608b570ab4032800d00ee01c434a869706e621040bd801304d209d424e85b10c42034c0b885a101ce1d142878cea87730ab424e86210e8a16841f18e0e82870f84006807700b61a540a18703016a1bd437b877d0efe1b84387875b077216ac5af8e610dbe4284731919707ba10e472e4b5f87c201dc006837302f6276e00286e580b601a22d5c3b907c201dc02d81430e0602d437a877d0dc2276c1dc8143001a38743728cd287730f8403b805b02861c0c05a86f90ef61cac37b877f0e6a1c3c37a877d0dc20c8c21383b90b560dcc6f48d310dbd16ae32586530b9e003403b86950d2e2da4420817b02f22d9c00980f302fa181c1348d250b5609c413a805719f61c66073809a8773382c6ef800d0286192c32984270b9e0f8403b805b0e0602d437c877b0e56109c34a86971c3a36cc2da839516cd050e1f080f900ee016c1dc814323d202d437a877d0dc21c644edce610872464472e471980ee016c05a86f70efe1cd4387849d0646003434a869706e621040bd8179002605f4134827104ea09cc38c816d80b602d437c877b0e561bd43be873d219605b41c7919c8287382c1f0849d06460a540a1470b999e0d221f0c1a7033a2de41f043b9877203e48f48323001a01dc02d86950d2e02d437b877f0e1e1cd43858de906e621040bd8179002605f4134827104ea09cc38cccd921aa36da385c6f90ef61cac37a877d0e7a127402d90cb22b20c7c2d085ad0c2e188c16286cd1cd90ee62138323093a321470581a702850c8e07c832300160c8c1c280f900ee01c402d86970bf2127415783b30c42380c18f85a10e160ee46f186d1053238d40d486fc8e1701c4157849d0c421a5c1d986530c96109c2e5832d1c410c8e07c8e25034e0c8c701470586e60c94563469d8d66337a32ac6e123f917867128e3d0d6638d2191c07700b603e48f480b50dee1dfc38786f50efa1b8400691b719e9050e03b805b016a1be43bd872b0dee1dfc38786f50efa1cf4370800d1bbe382c671806d0b420014003861702f608c43118387058903ee7088d3507be050c3858759085103e600680710d2a0acc1918065054a03e424480fb0772178436f80ed01a6182447a45e1a3960034038854502d3459c35640fb89120a9421382631a36444a07cc323054a01c407c81a716ee44745af83e081f30c8c152806505660034038869d0d2a1a5c07c85e1223a0ebc1d983b5063e0cdc07d83b902d21954076826301a601f447a81950bbe1e946d4818119dd19560388d911a6a03b407b80d3234601f40c08cda81f701dc02d80fb0caa0a7405a86f90ef61c1424c87188bc303e419182a500ca0acc006807119fa0ee468b8d110bc2276a68bc6df01da098c68b80d28bc31a5434b85e093b7276c70e4cfd8936127432a86b119a71acc2a246b18932398232ac49d09323a4207dc4991c1d03e619182a5001a01c434b80f907660c7c32a8d1b01f5195607c832300e20a9434b83b3063e003424e80fb82d203ec07c832300e20a9434b83b3066e003403b805b1a6a098c14e8d4b016a17fc67e86f681f701dc34a80f7185a182c05240f986460a94006807700e2016c07c8d1b178e02d437b877f0eb603ec6698323054a03e468d8065001a01c434a8697239a17861b98841142903e603b805b01f212745e380b50bc2126c73445e18dee1dfc3ad849d0936113a07cc323054a003403b807100b612745e380b50dee1dfc3ad80f901f7382c36f82630bfe398a07cc07700b602d437b877f0e1e003434a8697239a0dcc5b4865502f61acc3588e7f01f603e42a691570bc218fa68bc8ed1cc5344600680710d2a337e2a985458d2a1a5c7448e151d5642841b985451d29334e37b877f0eb601c434a8b478aa6113e00680771d56385422785ff1d291c668d58d488bff0f7c8cb43e1834e06a4734432380e20c8c2ff83e1054e05a48e5848f04c6444c8b38e948bff0c8c34b82a700e20ebc1e190d7001a1a542ff871901da098c68d80d31be605a447a85df1bbd1c66191800d0bfe346c0b48697054e01c41d783c321ae1a5438c8e47214203b472580d311ea177c70347198bfe0c8c34b82a700e20ebc1e190d7001a1a54329864b084e1c640b485cf0b6a23bc50ac0ed01a523c616f861c8bff0c8c88e88f1093617fa478c3230d2e0a9c03883af078623c424c8e46926b01c41538697075e0f0c88e8d9891e3127419181690d2e0a9c03883af078637940388323054e1a5c1d9831f00ee016c15085b50dfb23c405a45ff835206746d745af8532432a191c00d00e21a5419180ed0b5e122468d91950dfa45422d7c32300e21a542d786af1cd116be19180ed001a01dc038805b0d2a1a5c0d485af1a361c0c36f80b50dee1dfc3ad86fd1cc2428473185ff1c1523b634a893511e91bf636f8de90d2a194c3258697084e16d42e788ed11de315c5b380d30bfa316470582cb04c228522d7c3231bd201dc02d8497093212747318e610e061b7c1ef85b5016a37b437c432380e21a5419184890aa616ba356c695091201c42a7911300fe1bf22d7c69507c2472c7558493091e2d1c66943e18912346a191c6e51a22346c66f81a700ee016c6888d1b0e0602d400686950d2e16bc21390a10646) (ReplayFast.packedGroup 6 0x1c12035c00d015a01ac12d4071859a034a036c2cf01a501ae00586950ca6192c34b8c9b195632dc66283730bbe2da484491670b9e0b0c659400d993e002e0358263001605ac0068d5f1aca003403680a7015e01ac0388697073209a46b0406d80e201ac0b8816d001705ac035800d1abe3594149806d001505b6035816d04c701c40b8c69705560ecc196800d1ad105b60b680df01ba01ac006919f1ab505b60b6869700d601c414783af001a357c1498a271ac905b60b5806b070a00346bc8d5f02da123424786d11afd05b60068d7900f601ac038805b0d2e02d437c83991ac21dec157872b22860eca0b5c06b001a01c434b82a7144e0eba035c00d1ada098c00680710d2a05b419183c502d601ac34a90a1001a35d4006805b1aca44c46c280df092602d437a877d0dc205c45ab83e7232505ae03284a3055a05aa191c69502da0034038832300d7448403543238d2a05b4850800d1aea098c0b681f900da110c006805b1b0a35946af91290926037c671916b001e08ca0b8c4a1064501b634a90a1001a016c2518b5707ce35c46b28d751abe358402180df00da1b843be872702e245620b6c16d07310f2e1db81c686eb0dd46ab42359c5e380c2ef8e3c82db003424e823502da1d146ba416d84c612740fc800d00e21a546bc8d5f0aa600346b081f100f6359406f806b1afe45340b64235893a098c00686951aca35e414a807b046a0ab431085a10a1e068403590851ab508d6131800d1aca01c434a8553001a357c03d829500d635fc11a8d82878b47a48738e0284c700346b6826300e21a542a980ad0645098e068807104c602b41ccc00d04b50dd62ef8d34864700346c286b31afd0c8632b864b048e09341a141718b5a360a0a1d11f0dc102b624e8d1a80d706bc6bf400d80e201ac06a80dd01be0034056842b1b2a01f400582af093a44245a640ad801a01ac06e8934801b01ac06f80dd015a05c40a18071001a02b434a86530c960c8403282a504c60c8c36f8d171cc6126435885df1cda17142d28c56864701c4006806b06420a94131814301aa1a5434b837316d221044eb849b1a5a01c4006806b015a035419086970d2a21044eb84990c86194c32586990d36092412685991d5e17143468b6516ce174c5b64321828601c4006806b01ae02b406a86950ca6192c1908ce50dbe01f48818e630bbe23cc191849901a60b3c62e860312390c8e6f486df0d2a194c32585cf1cc216d462b43218286003403580ad01ba1a5434b837316d20c8c21390a106421acc2ef8545210a36a2190c69500e201ac06a8697001a050c1b98841107a02b406f832101a60b3c3158b6a86471a5c34a800d02860dcc0568b690ca6192c2e78b670c0e38041ba8e9086431a5c34a8b690ca6192c24c8cfd0b9e2d9c3038cca82e3212c2f041439c1601ac06e87471b7202b624e8d1b00d6037c0068e250d3202b419140f9a24e1d42056c071093a346c03580df1c0638941b98697001a1a5406a842b00fa20f406982ad01ba365432b864b0e1501ae07c806b001601ac056848901f201c434b85f9055e0ebc1d986210c3a0ed418f8623028616c4121838501661b440b88321078a37e2190c05b073105c6717848d1c69050e15785f9070a01c42d88e11091a1b4470a406b815a03e400686950d321a5c03581712396050c190837316d21824755908507aa36d41dcc3b716790c86056817123961a548ca8e6921421ab20b8c06b015a1224038832100ca1d1415685b102e239842458e6282e3122430e80710b62003434a869706e605c45b48841088e034c25d8b4a864302b424480710d2a0c848aa85531cd10c8600680f90d320c84191c2f302d10c8632b864b145905a636685b280d702b4038806b23963874249848f02d21a5487a4143a2a638f2035c0ad02863954246806b1c29050e24883210e0e3852056c0f90286002c0a180710d2e0abc1d9849d0c42090c0a182af01f201c434b8323015a0a441dc849d0c3a188c1d783b50bf20e1403b805b0da237e40d483ca87730c8c056829100e2050c34b8269855e0ecc18f83af076a016c86587270efa1cf4162862301f7127430e40ad80e2050c34b82af07660c7c02d849d0b6209a48f28337015a03ec7074269864601c407c8143055e127431085a10b62384434b83b3063e17e41c2807700b6194c3258ddf0da2172c8b986fd0ee644ea0a1c32301f2003403b807100b61a541f090e7016a1bdc3bf870f0e6a1d6c0a183b9089e09a436f8e612142398c47685df232e115400a801708d605dc135817d04e209d467280e7014109a667e90e707c201dc34a869706e62da4420817b02f2004c079817d04d209c413a827318a216ac35985df0a8a459c741444f8772050c1f0807700b60c8c07c90e7016a1bdc3bf875b0dea1df4376800d0d2a113c36f85ff1cc601fc88184970dde3392227c3b902860f8403b805b064603e487380b50dee1dfc3ad87350e1e003403886950d2e0dcc420817b02f2005400980f302fa09a4138827504e6113c2d586b3168d16ae6928cfb1bb6015438c444f8d2e1a540068373108201dc05f849b092e113c8cc86b30136349402a8dda8773050c00680710d2a387470583b919fa1a721dcc3b9028601c434a85530dfd0ee670581431c3a0f8403b805b064603e487380b50dee1dfc3ad849b0d66)) (q (ReplayFast.packedGroup 6 0xbd418a483d80c606dc069408d8dca46b404647798ef20eba3bfc5550a951d8606b87608efb142c0bd477b8ac607a23bcc3b10eef0bf41c147758bde0a2a3b9c39f01a51dc615381bb04d11d8e0dd87628edf0f6c214476d81fa0522226c1b700c611323b5c03d030201a23a4c4a90e911d9e25283208ecb0a4c2d386250c211d8e15790948ec300f4372475b85d60dda3a7c0bd01760eba3a6c2f106f11d2e37791108e930abc30f474786de0ea20fec1fd04551d1687685ae8e7f12641904735855e1cbe25380d28e570a448c1826a8e4f4414348472586de0ed41d447238daa47f238ec0e70906027a302c6050dc90fa61f583e90cbd1c6637290f10d211c5615783b08e1f0ba4184470b8d7a422a37ac20d0dea1cda1a3c0db008a09e4385433f867e19441a3470d846e4574217470b80ea45221d6c05f07591bf602f86fc8a1f01ec287470780c245aa382c07923511c0e14a91d88bff01ec2ff46ff891a434208ac0f302291bee03a91ae816b067c05a432380ce0c8a37cc19f23e905ce03a81728017002c844406f80b601ba0bac07702e908c602f8230811f01d4047426b80f209aa0bbc07702ed05ee03b817a811701d4045442980c210a2217c061085d10b6030842c82f301dc0bc423980be08e211bc05f046d04fe02e813e828301740a0413d80ba04f2228c07b08a1023603a808c812301d4048426f80f209ba22bc07b08ad1ab63bd86ac8def1dec3b546f58ef61c92377c77d23851a4e3be86928ddb1d2c3bc46df8e961dba36dc7670eed1b5e3b3876c8da71dd43b246d18eea1d8a367c7750e391a763bf869c8d9b1dfc3a646cb8efe1c8a00cc6db00311ac636b80188d5b1b4c00c469d8d9e0062349c6cb003101a606e805b00d116be02f85ae8d2303dc02e910e8d1f1984349468d8cc2424232bc6612125028e03e80a2813f01f404f45998cc6166218cc66706310c6e333831a88c701fc231446780fe119a123c065048d13ae33284ea8a3f1a5428f45218d2a1482291c6950a45147634a851c8293018c0a4409d80fa027204dc07d0135028603e80a08b2f198c2cb459f8cc6167a2cdc6630b351676331859c89e3199427844ed8cca13b2274c66509d113be33284ee862f199c18b431d8cce0c7218ac66706291786330868c8b67198434845b18cc21a3a1bfc69706fd149634a85248b5719dc34545138cce425a22ac00b1979113e0058cc0889b0abc8ba44378cea18fa034d1b300d110ae2fa828687c30f840c0817f1e7d0f867ad81831f250f1614a80e1076e0afa1dcd12b0e690dd60d3805f064a46aa190c067086d0ac60da855084c71c54397425b8d460f4211acfff064a3eaa0fcc74b0ec107de3be870c82e301d406d8279008a022a05ac0f1027902b601a842480d7002c653400d80160034647402585d618fa006c00b195600341b980b5015a0094005817100d6092c653406b8016328c34a869b0d2e325c143806a82e3002c84740b5816a00920b5c037084902d6005824d194d02b61cc8699015a0f5405a8e2f1b5238441db816a816b1a6405683d5004a002c34a8697193e328c64983b906e605c41db82ad09522d1459e861d089612d459b40ad801632ac0058cb7015a07e40128bc7054a019400586430d2a194c34d8697198a327c24785df06e6213c5b481f70efe1d443b88269037208d465980b50c46184466085a1064210e40fd8caf0b2e325c2c58b72816b002c64f83730bbe1a6434b8b7d0e9e093412183d3016908d6247800b07be08d431186110b4a330211ac69710922df4301842e83f3002c1318caa804b0f14012839882d319cc31f40258d2a0094842825a816b1a5c1b9842a815f144c31f406b84e62762012c0af00d6195c32586990d2e0f5422780251be638bc6d483b722ae3a540dc83491a960c9456083731c210096227806b015e096c0dc86570c960d2434c83d503f21a5c11a80251b1a36446da8d2b064a0f82012c169034e01dc1db80e1056211341ba805d016a1bec3ba874908aa177c0128dde88ab069c7008e1d064a292a11ac697046a46dc8df416b86e605aa227c6950d5e096e057825a8467017c119417180161a5c6628c9f1926177c1b9873e815f069c03580af019a033c31085a102e237cc70884550362113c6a544559c2207c402f8e2f1b520edc07091f082e302bc06780cd0c4201ac32b864b0d2e11540d881b5069216ac1b981d502d205c456245ab836216840fc8ddf1a6a017c07b8325239208da22ac0af00d6195c325869907aa11540dc83490b560dcc00586971936328c6498c8b076e0c9456045ab837207e47018ddf1b2234d402f83b701c20c9487f416b8d2e2cea057c5ab001a1a54842806b001602bc844815102d516ae24e86950aa611522a2c6fb0169115634c806b07aa0ee600586950d2e327c6518c9321120dcc1dc416b8cae192c34c834107a205a2035c3c5073201ac0058cb680d7195c325806b069202b40b5442b8bbe46fa035c0ad085601aa227c32501ee0a7c02f81f1226a08e2215c1b904b50f861b98a2e82d7002c64f837302d50f160058c8e8733002c655432381da0b0e24c80d284d303b48834263815a096e0058cc50d6632f20b8c51117820c946fc416d92a20e3c4b3416b80161a5c64d8c8b14ae3312057c6570c960d2400586950d2e326c6458cab2112) (q (ReplayFast.packedGroup 6 0x1b1c71a853104c201fc72088f49c6b1b1c71e852700fe38d2298c0c301820ecc80e43799e9639d440c837906ce031406180c10fc21ef47b284b912520ecc30e853112493d9644f80891eca3e4613089249ecb01f47b24f4b86f23d2c3f088191f1f37c44924f898cea15cc31f4f8784f23d927a5cf890f423e3c1b38f4b018a0304462854b1f0d3e3e1b38f8f1cda3a0a7c7c8c50a7a232a3b5c19d0ed53e261b386c1018603041d98e0c9f0f05bc7e74f5786ce3a0a7a5c6c106ce39b42f04e838d821782736c0c5018201fc3278e518aa21492720c5271c6b148c32785070b610de61bc88189c17079c1eb43798f920de46f8c2f106fb0e546ef437986f2240c3e4837906ce37c41be87a100fe01f4259889701123d2471a85211c823e22473c1e707a514c61ca8d7086fb0d9c3e483791be201fc47385270a623944130837d0f4a382c3cc437d85e209846ef837d070a3e1c7414e518f920de41b38df111ce14c429387b300fa225c71a8f569c1f0ffc2c648e78f52383c29588e702de240c1788e509c1f0d9c3d4888d011201f47b28f4904c2383a6f8ce7510423e3c6f84e0b889640823c7c5eb0d550de603e83790f1e3d2c1bc87a08f1f1e3c70585551be1382e3c78df90f3537c6178807d03b606540c8852d0212049c1858df08f1f155403e878f1f1e382c40a81db032a064429681091cd93e3e03e8f4b8a6e076c0ca437990323d2c1bc88a49f1314ec85e437985e239a41ca837902de23127c3c25b1eb70224159827c9eaf02247a44f4b89ea41cc40c4eaf8bf21ada755c3950d6d3a9e1d983d09d3b13e42744e998cde1a1274ac21d05093a4603e82db1ca93a36174830a9ceb01f473a44498212065a222c44508921b62707c82b1c6a19bc29485271c1e1a1a744c27704e63db2741c79902de222273fcf5d04ea3f9a73cc56f0b1d392e7258e790302060c7c74e799c9601f4799817f1ea538d671a87b29ceb14cc0f181949ce313d46554df18fea1fa46f887f09cdb1384263881a9cd301fc72cc5291cb1398e130844b20523e941928ff69cc304241854e5d8ade098422585e89cb313342914e558bde0a22728c26106f9392e03e8f471f6606147c34e47870e203a720c395105538f61ca881a9c7300f45a5c48b169538d60b788f49bdb08641454de980fa37a46f64e2f898e14f483f4e2b8cde0ca26f4cde91f22060c7ab4ded9bda3eda712c6670d553886016801d0cce199409c4e1d8bfa3f5270cc53d0a2d05ce01e86e5235a05ca70ac4f509c1384645484f511cd383e45b84f5120538360ed83d29c17205427a88209c0f01f429981dd0329380e29d8e01871642f26fec02d018205226fcc4f520e537ce159862a9be313d426384e09bdb3e240c28f4a9bd305fc0c08f389bcb014c04f4de38c0e434a6efc26106ed376e03c8291224934062a880bb0985115e24583df085e340422b4dd381da130a6e6c07b091a1bba6e4c12b0639370e0748dbf8366034a6dec1b501a536e62eb85929b6f15bc2c84db585720eea6d9cf991f36177c7cb4daf958210a26d4c273234d36962e082469b43069407b8174811746b40454d9d8a5a065a08bc4dd022e1b92380c0f101ee3caa08bc701022d366634e86e29b2b017488b4d91834a05d48a3813e9b1b016401c4d8983de09dc8d34d858afa360e33d865e87730a4415f83b9234d09ae14881ef04e609aa6bfc4930b4a10ba6bcc08908e935d61c2837e9ae309842fe902c9adb0e6c6b4c2fd06fd150e2a186090d69359628285688ee31dc41eb4d618a0e1a3a6afc56d0c7d35762b6858e9ab70b4c1eb465786d2195a6abc3651aab049c18b4d5184320c526a5c12f06be0c5a6a4c5fd0d6d35162748d418cb2165a69ec07700f6146269cc4cd217d34d626684e89a63039c2614d2d8d7a1aaa695c07500f2349e105827e9a4b18ec2c84d1f81ce027a68dc529099a13aa68bc2f70705344626684ee99fb0e2c1bd4cfb80ea01e46454cf58132065a677c6c505be18c2675c4f50d0d3396110825899bf105c2784cdb8cd6326a66cc6c30d55334e29d86b4999f0ba41c783288bcf17f42f34ccb8d8e078c1e94cc58a5a147a660c417214932f6173830a996f15ec01c45198a7a1462659c66b0d0d32be36282df07ad32ae27086350d0d329e2bd85790071328e266851c993f0d9c1e741e180f601e42f341d383c2074c0694c9b89e61a1a64bc1350635324e2798c8f825213aa645c2b904f93216088818898af088418a4c51870a0ef25e3c2eb06f91a2e27f868a978301ec03a847096fb01ec03c8b6896f30d7418e4b778cd21a1a5b9c2d307a12db603b807516d7070c0c34b698ade17a228dc4c70a352d9e02f875722be43ec8b1800f04652d96295852296bf014c04e4b4d96be06945a64b5f96be3e7c0d68fd296bf06ac0d381af1f411dee075877a969b06a40d38fae96970f7c5624b47836a03ac8834b4580ba1bfc84d813c967b010c59bc0df0dc92b162178ac182861b9252bc49d0c35292e2fa8486945f02fc05e861c944f195c34781e893b30edc0d0806892a30d5c0a4493583560c9409e472b84e607bc39545bd893615422dbc5b70b7a197a48ec5370d55212e15382e487e30fc41f7865e8903120442548f38b5a01bc476d0ed04650dd61928375220a08c211ac2352079212e1e686aa9093) (ReplayFast.packedGroup 6 0x1bd62fc85c4853b0ffc87c829d08e6454c044808703de1bd46c4523589ea4432919c44314e248b44dc52318946034a917c67b22b948b60448470955f082c8a94a75811209fa4dec9bd155e29d4915c3ff24530224239522780a20272912c2e91f29488e16b8286a44319b4343521f9d1a2c82900d20122ce485a90ec2430b95480e16b9202a43704448c052198c7a138a90bc2d7050e0a2410d80e7013948565388a730c0e43e28c1c5ab09e6460a2c0c3f50b013e5610283089f1b3e347ca81811e89484e26a851ea4230ffc237520f810247728c0d18109c548360888990a417044465552078d2e0bf46c2520587da127c23151678a5a459a901c21d050d480623c91fb85ae0a228fcc07700ea32128fbc53508ee125c27484cf099a11a28f9c4cf23e542ce33c90b2a3eb125c23451f3895a11a28f6c3e723d947c6266853508ee47b28f7c50309d547b628184e8a3d319ac67551e787160dda8f2c4f51865478e25b80d2a3c306fc1de51df8cc21afc35551dd85ae0a328edc673071e1ada8ecc1cf01a5475e12185c8a3ab04640cb51d38222430a8e6c3f52399474620a8fa4a39f33ac54551cd87ce165a8e5c4a30c3947262bb91c4a38f070c0c5518d85a6463221bc2e9086d0e9e1d38342a38b19dc2e251c38bfa181c60e51c18a7a2fe28dfc5fd0c0e2ada8dec53d21b146ee088818a9a5b19846964e19898e38623b6c76d02c907460e88194a36f0e2c5b051b18bfa43f28d7c1111ce146ae0888e8ca353044427051a38c760c2a8cfc60321a54676102830ea337044418551998ad617a28cbc111061d46560e1919387160ef28c8c21d0b3d463610e828ca3170d9c12b5189822213928c1c4e1230318f4185517d89ea2a52342c5d30d0939fe7448e7ea2f703740e44d01893634025a2c1ad16890dd614f8374811f0114047511580be44527dbc5fd1f6d423e0d4908e9b870a9c6e14d9181ee3642382c29b0e091c0e07087028bff122c2ff46ff80c21bfa74ec52f1d39450e2949142a1d71b148754e4186d639028bcc5d11ab936961568da48e2b06ec38a477b836a1dea05ac05d0169002e06386950196002c2a984549f87049c7e1517380a208aa8b8c46508c613341f384eea2df16d4383516d804645ae24b8462a2d31aa48b3c51f22cb19741c1516180ee01e45e34d2b8ae617a23fbc12909dd1f5e3eb87f6921700dc123489983ce15a244ac3ff08e51f5e5e0807b00f21f5c2f585f1111f22542f388988faf1f5c44785ed121e242c3fec07b00f2179a3ebcd2b0fae17d43fe515d85fa0d02400c36d21151f5e5be87d68ffb2df444a47f7a2ba20042f587fd16fa1fda8aec07b00f2179c3fe4daf8cee3d5a3a9c753000600446d7515b8cb6172a8acd0f10dc9455e17b837e8edb1db40b340a181ce0282562c27307891c1e5628706a10b07c4842515580aa04e28a9c3ff1b6d45461ff8d78a29b14bc275428381ca0a0c1724bf3983e0ffc5f946fb807a1bea8a5d10502814526497893907fe24c28a3ca1d07fe27ea8a1c4cd0a3d45062bf8038a2770e0c1d9436586ca178230cc1fb048d185e30b80d10c3144e603b80f7034a1b62342c66d0d0944de45084f5118d44d6174863ea12b16d484a51338e5208ca6cac19f01c236526edd1a70e76376a895c38f102d44a61b688dea24306b409f511d835646d288bc56102c1445603c81f10d392d5e29a841d1a8213ba005c53b019600ac34a8b570016230237cc3250df1023e13c808ea22717ac7d2511184c2418a887c603071e434a886c1c30abd276e06f82930dde365437089daa21707c41d6510984160c3a883c29922d91c6601e8718a20718dc18551018ac215420fac1f503e618fa87fc5770b3107160e283ac90fb199c84047b98f72070c43e45cd8d8a3ffa2e4c5cd0c9a172287ec66b0d6942760f6909ca1eb131c26f4ed98272057a75bd0f51d6e060c76c50f5830a05fc75a4d999b321b92562c017000e2b12877c5eb0b2d101620286cd0dc543ae16d83d686ab19e41aa8e82a1cf17cc35550e5a4120b02870c61d0b9943761b690dd21be4382871c6710c061ad2870c06700ca411480085b30cee23442d6904ea1bf032c0638550a1bb13cc2ac88c6a1b70324063806500c60cfc33c83451d060bf41d750d9871e42aa86bc2b304a5435629686aaa1a3019403182f50689432e0338065218315dc2e5509d85260eb2383c7070465426e32c865d0405425e0f69095854208ca849c5df109d424605f80bd0c41423e288817aa1130fd432f5085853208e2841c1050291410625183f508c54086044818a9fff1a5c3554ff78d8e1aaa7f3c73f08813f3e27f90be9f870d3c85b4fb79f4218e42f14fb38cd61a0a7d7c63909b616427d5c6a9032a064c027809e9f4b15dc2cb4fa18a7a14527cfc5f501320a227cdc40b083600e27ccc36102c502b600f80ac9f2f0e3c1de4ea786f20d9c06180c100fa0b4c14486a11d4d3e4e7a583789ecb01f42f9822505153d2e03e82d304320a12720c6c10a0616c271ec07d03b6064271ac5d50d0923b620b8440903323b4372437986f220ea298c5070cad0de61b388191e961b1c1bc85310a0e16c43ec80c50186030433b87d50c420ecc3038395208114c61b38e750186030429887b304c20ecc1ca901c8a630d9c298816f1f86098446b453186ce)))) (q (q (ReplayFast.packedGroup 6 0x313426381f51c5e2f8a0facbe724aa41fa0bad287180901260248c2723d24a1c5fc4049a4c615d48f48c370eee2f74263907902fa0dbc6c8907900ee05f41b7866b16060ba419583090616017c0fa804902e922b62f590fe910717ac2cf488186ce059a2bac8810aea4a1c9398c00910315d4943888311022f54335853d0d6a48642fe8bd324fa2f5a2bad287115a2f3a0bad07f0c7e41e40d4857501e605d2456d287181a112c45788ad24ca48546078c0b24fb444c20d840b24f905d60ba87130d614a4e0c9819701c6027a948c5fd0c4d360e33185771b054a3e111859ea51b0ba43378326a4c71054931528ba4f60dfa944d073102d4a1e20b926aa50b0664040c08108e92a7629e8a9ca50712842a852818b961714120861ca4ff14f45444abb94ee2a7c9398abaa4fb0e0c93dc303060a00e293cc07d032d47d68fa8486a4ef088c2cd52758bfa19cc35a527388963e82938c44b1f6d45a629b9168a4df092c2f051f18a6e47c2936c6071aea434a935c5370252140427852698cf6090c2bb85c6a4b7131431e925aa4cf112c90a44e78c9e139c1c04b0fa3b62c3a932c44b24b12ba65c291db15d1498e2f8926192fe165a92fc44b08dd495e225925706fd49760dd82e2a3a317c48e8525b9cc213ba92cd2510c65495e1c28632a2d3140c8b446338bfa178c31986b693470ae44d14449861a09fc0408448a4a704240df8192a49f14243465249840a166a91fc2b90c55487e10292018aee166a8fdc279061d119e1f38466a3e714f487151f189e645a26dcc20b1b7147b6027809aa20717c42cb429da49e0a747d74c6f8a7a1ae22a6c94b16390a762a68a910a9a0a749278c6f189a47cc29a9102a2d304a42784b1792962cca2a6c54d053a2c5c6378faea21b14f46144c6f8a6a125c23483f323d92c5e14e84cd0a52153458b91ed22d52c5e14e91f10a9b493c900924f0a9a3eba4f7c20b2475153691f8a9513de0a74927854c94372c5c4a58a1a93df0a7429a923f249e110c8b489ef22ca47ec27781090eee31bc90f8fa18a7a3e8431a8d85a4a21ae24f7d1f313de11dc29a84e909de0424637921f09e614f42ac4c6f9d1a2c5a4f7c44321f217e48508c6f07f236dc10591d713dd31be17e92530a6a1a5c27484f30cca110c24b84691b0a4924637910d1331495629e8c3aa2d348fc927916918851fde29b87f68a9b14d424b854d08d20fcc3fb52538cca17b429a85cca47f493c7d7923f053949461c282e2a47f48fc659510388ee13a427784f30212440a8fdc5ed08f647ea927d14305394936294851ea4770c3491d8590a49704247465249a42a2f12923c57b042a1662881d1030d0d49162bd82170b31490e1fc8db696d702245b5524186ae484291fc4f323ed48f61f3916aa4770fe408484eea47329c404489b898df485463752378a0213aa919ce8d20e6042427984eaa45f14a4266805900aa13ba915c4c7186145a62f59168a43b15bc89a89ca9a4b349418450818d2e420290cc6070ce21ad2908c243245d481e1058600a403125c25c8464a38b060c239518387fe138a8b4d1cd23e9452632086450b8944261738382853b0a7425a8faea113194432d85c49f5f125c2324cb7a45628d25f5c50921152fa631e830c97cb0ffc8c04a258a12195a14ed169053927fe27a8aa493470f044d182808843167c2cc8421196d27ce1c290ba93470614187498985be0f424c3c6f722c525fe32d838292fb19ec1a249738aee255633d921c9287082c8cb49418d7a24e214ec4b5053901b6170806c927319e4495c3590bc10fd61058308853b459c14e83f5128624ac91989849257110c4c49215130e481487c85f90b9208b4677824312da24ac4ab43f5a4020a741fa8a0117aa0224221847087eb48cc14e920107e924be02880a287eb110c90283f5242a24bc9168bd117a6082c87c83090bf20ba42e4824315c924be90a89fd13fe43e42fc85c9125e33bc4ef492f845a090c4e2892b85d2428a1fac9b3245a29aa14ed167053a2654919920122ce0a744958443127224ac221892f07ea35b44a089bd134e48546d789a2928325f44f989550ade082c7d7816985d205a21fad205088625044de8973134e485433084971346118c33b83f307ea481c2e2895d0bf2476a4a0d205088626044be849721f2485423185f912fe0fd48e2492f888624bc8a4846e9273459c4a089389297082c3874941928226f44c8494192fa082c8848cb309ba36da49cd167125e484449c492b925648cc2218941129527c63288f56928325044a489bd87fe2da4239827722a50a769199201053a26f422189f0941f0fcc84449f18222283c4f8808908e60ffc61f49f1a2122faa4dec443246626f214ed233053927be90a8a30853b0a7490089ef13e20444221922d13e7110c90a910917de460c5f449f18222110c4f89211145648548c18a2493e3481422189f113ee43e490a85f913e647141fa916a93df27bc221922d097a04448d7830f04162f924f7c4bd13dd451e866830f0616162c90c49efa28e46bc4f75147822246bc185914724310a7614e9233a39a45aa90ac5730c0e178a14ec29d24024814221923321f217e49088a79242a1af433b85c90bc20934318429da40a0dbc22182e307060e14328865b247248dc14e8b68a47319ac6f18aad0dea1ada91bd21521f2) (ReplayFast.packedGroup 6 0x2b9e2668b10955f084c10f8038954319ec121857d0866172a50bc3b1055e0aac2e444498892150604b80491885112604b85410892288c555838304160bf43878b20937b0d9c657492b812e2a52224c0971422261c04b8aa10a820e0c17382fd142e26f4263856f125618fc29c8fa1176e19cc2ef8449149124ae4de8c5d12552a8604b8c04948b0c9c1dd822d21ad288627a860121ea162c3444a1b8bae18a250bcb17157926f650d8aa0925729e44a58af08c5339e43148273161d1b4e1488dda8d1717e42f24547a0e62912286c20b1b6e139e26e830e86d71c3c57943038896411a04bc097009230cc04b8303186d0d6e2a286d30a8d0c0e4c3856f012e0c0c6b6835b1a2e309c5048b0315162f74105867305d2112c31f89bd098a2fec29b923a86b7025c4c383031ada42bc29c86971712309c2b78b03151630e433982e90bfa49d431f850d21f10c0e4c38097215e0c0c1ad82fd0cf2309c5048a8b17ba082c92b915318721a2c5fd435b812e282404b90af1516082c3878b028607025c8578539060635a41c285390d2e2e245ce8c391b6a2822181c69717122e741818a21175e272a181c3030bfa476c5814303963e252c554416992962bd204bc049012e35b40b48bb1060644347204169812e31645d8892b02d235b4360836b0a7a0d6c273436b9626252c50b41699ada1a5c0b4836b155e49cc4f6894b15cd2abe5038bf9155e2f6a0b4c56f1ada3f946368c031616131c0b44fe5940e30bc1058daf22f230aa495c5371255316604b90af130e49fc6b68c591c831b0435c835b870a0d6a706c53b0d712ec604b8b110c9e3d5a182c305070524ae720864f1761139e8558b0886d714e45c4435b86d6383204bc9870092025c1ad8c2917be49cc61f435b812e0d6c2738fe5125614f493990d916122504625492b9fca14f486c8ae70cf22f8435e892a9fcb2e0c9398ba289cf42bc1ad8097130e281c5ed8c2f0d7a30b47f28bf90a6e45a42738bb09fcb454c1058a8898bb112c4de435b930e3f9462e853d18da4364871855909e62c24622835b0d1931764c38fe518ba281a7f2cb9b174631b629e8c6c976f14f45db4e2f86c616ca6c8c36d0b6531c61fc859098bb2aec6164ba98a7a30ba04bc049130e1a5c29c8b89012e44345cf877706062ea435c8bcf871e2c925d4d10d06061ae41c786b50bfa2c9a181c6731609025e3bb9251130e152462e86970a722e240248ba90606082c04b8bcf21b22c22181c98706061ae433989c6860714f4503409798ba14e434b8b891752025c857820b07060c0c1158bcf1fca43645808fa10bbe1aea5e7c53d0e1e2c025d4cba9174a2f3c8558ae0979f2ea45e74c5d8eee49448578c5924fe1ae262cc673147911261058448976304a48f74ba98a7a2e6a5c4c5ed1a592c462968cc50a4649749414097824a025c0cb4b0f8ade1792574c14d02a2064a54ec41324d5299e25591e28e5f019c39749f187e20c824e4c3f921dd012602489878a5a459c92e83830cba22be941852290cb374c3f9c0ed01a20b922bac0cf098505d633590750d0d01260ba867f0091150617b83611aa905d60ba85750a822a9c8578c708a8315d462681750a822a74512817514ce43643bb8a448aeb15d402481750a822a222bad2630aea01240ba85410fe515d693185750093345c024457582ea4a1c2a08987098e14f483f8a6c8a830bdc2a04465894211922a0c36318ad0aee110859a845304c4114831a82eb0c1c45789f102e907863288382838b014c0cb4175915e071429691670a76437493183830cba1944291807f02ea1a846c885e102ba0e020e2cae9115e4a1c5878e2f162216842bb86770eee474433f8583171207142fe81e11392278c56c88650ce649d435b85410a7e189c3158397057615d24e4d1db247e27220e2cb15143223dc5d882e9038a1c3a5c4cfa10a7a112c5d48bd724ea2b92588ce2f161e2ba4931877717122c44603c6710c0e49825d6cf9b0b2d2c4662c8b11175a2ebe2fe91da97133e8429e844b24322e2486c8aec8c13092c2e541c5a3b643648518f97040e182c304854103892c3e57488af250e38bc87987770cee15dc6038ba918ba2ebc50b8b0f16252ea6263853d17521a84354838109e61384929855aa1e738bc3bb91f321e631745d78a1712fe2c3e15c8b0ea1e714f48794c07980e2e548de8afaa4fb0ae431450f3a4fa19cc86c90f30d6949f659890e3165547ce5898b3123e62caa932c41b0b35498692886b695d322bc57489f193e20e0a587c2e90e1e0f041858205037e04242cc86a903252ba693188af186e38bc57491670a7648645878c6d8bfa2ede92886ba961f14ec86e8907176e31b40ba90d90cee1a844958b1e95d349842fe877715d2499458752619c5e30e283cc2b7056a1512717c97f0bd62ea61c1859905ce3e52587cb0f1751364692e8fab017e1542457d263009222bc680916697a70ec41714bcf8bfa1aea55dc2b90bfa18aa457c52d115d29ae2508462915f25fc87783830836102c32e8303060a07fc2318522809301245448049152a498c0249287151622bc4c384f50706196c29e90f507f243bc8d88aba930f49cc53548afa3d22a0a3f9caa70fe629bc3fa9265155217ac0bac38324c20c0c1828f9a8093498c0248175186115d64c385da83eb08f42e5417582ea)) (q (ReplayFast.packedGroup 6 0x88492390870b320c641f58057023600e2926c6950a5a34b291bd07109d145660ea83a3079d44de11090de85e70b7c36282f2a2371704220434b869642da86fc34b1091437636283d49a6311e469845cd8bde1732048c3df0916018403d81a504da46e40fc90c922ee11448d3816f01211ac61ee804d0d6142360d9911aa0c300fc079817f01ba05dc94b86e4a0af122c1ef8428811b11b404650458aae068c8bd4117807e045a802c22b04a502d606e80b5007e4562460c20504a9032e0658cdb11be1424065c0630196058c89488c1196540063aa8fada13204fa460d129118e032c03191371a3623040b08cc5837e157238cc0d70e31032e06588c702121a144508e711b22237a41bccab11bd032e06580c70aa21a140328cc51182437446f8837102e42f48028fad2001401641b8367225520de0328063200a42f41c2834905fa20dc1c5835310bd40160338065208a400496290cd0b9616b44684cc5899a032c063855124992dde74688168d0b1a1486e88c10c9e437c6629237211a1a145bb84f300c60db40b24685a46e40148468b7711be13cc03187eb02c21a140848e8d11a219ec40b500596ee237c32784f3191e44da5bbd23716ee217c06480c700ce019446f86790cee0ec440b88d1071e142482b90050b5a4182895d12b10bd48de91b87eb259213cc34288d10cf6205c1748e6100c60d9c0b14c8f8a6e323a91bccb32591233629b8129246d1a1603384f3226e110420b868511993eb603183251f594b2651288de9183231c29e88c0a58f105c87752c580ca018c32d864d06890c9e1788387064d4b0e2f786c505b618c2960c67b21a14afe2f592bd882e3e92525c099149546462f99190811f036c04752138a5a484a922c5f3248934d62948d34888b01ec22252bb833e48ea8fdd1fb07814ae61dd92b784ea3dd216cc2d90592034a95ac21d21fd4ace12085c6a563165c9238f9aa55f052417d8316a4ef03ac8ba489989fa2262865c30105fe19ec865857715423e6c93b90f2a15714f485552ad819a033c30e52ab87161ada954c07d00fe121a953c07f0a454a960a28344a547193c3288106882315e42088596a5430ebc1a0529f867e09242cc929d8cb619341a1529b8d464a4a94cc11903214a5e89386e2a52b03042a852838cd6287a2dfc5bf0cbd494e1ab8258a03306ec1d750138cf6172a66cccd900913fa629b812924f13f8e6ef8c4c9fc3098467e4cd98d2e33627efc5eb0b313e1e8098f871fbd39fe73f90151ece09e47f04f7180fe494a7b5c1bb06fd3d867b090191ee209dc7f44f619ec209cc13c8f6a9ec33d8413a8fe2a4e71544290525d824a064217bc2f7062d09ee130827aa4af09845e349d198622744626525387ce00e291dc0f1027d487692a8c308a1b02ec28651f3824e058a8f8c2af0c4147be3398ccea3c7098413f4ad995b214f456d51d9845a30c2823c67b21e6197a5dbcbb7208d470615285c6a37b00fc372517f868a041432f51698b32196c18a431b8b32196c2bc857b0636047e08f8038a2830be417d8038a1e70bfc879471d80a61c7287ac1b902c943ce1808038a1af14b429150af8d6a1aec3388b7b07162f124edc05f13b5411e5a4839515c53f968e08bfa95c32b843038ade9f432dfc3038b7a958f1adc56386b49c8314dc8388039024213aa66cc53319b12b1e8ed838b159214f45634c93824e0c7262cc65d06811bce1c586f2958713d45614bdb8ce22cba3a9c0610ea52ce659c839515a92ede1c7838b15a12c5e29991de81ff03fc080865e8a8f19ac2a34af583b24762573c1b3075d2af60ca8159032d292e29c8a4a954f14b428e4a978716467a049c09303292a0e10e828a8ee70e743b94a6d803600ac0338425088128fe2e985d7156d287e3388c48942702f405d83b093f7082c50849d188962f8a4c3c35d195d24ae15383b08c532abc18a454d81ba1b922a3c6731619150625980488a1b02fc2a9422d898e30120b4c5d10bf618a204bc22d02760caa024c097009230cc0b48097009230fa224c3f9088105a62248ae702d2025c0248c290a7a49cc8d88bdf096a3102224c169012e012465983f5a3ca2ff20b4c541012f025c1c182f702d22a9c50f82fd0a9905a61c1865d02d214dc6498cb3125505a61fa8c590892025c1c182fd130e05a44fd89cb142619bc263921c82d314340b443f5889215bc04b838305fa0bdc1738a3f14fa19bc4c3917f152d025e1c1865d14da14dc649838307ea151c04b82fd05ce0c2410589d0812f151c1fa8097146a29b429b83830cba2bd22a3c3f507060bdc04b8547157929b61fa838305fa0bdc2248c5909ea2a0c57d894b1401151e17e8546940f0fe423749ef83b626f21faca6d07ea14dc4c3892b0ade0e0c17e82e70cba281c4f78bdb176d29b61c182f71256261c1fa8a8914da32ca1facb1712560e0c17e82e707ea2c4c5db4b1792560e0c17b8097162e32ca6edc4f320e524ae04b8a111256112429b856f07060b9c32e89ee92570e0c17b892a98e315f48a04c6d86ce05920fac57f03e93166659844897f310342774bdb96262a7493989ec93a341cc4e84bb7a0e6271a50dc5fd143529b68f88a9d07f2497c5364bb186a226263628988962f45f453d4b1389ea27e2588c35704a9281e503894b16012bd6105830f0612042431d8c7109dd) (q (ReplayFast.packedGroup 6 0x1fc78c8ee1252a3b3c8008f1aa52b19dc94a86bf0ac20e0294ac0c5252940060d280f720021bfa741c677018a030c03e85e11d061a8435e861d05c61724942824905124ba47818f1d1e1a189477f52e98de6218a942c0c3016e01f412c828b05c93e5633b83591db51c369428357250a1684789883106ce21fc1c7836110120ba47ca83611e0601f477892e905c60a1442c8dfd049a1c32942d2850cf63b6a942c8311e422dcc43f4f21871e3c425b9c07d05c60de41698b730d420a2276dc2430b96196c1a0470d80fe01f43868ec31e323b847678ef71de20f7c07b829903e2011488a470d80fe0dcc76d8ee51d96122c1ef83250e193c7e76e8f0901f31bfc07c908e9dff1f6c490826110a13bb675e8eed04f23bfa789cf131e3e238a78bc3731e2d3c7e7718f0500fe3c7c06280c3018219dc1b68f209e273c4c471836d25094ace018801d113e10942258e6911f54a167718f0500fe3c7c06280c301824a14790c5e10d461afc35e861d0aa214847918f210bbe23d2942c0c5018600bc33c8621048e3be679185a71df13c4e48d836d1e2516ae06280c30c3a16ac31044218be21082907c219192534b62f78d2ca41b134c5b240e58516039404e4aad84320a1a177c2ef02160c2a51fca3f155a1754558506993ae171a7a6c63b06112d7e1c290d28f3b078c2b4459383da13de1498232822b13dc08a4143828601ba08ac1151b62164c0bf8d8088f711ec212475388821b46073848316bd164e08a8cbf007e01bc37386cf022a36c465f81090cca41a436889831b0213d40ce917a8ae310e473d44f78cc213dc08a86630cce1d4c3ce84dd09ea45f446e88e11886043408985930b1a08242b8869d0dc601bc65f479d822a19843328c051ca60d5c74c8af28ea7045433090cd187513de2b184f68da319843338f4c89ef1e7414781dd097e045425984f708722d7c65f8e8b19ee3a9424880d70ea606a46c044f7822a13dc26e8e7a89ef155408a84f70da21b9c73d8cbf009601ba3cec1dd03ae1e74332866720ee1fbc3d08111114947960f389bc9e9b2a543308665180a04444cc4db9934204446084ccf8cc619843328c19983230942e88c1e948b0ba4339838f0e1e08145224c1d83b62202609c20522891366331866509b2287e2ea85d718251366331866506d7305c2e98c1c859f267c27a898a822b042433186450c8219843328667022a2a5460288e31886237c08884dd09b2266483481cf059e313c2e88c4906d62bd421a92770b890dae3308667152a191432086490482171c15782a9145a094c9128b0c859f198483488df0cc6310c4718667152a1904324869f0d4a12c457a82cf250a18c462482af055a15b450f8a2d226a2c320ecc2cf047e095a08ac10906d613d426e84f30d4e198c34f866503b2333c0b3816106ae064c97d8569097e12cc0dc8149003e02b404e8cad1b3e35bc7a68ce70df604544cb8db91321333e331810906d613d43338ccf0bae479454681dd2419333e61c8a9303ba04444cb41d982120dac27a8ccf097a198c32286411866232c46392fb0ba6073c0ec8c3509624bf495980d2999f13d408484bd20d24bea1b5c68109e6198c3328bfd0bae174c6018bff06d6199445288a10d4a199c53d866317fa12c425a8bcd199e4bfc5a89145040a082c23a920f13f1333e332866714f626f40b38161171a0d5c09d8ccf15e50dae33288a51142199c53d866317fa0fe42c58441093245145a892ff02ce0d5c1b552ff8c921a7c35292ff0c624bf40d9837ea5ff19246e1837ea50b198446f86a511c61914320869f096212d45f19285039e4bf457a91c10c614a163539284a5fb185493b454b8d4e191c06292a70a954bee3328667131e2a2c0888bfa8f3b199433388a10f3a04443f54eab8ce63aaa97cc35d13112476332891ca5ef089487f52f5843a4bce2f98598a5e314d420e84e8a5df00f48f54ab585da0c2a52ac9bb14aa098455a52ed876e0a541a352eb8d520652972d2e51a094ad633286950a521aaa91bc537246d01460288d1ea0cf17f42f24fb58be64ad27a4d0671f6a3d228dbc5f10b3d45be080851ea0d714dc2774849869a2122834c6a70325419e0c28f48a02340ec2d68ffca01f0a7c11b4c598c9e3162386c5ad053e1c325a1cb43072a2b7a806c49322dd101602183dd08da10147dcc0d70dc93d6629a84f09eab46dc5d24d5999a2403c83385b520d53346668900d0b4a4042668c5ad0b4e41a2666ccd11ab206146664cd1830605fc6684f4d9e9a060c0bf8f589e9b3d340c28fb89e933d540bf8f489f6b060c7da52e9922a1f8410588088e870abc30e41cb83961b3c3a152e781ee04fa91ec47724793c8679085111e3d4b9690482bea5bb06e41d092dd10794b8e1ef848b085d4b86363852f09fa059c2b4816109d60d4c0dc9082a5bf44fc38152dd818a39a42a952db80f201dc7a343b983de09cc1dc52d98be6165a96bd1a104054b566318c1309ea31d284bc49f07da0c825b3c5a7212e1cc436f85d880232d9c2178011075b005c1d6513387ce29aa677c5eb19dd0cae02e805f0655445688a9132a5a71a8414352d18bde0a1a967c12f06394b361a88341068a095c1d082dd10794b2e06f90e50dc90fae1b083eaa593450401c811b062d4a5e8389296a58b0d8418a5297825e140427643eb8bd6) (ReplayFast.packedGroup 6 0x8ac67785f921891e0e1b3806116e60a6c37a83c704b2030c0178257048e079c062801d15060de411583830aee1e0a541c0c5016e01f414485f509851bd6657892916e60e1441880c3018244ec33986510cb6467c35b86f512351bfe1b3807d1cea076c0ca86a307ae0b4c024837885370db414d86ff03f2030c0608cbd07622a0c419880d072a3f32541c29b03f237f4541867715792a0e0fc80c301820a6c1d88cbd0dfe00bc1238255040a2a0c70e85ff871617fa70ecfd10b5a3efa541ceb50ff50a6e37f81f9018a030c060807f0cf224e41ac894108a22a0c76d86a30d7e18742a885211d723afc14d8847122e0e2c70e4ebf91f22144483853d07163f4a14dc07f00fa01cc3018fc71faa3f5c7a88fd905360e4c24580d725dd3ae643d887310da21a4301853d1fb91bfe3f786ff19a3142485946ff818603040fc836d197a0ebc062807f005e37f455e86770ebe091c310855304aa081475a833319a21bfc38790590a22206a75ac70f10512af606080b700fa00b400e85b30bc2141c28186a3157a07a476c4cbd818603045e98a8388a235a20fcc0c301820d547ab8b730ca244ea043c677216a07e2041c5f1150501860418061010e24e44a086a10d461afc54180c5016e130a541c415255116ae420826111e90cce54185a70b4a3fd2043c061066639b40438083124a246c3f085ab1d6a2164130835719793ad63bb80828b5701841998e6d0fc22494041877710b209842d5824b1e013ace42c887f018603041d78607071640b2541ca83205d0cce0438083018a030c19983551ada0b7c16989251236216430d89290fc209842fd8f0a950716b47fc4333810e020c0308a83124a246c74185eb05ae1f8419985990cb60e0c42c8261018a030c78285a50c423c2a199c06101062a0c0438e8305ae1f8448d8925018a01fc1248eb504c221646b491f119a2181c19985ad1e453a0e06180b700fa3a0c1724a83818602dc03e893912821a8454182e4997b3fcc2d6901e810f020c4b980608107018404380830aee4bd475c8ebf018602dc1728eb3115a092465e4ebf8aee031406180c105c644ec32882df25013ae62bb8eb925ea0de275cc577018603041d492f51d67030c05b82e5115a093c75988311e4221fa75acf050b5a3bd2741c5f31505021e06180c1010e0e147418eb5227619447ab89251bc6246a75ac0c301820ec2741c08700c2198c06280c3018215dc7368da1076244ec75986510fc24a042f591130d8a3ffc66c83f90f7a11fc6bc889e997b030c0608b5f22751e0e32892808b5701f4048ceed01223ae41398ebe812309d413b8eee810f018403f807d00e63a0c2d587831062249443f82e31bfa216475a83871dc23c0c7618f191e1a3b3c132826104ce036c24583df034a03dc04885450db2112c389808702ed16ae0308e831d8a3acc2d588728feb210c68b837f197a1fd2762c061018a030c75986210b563b1435e85eb0c6116ae06180c50c4200bc12385ab1df13b1606180c50c42246441489170bfa0e3c78e4eb3818a030c8e4861d0bd61af47594eb59e0a3c5c77145ab8b5a16aa759c5770cee172c93790fe9cff01f473f4d7187160ae46b89033120614f447a4e8380fa0b8c74a83789cdb01f474a4b7386ce2dca6d7cffb0b5a40da6d0c0c301820de41d44b5f8ca2456a5a6cf2f0b163cea3afc07f0c9e1d44736475d8aa21d4629385228e1b181c8164451818603043bb83ae82f311b444f406188a2018406280c3018201fc38687511236211c1aa83af10e60e2c78c89410c3e05e448b47518e1a11440308f130b4a1d442e8875d12521d7c1a88b5f13111d7e42c887f0716434a3aec3551282030c06083af018a187c43d885107163c723a8c0c50186030448a884506aa0ebc438838b1e3a250430f470d8eee114603080839e26030c06084510b5616b448d891701060b8c7ab83b08107030c06083b301051c1606180c50c4116ae06180c50c4216aa37fc373106617fe1c7880a8b57030c017824700fe3bec1998efd0b4a245a228c651018600bc12380c122760dfc041882b122e213c2d683951ded020e6fe80c3005e091c0628621010605e419985ad10520e5442343339dea177c77e41799e06177c78e4083818600bc123807f1e323b4c77d8cd1064a20a2030c0c30182018404186510cf644ea041c061018603040bc81f90666171432d8082866705e406280c30c3907e606280c321c105e603080c3018205e432d913b1282238a0bcc0610182172c0bc8333142e36bc47141798b96018406180c10107090c89d40619e26018403f807d00e61c347ca8dfd25d24a545a686ff1d963acc7668ed51da6144424883df010617fc2288ed708da16ac21f8ed081070a6c28883730ebe1d740fc873b0e2609b484781790106004c38246ff9f2a3a0c6fe92e903561684030807f00fa01cc37f8f251d8e3b9c784848b06e60a6c75a875122be449c8b18da101b2060c77581571d913ad603f92e31e491bfe0d585a100fe124437f8ee51e0e0dcc14d842d00fe3c1c03e8ec509220184039875122be43248b18d8901b63bcc1278f0e8dff168403e86ff0ea2449c76e8edf1d6a0dcc07b908e9dbb1bfc3aa90991dba03dc34883951e3d3b7e2d086ff22be12440d58061018a030c039829b2002458c06d8edf049a463c2e452e98b42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x242408985d70ff21eb406c890c822701f40c880c50186200c49080d90f6d021e734807d032203140618087100624843db88bb01b3392c1f081110bbe071a043ce6900fa064403080c501861754043861b0f5e245c45a87fb1c960f842ef81111f19021e2bb80d9010e213c17192f502ee0e143ec8db510ed021e734807d032203643d083e11c96177c089808702ee0314061807d10ba04440e3c61d1f1905de1b380c5016e47440b385050985021e06280c100fe1f8c3f283831ada19740438e50822701f40c885770f42392c1f085df25ea48fc3e440d98aee39a403e819100fe01cc6f687b30f161e043cd82eb25ea47443c3879904c2377c5e381a70616044c08681770e221c4c0fb86d50e2e01bc7748f071d7a111c06c8545038e0a8c91f4ded8aee392c6f682eb1c9639a497a8e1d04c2466c45b4e1d9cd2466c3e34ded8ffe4bd413087be957b105c90049118fb63bfc55e889a90e317c4438490980c222ec2eb88b288a3018422889110baa2422228c45100c136be25a87e69b4336443ca8d711c9536461a581789ae3345c4198d591ae2098443b4d71930e1f126acc07d0bde37b2609c26115792f4e03e8dec957b01fc03e80891ed23d1c225816f109d246e11088ac87c301fc03e83e112363eec0c28f4e9253246c72580c5018601f42ef8f8d061e08144568620923701fc03e83e11f1523c620b8d411d39224635480c5016e130c438c535083a4aa2422c0611006175c2ea87f923a21fea414c06111f2175c475480980c2226c2eb88908fa714bc27c8cde8f0717cc8c6477580fa1dd2133c01d005e099a3afc06110e2175c43d470d80c221142eb88508bff22a447a9153111111462e985d712310d8e89b8178866701843d785d30f590a6e03087db0bae1f4a133c2d70455018603088e284bb0314060807f24e5018603080c500620c8411ac6770a1236420fcc1111e7d021e06180c10a4e4a9c32e913b16e5018612e8061010e07e411a408784ce0974030834d010e246c43f9137122a17444948989070a378c492426784ba345c06180c1076a0ebc12e8061069a0bd46a88087076a08d43f0891b1a2e216406280c30716249431082610e1908d617a834d0cf242cc2288343029e42da030c08704ba345c06180c1005e091c0bc83a900c22164419884706c617fc808406184ba05e4043806110fe099c43941799a2e3e4a030c087018600bc123825d1a2e03041da83a900c2099c41882f1070e38741b088310cea030c060825d1a2e0ed41d48087005e091c6fe807f04aa095c11a82050442086415989150fc215b405788fb0c7e1314140859116ca05e2133c0c30182345c1d4802f048e031405b807f06c6095412b83370432387417286bd0bc21d7c2a986211ab20ccc82c85110b561f2a030c0c30182097468b83b50752021c017824700c2246c4148363070e095414d82190faa098448b408784ba345c03080c50186030403f85a104ce07e41b18677010e178412183b10d421a8c35f86bd0aa24a1430e8521043209243c1884f10ee1f646b889208f0720ec06180c107620cdc14d86f584c21f2219bc5ff072a203214dc07d0de9099e2d0825d1a2e018403e8859053620c413385c921120cdc1bc87e11b4221fc1c3892504c21bd67b3803d01ae01fc8148b4b204d0cde03e82191aa20934142426780c2097414d88311a2e21642d083070186030403f807d0bf20cdc1388f4b04323d9443f83a9051624541c385f5124a1e0c37a8267161d1e0e48a807f00fa3dfc7ae92b30b163dea37ac0d7007a3ee437186cb041a3fb45a58fee866f20c442c8f8f0fc10a6e68b8859069a0bd41218d5104ae09543f082b3040a09ec492425d80c20314061829b0dea097443f83370f06090c55e88f10b911e0e030829b066e1f8437a825d10fe35b442c8351003a00bc48d878305be09641158cef124a17e42b9868a8f07018414d891b066e1f8437a825d10fe35b442c8929124a17ee2b985fb0d1709842f243378dea018414d825d10fe0d4403e82d31d223a5412b8929122a090c2e8891a84bb1bd4030829b101201f412e83370eee0b5c5e98858866f1bd400e802f066e19ec12190c104562c4219bc06105361f84030829b123624942b983b50dea1ddc42c82610d163aca12ec3b50dea018414d805b018a030c05b807f00fa24a43c187e105ca0ae455e891b124a186c2fd9039206e406c7e58f731b5e122c1ef826104ba097c06b803d227221647d383371ad12af600e802f0cf6090c86090048f07018414d89290dea0ed455e89150ba2246c121867b16be1e0c1c28a2c8f07018414d86f50eee1e0c42c4abd9d0639b23c1c80900fa0eec8a282b3040a0a1237ac78300c20a6c37a887f157a24a441880c3018221641d483871caa42ec1c388091cfe304c7e44e7f80fa0ae45e987e09cab018414d86f510fe20c442c8387018603041d48abd1252202406280b70f7a395473f82b90fc23e7c70384c29cff01f480a870f1eda3a2437d4e5590fe0e1c85d4abd80c20a6c37a887f157a1e0c42c883105ae1f847c89062982720240b788fb1cd246ac45f4bd398260a1255ec06105361bd443f88311012030c0608a830fc21e0c42c83a9070e489473f4a8380fa39523c1c6f5018603045e946f580c20a6c418801d005e2dcc1b383850dea0f1c12c87831d22) (ReplayFast.packedGroup 6 0xe241514559882a46da133c0610baa099c3ea44df90b6474443942a3910a018414d83c1037e1754042807d0546111e29c819485470314061807f005a007409c91d10c3622d43d781111b650a6e42287e684cf47444f641c782de495a043c0610be6087487f859f07f21054089808711361754449411380c224842ea8916810f497c0394085810e021443880730226216c3e288770896105c935922d0f29044e43880c5018202dc1b38501082e130c0f386c70a5e3a746368d6521064b741e94085810a021e43880c5016e17cc47884c2810b021c0948109076a02144388073018602dc03f807d05ca044c401889b12421f6c3db844b01123dbc7b48273061d044e03080730baa044c3df87d5061e105c90f411390e20ae4089830b061e430c6da82e7040a0e141bf8abd108d044e03f807d0ffe1f9c3c5844b01123dba043c5010fa6224466f4085818602dc7b2812f1b220212041c53724f101ce06180c1016e021c68b80831cd204bc4208d9110d2044c0e3882911f23d941b188f50f960b941d48dfd00e5044e0438d17010639a40978061096a222408987cb06c2099c47585d311de14047cc85ab1bfa3f0c12187a51eb6095a133c083010e088413341139ab2021a041c08702263564041418f824e49e2041c0871a2e018414d82a301061f1c3e287870ab6137a041c29b00c2021c04181130546063c1598863110a1e840448361097a0a04102827d1a2e030405b81e91092030c060807d0752111c1dd83c11e920e1c0e187f4888f20ac130880a8547049c7e18e070546206c7089072831f0a6c0438d1700c201fc22388630ab615643d2818f0f21156e03f87cb031e1f0a2acc4470536020c0438d1700c2030c060807f0ab2149c1d785210a7617fc044855b217a43f41c5909308e1156e03e8f671ec60edc2ad45ff9c0220d22adc07d0ef63d4a2acc083111202240438d17108201f42d5906304fe206c10285fe888f1e842238205010e345c14d807d0ab6156443689031086098483188210bff0d3c7c34559810e044c14d8061088e08142ad80c1016e07a403e8559038621746d084f51ec2056c12c455b80c21f1c26f87c4888f0a6c03084470f8e1f143c384dfa46a1f42223c0870106044c14d80c1016e07a468b806109be1e84223855983ee157a26fc88d1206210c3d484518112478a223c1c310b635c453a429b8106021c089806106be05e436290df040a0a6c1e8838500fe19ac85e86b70a7617e431886a90bd614842ff88ea85370b7c089c083010e030c05b811310523d941b0822118ae096417a817905c9044e06180b702263d9414d808585ca0e22039c26100fe01f403982b9010a391c80a438986c23392042c261202e3f047d18f63202a111c0d280f7010a0e241c380a4871b21ec428882d124244443ed4363869e0bd462b429b86c6044e68b845112121c34404811306be05e47a590df053608141218257056609ec46b41139a2e1c34030807f0ebe0e3408984f50ab214ec29284c509be0ffc46744e18a7615621c6c06100fe063e2938e030a41020e03f838d09c2063c08484b5038e14ac290853b01061d7c2ad84b30225156e2ad81c324f21e82041c52b0105138625a808702f20bd427090cf1051138629584b304b90e3603084b303ed071e030882911f217548e888ee831f12d4043818f0d5214ac36182211051063e03e8031031e20a42f8841523e9063e03f8b65098a063c2f884e11211044e0898060831f4aa41fc808309ca2422043c07d005a0074043818f038e04e41c6852d03291dd625e81f6871b021c08487f1233a1fc40438109061e00740168087038e04e40c7807d25d60e34361c061105223e487f85d511dd0e360e387f1031e01f400e802d010e04e497581090eea1f2c10588eb0cc633641c641c7810e04240308e690fe2071c47585d311de0c2c174830f103608141f0c357048609520e3ce69010e04243f881c7233a099e2f584170b3d071e7348061105223e42ea88ef0a02105c2bb90a5240219741028383061a0bac420418f810e0424030802d003a05640a5818f038e04e473487f1105223e42ea88ef082e15dc8528e8d20f6206a0e3c08703ba04a41338060831f021c0848061038e07740c7812904ba384465588a8838f021c08480c1016e00b400e81391c4239a425a87f1038e3a442f781e90d8614bc7ff838da18621020e3c7a5111206fc81087ca810f021c46280611cd2071c133c1f7037e099a151c07d1b39099e2af88ca83ef229427a88ca838f01fc29385630a41044e48385d711fd036604491ba810f231403e819100c2021c06c81c70f161ffc72583e10bbe19ac08987e51d221efc13092610fc5071e03e8191038e1e84030807d1cd2030401681f7116e22d449492211e9213cc104c357029205820fbc1111252235a0e3c07d032222b410281c700c239a43d988b7235e12f448141c780fa064473487a1125204447a483570e1e205206cc07d03221e8403e8e69010e018472583e101b2071c088810f1166174c4de8eb710ba01bc3708f490e6644b41ab9107102a19bc387894b251a0e341938209234d071e03087ff0bbe26f43f281138cd61adc1c2838b05c61f8a06cc7ef010e39a403080d911663a342e98815116a0d5c121825704ce095206cd147119d021e734807d0322018406280c3010e)) (q (ReplayFast.packedGroup 6 0x2ac3f28f3103361fd479c87f11e8206e48da8f288feb06ec7a087f1891a425c79f47e58fca1f9a3f7c0df1d611f9679b824b1d623cbc3f786e9227e1fd479c87e51e5206c47968ac51e651f963f28f410fe2446438091208feb1fc488c87c7833606dc3e38f288fe31b843f78eb08ddb0a5c37647ef8fce1fa606f91fc8fc706c43f18f288fcb06ec0da87e51e591f9e3938f348fcb1c9c3b247e38d223caa3b2cf351d623ce41db829501ba1e2c79792e504e63cca393c24d1e6d1bb631282c4801f019c03080d3051e0aac1538f331e623cd40f8872704661cc437687650bbe003c79f47bf83761efa3edc5c10fb3129c19047d5836e05223e9c2ad094e186a39acf2f169a2d9a393c0610b5a169c79e87351e8908e614782a5054e3cc479c81f1064a1c9c11c420f9d6207bc10285c11e7a3d0c2d080d5017e01043728b4b0dc63cfc07686cb1e6a09cc1078b4d07ce11dc23147d19e7e425c79e4725852209cc9728725234d1f2e06a87908ebb1d742a947c99e6e092c79747c78e0204fa3e2c015002e04fc88282328eaf1d543ab909921f604fc00982328f83068414a86ee810f1f0404387c382a23cda3e0c1551e6d08de876823685330a6479947bf893a4402043c145028e021a3dbc3e91b191ece2d68f428f5f09cc160433186623cda22bc5a50bbe115a3d6c07922151ea62da849322be31ec217801721291e963b187a180c23d0a3cdc0771e550e362d380030719003e2d38f33220e44b4370920508ee3cec59e8eb08007000c00788188f3344b432a47958ac615423c8d1fd1d61114e2298f288f17092c79b478789263d143b19041097628ba3c0d0951e79072e1e283b70342072a3bac5ef05ae2ab23afc75f15ba0e545a0475f871e0e2c565470d96860e3c1c58acc8dff186412c46f5976e07e637a838b03f20e3c56146f5967213d456d8395167d1b0e5cc8979022229a2336c9df13ca13d44f545ff87b635fa2f4cbf318e9153e0c6854e8b573ab474585b51bf5156e02c842482e7035c0b9454f809e04e2239c0530cc61994239447b80ae04e2239c3e708f505ae3318665004205aa1c6c2a119c50e260d28fac86f33a1408a8d14866f0cdc2d385ad1d1d0cde6ff85a51bdd0cce0ad8ca4853711e49024267802a10a2104c1d70ad107e61c5838f159103162a7825d01a502be35e8800810b2abc18c40738872165a030c08500e600c406280af00c212f40fb8cb2815f105c280911306421102039c08500c2007401788cf0ba607e403980af0f8a1f541b382df04ae09641218179045502be00e802f03f202bc183822b119e082c03980610ba60824439826706ae252c406426784aa090c387880c8413007401781f9015e0c1c1158113010902be03981f9010a007401780af04561f94089c36705be0962057c07300c2233c2e980c30182345c1b080af10e621dc1338833101a0bc419b8dde815f0d8403088cf0ba602146c88179130e0b7c25a8109024e06fc12b824306664084449407380c2021446781f900e602bc08982090f8e1efc51084bd0fa1082608980af00c201cc04288cf04121ffc3f48c5d1b5d08263ba92068227007401781f9015e08ac0398085096a082408987bf0f0e27b43ec844b053601fc03e830f1ebe060c7de429b80e607e446787d90896162c237411380e6021446781f9015e082403f84b5003a00bc11580c1016e01f401681130fce1ffc3c58089089611cc2c58f5e822714041da820b061e042425e81128413021425a81f9003a14dc0949292815f0d8468b8061076a233c2e980c3018202bc423820904cf0bd41334209901637f483984f302ca06fc7cb40af86c2345c03083b503f2233c04280730186030403f820907520a6c2b783790f8219bc17883870e9a02bc81e43799cba098483184b5101d0a6e03e87d910560e1c95c90628413345c03083b506c2233c2e980c301820bd4104891704cf090c33d92a084133f0c17a806100e60d840fc88cf0ba608243ea833302de3f82104c2430cf60d044f98256810704d404141f9810a0b5c5414085810a018446d85d7119d05de2c3863e822707a4043c20902cd02160398061018602dc03f807d010a021c089846b04ce22ec49087db098e112c0bb89111dfe1edc7b4829b100607e413c901705ca38f473a81091c2a241a14dc1271f8638f41c641f9810e099c042811300e624842258177228a21420bbc7db117601fc03e802d003a345c0bb880302721edc04481f884cf01cc08988d7089649640398061010e044c46b844b0baa20ec1c4837906a60a6c159826704c209ec2f482050ad6281c2cd426784ce1f5214dc0610baa0a6c13087d509bf090c12b4389810e044c46b883b018602dc17286f5053701cc225807f20fa189480b4267818a030c1bc861d24d105de7038048822705dc44b91d1022505de0bb889b082a099c881897f10a1099e0bb8061113617c403980851176131c8e884151232421c3368573004a0a6a0bbc08700c2175413381770712498c8e8884687131564102826104f618942f2856b0547105488141778546018404382670baa224c1b38177040a0e241bc88350486453c13d43899ada0b8c40783850cde35220bbc06106ce17544498085005a007412c8255048605e437f8b7302720f1c0bb42a380c2021c13385d5018602dc17284df0572) (q (ReplayFast.packedGroup 6 0x4479481a501de04fc3c841038006004422b8102846300447948077034a03bc10780a48353000c0088027005a0a7c08182ad0352122406980eb01da1d9479641a98022000c08182ad08ae16840088f29034a01dc0018f3d041e0f8c7584103a54642242e28659020d000e0088f2900ba083c0d4826304de000c79885c11e8a3d0c7958077034a08c4892913f02063ce43938f35071e1bb2081c0111e5201741378cc71992098c0018f311e5606941078077046246e4893824103520c7c0778035003e009c016829f07660dbc93d85b909aa05ec08190a10aa60a3a118c26300063cc41208027005a0a7c06a82c280070044794823100223ca40d483251e72083c13185a104de0cc418f829f1e6e000c79a83c30761000e758826f04c6168410787ef0006338a198c2a71e6a3ccc3f787ac84df3ac413780ab23f909be07780b100223ca409fc6e1223204fa131c0350e7d07c63fa813e835307c484c86e71d6206a479a87ef23f907c60088f2903e208c60d28f2a83e3004479480ef027906a60088f2901de06a415482a5054e3d147988f391e663d0c2d3908521f61c2449a41a9805a0a7c19141a78e4e3cc2081c4a5093e3d042888f3e80bf1c4463d81f1064a08c2008c03503523d140818767002206a47a282ad1e623ccc0f8820f00be1ecc119405f802206a47a282ad1e62017c79582af1e723ccc1b982a91e6a1fbc0d380d100ee083c07780350e5231ec89387f922c5040e00881a91e8a0ab47988f3303e20aa479a87ef055e3ce40688f2b020a040c1078cc9198e16842db8f3d0ff6098c11941a9802206a479a82a51e663cc4137872906621684883433184de1ca400881a91e6a0a947988f3303e21e0400880d1006a0c82137cf2b002206a479a82a71e723ccc1b982a51e6207c40d380d1041e03bc01a90c9224e09bc0bd85df08d106a61988f3d03523cc400880d1006a0904190433183523cc4758805b1e5600441558f390fde069c03b820f0926449489f8331076e1f1a198c7ef0dda3d0a160c38d1e8506a63f7820f003e00cc0d484930b863cf42d084391e763ac47a18625167a1cd4374913f0dae0b042ec82710b063cdc1b0822a83531fbc75881a700be3cac03b820f22c60044068803503521ea479e41a98642168467141a78022034405e8f2b041e009c01680a7016206a40d38f411e721d8c1558f451d623cc4198900d1e790cc614f800f1e850046013802d053e109c06985bf091e3cfc2dd8f2b033a004479e848f1e7e0cc42d0909686630cc4798805f1e5601dc107802d004e0a7c21380d301aa1514389848f1e7e0dd479c80ef006a1bf418f877d0765004625d8f45005a009c14f842701a603541988f311e56083c2da84930021123e3e58f3d09763d142478443005a009c14f842701a603541ba8f3906623cc47958105041e03bc01a83210b421ce43ae8f408f9712ec7a283311e6216d43e544bb805a009c14f842701a60dd479c8105020600d46648cc723e218742d085b71e7a1f2c79f84bb08c51f2e0168027053e109c06980d506623cc4795820f091600463f280108e73017c03b81a90dfa151418f871307660dbc8474427884e3ccc24480bf06ea3ce41988f311e56083c0168499089a126c79e8f451e8216d40d487ac884f0cc47988f2b020a115c7a284990936125c79e8f410a4a3cfc2da8511084e30aa1bacf2b01de0dd439c87130fce12a425187cb1e811f9e39c871306ea115c79583311e6204140818cc9198e1f9c2d085b71e7a3ccc3fdc1a7041e03bc01a83730f5a1fe60bd848b08d3142c2348f3e8fcf18841ba47d18a16154a3e5cf3f211e0dcc79947678fb23cf239cc3750dce3cac0d38077041e0cc4798805f08ae15140168027053e12243e580d288af009c016829f01aa45d21bac027005a0a7c7a2837501aa034c24d873886eb3d1422b8374875b0eb4217437586ea1ce63598f4086eb170c01a87671e7a0cc479885b500be3cac03b820f034e458c36a915f06ea3ac22e1c493091e1f4222bc5a11e8a3cac0d383311e62017c1078f3303e20dcc22b826f0bbe3cfc3d685bb806a009c016829f0912299c231445780ee083c077873921921c4c8dc817b0926123c2858f3d21423cfa198c331020a040c0198cc9198e091c22b8f3d0b7316ec2e1865e88af331c6648105020600cc12385b91e8a3cac3f3849709363cfc7a08f430a22115c79947e79d6200b4013829f01a603546638cc9020a040c01982470b723d1424985a11e5601dc10783e3005a009c14f80d30fcb06742dfc0eb1e59083e3f2820f1e8a0a5c3f3428f9e82423c79f420f893a1f941478027005a0a7c0698f3305223cd42df820f0f9116fe170861a8b7316e42df47f18aa63d023f2c2991e611f8e0d681a31e521f1e3e18f2c8e630aa48ba44278bf2109c2e440098e6244b43ac86e1085e00240374655864a452c80743758dca0024217429f9d623d0c3f28f31053e037479681b103663ca47958f39064a1f8c1ba9099000e1b9c037429f8caa1f94798819b0fe23cf42d68011053e3ce43e387f5a1e247f23f8c7e51e62195421c8f3b00860a643f28f3100be066c3cd8dd6871b0a841c6465581561fd47a084911e7a1fc432a47f58fca3cc40cd81b903763ca48da8f388fe344b43f28f310fe216848838f328efb11a41b7877c8fe3) (ReplayFast.packedGroup 6 0xb6c1e841038ba2189a07cc4131eb103be20b84ed0cb243ba06ac53709d610fc83540b383761542058c0e70135029690e86b4810f196c326834080bf0abc6df4011830a4bb2007c2a90c5e0b92002c47922da347a001c00f1e621c9c00180051e69003e14c8002800b0a447994003801e03ac0018f2d00223cf402f87c91d6202cc79a8087001e035405e829f1a0a1b843748733227e3ccc56280051e71021e00180b1010e3ca400780d51d620c7c05290f71e61029618f80b1010e3ca400780d51d621e2c797870101dd00460438f29001e124407580111e81000e09d8002800b07bc392400381f23cc43cd80b31e6a021c794800f01aa3ac402d8dd7007600140218041014a3cec797831f000503e60438f29001e1e6c08180f88277003c0438f290207067c2df40f981663cd40438f2913b63ac2001c1fb001e02f405c80b71d62000c12385a100723dc41f28f3f0a1e3cf2077c13d21e23412059c0ed001d02a627a8b8c801f03bc0818f3d015202cc79882931d621fbc02d8f3300f2003c8b186d5167a10e479d400f801e040c79e806709320a7c7a1806101a60abc79c8499053e06bc0d08f410f2a3cb2007cf4502063cf424c80ef015202cc7988eb10fde0a7c07c82c11e861d0400786ed07263ce2077c1031e7a02a40598f311d621fbc79980ef1e8a10e479d80430dca1b847a1912d0b4e441a077c13b1e8202a40598f3105261fbc758808701de3ce40818f3d00ce1e9209dc0a901663cc414987ef1d62021c0778f3902063cf4033829f092a12347a28f3f055e448a043c003053e021c0a44103815202cc7988eb10fde3d0c2d681031e6502ce0598f33055a3d1405487ef1d623d0c312878b1e5e1cac05585df0e823cfc36a923d167a3cea059c065053e448c79f813b01663cf209dc065053e126409d40b380ca0a7c0598f41093604ee3d080d2816701947a180a91d620a7c03080d3093a3d142d282970fc6143a055c2910f5d02a679a8f43034e02a4030829f0b4e16b47a28f3d05521cba054ceb10156018c032806701523cc479e8f37049e3cbc0f680410dca1b8488f912d046602cc21641038f32441a055c1a702763d14030829f0156034c7998103220e44b4370879081570a840308eb1053e034424480ab0e0e0c8c79e40ab9d6202ac054413b80c20a7c02e410784020cd412340f98fde1c8a077cf290356114a055c0dd0f8d02a679480610fde3cd414f810306463cf405580a7015203bc7a0826900ca3cc42d687c50eae10ba077cf2900c21fbc79a829f02060c8c79e80ab01f203bc21680650b5a3cc207cc7550eb2426437580f92241040e75880dd1e5a1f0c79487ef1e6a0a9479882a71e720c941548f450b4e3ccc883912d0dc21cb484c80a7027a03e6002806e81df0a7c06a80610fde3cd43988f450646034c79e84971afe0f7c79f405f9e86018421c8f3b1d62016c033829f1e620a6402f8f3f01de3d1402e8f3504ae2cf4370912d01f23ce40818f2d1e6616bc19281511e51040e3f78003053e06844a8845281f30a7c7a1806100ce017479a87ef09320abc93b80d314ce41dc79684c101f234047a040f983463732077c4391e763d0c79885a71d62010c077405f9e623ac421c8f3b00863d0c02f8f450b4e03be7999107225a1b84037405f87da3ac47a184391e760a7c030806700ba3cd459e86e1225a3ccc88385a10fb1017607687308023122414f85510276445a001cf2b00063cf40088f2900ba083c03b81a502063cc407c8f35027e1fbc2d0805f1e82124413687590759017e0838f39005a03e4013813f0206004495180031e7a017c2458f3f0f0e172a02fc1071e7200b407c8f3500be009c14f87ef0352034c0088f29034a01dc02e820f01de46e48938231063e0ecc1b7817b0a161432118c07702063cc40088f29034a03e479a87ef027e168410786fc820f03e479a81031e6200447948325020d03e607c8f45004e00b414f82a9142a06a607c849d1e8904fe07c8f45093a0a7c07c8f451e6a017c01680272122034a083c05f0fde040c798823100223ca4013802d053e122406980eb1d621be4796405f8fde03e47a281031e62004479481a500063cf410780ef053e03441578f391e660c941b9805f046205ec248850b0fe103e60818f3100223ca40d280031e7a083c2da849301f2041c79a87ef03520c941988f38820f03e40018f3d02063cc42da80111e5208e479940f980063cf40818f310b6a004479480ef004e00b414f813f04c603543f7810701a63cd4192849b092e3ce479b8f411e7e0f0c3a380f884c7000c79e849302063cc40088f29034a01dc02e820f224a43ec84a8cd71d6106a60018f3d0926004479481a5041e01dc0818f310b6a1bf209fc0031e7a124c0818f310b6a004479481a500ee083c18f86fd020f000c79e80111e5203bc013802d053e0354069849b092e3d045a28f3e8207000c79e80111e5203bc013802d00660a7c081810701aa1fbc79a82a513ae1cc41348247092e3d147a0831f1e7e3d0c2d28b44820f040c08380111e52069403b80031e7a083c09f8f451e863ac42d283e2827f01dc0088f29034a083c02e8103020e151484c80ef00660ab4123831f0279041e0018f3d0022009c0168033053e122424984911e8a3d04156824701a60c0408384d50a19040e0d482ab0206)))) (q (q (ReplayFast.packedGroup 6 0x9a6005826881a7002c069426f801641da01cc00b0071047e00590708197082c1b940678bea0264145406585e20e1c337832706ee0ca2031c44b21f100ae32e90d68053002c3144027801609ba00dc40d084d00560058131023d002e00a800b06d22004005c027002a0d9c03282550016088440282050036042418683e305d221546b6882e803700541b3806504aa002c110880f0195002e01383a9003600541b3806504aa1d5c16980290456199c031800a804f1d5c00a806319b6009c015866700170d7c3f78165002a002c033844114da11fc240402b804e1d5c00a8065003600a4169836704560952013ccdb00560054031802700360d9c63687f103b6165409c402b802a01941af802a844b08942f991688fd70d7c3dcc6c711cd1d5e00a806523151a163038b0e8cd314a468840c9a0ca402c2d6905c802b00541ab80c88b2b019c28088ec8193032425e801506c2032a064c0c9225200521d4c50911bd032640b866f10be236406488d1071e019c0328eaf0b91032640b866f1c69029e05386e4818f43c40d240b9824e0bda015c22104a9005600a802b1142031c05c80630a021fc40b2812903d100ae42f806500c614140b281bf101200ac06485050fe204245bb40c98a0a1fc409787ea8057228400ac80110be018c00a802b019214148f081648193217c40080150d0a201401580630192049c8f0815e81932004463885f002a00ac3dc83bc805701940318385067e0e3c41740158cd2231c26b87ff0a0a1fc43ab812700c60594895806700ca018c0158fa920763ff478887531eea1dec00a903e8057199c06480c70752144c00580670056006c22084b30aca165421247ff80c619a4463850509ae1d5c032833f25820e14468919f097a2362334c7ff0d0a1fac868866919d51a1603183071016042440a868502c613cc406928900ca018c1a282e711820c223ffc7ff19d52056084880f8a0a1fc2405c30709ae2004405880d1ce2231c3abc0630ead203640088de8eaf1d5c0b2480b89e620da404cc51067d200e09a906b0cba0c5a3abc1dd0ead200686d8801018e02e4031850923e61bb2400cd610195024e0ef8092838b015c0e247ff8cde205a3fdc5010fdd0eb61b383ac8fdf04bc1af90b70fe205e43f747f180c6058a3f7cd4b0cba0d7c3f787f08ff303441d947f5837e26f23f8c2452592102494b47ef85f2352a3f3c5f116ad0e0620b84ff07021a843518d448fcb14dc27847e38c9a193c27f8cc08fb3419482f85df205503be28080ee8fa72c4c50447cba4fe2a2a3e4c0c11a2e0eba3e3c4f90f8b14bc27847c398d231e463b8fb718a91ece219908889db1cfc27647af8d2a197c269c4d509a51eb60ee85330325134e26980388f5306cc0f447a586be0f3a3d0d075189d000e3728761007e000a000c29301be0004965479d81be439459e41e584b60f5c0f2805e8f370a743924799946228dc2e88a2a8f2b06c40a4478f89221e3a3c8c0790522458a3c7c76f0086050a3c5c65d099e13445578c968f0f194432d85c68f03140407c477d8a0234e20b7c16f230d1dc610e82d711061b44146476780fa0a123b2cde90f791d7601a802302711d5e00d80270ead19569228bac82db19540b647578272058a1adc0770a2212341ad421b8422086c01c465587160e544a941ab835619523a6cb930c0e2e523a3c17f23251d061c5918486ef1d341bb81a5220a441a39fc11d025a00e2244c0eb09111ce60ce9060822f010c08b473588ba4832398c1e725c10916280824488d31b1c234450f8d8e143a14fc6c5053d17062e087d2801f03b4007472f8a6a2fe2396c361241d136626c8cce8a9703042a5472b854e4232394c4971a611c9e1a991588e4b14a465140e3831a038a391c07525b5192e32586530c2e172c253869521421d0c0064711a1fa42ba384c30122fd1c1e06f8b4a8e0317cc90146ff8dfe095a37ec055216106960d292e68df307541e7433d867a0fc2376ca270ed91b762f7891c8c5f01242e1c5f52101114e22992c28b7f198c3c745bb899a23322dcc509015d0916096841909d9080e12282028b6f1b1c3b88cca8b5f13f464745538212064a287c5330f39143630186268a0f19dc1c044bb8a0e0db434744a58bea3ffa247c66321cd122624e805e84df08541374479855a095a234c52f113104ee362813a845f408c7bc8275206105060a08c7f0c0e32020a0c5fd0c0631f200ac0d7007a1b943709119223e01d402d81ad092244846eb8015028208bc217434f869e4b2409590b688af02241404453893a262465780eb00bd10b63638e248207180c08144278a6a13a21f1c2eb06190f0e15582468773092431843b18ada383a1d6c1e506610e9e85e8cb3071b155c1de4375938e24e450843739e9a163a19ac0870b8d0b4616890dc86630b741eb4325833e0722191c65b06020bfc7cd90ee863303841db83730771045e82286dd0a9903ce079811685b72b0482b42c380b60a4c6eb42c1816e03040f4408586c214bc09784eb0cba133c2688084853f17bc95a40e381c6013c04e42998de62b5a147c361192509be653859a84c717bc10d91dc84734ac49238ca71f364a3a119c14705fa0e9a118c57724c9083e17a834f02560c62100c05502c506a610c8848834f01fc03282ad246104fe03f84a11b7904f635083d08277) (ReplayFast.packedGroup 6 0x263c8cb8a8a815302a45ce40ff81fe058a3f2c06105ea0faa3a7d227051113b620880610b2e19642bd84ec8e4f01842cf859908461dca37ec41d1a824bc2170c5eb05c24a7a244c25902ca0b8617087a882774b0c244813a8b2b15ec39f4421817e033c0f443bf891205821a0cbb9170e2eac9338bba820f48e44a44087810e12f4083433598a631ca092c4f517fd041e0838c33024a01841ab8341077e165409486fd09e6323c3f2864f099e106419a823b08411bf6092859506ae041c28085bb0a9244348254595877e04941ab90a90682041c04389910386157429d879b22190efe1a08357024a041c1df80870b2a04a465984f31a362d6c2a4910d071640fc0ec8ae702cd16561a08107132246545ad4341820e0efc5cf4125820e04941fa9220824b041c0928c3c820f04941df81070ba62e8461a82fd1aea0e9a083c3bf0ba604946598ba1186a0d5c03584f3010e07642e983bf024a13d45ae8bff071619948568993025249ac466816302ce1064327865d09a2041c573834089df0e6c5d843bf810e01841d083bf010e107e16f872706a607640308595079d0efe1df808700c20e821f8c3f1186510368a184a11cb10fc688686b8877f0d4404382df027b1b1409e863087430e8c1d083a58962130406941378a3a1a9c32f4123826e048a19ec535054f0a9c27584e9081a1cfa153c535099e047c39f841f09e10a0e35486a30c6107f637e84ee824b021c0fe84bd024907f61a883a4824b049455082430cf601841ab8301105207f2092caa1054e0a0c043867b048601841ab8301067a0e140ec84df04aa0acc16b820506ee04948d083bf128e29f44db845707e229ba1dfc3bf03862512153c307054e07f6043833d070a0d5c141867b04862a840ec84df04aa0acc16b8205024a468465981fd12e22e3c4f28457170a0fc62f6877d082614d48fa41fd8cd602a46378b9b099a07f2153c087067a0e141ab82a68507021c1ab8283074b0b7c26f433d86ae090c33d8061145a3b6c19f8787094e051c03684de85070a0c04342a7a176137a141c4d71542090c33d806106ae0c040ec84df04aa0b5c170837705060e140929155054e13cc3d48166854f0acc15390bb14bd0a9e1dd920b12dd049633d806100921cac1d78147068a057c09283a885070d5c121867b00c23b6c19f8435105909160dd80d2810f09142e985d7010e311a083c061047e08ec083803908120cf422040878cf601841218aa106ae0c0426f8255054e086c04380ed05c9021e030867b06ae090c26f82830cb6021c96683a3086a01748eb434d87e21102122c2451881048e0918038848b17541228c3c84f70d4403081e704f50cd612b89f322b9091612283350cf6090c1a8830103ce018455082830a0a1964329864504aa1bf40b34335848a2a84121867b00c20d5c18084df04aa086c15384bf05c90a9e33d82a705520cd2180c301254909ee36383d307460e841374245986631041228fc304f61754122834d187907f63328695245e07f21a6c2430cf6076c1a984df04aa0b4c14186590ca619142bf81fd22e64972141c35309be0b34121882e84f7175461e8357048609ec122828318b232cc27984f5191e2ff2141c2450486018455084df04aa1d3c153872b05ca0a0c94c821a84f709ec2ea834c84f70d5c4079211070a090c5cf867b05fa0d140a280611542095410d8db51415091613d824518ce175463183a50eb70e6c1a89210874b175463183571766090c33d8aa105fa48441a2838500c2051412a821b1b6a2872122c24518810d361cd8351242230f2122c5d5187a0d5c13d9211074a19ec17e8243068a05141218061105e19643ff8245102d09ee4c88815048619ec550827b16de206455182f5069a20ac1a2427b90360d44121867b00c22a841a58b5b06a2090c3ad84df04aa2a4415982d3040a09ec4dc482b80c2083c415434b85ea0d2c41080fd06891d6e17582430cf6137c12a82d3059a08141868111105e19643298645010e07f41c282450eb627f41308c14905f19ec2e39013086a1872415c82b028a00e2416c14701a520ae11d821304a9083e10f820e90530ddc12a482186ee437a40dcb5b232a2e7a40cd145040a2c4240bd1e917f92056620880f8baa30f2314c6a909d1143e1b3850e884f109c314480d86ce16da405c53919e920261ca90aa900b079c64f44478132111a2dbc6c71c15143e0f18e750b6e143a229c36708a520061c282f2810b13f404242d5858e0b540694567817a159a0a4c16702c6073c0a447af825207740c9407185ba01c2005c00b0f5d134e00584d289db002c27641e58016079237ec00b0df91e2e005878a8437002c10d473f80161cfa32ac00b0ca912260058488869f002c1a745b7801616da229c00b08a501b6005806c810b002c042432380160c8a09fc00b027d1ffe0058c7085a3002c16847f18016448a3dbc00b0f6d0176005805c80bf002c02f47ef8016411a3b9c00b194d031600580c480e3002c0384763801648da3abc00b25f918a6005928a85b3002c16c4595801649da1f5c00b07d5120600592c88473002c11c447f80162bd218dc00b0635109e00587728843002c72043e3801645021d4c00b21e50e1e0058a6686ef002c5574373801610821b4c00b1f350d7e0058dc283a7002c0e9432980162d1a193c00b0ec5)) (q (ReplayFast.packedGroup 6 0xeec24a855703460a5c07087d303921c6c38f86d50dee1b6c3f485d90c222df40ef874b040a205445541df9de209cc7814131862a0c7409883e2802b00541f18316838327bc04841b385be1b144c483d703660ecc1208256821702f405d80bf03be0ecc16840918122246c25e81e50216070404880730cd632cc68b816d82da0ef435c855712b624dc4ce8df112d1079608581c1012201cc4bb892d12a637c468b8966838312f40488d170382042c0f280908383081c085809100e60a0483983ab109a19bc31190d9071e0e3435b8f97092a0a5c07081c1096a028418587cf0f9a43a2185c361056b4adc80e428180e60a04659868103f20ef4856881901c207045648b1d1396207435c86b71fc2182c130835b16d10a060398cb303f20eea103c10b012201cc0f681e586c207920bdc36102f507b60f4866f01521a1a0f4cadb23d22b520f2c4c102f704bc280816702c606c40f4410b8122261c1ae92f903660b7c030825704820e92048c0730122474488983f9021605ec0f284bd0cde4afc34388371065079603080910216444c205841b0962130421392bf00e6474488983f902f633bc2fc84bd0e3219bc8e7417b947224fc6bc89ae82170244456820500e6042c387895882170244456820522260fe48e892bf0e1e08140399197138a35e457240918122042c0f2817b097a19bc34381ed13620e344db41ed952207b45308df121b2294429d829d0e4a1f2a0f6c66f0d0e0e3452f41e5821625140858091152212d40bd89b503ca37c4179881114a507960bd84bd03ca37c44098a5083cb19bc34381e5011213cc4208db714ea0fe44178d3524fe43f20f2cdf105e62044526417b80e628f2085c10b1322042c0bd894b126505ee085807312b1042e0bd8091096a079417485a10c4609b42ec876920e60c2c27981090216043c1848d1b097a0a040f68207251a0e3c4f3428185d219bc1958a45177621bc5c38bab17661a74225853d09961452136c94b13da252c174866f20e60c2c27981090612346c2c585870c7e13148a68a4513ca27a44f1844b238a14620f2c2df02f6061e1748843061105ee0f284b50b42188c03982810bb22bac4e68b25104a208c56e87690dbe19ac1778089224e13c41e09193077a061c15a82b7072605ec2a1826c89e3070c25e8b18850301cc4e38073096a02440f2820b0c020c3c18484f30d02042431d82e71a3616441fc87c709e20a0415982830bf21adc87e838515b20dfc56342818502115c0c283c115a507960488073160a01cc0f28841228a204c4e141e580e6082c0f2914506122b3c173881106fd079610582df0d8a01846db83f9061e180408484f309e20a0c309836703c920d62808d34905f177c2384091905e02444d98a9100e628ec6f88a4f102632cc25e883290270b8c408c061073e0e741d24091905e01cc0488957130a252c4984091905e12d42d0862300e602442ec8bd113fa2bdc36f808905d21bac185810f014201bc5228ec106ce2e42048c82f096a1684039884501221c3c522883481230bbc4e28ae515aa2bec4098811041602246938281056a0adc6db825f056610041fe80a11b32445475d8ec104960242422c82f05be210c387807315e5210e102883a90830814089483b86ce096241bc4f5151520be41b8cb309ea20ba41bc837196613d425e898e906f46ac0888073228e2c1241ac9df04162e42419ca5d071a29f2417c4bd15150fae17d83ea905b0ba47c484c524651dc62f787708e9f1d3c143438da1b20e3c1c6482984420a3a40dc1db0325206656e895d215a2c62407d2ad07651f961fc92008ef704445f491a88e4f13940888a3c8e333aac527445380c2114a32ac15902b60f4a314c2a904ad157e207910289f32a4420f85d514e6112c54d432d84b20cb41294489882e14bc27c83a180c20e8432a84e8810f08141d04073891201cc043855f0c51195626784d1042918a620b85011fce15e426790a48913021c1b186550c5212242ea8a8e8cab195424485d50c522ffa32ac4890c5219542ea8087188a0d5c13d85050bfa2e8438c83f92302486c084899303ba059a38ccfe70af24bd491f8a0c8cab1224314866b0baa33ac61a46538a663fda244c6290ca601cc32a8c4b04f6181c86984891ea919560398c468ca701cc0ba462980e6021c2afc67b048649a486084a70e8619ec1218061219628b2244c2fd24d9108e32d856b0bca09849368a58883f29dc548844b153d0856111821500710e862cd859f0cb218a2191c5f30ca90b8605e80d1098508be6e990a7098501ce25e807283fb007c21187270822198c03085970cb2194c32681fc828b0484835407380e6021c03085eb047200d495f841719b63f9a039c073010e17ac030823906ae051408c8cdb02c501ce043835700e60b5c10e8258820313d45ee40a39f0a3c9c7d887191fb501ce0438061064617ac11c807307421f9420f835703b2081400f84b50146051401a84b1074a45ac3108cdb1fce058c0b283f9021204040df82e103661dec1bf8525091202a43e9880f077a08bc5a886b31c0112262af84e518163f9490c8c0c883f021c1d083570bd6018411c81450b324a7466d84888743018467783a1083d01ce04385eb0cf615dc1218073218113b620b850109d9205e1a983a3028e0cfa40ac4f516b24514545480f89ea) (q (ReplayFast.packedGroup 6 0x27c207cc0a105c203ec07c8107150a37e45544107a0e60b3c387820520e646ac5018c2117ae303c6bc8089071a0fe45cb920106ce470c7bc40f9948e2c7c0f68afc81ab01cc06a85d7030e041c5828a8d20e613cc07c4107830e047c06a85d700e605145488a4114e2041c93a84710a76112c8a18a98828b061c0fc852f095e03542eb800100e62c149198e8d099a04243e383f908721cc40e0814483f3061c06a85d7000234048a181fd1865061e08f80d50bae01cc0f2818713722a44520866f0bfa352491f862b070a298c1598804830f079406a85d700e62c1474681090a0a000404a817783ce220206ac18701aa000429a841300e619ac5858a9318820ba4387925b02ed061e06a80010cd6047c0c389bf152229dc558894d1af202242c5847114ea107c2ef8cd32285061e000811f01aa01cc335818720e63a3438784f30212346c0fc858b188107e60fc894b146627d492f8a1883f32fb410389a4830f274c593896315de2cc4105808914ea11c42ef844b0d6a2c5429d914281ab000408f80d50966079206ac0d5030e26fc53b8ab103f22a120c3c2e90e1e061c105858b1276486c50140d580e62c9c03989d301aa258c8a88aee840f35e451440f9a49603e20fcd1511299061e60b919b1349047e0c3811f03270b4c4064187823e061c8c886d10f05061e0fc85d70baa079408f800100e6061c0c98c3c830f34048a181fd05a62a8c0c38b0483fb30fc5ef9271185107e60f2811f000207d40c98d0122863ebc61c8c4b17c230bc1b38ba9060507d662385d3188107b68d7896283cb00040488cb283bf105c8c84145800219fc5f8846f0002051403984f9066a175c5e18a45165905b62eb8c3c828b01cc2e985d502da2ac208fc145023e08748c886d103ca0a14159800103be01cc38685d51ea9079608f81450be608741718287070a0acc0efc00107762e842ea8ba481fb059c07e81648383193c32c9280832701842808781217e0474267821b00c21cfc11e909a82db2ef45228b26828b3ed408fc001012903560398afd0bae2bda04ac073012a175c5d28b0b148a2a4a04aca8d173e29145824091a0ea175c1fa4001896a024416b80010bde01840a28095050e19ac108811f01aa048410d840919361d8a0a2c0910bde485a000c4b5000104968868c3280030244092872d01221c04260809108a612f40008cb3028a077c2e98aa309ea29fa0a2c091097a32cc00085ef05ae0a1c102807307ea174c38781c8800332cc2798091024a025416b85ef00c2062c000852d050e084426985228003024465984bd07ea168416b85ef04e2188c0398549028a0eac14381f9040a00047f284f50202454c61b4001a06640fc78d824b0002401a0a2c091097a32cc258812500e605140b68205032617e487e87cb1fca1c3c0ccc4f51605064e10881cf012a0b5c03082830326046401c87b3070505b604882d725a1051603080d30c2a09043c38382812b025413141258982024425a82d70bde1d3a087c29d0a41042e0928c348123043c08580910bd6018429b92c7082e07f432c81450ee5024625e810b021e20a40484149985614f461a40918216198c08785eb19b201cc048866b029232cc0fc86b70332181c2d38a91251a2b841d38b1c821712f408781c1012232cc085804902da19ac2dd81e507e2233403085d317421e2c0fa41e580e607946378b008217070425a810b021d079603981e48383043c0e0828f043e13040308361096a027c0f481cf024e12c41d2806d04ae0ab4141929283d3049c0c841c1821e12f402480910cd627bc0b68cb300e61adc0cc85d30c0e169c0f48b24833307240fa81988317481491e844082db01cc3af85d30e19043e25e816d021e17ac276410f898205b40a4817b029202440b684b51966043c0c580730ba607b40e08a63068214a4416418b812205b425a8cb30292043c0fa818b177107d61c68a451549062e04884b514ca09b44ba410f812201cc08785d3038225744e68b1915d62064412882314822b7490a9219232a070c5b5839305de123484783c10e2641e2087c8d31646290c56f8aed1656273c58d882712be0e9c17780890416115c0e18393072209fc0c58db7056e157412f810f07fa14fc36c41e59636174c58c416d82da01840f285eb060a08e20f6c38f23b6181c2d381e9a51a2a420f2ccb3029205b403980910cd607942e981c10c0e486435b838522ae07a44cd8c09163246ac55141e989ea155c57b8f97172107060e08bcf1775079633f92d50392079468b81de83cb19fc4a58a450cd9077e4ff8a8083932c6c27a8af882db32cc33f814900e6024433580610dea1adc0b685d30c0e169c0e085eb0472072494683eb152107260f48961215a2c720e0c81918ca0e345dd416d8cfe19ac37a86b7033205b48568b1b00ca2dc20cccbb509ea1d320a4c09100e60d9c09ec2df04b2095c30c82ad055604f2048c1c100c2024493588cd0832193c08f843903e9042e024807300c2042c0cc4135826a200c18b841908120f8a094c1290a0223342688148833314dc935812903b604c66f28198802b04c410f82130029070625e81c9038201cc0f681c10cfe12d46598091009201cc1d586f507761f4c147836100a20ad20e4c0730122012465981c10756188c0f68681009205f42d080730cfe1bd485e86b7077a) (ReplayFast.packedGroup 6 0x1fec279835d021205640de83cd079e03441fc824902460fcc18142c38a9204640958179005200dc1ae909f05860d9615a87430f660f0c12a42c386ba0c7484f8179025600a40de80d108620d9424e908883ef0e24161413d83ee238a08cc35d023204f21f4d21d07c506f60ac814f0f4a06f403842d18cb6194421985c516be0b4412483d087c7151c35c43cd89ca30121e0d21d028241b21a6c2130cce20843db834c876722bc28f43b188660fa422043ad97ee31e463f83b118490e9e35183cd03290e860b78372872f26b422b8a3682df17442eb89a9165e316c0b78b7a87130e240a485d122190e260a485d118650cc6350833086ef28dc6408b811be22cd21b9c9a718aa2dd40b78b28866b0cd45994365862a095417c824686b7437c28983b28683049c60e413b827643aa19ac9ab16fe05bc62f433187ae038c142432b8a6a121a18dc511184d04ee748813a860b42dc18242c581be0b1490486e4861702146264305a55e058a0e4c1c907a50c0e2be85c923960fda17bc67b14590b46157880e859f03740e642c7893615a204dd12f0662026a161cba918710ad6068913c854306ec3fc80b2851f03ac26142818cee0d9213fc7410e8e430a136c07d051508961108361038209641128263816e030c1724133920a2db43da4121826604843b9425f84c21a12114c2211eca17cc2cc865b045108f61528246847317ac843422984520c6a023c0d7008d04d610883728107020c09a42118af2157a103c4cf0e5d07f606f82c2811b03dc1c44047808e02320fac04305b507b602089d8839703843e041b381c2072a0d8c2a12019064603d86b0830f263c27a898282f7049c032417584320b4c215414584820b1c128412387ee193c2e5411f9cb21034231405780ae109208cc361036502a606187c8812f048c1bb831c812b1274940402986c20f8c014409180023a62043c4592501021600090cc80cb206c29c8190800301cc04b85d500022c1c0438065010a061c0ee91d100c23ed43d68119047212fc7d5408780e60214000814519650216032928709da05ec043406580e6025c2eb8b0500030004032808724d60fe40548a9d0b76025c2eb8c3f17be497c6144065800204bc3fd850100ca01841b08f99021604d40d890b880cb0004030852f010a1ebc0434001800241cc054809120e613cc032808701520004287809480cb02a40008065023d05b623f81e882170d840b34065821602a403280968217025c05485d502d902a6054810b257a1aa420b81f4815305d40858fb503da021c02490730fa602a45a88df1180102a627a84f300921f4c41b8c3716b23a348888109183a02a20c8c1db0322027c94d83ac821707b4043810b082e14dc0facddb0741042e04b85d502ea042c839417b8a0204bc3548cde82eb07b40438533012e018428281dd0f5a042408c82390d4215a429d8e8d23622a4204bc00100e62c2c0fa817b02ea19bc0008097119a131454982e9188218fc2c3830883eb05ec0ba81f5000201841b08135023d05ee0ba9287012f07d4000809682eb07d404381750a0204bc3fd836102f603ac0b34029890200cc01441f580e60004585800103ea021c54982e91cc21eb20fac1f503f3049c3d641f583da01840428187000207d20f6c06103830884962865b05f20bec1b482ba830f021c0c381c08393059407e87d48383021c0e081c900cb141403981e50b42175c0398b05173e019468b8b5a839307042828073010e07240f2c36103ce1fac3b681b718d907260008c4106c21684000807300c22c2c6258ba500ca2d8417b8513023608141bb8db7086611220e0c08703ca061e2bb806106c2061c15d8c5708160f8a0bac00102e904ae10f812b16f106661fc921a830f088c1184145960613d4579411f812241ca083c5f10df903e6084866881ab035441b8a7c81ab13d453d4097a0ea41ca043c0d5010e17c404b8cdb0df9025e06a8087082a440c2bc856b0ab2081400084b323a212dc255811f00e6018411180970baa03e454889bb237e419c91f8a55084e299207cc70f12be2be40e4877a812f081404b89bf15222adc8df8422812f025c4c5899f1bf2258a04bc70f163e2bf427a877a810f000406a8097020e03e420b8145010e2a448d884890f9505162448073161219ac2ea84172362052495e86a919360e8207cc00101aa025c083811f01f226fc53b894d083e48b2083c417099a450c74e8d0081f3000420b80731616021e83982e909e6021c184409781f2041c04b8073147a2a442fe862b05662a443358d49070a17f48ed880514bd041e04b80f90baa047c06a866b020e05148398e8d0e1e265410285fd1a9218ac8ed839705660d1c0c3883b12d9061e26e847512f50516174919b0e1e08140a28c1b17aa28043f28d78828b17f46a4862b23b60e1415988051719041e039809701f2047c4ac80730cd62c2403985fd1a9218ac1c282b3028a271491f8106828b466c8cb863b138e09cc8334107900a2b5204bc107012e19bc8e78a7a812f0ba433790730e1e3a34279820502122914054836704aa025c0b1410780e628f407c85d501aa01cc579895903321c9c3bd83f9040a480458340f980e6000408f80d501f212bc5858a9320e61c3c102899709e6198c33f91ab140630845eb8df11af22d4c1fc86972402166c220867d0cb6))))) (q (q (q (ReplayFast.packedGroup 6 0x54017801d005a37f46d2818f0d521a8c2968bd3010a046c140892511f6227c3f088591cc620c20acc029000a003c25380371b4a05640b690b50cee18a4310416d814602141f78bb721ae0fa20acc005010f10cc30b400f80fe0fb400a400581460eac014800f000a003404381458bda18b443e412796ea2ca40bd8a2a810f021c30b86770215021e05183ab000a0034014800f0a721b2443e8087090a0512043c0291aaa049c32e865b24f20fdc00a40058052003c04387750a72049c0028196810f00a403f801508ba128c30e8617055a05640b68677010d05b605186c90c9621f20acc53908fa05160938196825719446ab411b802a07fc0618620801f003c01481451aa9003e05180291aaa196c396816d010a2edc414865d0756324c10281750256003c1fc811a801f028c1fb800f1a3e0054508806102b1064e15482e482f312c400784790c4105b60148d550e5a01fc00a80230946028c0b681791a3e003c26081e904ae073c0d3417989460b8430f416d8e5a2d7c1208d1f02d9052614c83950de62cea018cf6b0aa100a668b80311aa200a40a2c6510217142471740958bfa3092014c03104320524018821904e2028c1d58307010a2edc0858d5105f60be410c8175012a051401440e581ca0a1a085c1410c2e3fc478e804100de1b8c365820d03de40b2014c02903fe01fc0bc4031821612f4018411b9b6e3132022c08500ea2edc1d58307062a3fac1738587008a09dc0f7811b0fba275410686730e4218fc2648692812f028c04b410b821612cc018417980c2249430e87d88217028c112810a82ef2dd463c8bbf152e31d2085c0311ac2028c085812b8ebe02140bb410b8062028c095810b0d1e025e0428141176e434c04b412386d63092085c12b02ea00c405183ab0cce1a3404285f7176e0e6425f818b0aca048c0b28205021637f401483b10866193c220875107f236dc19a412b8a0a00c2085c3110216075c182412384b204ac12a40318146048c0184175843e3722043c57d2142021a091d24f0a1202bc091876d01d61bb20b7c259047a0952018c0a302f2084c10f8031010a2edc0ba83e8812f02140a08bc523b62cba018c0a302f2088404b8085176e05dc10f820507d205bc62685fd1b6e39e4303837700c22fcc01484330062084c10f84d302de151c2fc86b90b9214ec12482830a3d05de5ba8b2918ee0bc40bb417582ea1cd4016848083071f84130885882f30c5417380a3010a2edc0bc417b9be231da0bccb631fc628420bbcb751bbe28aa08dc11b1409025e05183ab025e4b3c18b82130cba194417d808502f62edc0bb8097040e05e4497921d0a923f4c7ce8f81030626620bdc50309d61a8c2d84179840e14a4291845f22e105de160876482df151c35b4159a05640d413a8f8282930b5c12c412b854a0b92091c0cd02321bfa08dcc231bbe2d5208cc0cd01760b92051c0a3023209ec3fd80a306ba14142598a25010a064c8f287eb0b6e0b340f38165036e0d6c11085f702320cec0bb8311021203f4227834d085a22fc48a889f0a4e48ac8c14119814614140f240a39a2e04ac1ae8119035244dc4248fc3216e0bd41aa82050426046c0518695010a05240ba812300c2134c0b782df195e262412b815906720d320b7c14117e24a0c35b838504b60acc315839682470464095884904260d7485b811b014605d40a48355010a1fec34a82f5226e048c0a0816e82eb1cd4295825d007105be31383ac82930bd41ae8243154205bc415897c82470b7c65781491311028e1ae8119216e046c1aa82f51f8621240d4831f0ff61524042921d08aa05d425a82df195e2624050825702b2052c19c8123014505d608c8355010a04ac0ba806100522a840a09283014905d608c8355010a48742a4835d02de185c0a0905082df0d5417a835d216e1fec33d824315420d2c1a2813d029e41320a4c25702b20ce48268123827a0d3208cc12b02f200a409181490e6a00dc26981191a02062c29241498232048c32b87fb02f207041a0812b005205d4102821902f605241bb833506e605bc73c4149800219ac34187a107ea052431d858e82f710cc0428441066a490c1b94175824604ac0bc8029006e04641ae909f012a05d41e1825107920f1c0e4417586ba0c740bd82d302ea0cc414580e30f4905ee08c812b02f200a4091909f012a0b9c32b87fb03820d040bd800107420dda0bdc1bd0f4205240a0862682930fd433587d3143605ec61681491fca131c6af41bd8a92185c7d983c0812b196c3288433012905ee8d890e318d613d460d4123825605e4014803702320d7409184d30e6a05ec15082b50a3e1a8c117417b823214240bc817b043204ac014812309e632cc1bb803709a60d740de81411be6096e12d86f9076506f60bc812b005200dc269811906ba10cc2be81bd062e19443d982d116be4a0451792ad034e12a43518520837b056432a83cf0d460b34124852307ce0c0a0bdc179025600a401b812309a604641ae831d213e0d9439a81590caa0f3c351852308be374a091c50909e60b0c10c817b024632cc1c283e882f704ac0bd4123823205e40e082c30432152428484f30246185c6598377243a05041d0906e824704640bc82c30a9204ac014835d086615f409183170ca2025604a87b282471424042812b02f200a42be84330232) (ReplayFast.packedGroup 6 0x2f1c42b4315a2c2215a189c3f900f601d403c8d27122648a420e889c862309c4024430596da1e22181c9811716070c5f34301965231a462a880916e90bfe36286dc85f7342c68686aa823f156c7f3400d88d21abc08f91f700190be61fc81090f89048e0918a1f18310bde2eb8c4885eb45145ac42f186a6073a168d18502fe430a14ec6971a5a0a74296846485970a440f78da885870eec8a282b3040a0a1a12ec38f109a0ef415e82b4812f068412e40338cd6025a010c0330041026e0428abe809f013c04d42c18222465c8c0820507f246da15dd18107f2492418742b585d2476c86c870f214612540d1909c855307543ab41f986b207e2090c5eb02410a9e2058fa4854b17f454842a185960a22045c20b1345020e04189988007035c0458002853347ec8e3428386264552140c6ab0c920dfa015c02b070509ee1ce82e2806f00dc011822a801328fc004426b81be09ac020860484ef1d143b0426799022fdc83f8c60814f02f415490688097012c3b787550eb2426437580a72475072e38181cb0e79097607083ca8393010c2a640d581aa072212dc5230a9109166918d210d5504d61088215026908661c58218847b2d8c60291d3152908e6262852323b1081e11c80990a7217cc10e826d23aa081a11cc40f0af24b62117c44b0c6506fe8a2820507760acc9684177a32606fc0bb41d98c2e408a0a1d1a30bc9005e24d8244801307645594007892616d40049095002e001c0a1842e844f369401b87da844b03748d991fe8443142c2a44217880a3dda0f2c1e5138106a61b681a8830f089c10b803880b3061c4cc400f80b2003a10fc085243908662fe86330d7614443a0421386ce356a107d119223e12441339120841b00cc00f822a8307060c49240a381461f0a090c4170242165a103d2450072089c09a42038be615ec10b859c83ff105c74e40ef8bd64b1c07784110b2907e633c85e10d423e9487f86990aee198412190c10e120f9410a41e980c24a420f2ca05022224f20eccabf0ba22ae20e7c24309be205c16f82cd00e210d407d91d683932aac8be8a868383051c0eb8164837b1a8c1e940b181620caa0d4c5030d1904060808bcc832f0154115418f80fa0a220bdd1ad0ec105e665c86fb19e105161698367028905de2a990c282db416c2da9008829f14d428082a6804b1314012413b86ce04ea014c1e706ce1b1c28281c8804f0d9c0f384fd005211a2010c021004d049e2bf8126808b0db4022401b899e006a09bc7e3070100be34a8136804f00bc013414583b60f5a090c659024241aa006ce59001a34d2093c2ff0405047e2348e590d5d042e0b3879502c502e61ff8a0a815302ec2ba40a397de31542258c76812f2f6c33a8c48810728440448be2805b31a44d381c3177d001668b8004802b30441ff8be6800b00140518361012e0bd433d824312fa0bdc1078301028e02a41d787ff055e171a007c05305150016002810b012d002e27f90b2800b345c00584b50009002e0a280a3012e06a40cb820504420504041800b25064aaa005cb7b16ea45e45c0400580160d847e180048017345c1b0800b02160012005c0b901460d8400281a905ea05140b6810900161aa4351852906c62124102821302ee310c624818f1aba0fe4030801508860d3c007802d088205e40a783b90689003e0ec84c10d461aa4218862101a60ee4141843d028e0cfc3958164801705b4084814501721a540518361000a0bd4333800f023e065c10282130442087c0bb84bd0015003e0a28361000a06a405c864f0c9a148c221812707ce0aec0078015802a312490a8c23135632dc5fa41278a4629ac28f400b84ba134c093800a801f02e4097800e802b31dc63a80151a5502e61b080050172042e33c810a817305b408480a3028a05ec0cb8205044202e40bb419786c22124002417b825e05b61b090b7000902e625e921d017217a490c8c4c817305b405c417782ee05ec0c7c5910c7215b42718c1e82f717a48bc8c8117ee454c6124015802a31da007c4cd0a52003c334411f823e283c72c4175924a1ef442c87e1113e304c47d416d8b2236dc2b68c7c81072f2c5df8083178905a68fa804f0161056680c851e828b025c095c0732199049e2c085228237180c93e40b998ee2fbc63a926718a9025e1b0800481072f240b489ea801f003c291407f810a2eda022c5030e1500a687a876c802b2dd41308a2a801f119c006d1332285001600281f90051001601480b90052028c002800d002a063c351808517d6018403f83ab124a2edc3ec400d801e1dd40078045001a14243854045881608e2006c02901460eac002800f012e003404284c1024e01141fc83e707ca101c6f280831f4204ac2b6858d0b22169482a90271efa177c13b8a3481070eac832905d028a16a435b40458052028c002800f010a020c04b800d09820f6401184b50756049c04f81591f42046c095856d02da0ffc2c690250b223dec102804482db2e2c57889f722222fd20acd05321a62fca0a2cb7b025728c463e8df1165d046e6118607183d025e0518148801f00a408d8097001e046c2848096823700a4002800c810f169c2d29002805b193c32683f6803b1a5486a400f825616ca006c7b31aa9001605183ab00520014007800d003a14e40c78015028a021a00ec029000a003c05183ab02b2)) (q (ReplayFast.packedGroup 6 0x3b602786a5051103462d0804f1c3e32947228e4900861c1a067c04f0b82095a05fc08514210246721848319c101f602180411b89013e03e804f00c2394a03ec04f0d4a19241c1806100fa1984126824f1bf632fc70b8cf704da060c0488276814f0fd462140a38d4e1a7c3528cbf1b6233dc72986fb02b606141224073970217f45bf406d997e05cc67b405da43a3a92027c04f095e033c05f80d10d4e198c33086650c8e12c424d806d070e01743f891490a3a02140518c4923b2487412185d104cd01b635386610c8e10d424f84a70a3a021490e81411d51013e042806d0a0a12f425f804f0d4e192434f866100e60b540eb82090a7606e47b5816506ae151c5db86b880e7191432086490cc20464172884b0326275c0538141145a0dfc5db8e6e80db013c039808500da198462786630cc2310c33082d500da051c1ab8e530ba203b4624414785661a9c321869f0d4a24ac14086670cc22edc1dd8a6915c6252c4f540c786ae393a039c04f0d4e190432486610c8e033406383570466051c729834300e606ec0ac921d1c9d031e05d80cd009e1a9c323822506be20f40dd851f04ba06ec6d68d4f1976031c6be4225810a0894324866104fa06e40da8f6b176e32a46cd8d3f1ad6031e06391fe84fb19243308e6704d30dfc5db42258d4e191c29d851f04b907de32486611c7e393c7b5807e83ab06946b340719c8a1e3c721404f8d3e0d9c0fb807103aa0f4c1d18029009d07de16680cf04de0d9c0678e5305ba0b3416f86a70cc6191c11287f104d214740fb8e4e844b033c21a805d2291013e1b382dd05a60b341da86a70d3e191c038819b03aa0f4c059883d02be147c12e8dad197635f4112876b02fa013c679425d8cc2087a076c11904c6191432080ed00ba470417242438cc2185c0a08eac84630e2c16141058d2e2c5c02440f58ce215b489a91db1d1a0e3c8f783bd109a03d4307860d020908a6359927c842b12ec024401da21e00720e5c1c30ab9061e4008c6e81b7036c13c82be823f00dc08f410182022f8a064c36701fa0852043c60f020900e608780870191003e2bc92450be6061c01c800f0b3d05b64bf92f4821f05b4087812b1891043e668816c81c3476c86c8495071e0ba41dd83bd0e1e428c07081a3021d05b60b68ba1160e0e3c0028a8f07760ef407081ca82db289407fc0851891021e043816c812f068414a80970d9e03fa10bc357068507f6173837e803b007412e41cb803a0ad20c4c01d039504ce00e81fc824f00748f5410f803a4272082c01d1b2903fe00e854481f300743774019803a0062057c01d0d5901ee03d8e4c80d712a405940518aee198c33d805100c203e403585970d36090c38490c108660852035c57712aa19ec07c806b08160144030841b0752360c2bb8663087602bc10a40f980a201842bb86630cf6480487f823108161a6c3f78973087602bc093836880a315dc4aa91d1240a41248e885770b0610e478a920125b2410c0288216815f041407f407b822a342a03cc62300ef168400085dc80eb26b42fe89aa808b0424405401d810a09f400e8077008a01ec5b687ce808b01d403c8c8b00f600140c48045060a2a2a022c8e106da01ec00e829d120a03e402280af216a252c5fd84f30c9a46244e488fc81f324144a0881e80f712ec470401d831201ec3c6801d0f2601dc3c288e11282043a03dc189000a1e2400e879300ee1e1407c870f05721ed403d8079040a082c3d58fdf23321ec207cc18900ee03e43c2410f99f61ed203bc1331192238435f810f00ee01ec03c88d50bce34ac46984bd0a0e23dc27d851b117104ce087818900ee01ec09985190f4504ce5b6810f003a01dc03d851910cd043e4708189226204cc13e8229053e1ff44808527021e477a14fcbc116da1e5a114c27d11c20624898829f0f62247c696852704510a7e14e88e1053e0624898807700f601d403c83111a5a17bc29385290f4e2fec6428b691a562a2c47e92f711a50c46898807b00f224142938b69091e243a14fc6bd0d7e241214ec18916da1e7a13ec01d10c104ce4709131003a01ec03c852b171204cc43a85e710f104ce470852b031244c42fa91df171204cc3fe87b104532db44804133826606261148923045209f4114818904520a743ef822900f601e44918b691226081c5e0889c853b08a403b807906220c5a114c01d097608a40248839053a01dc03c837a845308a4391429d90c20e2c41c4229a262026403b807b053e1af42f786dd249a0c4c114829d11161464443429d863a0c52114c09900ee01ec03c8229053a3f1218ec07700f60c74472851b17f50c7603d80751a7a2254453431580ee0c5447e4313853e17bc926831d06250cae0dd80c4862721ac03b807906250c7603b80791a7a219c67e883e853f02645e0829e862b22c470c88e8862733f45ac429f80f601e4447401d803a14c4491801d04fb12f43fe892681f301d403c827c803b007447088c30cae140c03b807b0a36228a00ec0f9000a1b04330829f021e00743cf429f8d821f5c95a87ed23f2228a087c0050fad03e60028807062a248c00280f90f7614b403b807b009209ec04987fd124e173408786491aee3dac25080c481f303e40c4c005100d03e603b8075053e1f7c64288bd03120c4c07c429fa3f222f403d8079053e249c2f38922862f) (q (ReplayFast.packedGroup 6 0x6ec3bf402d8006168400384411baa013c71b86a5065a094c1e182871c2e05ac38e827308d601b2008c6450c8219243308647092e126c2558cb5005e02144e84007997e00440038003009e09640ae804f1c6e39ac02084f30d4e1a7c33086650d4a199c1ea8db103420edc0ad8069048a05f434486c28023000c6ea40078006375465f802d1d160104008802d0b42013c3228641017238dc73585cb2292037c14a8007055a1b9405a80eb0dc23a9488f813f25c63a5a05cc02d088102d60d780c0805b0044001802c80ab0254611402d809e19843328cbf1c6e37547358ea101be010421c85710dca1b9c37486cf227e015409e883b04a600b4120911b1b620ca405a40559baa01040278e3701be1b94374913f0dce1b3c371917709663754020804f1c6e39ac353869f0d4a045412280b901c60f5402a8db0817337540278e370cc61994352828d19ee09e404780b913f103062488126816f013c06f807d01c6045468440118022185c00180b5809e32fc71b8dd51cd63a9475680df00820a540d78495024d02860bd808e80fb013c06f80d719b9016602782528023000c02786a70c921984323849b002202dc06080c3254e1d9c1c180c50966381c04281748023126c001804f0022004c73d8cbf1c6e375406f805901d60ca42b184c308d61b9437191770d9a023c67b87291d2e0f74201807d087a07d4745407d809e1a9c34f86a51d421374122818d0ace055c1e84059809e38dc65f80031baa037c00880131b621b94374913f009e38dc7358ac51c2d00b606f86630cc2199433381a1076e0f144ec81cd171a05f427a802d041629a202ac0df0cc61984332829503420edc4ec81cd171a036c0be855509ea015401683030b12383a02ace5b19ce27641e2817d04e20282009c07d195a013464a40118872000c0278cbf1c6e37547358e8b01be010400383290ac60b84372846b09061b8c67b9177011d001e65f8041009e38dc14a86a70cc61a7c33286a51b620684003848b1d2e11cc1f3847719ee015c0088244800f32fc0278e3701be049a001c0070872000c12586610c8219142e580851892185c19b85aa800f001c000800306ae0d9c00983850c92198413440138006092c009800700c2000c02a8155016a016426c8357019e3f9c01a87d4819f396c26e8e6480b305440aa804f0d4e191432085c706ae2ba402c8e231cb639946cd8d6b01be05fc07940598cc619843328667036e1f54157844d041a09bc073827102e6333402c40b582a2055403086a70cc6191432086610cca32b46488ca9197206dc26e81230b8e0abc5748c8d04de05fc02c40558026001c02a810900c2013c6f08deb193234bc6f387e90dc2447c05a84d909ba37d421e8def041e17fc6fb87491bfd02d6322864101e101560098109000e01843228641016a34fc078804f1a6e0a4c644803f1a7e198426c8055087a351c2d688f31892033c0f98e2a816b004c0038003009e198c32086490cc2199c06883491c4632a472d87e90dc244b40ac800909b21374732843d02ba02d40198687189105662d091071c1103460098109000e0184322864101a203c62e585c7087a0efa068c013000e000c33186610cce002426c8055087a057407f80b58b5a168c6588e731b46136c21b80b480ab042403086610882058424c80eb00be000462485a71d46137473e4013800e004c33086630cce46740044013800e0184001804f0d4e198c32286410d3e198433280d1087a092c2e380f1029a055c0098ca11c6234dc6c98de101ba447471180550ad205e471940138006001c068843d049603c40ab814d0c8a19042e385a100c21a9c331869f0cc219940098cb91922056402a8569197605e63d080a70aae175c61d4159993232240d58ca880ab0abc0dd826f00d5004e001800701a210f412580f102ae053432286410b8e168410280df0fd21b8437386e9225a1b3c89f805502b2004a0b9cdab02f233c40c08d7a8027037c6ee8d331b1e13dc0cf801303e105661388061009e1a9c34f86610cca1a943338291220e0a2415f8df51b16039c1db8de7064e15a418780d480ab037c0ab814d00aa198c33086650cce08341ab822b050607ac0be84f71bea34bc6c583250aaa03540428e8d161903c62d0804f190e34246898d03167a1b8489691071a0d001e001804f0d4e1a7c35280070ae232fc71b804301e2091459b86e1223205346a981a51b0103c6003843d022a3a82003c0030d4e1a7c3528cbf0882056c122800702aa354a003ce8b01a2001c1258dfa800f013c71b80df237a1b841078ea5223203c400389351d5a1d2473540d18c8a190430440918cc619941f384770849000e0018ca51c86034472984391c8a02442d085a51cae051e24e80ed855a186a048ce43087239140278e1f0cc61994048855b07ce392497187590dd61fa2048c04f1c3e037c7218477012238e472440d1809e095a067c293046e2cda01dc6610281000e001804f0d4e198c34f86610cca1a943338e1f194a395c14b804304ae394c0fd8625167a4b2c3708271223e065c2ff82fb1c8a10f472684dd010a3092001c04f04ae033c24e82ad000600ec068861a80770fe439485050881000e0fd80cf07f2013c35386630d3e198433286a50cce03b411581970076387c6528ce11c0a0bec13a8003088205f42798cb303c9) (ReplayFast.packedGroup 6 0x162c09240158cca12f425a8623009e198c3308e331d3e39dc7338295014e010c1628085002a031c1c68b0c8007000402786a50d3e18c421c84c1002e001c311802d000638cc73b8e67167a1ba489f870302a236b2016c32f1bfa1132001c0010c46001c00b84c1097a013c352869f0c62000c01681511b3500b60008623000e005c26084bd009e1a9434f8631000600b400b803b02a236c201dc0070002013c00b803b02a2364a01dc043035e037c14a8b3d024e1ba424686d700f2054484b8da6805b10e40a88d9e800710e402780dd000615c47138061089a47f472d92df0dd1000e02780031c623a840308b3d089a1ba496f8e648007013c353869f0cca1a9433385570392045c5fd8a8b0dce04443678003029a34241db82451a1e01842264017800e000400b8e4f005a365c25e84b5007639342ab8667151619945fd8e4d0cc619840538101022a2f9201dc4c1009e387c02d86230d3e1a9421e86311ca639140308491089a062471f402d802e054c0a5807a802f393c69d80070002005c279816502c612d40718ce10ec21b8488c81d4802f001c726843d087e01c2003ccbb000e32e408a8c870002198425e8ca502ae32442ab8013810a30ea008d21b0649001e65d8007191206b421e843f196232b4248876f0eaa426491d8333190d001e6528155029a32e408a8c868007068c1674001809e198c0018007007600440098ca1008e094c000911b1986189462040018006013c00380110026328402382530cc619840008c790c4a051c66140138076001c00884410006004c02780171c6236ec713858b00de1ba436b802d009e36ec2c584990cc6198433286a5212e0c840538e2d004612cc25f840519ba0a1c04f402d8b4200b200bc003009e094c00180110026037c00386e50dd21b5c01d80170b42446c03b86251bb239f42c5802d8002176a00bc0170006004400980070cc61984333800909b200040168625052e31e4965820b007d00b600380030cc2198c26c86670012005c008802d007f139c6e2403d8ba20bda016c0070cc2198c26c86670012005c01d8011088200b401e85c11cf900f626e90c2805b000c008801301be1b9437087330596051c70d40178006004400980df000e1b94374913f007611046e7802d002e18942e08ea2802f02ac70940118076004491e8e930076004465c804f1c62000c6e78041166e1b8488f84391d0a00b400383df0e0e35fc2d081471d45004621c804f0022014c02e801700d2037405b8d92802f000c01e8007087200ec3a9805d02d6014c008802d00b2018401f8041166e01b437386cf06f205f4073818d1b4607b48228e5f002e3a1a01fc0df02fa039c02d843900b201846e3848b00da00fc67f818d1b0e1fa404b86e71b821b3c00b90451ba100f602e816b00a600440018007087200b402c807d00d2023c6e38cd5007a01b2047c6a5009e0a343318665015a05ac02c86610cce010459b86e322ee01b4674827902e205f423d808503ca3452036c04f00da1c1a034c003009e38a46dd804105b5017602980110006001c21c802d00b2013c33186610cca11ac25984ab090601f402e8e291b7601045a587a10ba2029a02ec07d00ba371c66a803d05b501760208b370dc645dc0478ce90e0e16842d2861b19f1014e0088003009e014c23584770906372c71680a119d9014e0088003000e10e401680590076018402786630cca0174073875308e6014c0be8e811b9638b42128041166e0f6437086e7223e1b3c6bf8e9b093a130c069855503a6066c8bd8da680bb198c33280ad0022000c333805d08f6021491e86a5009e0a3433086650cce372c7168ced1a3209e40f2405d80fa013c0be805d1b9638b46768d05235a05c202ec6a7038a0242008c003000e10e401680590d4e004465a847308ee02440e2806880b3191432082ad0b8a0162008c05d000e013c650803b0872004403086a70d3e028c07387530e3a130c069817d04e215540e98c910ad206cc0dd8ca8814701740b584391962000c64a804f194200b4641806902fa05c4378915f25c601b62d09253048d01a664a804f1942320c13c86a5051a198c33280ad0cc2199c23d808503ca321a02ec43919620f7c0088003192a013c650802d000e11ac2418c83011e1bc48af8d7f25c6330c2d080ec808f32542c58cac807700b40238003009e1a941438003000e10f432086450b8a013c3318661007501663308663009e1a94143803b80021e6401d8e3b1bb209cc70d4047855a03ea016c00300b1001e0168cbf000610fc009804f1c6e375459b86e1223e037c21e8e8b000e011c2b087bf0a963ab40d88dfb05560ca400b80e7014609e467b4047887a3a2c21f8e7b07b63a942488428805b191432086490cc2191c0168497093612bc017808500b900b67508cbf000600b4023804f1c6e37542208e8b01be010437286e1223e4b8c91e8e96808f00b465f8003009e10e471b8dd50026037c37286e10dc644b48bb85931bf6385c13585c1008e3ab42ef8e96808f013c71b818b053611ac0478cf6805b32fc0038003009e1a9c34f86a50b4200b421c85711c6e004c06f86e50dc61b9c36686cf212e0c8474b802307b2011c12284dd080611ac2368cf7050e347a023c0351d2e1a9c33286670c8e1d740be804719ee153c6d88d810a46045c0ce8ea522f6)))) (q (q (ReplayFast.packedGroup 6 0x21459040a1810a2d3a04fc08513b9025e0428b8081230214568408f810a2d52046c08510a5020604289d480fb02144bc407b810a25aa03cc085129d01de042899880cb02144b24055810a2632003cd7907f2001a00fc08505be015400280770282007c2bb82bb010a0b7c0a0800500ee0b4c16e8109022201d40ed80790446019203cd0ff24021aa42f88130803f021400282d305be01dc02a814100f2042408880751c7a0d9c0e7801e80f3021462182d311c628441058367039e0c341748b0c80ef0a9404d4071a426000a02fc4cd000500e634b82fd007100360e0800c80770d4402f401f83b60d9c0af80651036007c01d406f9fd20482036c2a9019101ae08486690005016e02d82fe80d30b5c929405f87361ee202ed1430005016e34c8144808717b43628042804b1b1c0f18212802b00545d285b900b1005602c8015173e016c2e8802480b701642868025846a043a00ac05900b62e0c0028a5f1746218c00a896f004a3ed40fc89e115ae0ba41be82151675009602c85b9174a2e8c2fe810f24ce000c2b986710d6a14ec90a916708862cec0128aa6802b01640028a5f002a043c02e89e1026e46440cc8b8c802b016443181f915ae46ac00a405d974601642dc8ba5000a297c6f185fb070a2cec09b8b8d03fa466a02dc00514be016443185f1026a084402d896f05822e3429a841d020e1f9c27d919109e605a48b784e11739016e02c85b9174a2e8c2fe85f110c6081c08289e1167609841758ddf02920d640fc81d8808b01148614059810a2e9a000c0010ca5014e000862e809f0004252404b8002170a023c00119b1010e00086aa8073000432f401b8756052401c400b801613fc7e7864f0b660db4005ca9d00361df40018781025e042400585f10bea02140218a9513f60c3a021cc771566269c5ba81c71455002e2598413153a1e04096800b0162110c29a850109d213143be8003043e1452005c53508264aa40a782030a0213a426284b3153a006c3be800b043e12d404280030a8e0cd4180856f0c7e145c05286b906e201ca00dc4b3010a1df490e800b0a8e3612005c5350826002c95483570a0249ac41a8781025a047419e84e9003612dc8fa83a9047619648f692d704360942005c00b025617c4621812b00161e0408485f50086011c350831f04160dd2023c0051529010e002830f15290106295800280771f540de402fa34a09cc8f3401583522e32001c015144a2e6c0028a89005e0074001402f805e2c02019c38b037d000e0018014805f334400a402d87c200f2010c20b1a49005e2f68099054212b423f8446802b0214618401181ea0382003c111061a0814900802102dd000e2dc8c2e8003192400b837f000212f4001849b000e013c320869f0b7a0ac40dc83d50692004400a8ca8802f000c00084bd009e1a7c352806b0c61001e00084c1009e1a7c352802d000e069c3184007800e32340278ca100061904324869f1ed606ec0dc81b5195232441ea80110686092c00b8c94805b000425e80030d4e191c12d401786323272003c007002b000425e8003093614ec02786490d3e16f42a48031056202cc28583d50022366c6b580150e723994687815b03ed005633286610cce045406a808521862d8a008c66100fd001e00084bd0982000c24d804f0d4e1904324869f0d4a08fc3188007018a06e410b4007855e0caa001c017000e0004311804f0d3e1a942608003087e18c40088e331cee2cf437086e9223244fc00a8d4f02b6057468e92bb1b5900560278e33005a399c38181531b59004621f843d02aa056c0ae80110fd21b9c00a8d47011a35ca00ac7e90daa1b8406f805b0922083c69481a30f2234ca008c04f1c4e38a469b8d090922012a001c001097a198434f8003002e1a9c32186a506ce0d5c0428011243a399c1408bb6802300043238641096a1914324818b005d000e00184490006199400084bd0962130400b8007009e1a7c33086a50cce005475080d5027a18c47458ea51c6e00b402f80df1aa636c410785570e2e00445fd40158006000425884c1000e013c34f86a500c218c4226805f0066353474f8dab1d0a00548ff40338006110400084b50d4e198c33280ad097a1984333810102c211ec0408194802b083c3704003802e001c000804f0872000c00a80331a8639dc71381ad01be07c407b8d6e806712d425e86630cc219940198ea1014e04041ff90cd180900ce02786a50d3e18c41578647096212d425e84c10d4e018402f83a50336147c23080331c6638c46c98d631c5a155c18d4033896a1a9c323851f08c2010c02786a50d3e18c459e86e10dd2446436b80790066353474f8e931af612343488133063e089c6fa40338cca12f425a86a70cc6198433380a701aa04041ff858506ae02140198aff047244d200ac439000212d425e86630cc2199400a8e5b0082399200ac0030002013c352869f0c6210e400b8007002a350c71380df223a0d5c1138dea802b00040038439002a06bc25a84bd00b6013c33186610cca010c01d8ea11c6e029c08080df052a0ffc3728bfb0dc214fc07c403b800212d425e804f0cc61984332803b1c620106053810107fe00fe0428c048077001c0218001087200540d78647096a12f431186a70cc6199433380df052a2cf43ce81270dd209c424686d700f2047c84b8dcb0a3a) (q (ReplayFast.packedGroup 6 0x35405080f901ae08642f9804f00064734098400f8bfa0004948800f071618cc11786bb00e3110c099400f80c2024c04f821d001d01a60318093008a011c07980a5019e038c00280c1228a081418585fd00d2003e2f985fd25e6167c87f800f07f21c4492f807080d303048a2817d017a0452031c0630029019e55d830a80c70c2c55d8046808b001403180450616018c02380bf00ce01a42b7811c80d3018c02385fd0d15019e18585fb01fd018e002806301c600bc0238067013e0ae4039862a80cf018c05c80dd040a019a023c02f01e100ce01780f100660c2c04985fd247e0052019c07f005e00cc06f80b30ce61adc2fe830a8067011c019800102ed011e019802f012e038c00e80908067040401780050136052405b402f800a039c00a804700664514175802f017d011e0348001008e03aa034c0a7007e486c03b4033802a12f4008803301b22d64034809100fe43648ed8e8d23de038442683bd0a7e0434043406980220374102806881b3036c00a403380220054019808e80e314ec03840a7802a048c0a280d90002011c05385ef096a03941ff87010229039611880a0814f03640728001008e029c25e82f4814f036407283f9040a220c08a83ff0416035c25c80a681cb02fc2aa804b07f20374102820b1106045206ed14501d5036606e803f097a0fe405f800501ca039c06c807681cb001454580c5014e250c8cb8115040a220a06ec01101d6036e002803301cd011e34b8047027a1a842df40d98222045a069d145024e0c3a05ecb0f0c4e18ac132858b068e11d204ec05f024a140427484090005013e32c812b0645005e00b807680630044018839f05c500c601880bd00220b242158017050a0274011804f070500c6008803101a60b4c027c011009e197414386a9000704c4535800281a7008c018865d002e036c06c80dd01a604b409840dd802204ec517830b0cb6194432e81310886481490a813481b71aa402080e481b300c4008804f8082013c32e92d305b204bc09840318062004409d80f080630c2c008810f1ada151a008c011004b03c40b681150616009417e80050bfa09c41b780e721f22c3c087837f0c6e0e14184801501ea1aec1dd83bd03de123415e8030804b0094185402b860e037401540858bf2431c17940438d2e010c0208e8d010a19cc0c340b180ca02c406c84b501b5036604087f501b105461858c0701fd01f6032801d00f9037606e8111018d053e1738637021d04ce29d813282932ebc185412780f6044404740018d5200040758127029205440a7838b0029054600286a9000214e406a80a1019e451417586a923ce4694118827301ad053e35c8635028d053600a80f1029736d405f41498a6603ec0934147a0fe0c2a000c697002e0124000830b008e009417e837f070a024c6b6805980b236d40784141816e0e3c0604099813215a2004c09b01fe002408d413f8416039a09ec1150126051410591090611040600280c081330b1c3e84093802e02fa031c0170a81014e1ff8d24808f005c023404b802e0122018c1a30da500960788015175e03b200bc01722ca16bc3bb80250202151c0b68115061615bc1c182e70c7d00961718017004a04fc09e801780c600c42fa809900a6005c36483a7031e024a018c01100c605046b68547028e0e140188e0d009500c6031814104f60c2c22192052396485407f80310c9e19642e2414782820c2c031812706fe197409880310886485407f414185c6018c09fc30b024e0e0c32e86510cb60bf409880030886481409f8715242a0aac2e780fe80c7018c008c01105c5018e078862300c60504029406382da045418585fd028e018c0644147861649c40684031824e09ec0988003240a472c25090890061051600280e6812714e404c81d1088e09ec049832901a604bc0254141888e076c364413f85c606ec3bc404b824e04ca00bc04b0d8a32f400b413d83ba111a09bcdf101d504d62e280fe8007147c00141338a42000a098c523000504be22d8002825b117c001412b89aa000a093c52d000504962948002824716e401f40398aee19ec01c410f9aea3522015ce8d01a9004601584bd000a04ec008402b8bde488c1c2802b01fe378c185402b82760e1425e84b5040a0c2c0b6810f024600ac8b38383240a06ec17e8a16824704941c1410f822a043c8a98122824b12f41c282fd043e0f8a091cbfb171a42b402a410f821e0ef4067405b8a761e6c10f40118022016a037c013039601da02dc01300b201dc92890ac808b0114073401180b6048c037811501ce0044076405b80b60052091c5ef00b6039c02c82310eee03aa037c06f0ee1047e105830f05f2349208ed1d10229045e0e18298810b02146dc4115810a310a039c08500e501d60428074821f02141814083810a020a084c085047902560428094820b02140a04101810a08b207dc08524a903e6042889e81ef021447140f5810a2372079c08510fd03c60428c4e81db021458640eb810a2d8a073c0851529038e0428b4881bf02145e540dd810a2f6206dc08515e1035e04289f681ab021453c40d1810a2f8a067c085171503260428be6818f02144c040c5810a2682061c085135903060428a688173021452d40b7810a292205ac085150d02ce0428ae28163021457f40ab810a2812053c0851445029604289ea8147) (ReplayFast.packedGroup 5 0x490401e4009822a002404580f080130e2c0018385028202e49208008802702fc001801500ee045400090ad0026001427e811f01cd005e02c80038002000c00b852f00be13f4274923d0261005e00080030a5e1b1c1b384fd03ce009c0e08098800f110c09840038616000c00380f10002151c2fe86b50a7603ec02e400f810611d2001c00d000e00040018d0100b9000e1a8800301f608841788061209d00360058000800f0004005800305be001c1a884de800f0004003800d000a27bc16f830b001e016c2a3811500322a2c06480c50416022400b86b480331b1435c8385198a0f5200bc82f14e9003e18589ef000a003408a800701a2039c105800f01221144032400f800e04dc185400d80024afc0014007827602fa001c003027602fc0038003000233bc38280ee800f0014006800301fe0c2c08a80010ce2181c35a825f00b603aa001c0010a02001c0068105000203fc33880030139001e07f8001020e001c08a400d80020d9c27e800d004d001e08180f0800703ec35a4001828a00640008d6d003e003c0018bfb018a46ac0514003861600040038d6d0006151c00b814f03d217f401f86b5022214f418682050061001e05f8019004a08141058115001e000c01f830b000201dc0a8875b21fe053c2f88367000e0342012c03f001e465c03b401f8002007c01d8019803203aa00fc0290001006600782eb007e466c03b400f8002003c40682b3003e18ac001400f801e0814001800106ce0964159801f0c55003e02580dc8007000c1b3800080070064001800f028a0814069401981e20004001813b003204540078145040a13bc8f280b1008600ac029803e80330004078813b001e0514677801909de02140584019800203c40018cef093a0b7c2f58257055a18848898051054e10fc753806c801f00044f780f0800703c40898001805e03c400a802f0002000c01f800f028a0c2c01285fd02220c3c016838b072202348cd921b05de2ad40a1863b009a178c1ee819100321c4c39d8d890c6e321484786b4805b1adc31b919a804b0c2c03d8075018e0e2c10c86330d7601040384003805e0c2c0018b8d012a00b4012923f015500b60478005171a000402a827f0169000e18580010bfa000c016808d00f6001405c919b024e465c90d82ef05da050c02683fb015e18ac39b82ca805b0054007c02f004a052c00a830b0bfa476c1c2802f004a48fc6b48080800700041b78077000a0422000c005061601a40318093008a000400180d502ee0282001c00f0006045402385fd0066454c31382050059003e03480630126000405a8177011d000e023806900c6024c0228001001e))) (q (ReplayFast.packedGroup 4 0x98a014c003023100066b08000804f1c2c000402580061082010d0b30001007e0018a12803b1a3c00040198d1a000200bc5090001005684580008027000c1d5401180060b92007c5b30001003600187f280130db4000400780062e346018af3003a29ea001ca250003002400081df000a000c00a8009000e0004008805f03fd001e008800d0026000402f812501a202fc00780c50112001c238400f8002003c041807707f201ac8e3401380220034000812500be017409891330fed00460088013097a03ec03080010012048425e806e802702fc03380f0802302fc009801101e2046c07f4011802212f407d804b00dd004e07385a1001a004400480d101c203b401c84c5028e000c05f80fb097a053411480f0802303ac001800900020e2c07b80e7029a007c0908076801300140088009027a045405f80eb01ce04fc8a240098032004c1c8839300220454013800d01ea034405f807700120014073820b05de008422b8309080212f415b863d05da03ec22285148027004c008c1450022005c01240118006004400280e7000214dc00c817701d5009e000800d0139005e0018011004d002600c8009002d009e00c838b01d500960018011003201dc075801f85a20ef200cc003002900260028003070a045400480c300f20e2c065807d00f6) (q (ReplayFast.packedGroup 3 0x2c012828e800700840138019003a000c002800d212e10e424c8fe7051e00d40118a4b0272042a006c01d0042009c00c802d001a110400782e1015a295c085801b1216015a007c003001a110424180270032005435086170516003c1248288801f008400c801a801b07840074003804200740068013003e0124001400d805e003c328837f004200b400c8027000a00c4014800d01d200ac4eb801b064200dc12a4031804200b40028259041a1e54002802d040208ac0fd8256805b00640138021001e007432692f5054600b2017c019004e185a016c2e1005a1bfa001c0030f5100b600188648037000c00d402b8006) (ReplayFast.packedGroup 2 0x12005c00384d7002a1a8c01080010006009c002876d02ce03f4054800b0906065423d400b804e000405480bb019a001c26b80210006006400281671fce1bfc3ae84470021001e01080010006009c0028007001602a43b640038042007401380030252)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36241 : (runProg 6 (evenMask 217) (s36241,get4 s36241 0) p36241).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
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
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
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
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h85 h94 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36241 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4303,(R Z7594 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z5273 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1731,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1731,Z1731⟩,⟨Z2829,Z6448,Z2829,Z2829⟩⟩,⟨⟨Z247,Z4514,Z247,Z247⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5377,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1962 104),(R Z5869 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3079,Z6630,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z422 65),(R Z4659 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R Z5473 u43 43) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6116,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3413,(R (R (R Z6819 u28 28) u68 68) u85 85),Z3413,Z3413⟩⟩,⟨⟨Z654,Z5010,Z654,Z654⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),Z5584,(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R Z2556 u117 117),(R (R Z6286 u77 77) u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3898,Z7006,Z3898,Z3898⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4344,(R (R Z7646 u28 28) u85 85),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),Z5295,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1757,(R Z5783 u117 117),Z1757,Z1757⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6496 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z297,(R (R Z4554 u43 43) u107 107),Z297,Z297⟩,⟨(R u7 Z1148 7),Z5395,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),(R Z5986 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),(R Z6694 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z473,(R Z4712 u117 117),Z473,Z473⟩,⟨Z1352,Z5492,Z1352,Z1352⟩,⟨(R Z2345 u77 77),(R Z6162 u116 116),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3488,(R Z6866 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z713 7),Z5040,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,(R (R Z5620 u43 43) u107 107),Z1584,Z1584⟩,⟨Z2613,Z6320,Z2613,Z2613⟩,⟨(R (R Z4088 u43 43) u107 107),(R Z7185 u77 77),(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4392,(R Z7740 u28 28),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),Z5321,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R Z5804 u43 43) u107 107),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨(R u121 Z2949 121),(R Z6536 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4590 u43 43) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),Z5418,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R (R Z6024 u68 68) u116 116),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u126 Z3303 126),(R (R Z6721 u28 28) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4941,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1389,Z5515,Z1389,Z1389⟩,⟨(R u63 Z2411 63),Z6200,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3547,Z6898,Z3547,Z3547⟩⟩,⟨⟨Z761,Z5206,Z761,Z761⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5643 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2658,Z6366,Z2658,Z2658⟩,⟨Z4196,(R (R Z7332 u77 77) u85 85),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4435 u43 43) u107 107),(R Z7792 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5345,Z1032,Z1032⟩,⟨Z1919,Z5835,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6576,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4615 u43 43) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1227 84),(R Z5439 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6062 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3351,(R (R Z6770 u68 68) u77 77),Z3351,Z3351⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z4962 u117 117),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z5556 u43 43) u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R u104 Z2485 104),(R (R Z6248 u77 77) u85 85),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3670,Z6955,Z3670,Z3670⟩⟩,⟨⟨Z799,(R (R Z5238 u43 43) u107 107),Z799,Z799⟩,⟨(R u1 Z1677 1),(R (R Z5722 u43 43) u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2738,Z6406,Z2738,Z2738⟩,⟨Z4248,(R Z7503 u85 85),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4308,(R Z7603 u116 116),(R u1 Z7 1)⟩,⟨Z873,(R (R Z5278 u43 43) u107 107),Z873,Z873⟩,⟨(R u100 Z1740 100),Z5768,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u63 Z2839 63),(R Z6458 u85 85),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z267,Z4524,Z267,Z267⟩,⟨(R (R Z1126 u85 85) u94 94),(R (R Z5382 u43 43) u107 107),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨Z1977,(R Z5962 u68 68),Z1977,Z1977⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6644,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z440,Z4676,Z440,Z440⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5477 u43 43) u107 107) u117 117),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6126,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3428,(R (R Z6826 u68 68) u85 85),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5017 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1555,Z5603,Z1555,Z1555⟩,⟨Z2570,Z6296,Z2570,Z2570⟩,⟨Z4059,(R Z7059 u77 77),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4352,(R Z7654 u85 85),(R u65 Z26 65)⟩,⟨Z910,Z5300,Z910,Z910⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z5790 u43 43) u107 107),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6506,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z305 7),Z4560,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),Z5400,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),(R Z5994 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3207 126),Z6706,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4724,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5497,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2380 126),Z6174,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3500,Z6884,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z720 7),Z5049,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,Z5625,Z1600,Z1600⟩,⟨Z2621,Z6328,Z2621,Z2621⟩,⟨Z4096,(R Z7248 u28 28),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4405 u117 117),(R (R Z7757 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z997 84),Z5325,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1876,(R (R Z5809 u43 43) u107 107),Z1876,Z1876⟩,⟨(R u121 Z2953 121),(R Z6546 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4595 u43 43) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5424,Z1210,Z1210⟩,⟨(R u57 Z2093 57),Z6032,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3315 u127 127),(R Z6745 u68 68),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z545 u107 107),Z4946,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1393,Z5519,Z1393,Z1393⟩,⟨(R (R Z2448 u107 107) u127 127),Z6208,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3610,(R (R Z6922 u28 28) u77 77),Z3610,Z3610⟩⟩,⟨⟨(R Z780 u12 12),Z5214,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1641,(R Z5648 u117 117),Z1641,Z1641⟩,⟨(R Z2662 u116 116),Z6376,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨(R (R Z4220 u43 43) u107 107),(R Z7344 u77 77),(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4440,Z7822,(R (R Z162 u12 12) u20 20)⟩,⟨Z1044,Z5350,Z1044,Z1044⟩,⟨(R Z1923 u117 117),Z5841,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3018,Z6592,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z368 71),Z4627,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),Z5457,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,Z6074,Z2183,Z2183⟩,⟨Z3357,(R (R Z6781 u68 68) u85 85),Z3357,Z3357⟩⟩,⟨⟨Z602,Z4972,Z602,Z602⟩,⟨(R u84 Z1438 84),(R Z5562 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2503,(R (R Z6256 u28 28) u77 77),Z2503,Z2503⟩,⟨Z3794,(R Z6976 u85 85),Z3794,Z3794⟩⟩,⟨⟨Z808,(R Z5243 u117 117),Z808,Z808⟩,⟨(R u65 Z1694 65),Z5738,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6416,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4276,Z7518,Z4276,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4329,Z7622,(R u1 Z14 1)⟩,⟨(R u84 Z891 84),(R (R Z5283 u43 43) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,Z5772,Z1746,Z1746⟩,⟨Z2848,(R Z6472 u85 85),Z2848,Z2848⟩⟩,⟨⟨Z271,Z4532,Z271,Z271⟩,⟨(R u7 Z1132 7),(R (R (R Z5386 u43 43) u107 107) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),(R Z5970 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3121 u116 116),Z6652,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z459,Z4684,Z459,Z459⟩,⟨Z1322,Z5483,Z1322,Z1322⟩,⟨Z2310,Z6136,Z2310,Z2310⟩,⟨Z3445,(R (R Z6839 u28 28) u68 68),Z3445,Z3445⟩⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R (R Z5023 u43 43) u107 107),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨(R u63 Z1562 63),Z5611,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6304 u85 85),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4068,Z7073,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4364,(R Z7696 u28 28),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),Z5305,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u100 Z1792 100),(R (R Z5794 u43 43) u107 107),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2926 u116 116),Z6518,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4567,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1177 u85 85),Z5405,(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6002 u68 68),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u63 Z3230 63),(R Z6713 u68 68),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z483,Z4927,Z483,Z483⟩,⟨Z1375,(R Z5503 u117 117),Z1375,Z1375⟩,⟨(R u126 Z2388 126),Z6184,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3506,Z6888,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z736 71),Z5195,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1604 u127 127),Z5629,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2630,(R Z6342 u116 116),Z2630,Z2630⟩,⟨(R Z4107 u117 117),Z7287,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4412,(R Z7767 u28 28),(R u65 Z67 65)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5333,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1893,(R Z5819 u117 117),Z1893,Z1893⟩,⟨(R u121 Z2957 121),(R Z6560 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4602 u43 43) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1217,Z5429,Z1217,Z1217⟩,⟨(R u121 Z2119 121),Z6042,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,(R Z6756 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z578 76),Z4952,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 Z1425 84),(R (R Z5542 u43 43) u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6224,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3644,(R Z6931 u77 77),Z3644,Z3644⟩⟩,⟨⟨Z787,(R Z5218 u117 117),Z787,Z787⟩,⟨(R Z1654 u94 94),Z5711,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2667,Z6390,Z2667,Z2667⟩,⟨Z4228,(R Z7363 u77 77),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4448,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1076,Z5367,Z1076,Z1076⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z5848 u117 117),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6600,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4633 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),Z5462,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2188,Z6086,Z2188,Z2188⟩,⟨Z3375,(R Z6797 u68 68),Z3375,Z3375⟩⟩,⟨⟨Z615,Z4984,Z615,Z615⟩,⟨Z1459,Z5567,Z1459,Z1459⟩,⟨(R u57 Z2515 57),(R Z6264 u77 77),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3820,Z6988,Z3820,Z3820⟩⟩,⟨⟨(R u1 Z823 1),Z5262,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5744,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2815 126),Z6424,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4284,Z7538,Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4336 u43 43) u107 107),(R Z7639 u85 85),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),Z5289,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 Z1753 100),Z5777,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6488 u85 85) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z293,Z4543,Z293,Z293⟩,⟨(R u7 Z1141 7),Z5391,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5978 u68 68),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u126 Z3195 126),(R Z6668 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4700,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1338,Z5488,Z1338,Z1338⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6146,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3470,(R Z6850 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z5027 u43 43) u107 107),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1574,Z5615,Z1574,Z1574⟩,⟨(R Z2608 u116 116),(R Z6312 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4080,Z7122,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4387 u43 43) u107 107),Z7722,(R u65 Z34 65)⟩,⟨Z943,Z5316,Z943,Z943⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5799 u43 43) u107 107),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u57 Z2945 57),(R Z6528 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4579,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1197,Z5410,Z1197,Z1197⟩,⟨(R u104 Z2070 104),(R Z6014 u68 68),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z6717 u68 68),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z491,Z4931,Z491,Z491⟩,⟨Z1385,Z5511,Z1385,Z1385⟩,⟨(R u126 Z2394 126),Z6192,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3522,Z6892,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z749 71),Z5202,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z5638,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2652,(R Z6356 u85 85),Z2652,Z2652⟩,⟨Z4114,(R Z7299 u77 77),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4416,Z7779,(R u65 Z71 65)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z5337,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨Z1898,Z5829,Z1898,Z1898⟩,⟨(R u121 Z2961 121),(R Z6568 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4610 u43 43) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5435,Z1222,Z1222⟩,⟨Z2140,Z6052,Z2140,Z2140⟩,⟨Z3324,(R (R Z6764 u68 68) u77 77),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4957 u43 43) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u84 Z1429 84),(R (R Z5552 u43 43) u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6234 u77 77),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3651,Z6938,Z3651,Z3651⟩⟩,⟨⟨(R u76 Z795 76),Z5227,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1659,Z5715,Z1659,Z1659⟩,⟨(R (R Z2689 u20 20) u36 36),Z6398,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨(R Z4240 u117 117),(R Z7387 u77 77),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4459,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5371,Z1088,Z1088⟩,⟨(R u104 Z1954 104),Z5860,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3048 121),Z6620,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4640,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u121 Z1270 121),Z5468,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u100 Z2279 100),Z6098,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3385,(R Z6811 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z623,Z4989,Z623,Z623⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5578,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),(R Z6272 u77 77),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3825,(R Z7000 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z5268 u43 43) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1712,(R (R Z5753 u43 43) u107 107),Z1712,Z1712⟩,⟨Z2825,Z6440,Z2825,Z2825⟩,⟨Z4292,(R Z7577 u85 85),Z4292,Z4292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4304,Z7598,(R u1 Z4 1)⟩,⟨(R Z859 u85 85),Z5274,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1734 u36 36),(R (R Z5758 u43 43) u107 107),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u63 Z2830 63),(R Z6452 u85 85),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z261,Z4516,Z261,Z261⟩,⟨Z1114,(R Z5378 u117 117),Z1114,Z1114⟩,⟨(R u104 Z1963 104),(R Z5954 u68 68),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6632,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4660 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5474 u43 43) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2284 76),Z6118,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3422,(R (R Z6820 u68 68) u85 85),Z3422,Z3422⟩⟩,⟨⟨Z657,(R (R Z5012 u43 43) u107 107),Z657,Z657⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R Z5599 u43 43) u107 107),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2560,(R (R Z6288 u77 77) u116 116),Z2560,Z2560⟩,⟨Z3966,(R Z7007 u116 116),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4345,(R (R Z7651 u28 28) u85 85),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z5296,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1758,(R Z5784 u117 117),Z1758,Z1758⟩,⟨Z2878,Z6498,Z2878,Z2878⟩⟩,⟨⟨Z298,(R (R Z4555 u43 43) u107 107),Z298,Z298⟩,⟨(R u7 Z1149 7),Z5397,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),(R Z5988 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3202 126),Z6698,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z476,(R Z4715 u117 117),Z476,Z476⟩,⟨Z1353,Z5494,Z1353,Z1353⟩,⟨(R Z2346 u77 77),(R Z6164 u116 116),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3489,(R Z6868 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z714 7),Z5042,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,(R (R (R Z5621 u43 43) u107 107) u117 117),Z1585,Z1585⟩,⟨Z2617,Z6322,Z2617,Z2617⟩,⟨Z4091,(R Z7227 u85 85),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4396,(R (R Z7746 u28 28) u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),Z5322,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R (R Z5805 u43 43) u107 107),Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R Z6538 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4591 u43 43) u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1206,Z5421,Z1206,Z1206⟩,⟨(R u104 Z2080 104),(R Z6026 u68 68),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u126 Z3304 126),(R Z6722 u68 68),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z519 u43 43),Z4942,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1390,Z5516,Z1390,Z1390⟩,⟨(R u63 Z2415 63),Z6202,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3548,(R Z6899 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z774,Z5208,Z774,Z774⟩,⟨Z1637,Z5644,Z1637,Z1637⟩,⟨Z2659,Z6368,Z2659,Z2659⟩,⟨Z4200,(R (R (R Z7333 u28 28) u77 77) u85 85),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4436 u43 43) u107 107),Z7795,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1034,Z5346,Z1034,Z1034⟩,⟨(R Z1920 u117 117),Z5838,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6580,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4616 u43 43) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1228,Z5441,Z1228,Z1228⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6064 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R (R Z6772 u68 68) u77 77),Z3352,Z3352⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4963,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u84 Z1435 84),(R (R Z5557 u43 43) u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u104 Z2489 104),(R Z6250 u77 77),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3729,(R Z6971 u85 85),Z3729,Z3729⟩⟩,⟨⟨Z800,Z5239,Z800,Z800⟩,⟨(R u1 Z1678 1),(R (R Z5723 u43 43) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6408,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4260,(R Z7508 u85 85),Z4260,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4316,Z7604,(R u1 Z10 1)⟩,⟨Z882,(R (R Z5279 u43 43) u107 107),Z882,Z882⟩,⟨(R u100 Z1741 100),Z5769,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u63 Z2840 63),(R Z6460 u85 85),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z268,Z4527,Z268,Z268⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R Z5383 u43 43) u107 107),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u7 Z1990 7),(R Z5964 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3118 u116 116),(R Z6646 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z446,(R Z4679 u117 117),Z446,Z446⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5478 u43 43) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2295,(R Z6130 u28 28),Z2295,Z2295⟩,⟨Z3430,(R (R Z6828 u68 68) u85 85),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5018,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u63 Z1557 63),Z5606,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2576,Z6298,Z2576,Z2576⟩,⟨Z4060,(R Z7062 u77 77),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4356 u117 117),(R (R Z7658 u85 85) u116 116),(R u65 Z27 65)⟩,⟨Z915,Z5301,Z915,Z915⟩,⟨(R Z1788 u36 36),(R (R Z5791 u43 43) u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6508,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z306 7),Z4561,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5401,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z5996 u68 68),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z6708,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4921,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5499 u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u126 Z2382 126),Z6176,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3501,(R Z6885 u77 77),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z722 7),(R Z5052 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1601 u127 127),Z5626,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2622,Z6334,Z2622,Z2622⟩,⟨Z4099,(R Z7251 u28 28),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4406 u117 117),(R Z7763 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z998 84),Z5327,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,(R (R (R Z5811 u43 43) u107 107) u117 117),Z1879,Z1879⟩,⟨(R u121 Z2954 121),(R Z6548 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4596 u43 43) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,Z5425,Z1212,Z1212⟩,⟨(R u57 Z2100 57),Z6036,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,(R (R Z6748 u68 68) u77 77),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z573 76),(R Z4948 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1421,Z5534,Z1421,Z1421⟩,⟨(R Z2449 u107 107),Z6212,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3613,(R Z6923 u77 77),Z3613,Z3613⟩⟩,⟨⟨Z782,Z5215,Z782,Z782⟩,⟨Z1649,Z5650,Z1649,Z1649⟩,⟨(R Z2663 u116 116),Z6378,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4224,(R Z7352 u77 77),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4443,(R Z7842 u116 116),(R (R Z163 u12 12) u36 36)⟩,⟨Z1046,Z5363,Z1046,Z1046⟩,⟨Z1924,(R Z5843 u117 117),Z1924,Z1924⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6594 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4628,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1242 57),Z5458,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2185,Z6076,Z2185,Z2185⟩,⟨Z3359,(R Z6790 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z605,Z4977,Z605,Z605⟩,⟨(R u76 Z1439 76),Z5563,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2507,(R Z6258 u77 77),Z2507,Z2507⟩,⟨Z3795,(R Z6978 u85 85),Z3795,Z3795⟩⟩,⟨⟨Z811,Z5245,Z811,Z811⟩,⟨(R u65 Z1695 65),(R Z5739 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2809 126),Z6418,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R (R Z4278 u43 43) u107 107),Z7531,(R (R Z4278 u43 43) u107 107),(R (R Z4278 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4331,(R (R Z7633 u28 28) u85 85),(R u1 Z15 1)⟩,⟨(R u84 Z892 84),Z5285,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1749 100),Z5774,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2857,(R Z6478 u85 85),Z2857,Z2857⟩⟩,⟨⟨Z287,Z4536,Z287,Z287⟩,⟨(R u7 Z1135 7),(R (R Z5387 u43 43) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),(R Z5972 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3123 u116 116),Z6658,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z460,Z4687,Z460,Z460⟩,⟨Z1328,(R Z5484 u117 117),Z1328,Z1328⟩,⟨Z2313,Z6138,Z2313,Z2313⟩,⟨Z3446,(R (R Z6841 u28 28) u68 68),Z3446,Z3446⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R (R Z5024 u43 43) u107 107),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨(R u63 Z1563 63),Z5612,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6306,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4071,Z7076,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4372,Z7702,(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R Z5307 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1794 100),(R (R Z5796 u43 43) u107 107),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2939 57),Z6522,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4568,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z5406,Z1182,Z1182⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6004 u68 68),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨(R u63 Z3231 63),(R Z6714 u68 68),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z484,(R (R Z4928 u43 43) u107 107),Z484,Z484⟩,⟨Z1378,(R Z5504 u117 117),Z1378,Z1378⟩,⟨(R u126 Z2390 126),(R Z6186 u85 85),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3517,(R Z6889 u85 85),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z739 71),Z5198,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1605 u127 127),Z5632,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2631,(R Z6344 u116 116),Z2631,Z2631⟩,⟨(R Z4108 u117 117),(R (R Z7295 u77 77) u85 85),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4413,Z7775,(R u65 Z68 65)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5334,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1894,Z5823,Z1894,Z1894⟩,⟨(R u121 Z2958 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4603 u43 43) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),Z5432,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),Z6044,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,(R Z6758 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z579 76),Z4953,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1426 76),Z5548,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6226 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3645,(R Z6934 u85 85),Z3645,Z3645⟩⟩,⟨⟨Z788,Z5219,Z788,Z788⟩,⟨(R Z1655 u94 94),Z5712,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2668,Z6392,Z2668,Z2668⟩,⟨Z4232,(R Z7367 u77 77),Z4232,Z4232⟩⟩⟩,⟨⟨⟨Z194,Z4452,Z194,Z194⟩,⟨Z1077,Z5368,Z1077,Z1077⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5853 u117 117),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6602,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4634 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R (R Z5464 u43 43) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2242,Z6090,Z2242,Z2242⟩,⟨Z3376,(R Z6800 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z618,Z4985,Z618,Z618⟩,⟨Z1461,(R Z5573 u117 117),Z1461,Z1461⟩,⟨(R u57 Z2518 57),(R Z6266 u77 77),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3821,Z6991,Z3821,Z3821⟩⟩,⟨⟨(R u1 Z825 1),Z5263,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1703 65),Z5745,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),Z6428,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4286,(R (R Z7568 u28 28) u85 85),Z4286,Z4286⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4340,(R Z7642 u85 85),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),Z5290,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1754 100),(R Z5779 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2874 u117 117),(R Z6490 u85 85),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z294,Z4544,Z294,Z294⟩,⟨(R u7 Z1143 7),Z5392,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5980 u68 68),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u126 Z3197 126),Z6670,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4704,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1339 u94 94),Z5489,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6148,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3471,(R Z6853 u68 68),Z3471,Z3471⟩⟩,⟨⟨Z705,Z5036,Z705,Z705⟩,⟨Z1580,(R (R Z5617 u43 43) u107 107),Z1580,Z1580⟩,⟨(R Z2610 u116 116),Z6314,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4084,Z7127,Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4388 u43 43) u107 107),(R Z7734 u28 28),Z35⟩,⟨(R u84 Z945 84),Z5317,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u100 Z1846 100),(R (R Z5800 u43 43) u107 107),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u57 Z2946 57),Z6530,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4580,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1198,(R Z5412 u117 117),Z1198,Z1198⟩,⟨(R u104 Z2072 104),(R Z6018 u68 68),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z6718 u68 68),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z493,Z4934,Z493,Z493⟩,⟨Z1386,(R (R Z5512 u43 43) u107 107),Z1386,Z1386⟩,⟨Z2401,(R Z6194 u28 28),Z2401,Z2401⟩,⟨Z3524,Z6893,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z751 71),Z5203,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5639 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2655,Z6358,Z2655,Z2655⟩,⟨Z4115,(R Z7301 u77 77),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4428,(R Z7780 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,Z5338,Z1025,Z1025⟩,⟨Z1899,Z5830,Z1899,Z1899⟩,⟨(R u121 Z2962 121),Z6570,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4612 u43 43) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1223,Z5436,Z1223,Z1223⟩,⟨Z2145,(R Z6056 u85 85),Z2145,Z2145⟩,⟨Z3325,(R (R Z6766 u68 68) u77 77),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z588 76),Z4959,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1430 76),(R (R Z5553 u43 43) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6236 u77 77),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3663,Z6940,Z3663,Z3663⟩⟩,⟨⟨(R u76 Z796 76),(R Z5231 u117 117),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u1 Z1663 1),(R (R Z5717 u43 43) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6400,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z4244,(R Z7392 u77 77),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4460,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5373 u43 43) u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1957,(R Z5863 u117 117),Z1957,Z1957⟩,⟨(R u121 Z3059 121),(R Z6622 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4644,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),(R Z5469 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2280,Z6100,Z2280,Z2280⟩,⟨Z3386,(R Z6812 u68 68),Z3386,Z3386⟩⟩,⟨⟨Z625,(R (R Z5003 u43 43) u107 107),Z625,Z625⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5579,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R Z6278 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3854,Z7001,Z3854,Z3854⟩⟩,⟨⟨(R u65 Z840 65),Z5270,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1717,(R (R Z5754 u43 43) u107 107),Z1717,Z1717⟩,⟨Z2826,(R Z6442 u116 116),Z2826,Z2826⟩,⟨Z4296,Z7587,Z4296,Z4296⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4306,Z7601,(R u1 Z5 1)⟩,⟨Z864,Z5275,Z864,Z864⟩,⟨(R Z1735 u36 36),(R (R Z5759 u43 43) u107 107),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2833 63),(R (R Z6454 u28 28) u85 85),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z263,(R (R Z4520 u43 43) u107 107),Z263,Z263⟩,⟨(R (R Z1123 u85 85) u94 94),Z5379,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨Z1969,(R Z5956 u68 68),Z1969,Z1969⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6638,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z428 65),Z4663,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5475 u43 43) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6120,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3425,(R (R Z6822 u68 68) u85 85),Z3425,Z3425⟩⟩,⟨⟨Z663,Z5015,Z663,Z663⟩,⟨Z1553,Z5601,Z1553,Z1553⟩,⟨Z2563,(R Z6292 u77 77),Z2563,Z2563⟩,⟨Z4055,Z7031,Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4347,(R Z7652 u85 85),(R u65 Z24 65)⟩,⟨Z908,Z5298,Z908,Z908⟩,⟨Z1763,Z5786,Z1763,Z1763⟩,⟨Z2885,Z6500,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4556 u43 43) u107 107),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1161 71),Z5398,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),(R (R Z5990 u28 28) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),(R Z6702 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4716 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1358,(R Z5495 u117 117),Z1358,Z1358⟩,⟨(R Z2347 u77 77),Z6168,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3491,(R Z6871 u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z716 7),Z5044,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,(R (R Z5622 u43 43) u107 107),Z1590,Z1590⟩,⟨Z2619,Z6324,Z2619,Z2619⟩,⟨Z4092,(R Z7232 u85 85),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4400,(R Z7751 u28 28),(R u1 Z41 1)⟩,⟨Z958,(R Z5323 u117 117),Z958,Z958⟩,⟨Z1873,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1873,Z1873⟩,⟨(R u121 Z2951 121),(R Z6542 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4592 u43 43) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),(R (R Z5422 u43 43) u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2083,(R Z6028 u68 68),Z2083,Z2083⟩,⟨(R u126 Z3305 126),(R Z6725 u68 68),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4943 u43 43) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1391,(R Z5517 u117 117),Z1391,Z1391⟩,⟨(R u63 Z2417 63),Z6204,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3550,Z6900,Z3550,Z3550⟩⟩,⟨⟨Z778,Z5212,Z778,Z778⟩,⟨Z1638,Z5645,Z1638,Z1638⟩,⟨(R Z2660 u116 116),Z6370,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4204,(R (R Z7337 u77 77) u85 85),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4437,(R Z7796 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,Z5347,Z1038,Z1038⟩,⟨(R Z1921 u117 117),(R Z5839 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6586,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4623,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,Z5454,Z1232,Z1232⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6068,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3353,(R (R Z6773 u68 68) u77 77),Z3353,Z3353⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4964,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u76 Z1436 76),Z5560,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u104 Z2495 104),(R Z6252 u77 77),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3754,(R (R Z6972 u28 28) u85 85),Z3754,Z3754⟩⟩,⟨⟨(R u76 Z801 76),Z5240,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u65 Z1689 65),Z5732,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6412 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4264,(R Z7509 u85 85),Z4264,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4320,Z7612,(R u1 Z11 1)⟩,⟨(R Z885 u20 20),(R (R Z5280 u43 43) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1743,(R Z5770 u117 117),Z1743,Z1743⟩,⟨(R u63 Z2842 63),(R Z6464 u85 85),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z269,Z4528,Z269,Z269⟩,⟨(R Z1128 u94 94),(R (R Z5384 u43 43) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1992 7),(R (R Z5966 u68 68) u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u116 116),(R Z6648 u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z450,(R Z4680 u117 117),Z450,Z450⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5479 u43 43) u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2306,(R Z6132 u28 28),Z2306,Z2306⟩,⟨Z3441,(R Z6830 u68 68),Z3441,Z3441⟩⟩,⟨⟨Z689,Z5019,Z689,Z689⟩,⟨Z1558,(R (R Z5608 u43 43) u107 107),Z1558,Z1558⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6300,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4063,(R Z7067 u77 77),Z4063,Z4063⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4360,(R Z7659 u85 85),(R u65 Z28 65)⟩,⟨Z917,(R Z5303 u117 117),Z917,Z917⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R (R Z5792 u43 43) u107 107) u117 117),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u104 Z2912 104),Z6510,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z313 7),Z4562,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1174 71),Z5403,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 Z2059 104),(R Z5998 u68 68),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u63 Z3228 63),(R Z6710 u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u76 Z481 76),Z4924,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1372,Z5500,Z1372,Z1372⟩,⟨(R u126 Z2384 126),Z6180,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3503,Z6886,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z723 7),Z5054,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1602 u127 127),Z5627,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2623,Z6338,Z2623,Z2623⟩,⟨Z4100,(R Z7254 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4407 u117 117),(R (R Z7764 u28 28) u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),Z5329,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1885,(R (R (R Z5812 u43 43) u107 107) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2955 121),(R Z6554 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4598 u43 43) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),Z5426,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2115 121),(R Z6038 u77 77),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,(R (R Z6752 u68 68) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z575 76),Z4949,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1422 84),(R Z5538 u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6218,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3633,(R Z6924 u77 77),Z3633,Z3633⟩⟩,⟨⟨(R Z783 u12 12),Z5216,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1652,(R (R Z5708 u43 43) u107 107),Z1652,Z1652⟩,⟨(R Z2664 u116 116),Z6380,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4225,(R (R Z7353 u28 28) u77 77),Z4225,Z4225⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4444,Z7850,(R (R Z164 u20 20) u36 36)⟩,⟨Z1047,(R (R Z5364 u43 43) u107 107),Z1047,Z1047⟩,⟨Z1931,Z5844,Z1931,Z1931⟩,⟨(R u57 Z3020 57),(R Z6596 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4630,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1244 57),Z5459,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2186,Z6078,Z2186,Z2186⟩,⟨Z3372,(R (R Z6794 u68 68) u85 85),Z3372,Z3372⟩⟩,⟨⟨Z606,Z4981,Z606,Z606⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5564,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u57 Z2509 57),(R Z6260 u77 77),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3799,Z6983,Z3799,Z3799⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5259 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5740,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2812 126),Z6420,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R Z4279 u43 43) u107 107),Z7532,(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4332,(R Z7634 u85 85),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),Z5287,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1750 100),(R Z5775 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2858,(R Z6484 u85 85),Z2858,Z2858⟩⟩,⟨⟨Z290,(R Z4539 u117 117),Z290,Z290⟩,⟨(R u7 Z1137 7),(R (R Z5388 u43 43) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),(R Z5974 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6664,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),Z4688,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1336 u94 94),Z5485,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6142,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3447,(R (R (R Z6846 u28 28) u68 68) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R (R Z702 u77 77) u94 94),(R (R (R Z5025 u43 43) u107 107) u117 117),(R (R Z702 u77 77) u94 94),(R (R Z702 u77 77) u94 94)⟩,⟨(R u63 Z1566 63),(R Z5613 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2605,Z6308,Z2605,Z2605⟩,⟨Z4072,Z7081,Z4072,Z4072⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4380,(R Z7703 u116 116),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),(R Z5308 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1797 100),(R (R Z5797 u43 43) u107 107),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2940 57),Z6524,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4572,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,(R Z5408 u117 117),Z1184,Z1184⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6006 u68 68),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z6715 u68 68) u77 77),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z485,Z4929,Z485,Z485⟩,⟨Z1381,Z5506,Z1381,Z1381⟩,⟨(R u126 Z2391 126),(R Z6188 u85 85),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3519,Z6890,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5199 u43 43) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨Z2632,Z6348,Z2632,Z2632⟩,⟨Z4111,(R (R Z7297 u28 28) u77 77),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4414,Z7776,(R u65 Z69 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5335,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1895,Z5826,Z1895,Z1895⟩,⟨(R u121 Z2959 121),(R (R Z6564 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z334,(R (R (R Z4607 u43 43) u107 107) u117 117),Z334,Z334⟩,⟨(R u84 Z1220 84),Z5433,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),Z6046,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,(R Z6761 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z582 76),Z4955,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1427,Z5549,Z1427,Z1427⟩,⟨Z2454,(R Z6228 u116 116),Z2454,Z2454⟩,⟨Z3647,(R Z6936 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u76 Z790 76),Z5220,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1656 u94 94),(R Z5713 u117 117),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2671,(R Z6394 u116 116),Z2671,Z2671⟩,⟨Z4236,(R Z7369 u77 77),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5369 u117 117),Z1079,Z1079⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5855,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),Z6608,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4636 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1265 121),Z5466,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2254,Z6092,Z2254,Z2254⟩,⟨Z3382,(R (R Z6806 u68 68) u85 85),Z3382,Z3382⟩⟩,⟨⟨Z620,Z4986,Z620,Z620⟩,⟨Z1464,Z5575,Z1464,Z1464⟩,⟨(R u57 Z2524 57),(R Z6268 u77 77),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3823,(R Z6992 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z827 1),Z5265,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1704 65),(R Z5748 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2818 126),Z6434,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4288,(R Z7571 u85 85),Z4288,Z4288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4341,(R (R Z7643 u28 28) u85 85),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),Z5292,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1755,Z5780,Z1755,Z1755⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6492 u85 85),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z295,Z4547,Z295,Z295⟩,⟨(R u7 Z1145 7),(R Z5393 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z5982 u68 68) u85 85),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u126 Z3198 126),Z6672,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4709 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1340 u94 94),(R Z5490 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2342,Z6158,Z2342,Z2342⟩,⟨Z3472,(R Z6855 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z707 7),(R Z5038 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1581,(R (R Z5618 u43 43) u107 107),Z1581,Z1581⟩,⟨Z2611,Z6316,Z2611,Z2611⟩,⟨(R (R Z4086 u43 43) u107 107),Z7142,(R (R Z4086 u43 43) u107 107),(R (R Z4086 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4390,(R Z7735 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R (R Z5318 u43 43) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R (R Z5802 u43 43) u107 107),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u57 Z2947 57),Z6532,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4583,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,(R Z5413 u117 117),Z1202,Z1202⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6020 u68 68),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u126 Z3301 126),(R (R Z6719 u68 68) u85 85),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4935,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1387,Z5513,Z1387,Z1387⟩,⟨(R u63 Z2404 63),(R Z6196 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3545,Z6894,Z3545,Z3545⟩⟩,⟨⟨(R Z754 u77 77),(R Z5204 u117 117),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5640,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2656,Z6360,Z2656,Z2656⟩,⟨Z4116,(R Z7314 u77 77),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4432,Z7781,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1027,Z5342,Z1027,Z1027⟩,⟨Z1902,(R Z5832 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z6572,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4613 u43 43) u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1225 84),Z5437,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2151,Z6058,Z2151,Z2151⟩,⟨Z3326,(R (R (R Z6767 u68 68) u77 77) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z591 76),Z4960,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u84 Z1431 84),(R (R Z5554 u43 43) u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6240 u77 77),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3666,Z6950,Z3666,Z3666⟩⟩,⟨⟨(R u76 Z797 76),Z5233,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u1 Z1666 1),(R (R Z5718 u43 43) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6402 u85 85),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,⟨Z4245,(R Z7396 u77 77),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4462,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5375,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1960,(R Z5864 u117 117),Z1960,Z1960⟩,⟨(R (R Z3069 u107 107) u127 127),Z6626,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4651,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z5470,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2281 76),Z6104,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3388,(R Z6817 u68 68),Z3388,Z3388⟩⟩,⟨⟨Z652,Z5006,Z652,Z652⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5581 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),(R Z6282 u77 77),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3866,Z7002,Z3866,Z3866⟩⟩,⟨⟨(R u65 Z845 65),Z5271,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1718,(R (R Z5755 u43 43) u107 107),Z1718,Z1718⟩,⟨(R u63 Z2827 63),(R Z6444 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨(R Z4299 u117 117),(R Z7588 u28 28),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4307,Z7602,(R u1 Z6 1)⟩,⟨Z869,(R (R Z5277 u43 43) u107 107),Z869,Z869⟩,⟨(R u100 Z1739 100),(R Z5764 u117 117),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u63 Z2836 63),(R (R Z6456 u28 28) u85 85),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z265,Z4523,Z265,Z265⟩,⟨(R (R Z1124 u85 85) u94 94),Z5380,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z1975,(R Z5958 u68 68),Z1975,Z1975⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6642,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z436 u77 77),Z4664,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1288,(R (R Z5476 u43 43) u107 107),Z1288,Z1288⟩,⟨(R u76 Z2287 76),(R Z6122 u85 85),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3427,(R (R Z6823 u68 68) u85 85),Z3427,Z3427⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5016,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1554,Z5602,Z1554,Z1554⟩,⟨Z2564,Z6294,Z2564,Z2564⟩,⟨Z4056,(R (R Z7056 u77 77) u85 85),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4349,(R Z7653 u85 85),(R u65 Z25 65)⟩,⟨Z909,(R Z5299 u117 117),Z909,Z909⟩,⟨Z1765,(R (R Z5789 u43 43) u107 107),Z1765,Z1765⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z6502,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z304 7),Z4559,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5399 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),(R (R Z5992 u28 28) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3205 126),(R Z6704 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4723,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5496,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2377 126),(R Z6172 u77 77),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3498,(R Z6878 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z719 7),Z5045,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R (R Z5623 u43 43) u107 107),Z1591,Z1591⟩,⟨Z2620,Z6326,Z2620,Z2620⟩,⟨Z4095,Z7247,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4404,(R Z7756 u28 28),(R u1 Z42 1)⟩,⟨Z969,Z5324,Z969,Z969⟩,⟨Z1874,(R (R Z5808 u43 43) u107 107),Z1874,Z1874⟩,⟨(R u121 Z2952 121),(R Z6544 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4594 u43 43) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1209 84),Z5423,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2089 57),Z6030,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3306 126),(R Z6728 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z525 76),Z4945,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1392,Z5518,Z1392,Z1392⟩,⟨(R Z2423 u43 43),Z6206,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3609,(R (R Z6920 u77 77) u85 85),Z3609,Z3609⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5213 u43 43) u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1640,(R Z5647 u117 117),Z1640,Z1640⟩,⟨(R Z2661 u116 116),Z6374,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4216,(R (R Z7342 u77 77) u85 85),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4439,(R Z7821 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z5348 u117 117),Z1041,Z1041⟩,⟨(R Z1922 u117 117),Z5840,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6590,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4624,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1235,(R (R Z5455 u43 43) u107 107),Z1235,Z1235⟩,⟨Z2164,Z6070,Z2164,Z2164⟩,⟨Z3355,(R (R Z6776 u68 68) u77 77),Z3355,Z3355⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4966,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5561,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u104 Z2500 104),(R (R Z6254 u28 28) u77 77),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3756,(R Z6973 u85 85),Z3756,Z3756⟩⟩,⟨⟨(R u76 Z803 76),Z5241,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u65 Z1692 65),Z5736,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6414,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4272,Z7513,Z4272,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4328,(R Z7621 u116 116),(R u1 Z13 1)⟩,⟨(R Z887 u20 20),(R (R (R Z5281 u43 43) u107 107) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,Z5771,Z1744,Z1744⟩,⟨(R u63 Z2843 63),(R Z6468 u85 85),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z270,Z4531,Z270,Z270⟩,⟨Z1129,(R (R Z5385 u43 43) u107 107),Z1129,Z1129⟩,⟨(R u7 Z1993 7),(R (R Z5968 u68 68) u77 77),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3120,Z6650,Z3120,Z3120⟩⟩,⟨⟨Z457,Z4683,Z457,Z457⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5481,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2308,Z6134,Z2308,Z2308⟩,⟨Z3443,(R Z6833 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z691,(R (R Z5022 u43 43) u107 107),Z691,Z691⟩,⟨(R u63 Z1560 63),Z5610,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6302 u85 85),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4064,(R Z7070 u85 85),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4362,(R Z7672 u85 85),(R u65 Z29 65)⟩,⟨Z935,Z5304,Z935,Z935⟩,⟨(R Z1791 u43 43),(R (R Z5793 u43 43) u107 107),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u104 Z2914 104),Z6512,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z314 7),Z4564,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5404 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6000 u68 68),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z3229 63),(R Z6712 u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u76 Z482 76),Z4926,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1373,Z5501,Z1373,Z1373⟩,⟨(R u126 Z2386 126),Z6182,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,Z6887,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z725 7),Z5193,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1603 u127 127),(R Z5628 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2629,Z6340,Z2629,Z2629⟩,⟨Z4104,Z7262,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4408 u117 117),(R (R Z7766 u28 28) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z1007 84),Z5330,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1888,(R (R Z5814 u43 43) u107 107),Z1888,Z1888⟩,⟨(R u121 Z2956 121),(R Z6558 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4600 u43 43) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),(R Z5427 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2117 121),(R Z6040 u77 77),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z6755 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z576 76),Z4950,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1423 76),Z5540,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2451 u127 127),Z6222,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3642,(R Z6926 u77 77),Z3642,Z3642⟩⟩,⟨⟨(R u76 Z785 76),Z5217,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1653 u94 94),Z5710,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2665,Z6386,Z2665,Z2665⟩,⟨Z4227,(R (R Z7359 u28 28) u77 77),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4447,(R Z7852 u116 116),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1049,Z5366,Z1049,Z1049⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z5845,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3022 57),Z6598,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z387,Z4632,Z387,Z387⟩,⟨(R u57 Z1245 57),Z5461,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2187,Z6080,Z2187,Z2187⟩,⟨Z3373,(R Z6795 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z609,(R (R Z4982 u43 43) u107 107),Z609,Z609⟩,⟨Z1447,Z5566,Z1447,Z1447⟩,⟨(R u57 Z2512 57),(R Z6262 u77 77),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3800,Z6986,Z3800,Z3800⟩⟩,⟨⟨(R u1 Z817 1),Z5261,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5741,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2813 126),Z6422,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R (R Z4280 u43 43) u107 107),Z7533,(R (R Z4280 u43 43) u107 107),(R (R Z4280 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4334 u43 43) u107 107),(R Z7637 u85 85),(R u1 Z17 1)⟩,⟨Z897,(R Z5288 u117 117),Z897,Z897⟩,⟨(R u100 Z1752 100),Z5776,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6486 u85 85) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z291,(R Z4540 u117 117),Z291,Z291⟩,⟨(R u7 Z1139 7),Z5390,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5976 u68 68),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6666 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4696 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1337 u94 94),Z5486,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6144,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3469,(R Z6849 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R (R Z5026 u43 43) u107 107),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨(R u63 Z1571 63),Z5614,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2607 u116 116),(R Z6310 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4079,(R Z7107 u85 85),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4386 u43 43) u107 107),Z7717,(R u65 Z33 65)⟩,⟨(R Z942 u20 20),Z5310,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1817 u107 107),(R (R (R Z5798 u43 43) u107 107) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2941 57),(R Z6526 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4576 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1196,Z5409,Z1196,Z1196⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6008 u68 68),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z6716 u68 68),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z486,Z4930,Z486,Z486⟩,⟨Z1384,Z5510,Z1384,Z1384⟩,⟨(R u126 Z2393 126),Z6190,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3521,(R Z6891 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z748 71),Z5201,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z5635,Z1614,Z1614⟩,⟨Z2651,Z6352,Z2651,Z2651⟩,⟨Z4112,(R Z7298 u77 77),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4415,Z7778,(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z5336 u117 117),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1897,(R Z5828 u117 117),Z1897,Z1897⟩,⟨(R u121 Z2960 121),(R Z6566 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4608 u43 43) u107 107) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1221 84),(R (R Z5434 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2136,Z6048,Z2136,Z2136⟩,⟨Z3323,(R Z6763 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z584 76),Z4956,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5551 u43 43) u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2461,Z6232,Z2461,Z2461⟩,⟨Z3649,Z6937,Z3649,Z3649⟩⟩,⟨⟨(R u76 Z791 76),Z5222,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R Z1658 u94 94),Z5714,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2677,(R Z6396 u116 116),Z2677,Z2677⟩,⟨(R Z4239 u117 117),(R Z7382 u77 77),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4456 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5370,Z1082,Z1082⟩,⟨(R u104 Z1951 104),(R Z5858 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3046 121),Z6618,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4639,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),Z5467,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2264 u12 12) u36 36) u43 43),(R Z6094 u116 116),(R (R (R Z2264 u12 12) u36 36) u43 43),(R (R (R Z2264 u12 12) u36 36) u43 43)⟩,⟨Z3384,(R Z6809 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z621,(R Z4987 u117 117),Z621,Z621⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5577 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),(R Z6270 u77 77),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3824,(R (R Z6999 u28 28) u116 116),Z3824,Z3824⟩⟩,⟨⟨(R u1 Z828 1),Z5266,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1706,Z5750,Z1706,Z1706⟩,⟨(R Z2821 u117 117),Z6438,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4291,(R Z7572 u85 85),Z4291,Z4291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4343,(R (R Z7645 u28 28) u85 85),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z5294 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1756,Z5781,Z1756,Z1756⟩,⟨(R Z2876 u127 127),(R Z6494 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z296,Z4548,Z296,Z296⟩,⟨(R u7 Z1146 7),Z5394,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),(R (R Z5984 u68 68) u85 85),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3200 126),Z6690,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z472,(R Z4711 u117 117),Z472,Z472⟩,⟨Z1341,Z5491,Z1341,Z1341⟩,⟨(R Z2344 u77 77),Z6160,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3473,(R Z6863 u68 68),Z3473,Z3473⟩⟩,⟨⟨(R u7 Z710 7),Z5039,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1582,(R (R Z5619 u43 43) u107 107),Z1582,Z1582⟩,⟨(R Z2612 u116 116),Z6318,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R (R Z4087 u43 43) u107 107),(R Z7179 u77 77),(R (R Z4087 u43 43) u107 107),(R (R Z4087 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4391,(R Z7738 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z5320,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6534 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z322 71),Z4584,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),Z5415,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z6022 u68 68) u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u126 Z3302 126),(R Z6720 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4937,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1388,Z5514,Z1388,Z1388⟩,⟨(R u63 Z2409 63),Z6198,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3546,Z6895,Z3546,Z3546⟩⟩,⟨⟨Z758,Z5205,Z758,Z758⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5641,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2657,(R Z6364 u28 28),Z2657,Z2657⟩,⟨Z4192,(R Z7323 u77 77),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4434 u43 43) u107 107),(R Z7785 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,(R (R Z5343 u43 43) u107 107),Z1030,Z1030⟩,⟨Z1908,(R Z5833 u117 117),Z1908,Z1908⟩,⟨(R u121 Z2964 121),Z6574,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4614 u43 43) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1226 84),Z5438,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6060,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3328,(R (R Z6768 u68 68) u77 77),Z3328,Z3328⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4961,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u76 Z1432 76),(R (R (R Z5555 u43 43) u107 107) u117 117),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6244 u77 77),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3668,Z6953,Z3668,Z3668⟩⟩,⟨⟨Z798,Z5237,Z798,Z798⟩,⟨(R u1 Z1672 1),(R (R Z5719 u43 43) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R Z6404 u85 85),Z2735,Z2735⟩,⟨Z4247,(R (R Z7502 u28 28) u85 85),Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4464,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5376,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1961 104),Z5866,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3071,Z6628,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4652,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5471,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2282 100),Z6114,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3390,(R (R Z6818 u68 68) u85 85),Z3390,Z3390⟩⟩,⟨⟨Z653,Z5007,Z653,Z653⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5582 u117 117),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u121 Z2548 121),(R Z6284 u77 77),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3868,Z7003,Z3868,Z3868⟩⟩,⟨⟨(R u65 Z847 65),Z5272,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1729,(R (R Z5756 u43 43) u107 107),Z1729,Z1729⟩,⟨Z2828,Z6446,Z2828,Z2828⟩,⟨(R Z4300 u117 117),(R Z7591 u28 28),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36241 ok36241)
