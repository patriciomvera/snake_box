import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s28824 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8412526029114077249560) (lf 57349) (lf 57349)) (node (lf 864778000343957648) (lf 1026926275271098432) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 125908377182341) (lf 5534689831825006821388) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436039342) (lf 8191327250706466537534) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 684626317392527492) (lf 810733701947621404) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 8486529214475047567450) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936861435992506508) (lf 8191093040436098662420) (lf 936861435992506508) (lf 936861435992506508)) (lf 3162371)) (node (node (lf 1812127763) (lf 918828889097732140) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 1103503965503078436) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109332) (lf 7969876227838769135638) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3342663)) (node (node (lf 14563877015) (lf 8486529193584326639668) (lf 14563877015) (lf 14563877015)) (node (lf 9150449853405433594008) (lf 7453160220494521352200) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6778798148) (lf 7305793449980110340134) (lf 6778798148) (lf 6778798148)) (lf 112159514787912))) (node (node (node (lf 1204359) (lf 8043645190834743672856) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 1080980466318344264) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 126457663250566) (lf 6272568601973985820684) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507057660081) (lf 8781623065464292442182) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 112711552868493) (lf 136349911416860) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577771) (lf 1117024664419172454) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448519) (lf 7305766418486741418004) (lf 14027448519) (lf 14027448519)) (lf 3326221)) (node (node (lf 83417800140907063963435012) (lf 1117018063456993324) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466515) (lf 1103500667773452336) (lf 1466515) (lf 1466515)) (node (lf 48933972287513) (lf 7969741122048971030554) (lf 48933972287513) (lf 48933972287513)) (lf 100064618266635)) (node (node (lf 10404368998033136959498) (lf 1080963973643829302) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953575607) (lf 6272640657369000624136) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 7969885246033140170794) (lf 16040911015) (lf 16040911015)) (lf 1035953267681312868))) (node (node (node (lf 2483134469) (lf 8043735262827291246616) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113556504708) (lf 8043735291414593568844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 882806691430170636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1859763)) (node (node (lf 1302673) (lf 1035913683316555804) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 1103503963624030216) (lf 4228243499) (lf 4228243499)) (node (lf 12396716465226540220432) (lf 8191327227616722354196) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3162395)) (node (node (lf 117110136348821) (lf 7822284277342989189172) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 1103503967784779846) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244826) (lf 828759099465662500) (lf 122060489244826) (lf 122060489244826)) (lf 85770967253020)) (node (node (lf 10537361549) (lf 8855419040162426601526) (lf 10537361549) (lf 10537361549)) (node (lf 17248559289) (lf 7969786148149640167432) (lf 17248559289) (lf 17248559289)) (node (lf 16712081637) (lf 8781623053369664536624) (lf 16712081637) (lf 16712081637)) (lf 131948912394251))) (node (node (node (lf 188423) (lf 1117024659184680984) (lf 188423) (lf 188423)) (node (lf 12416589991) (lf 136353132920908) (lf 12416589991) (lf 12416589991)) (node (lf 44535388872717) (lf 7969930265536739541004) (lf 44535388872717) (lf 44535388872717)) (lf 16711884985)) (node (node (lf 5435957261) (lf 8486322023603420708908) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446959) (lf 1103490770289606676) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916691) (lf 7305703369191469744150) (lf 14295916691) (lf 14295916691)) (lf 3244331)) (node (node (lf 711652314142883974) (lf 8043699249423435006004) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106115288719541) (lf 5534689829625983565832) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777873) (lf 8191246171619522560036) (lf 1777873) (lf 1777873)) (lf 918833289358835764)) (node (node (lf 12819095707) (lf 1080969471201968192) (lf 12819095707) (lf 12819095707)) (node (lf 1613893) (lf 8781505937789120135176) (lf 1613893) (lf 1613893)) (node (lf 1080994217999302828) (lf 936859785516154954) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1116978479695626264)))) (node (node (node (node (lf 548869) (lf 1116991673835356184) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 8855473088855513284672) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 6272559594774731063308) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856716849) (lf 7969903274725300846660) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 614411) (lf 8043600157037493141532) (lf 614411) (lf 614411)) (node (lf 11745452195) (lf 1035947768177016922) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 6494019607249497178132) (lf 1695823) (lf 1695823)) (lf 3293443)) (node (node (lf 14161191059) (lf 8486457131592242069548) (lf 14161191059) (lf 14161191059)) (node (lf 8855301943827497320592) (lf 1103489671985922086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376071191) (lf 7674737329858134196246) (lf 6376071191) (lf 6376071191)) (lf 3342667)) (node (node (lf 10268876937) (lf 1035926877456089140) (lf 10268876937) (lf 10268876937)) (node (lf 12013887643) (lf 8781325793804024987656) (lf 12013887643) (lf 12013887643)) (node (lf 15369789637) (lf 7674737338654227218470) (lf 15369789637) (lf 15369789637)) (lf 9060565064))) (node (node (node (lf 1335435) (lf 1116998270905221144) (lf 1335435) (lf 1335435)) (node (lf 15369281699) (lf 1080983764853276744) (lf 15369281699) (lf 15369281699)) (node (lf 40136939708425) (lf 8191029985643268849676) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 8191327260602071187536) (lf 811091) (lf 811091))) (node (node (lf 6346382602072256233604) (lf 1117004868243521564) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 1103464381204840456) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 7674728321559367811092) (lf 14966972619) (lf 14966972619)) (lf 3260687)) (node (node (lf 117108257235091) (lf 1080958476085968940) (lf 117108257235091) (lf 117108257235091)) (node (lf 3557179412) (lf 134703731900490) (lf 3557179412) (lf 3557179412)) (node (lf 136354006204568) (lf 891813891624452122) (lf 136354006204568) (lf 136354006204568)) (lf 774702707851493400)) (node (node (lf 120407060603027) (lf 918834386655871030) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819292319) (lf 7305658325498614562824) (lf 12819292319) (lf 12819292319)) (node (lf 131407143526567) (lf 999900284157935664) (lf 131407143526567) (lf 131407143526567)) (lf 1080989263955099748))) (node (node (node (lf 9463472261) (lf 8855392002071987912728) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 8855392030659290234956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 972878683977744396) (lf 120410416455883) (lf 120410416455883)) (lf 2007269)) (node (node (lf 1433739) (lf 810742495758942252) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 1103473177566429196) (lf 7449600047) (lf 7449600047)) (node (lf 16174948559) (lf 6272631657866327261206) (lf 16174948559) (lf 16174948559)) (lf 3293467)) (node (node (lf 7822230220957885309074) (lf 864790091615698996) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135802505339063) (lf 1103512765085892696) (lf 135802505339063) (lf 135802505339063)) (node (lf 778331) (lf 891813892295540772) (lf 778331) (lf 778331)) (lf 94567060275244)) (node (node (lf 1302559) (lf 8855464076158700388406) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 882806691161735176) (lf 5033730115) (lf 5033730115)) (node (lf 136355549855972) (lf 972881985465417790) (lf 136355549855972) (lf 136355549855972)) (lf 136355549077616))) (node (node (node (lf 1237127) (lf 8412490002516081475612) (lf 1237127) (lf 1237127)) (node (lf 1368201) (lf 8855419056655101018196) (lf 1368201) (lf 1368201)) (node (lf 43985633050636) (lf 8781623033578455236620) (lf 43985633050636) (lf 43985633050636)) (lf 2007277)) (node (node (lf 9731940489) (lf 8043645201829859950636) (lf 9731940489) (lf 9731940489)) (node (lf 11216124826914795126800) (lf 1103472078725873686) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1744981) (lf 8781442895090918227990) (lf 1744981) (lf 1744981)) (lf 3244337)) (node (node (lf 1253401) (lf 1117004869854134324) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 7231790284410349322248) (lf 12953526455) (lf 12953526455)) (node (lf 1859683) (lf 8191327236412815376420) (lf 1859683) (lf 1859683)) (lf 98965107064884)) (node (node (lf 14966841503) (lf 8855355995265201438784) (lf 14966841503) (lf 14966841503)) (node (lf 55530505183301) (lf 8191237149027105013768) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584211047) (lf 1071971072872398928) (lf 7584211047) (lf 7584211047)) (lf 8043555118842196099096)))) (node (node (node (node (lf 548899) (lf 8043600154838469885976) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 1117024661869035584) (lf 12013887651) (lf 12013887651)) (node (lf 4899528771) (lf 7231790286609372577804) (lf 4899528771) (lf 4899528771)) (node (lf 7583957040) (lf 8781623064364780814404) (lf 7583957040) (lf 7583957040))) (node (node (lf 1663115) (lf 7527136358968959959068) (lf 1663115) (lf 1663115)) (node (lf 26941055131661) (lf 1117024663613866074) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 855785094202769428) (lf 7449747535) (lf 7449747535)) (lf 3227913)) (node (node (lf 14161240211) (lf 8412697176895033917484) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1103512761730449446) (lf 12282405043) (lf 12282405043)) (node (lf 51682952757270) (lf 7969903249436533407766) (lf 51682952757270) (lf 51682952757270)) (lf 3342673)) (node (node (lf 119307280490633) (lf 136351522308148) (lf 119307280490633) (lf 119307280490633)) (node (lf 11946770586) (lf 7674539163777948139528) (lf 11946770586) (lf 11946770586)) (node (lf 1892455) (lf 8191291208715307974694) (lf 1892455) (lf 1892455)) (lf 1026932871938015243))) (node (node (node (lf 1597603) (lf 83569997840408) (lf 1597603) (lf 1597603)) (node (lf 12148121765) (lf 1080989262411497544) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852101) (lf 7969732107153134878732) (lf 48933703852101) (lf 48933703852101)) (lf 2023669)) (node (node (lf 7527046286980775231620) (lf 954848890023739420) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 1103478674856214536) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 7453376399873705295892) (lf 16040845519) (lf 16040845519)) (lf 3195157)) (node (node (lf 86321931657349) (lf 7822239241346715402292) (lf 86321931657349) (lf 86321931657349)) (node (lf 99517816152213) (lf 134706147819630) (lf 99517816152213) (lf 99517816152213)) (node (lf 51683154083914) (lf 7674737332057157451802) (lf 51683154083914) (lf 51683154083914)) (lf 918817895927611416)) (node (node (lf 8043492070650799079562) (lf 8412670160794827784246) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532542) (lf 6494019600652427411464) (lf 532542) (lf 532542)) (node (lf 135805189808295) (lf 7674728336952530599984) (lf 135805189808295) (lf 135805189808295)) (lf 126452897759334))) (node (node (node (lf 10000375941) (lf 8855419023669752184856) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 8486529206778466173004) (lf 15503515811) (lf 15503515811)) (node (lf 927853687049044106) (lf 7969876222341210996748) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712130743)) (node (node (lf 1695879) (lf 8412526040109193527340) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1103490769752735756) (lf 16040468655) (lf 16040468655)) (node (lf 16174948497) (lf 7674584207470803320854) (lf 16174948497) (lf 16174948497)) (lf 3227941)) (node (node (lf 1237015) (lf 954862082686779444) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 6051162634893771505672) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610177917086) (lf 1071957877390688292) (lf 122610177917086) (lf 122610177917086)) (lf 1026915282369413164)) (node (node (lf 4228112407) (lf 1080963973644107830) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 972878683709308936) (lf 14161584323) (lf 14161584323)) (node (lf 60480320782378) (lf 972885284000301124) (lf 60480320782378) (lf 60480320782378)) (lf 6715317487938654404632))) (node (node (node (lf 40133852209157) (lf 6715425576528734748700) (lf 40133852209157) (lf 40133852209157)) (node (lf 1351817) (lf 8855464092651374805076) (lf 1351817) (lf 1351817)) (node (lf 130305886871749) (lf 7453160227091591118868) (lf 130305886871749) (lf 130305886871749)) (lf 901182)) (node (node (lf 1187977) (lf 954857684640268332) (lf 1187977) (lf 1187977)) (node (lf 12953460911) (lf 1103500666028621846) (lf 12953460911) (lf 12953460911)) (node (lf 396363501956268052) (lf 936849887629803542) (lf 396363501956268052) (lf 396363501956268052)) (lf 3350935)) (node (node (lf 48929945329673) (lf 954862084163272756) (lf 48929945329673) (lf 48929945329673)) (node (lf 16711622839) (lf 8191020976244990836744) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 855785095410728998) (lf 7181492323) (lf 7181492323)) (lf 100064618414134)) (node (node (lf 10537345169) (lf 8486457142587358347328) (lf 10537345169) (lf 10537345169)) (node (lf 97926090784102505085681668) (lf 8191246156226359771144) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449960527) (lf 7305793463174249873470) (lf 7449960527) (lf 7449960527)) (lf 8855211858086892765208)))) (node (node (node (node (lf 1204357) (lf 1116992773347000344) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 1080976068271767624) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 7969660049559096819724) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194321) (lf 7969930297422576746566) (lf 16175194321) (lf 16175194321))) (node (node (lf 80999653353768227677749252) (lf 954848888547246108) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 24741830492172) (lf 1080989262411546724) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989319) (lf 972878684514615316) (lf 6375989319) (lf 6375989319)) (lf 3195149)) (node (node (lf 29139004497941) (lf 1117012565898772524) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499315) (lf 134702523875376) (lf 1499315) (lf 1499315)) (node (lf 1777753) (lf 8191327228716233981974) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 7969822186296669536392) (lf 954863182198407222) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592311) (lf 7453223270889304653832) (lf 4362592311) (lf 4362592311)) (node (lf 16040911075) (lf 891813892698193962) (lf 16040911075) (lf 16040911075)) (lf 1080976068271767563))) (node (node (node (lf 1409359877) (lf 8043699234030272217112) (lf 1409359877) (lf 1409359877)) (node (lf 15369412773) (lf 136354877718600) (lf 15369412773) (lf 15369412773)) (node (lf 396360752573235268) (lf 7969759128750899150860) (lf 396360752573235268) (lf 396360752573235268)) (lf 2023651)) (node (node (lf 385055) (lf 1117012564825030684) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 1103490769484300296) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 7674755343157132083220) (lf 62127843418185) (lf 62127843418185)) (lf 3162391)) (node (node (lf 117108257235077) (lf 819754095341912116) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002839869819446395028) (lf 1103500669115629636) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245066907) (lf 7305658340891777351716) (lf 122610245066907) (lf 122610245066907)) (lf 1080947482513244184)) (node (node (lf 1946370060) (lf 1117009268034928694) (lf 1946370060) (lf 1946370060)) (node (lf 12953575609) (lf 7231916385199915925512) (lf 12953575609) (lf 12953575609)) (node (lf 1892581) (lf 8191246178216592326704) (lf 1892581) (lf 1892581)) (lf 136354877718535))) (node (node (node (lf 13221666949) (lf 8855464059666025971736) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 1035940071595622476) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 7969885229540465754124) (lf 1679437) (lf 1679437)) (lf 16712130745)) (node (node (lf 7600842271574581133446) (lf 819749695013699628) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 1103472078591655956) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 7305658333195195957270) (lf 6107603027) (lf 6107603027)) (lf 3309863)) (node (node (lf 3691192343) (lf 98963160629300) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 7453115184498247565320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248805073) (lf 8191237164420267802660) (lf 17248805073) (lf 17248805073)) (lf 136350985707564)) (node (node (lf 1302679) (lf 954868679756546112) (lf 1302679) (lf 1302679)) (node (lf 15235342531) (lf 7305766411889671651336) (lf 15235342531) (lf 15235342531)) (node (lf 16175177901) (lf 936857586492899398) (lf 16175177901) (lf 16175177901)) (lf 8412417942723020161048))) (node (node (node (lf 9740205138888510980100) (lf 7822230220953321111580) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1515657) (lf 1117019165652992084) (lf 1515657) (lf 1515657)) (node (lf 114912724033677) (lf 6272631656766815633428) (lf 114912724033677) (lf 114912724033677)) (lf 17249018049)) (node (node (lf 14027202705) (lf 136350985158700) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 1103489671851704356) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 7969849206241004863510) (lf 119311307530389) (lf 119311307530389)) (lf 3342661)) (node (node (lf 84122774184073) (lf 8486484157588052852788) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 828744803935240200) (lf 12416622745) (lf 12416622745)) (node (lf 15504007363) (lf 936849888703545382) (lf 15504007363) (lf 15504007363)) (lf 954868683179196480)) (node (node (lf 1581213) (lf 8486484164185122619456) (lf 1581213) (lf 1581213)) (node (lf 125908377182403) (lf 8191291192222633558024) (lf 125908377182403) (lf 125908377182403)) (node (lf 132507192058031) (lf 7674737351848366751806) (lf 132507192058031) (lf 132507192058031)) (lf 810731500642664472))))) (node (node (node (node (node (lf 90117) (lf 8486313005409049673752) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 8855464081656258527296) (lf 1335331) (lf 1335331)) (node (lf 1026937276964839618) (lf 5682263784414951669772) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1080995317645164718) (lf 7674737355146901635140) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 106507) (lf 8855247889082935050268) (lf 106507) (lf 106507)) (node (lf 10994736874783047434250) (lf 1026940568922259546) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062963875027697804) (lf 828753600833699860) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3187075)) (node (node (lf 10134659219) (lf 1117004869317263404) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 1103512761596231716) (lf 16174817457) (lf 16174817457)) (node (lf 1098995421161226388) (lf 8191237156723686408214) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162443)) (node (node (lf 101715094462601) (lf 1026919678201331764) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819259563) (lf 7674521149379438624776) (lf 12819259563) (lf 12819259563)) (node (lf 6778798116) (lf 7674728331454972461094) (lf 6778798116) (lf 6778798116)) (lf 116557292929096))) (node (node (node (lf 1335431) (lf 8412580072309605793816) (lf 1335431) (lf 1335431)) (node (lf 10773348927598900822020) (lf 136353669611592) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1035941177349128326) (lf 6493929530858903093260) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17248952529) (lf 8781650087062056714310) (lf 17248952529) (lf 17248952529))) (node (node (lf 112710479093893) (lf 8412634117704157593628) (lf 112710479093893) (lf 112710479093893)) (node (lf 95119232770189) (lf 136355548889194) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966989007) (lf 7674701299961603538964) (lf 14966989007) (lf 14966989007)) (lf 3162383)) (node (node (lf 83418980732527781374738436) (lf 1035922479409578028) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482805) (lf 1103512762401538096) (lf 1482805) (lf 1482805)) (node (lf 16711885013) (lf 7305703371390492999706) (lf 16711885013) (lf 16711885013)) (lf 9060286475)) (node (node (lf 87421711769747) (lf 136351656247350) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575599) (lf 6494001586253917896712) (lf 12953575599) (lf 12953575599)) (node (lf 16577781959) (lf 891813893100847152) (lf 16577781959) (lf 16577781959)) (lf 1035953265466703883))) (node (node (node (lf 4630618117) (lf 8412670144302153367576) (lf 4630618117) (lf 4630618117)) (node (lf 1368103) (lf 8412670172889455689804) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 891813890684928012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1728691)) (node (node (lf 1433745) (lf 1117019161894895644) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1103512759717183496) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540187664) (lf 7010456384819777716246) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3195163)) (node (node (lf 117110136283269) (lf 8043645206227906461748) (lf 117110136283269) (lf 117110136283269)) (node (lf 34088551858198) (lf 1103500669518282826) (lf 34088551858198) (lf 34088551858198)) (node (lf 122060489179290) (lf 7305703376888051138596) (lf 122060489179290) (lf 122060489179290)) (lf 954848891969896476)) (node (node (lf 86322065875085) (lf 1117012566569861174) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119024) (lf 8191147077034557440008) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1974501) (lf 882809992917844030) (lf 1974501) (lf 1974501)) (lf 16644104298))) (node (node (node (lf 319495) (lf 6641602571436743295004) (lf 319495) (lf 319495)) (node (lf 1450151) (lf 1117024662674341964) (lf 1450151) (lf 1450151)) (node (lf 43985633099844) (lf 8191291194421656813580) (lf 43985633099844) (lf 43985633099844)) (lf 9445854497302812229816)) (node (node (lf 3288473609) (lf 8855256905078282829868) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 1103496267847827476) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 7674638250666331865110) (lf 14698569923) (lf 14698569923)) (lf 3309867)) (node (node (lf 819738705199775878) (lf 8412634130898297126964) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639157) (lf 6493920521460625080328) (lf 12416639157) (lf 12416639157)) (node (lf 2105561) (lf 7969903257133114802212) (lf 2105561) (lf 2105561)) (lf 954862086109429812)) (node (node (lf 14966579355) (lf 136352327336000) (lf 14966579355) (lf 14966579355)) (node (lf 55530236715075) (lf 7305793433487435923464) (lf 55530236715075) (lf 55530236715075)) (node (lf 1957999) (lf 972888582535184458) (lf 1957999) (lf 1957999)) (lf 6641602569237720039448)))) (node (node (node (node (lf 286731) (lf 819738699897421848) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1117019164310814784) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 6493920523659648335884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584202832) (lf 7969930296323065118788) (lf 7584202832) (lf 7584202832))) (node (node (lf 1155211) (lf 8412535038512355262492) (lf 1155211) (lf 1155211)) (node (lf 783720904639398026) (lf 1117019166055645274) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 828759098391920660) (lf 5436465227) (lf 5436465227)) (lf 3318163)) (node (node (lf 10403111059) (lf 954857686116761644) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 1103490771497566246) (lf 1466419) (lf 1466419)) (node (lf 5973270551) (lf 7969885235038023893014) (lf 5973270551) (lf 5973270551)) (lf 3178833)) (node (node (lf 12416393365) (lf 8855473082258443518004) (lf 12416393365) (lf 12416393365)) (node (lf 12752142506) (lf 6493947543058389352456) (lf 12752142506) (lf 12752142506)) (node (lf 15906676933) (lf 7969885243834116915238) (lf 15906676933) (lf 15906676933)) (lf 7114129419))) (node (node (node (lf 1597579) (lf 918817891968155672) (lf 1597579) (lf 1597579)) (node (lf 99517413499043) (lf 136354072313928) (lf 99517413499043) (lf 99517413499043)) (node (lf 48933703852103) (lf 7305604284502109274124) (lf 48933703852103) (lf 48933703852103)) (node (lf 811059) (lf 8781623070961850581072) (lf 811059) (lf 811059))) (node (node (lf 7526974222789667537028) (lf 8043735265026314502172) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 1103472077786349576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 7969876226739257507860) (lf 16040714443) (lf 16040714443)) (lf 3293455)) (node (node (lf 99516339626131) (lf 136350985437228) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140413874196) (lf 134704134553680) (lf 29140413874196) (lf 29140413874196)) (node (lf 1794139) (lf 936849887898239002) (lf 1794139) (lf 1794139)) (lf 810731504870522904)) (node (node (lf 14698127515) (lf 8855355989767643299894) (lf 14698127515) (lf 14698127515)) (node (lf 864796144030826654) (lf 7453232278088559411208) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 127008828350631) (lf 1071957878195994672) (lf 127008828350631) (lf 127008828350631)) (lf 1080989262411497483))) (node (node (node (lf 10000343173) (lf 1117009266021662744) (lf 10000343173) (lf 10000343173)) (node (lf 10847144912193109417990) (lf 1117009269511323724) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 999900281742016524) (lf 120410282221763) (lf 120410282221763)) (lf 2007253)) (node (node (lf 1695883) (lf 7527082324569524437036) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 1103478675124649996) (lf 11879702699) (lf 11879702699)) (node (lf 16174948557) (lf 6493992586751244533782) (lf 16174948557) (lf 16174948557)) (lf 3326235)) (node (node (lf 7822230218758660702340) (lf 8855301945472603127860) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107859607) (lf 5460866824533992112136) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376087583) (lf 936849888569327652) (lf 6376087583) (lf 6376087583)) (lf 954857688062918700)) (node (node (lf 2080595991) (lf 1117018064128081974) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 891813890416492552) (lf 5033746499) (lf 5033746499)) (node (lf 61030076604459) (lf 891820490707484740) (lf 61030076604459) (lf 61030076604459)) (lf 136355548889099))) (node (node (node (lf 1368199) (lf 8486276978811053899804) (lf 1368199) (lf 1368199)) (node (lf 1450149) (lf 1117012568583127124) (lf 1450149) (lf 1450149)) (node (lf 114912724082885) (lf 828744804740546580) (lf 114912724082885) (lf 114912724082885)) (lf 17181868268)) (node (node (lf 1187981) (lf 8855301941074556616748) (lf 1187981) (lf 1187981)) (node (lf 11216124835161333678096) (lf 134702523662358) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972254741) (lf 855785094336987158) (lf 48933972254741) (lf 48933972254741)) (lf 3309873)) (node (node (lf 13745439023113) (lf 8043735278220454035508) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 7305577260705321746440) (lf 106115288719513) (lf 106115288719513)) (node (lf 6913040483) (lf 828755801064947750) (lf 6913040483) (lf 6913040483)) (lf 98963160465419)) (node (node (lf 1302685) (lf 1117004870659440704) (lf 1302685) (lf 1302685)) (node (lf 55531042054213) (lf 7453376393276635529224) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856897071) (lf 999917876880851032) (lf 62129856897071) (lf 62129856897071)) (lf 8412490000317058220056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412535036313332006936) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 954875276826345544) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 7305577262904345001996) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194349) (lf 7674755370644922777670) (lf 16175194349) (lf 16175194349))) (node (node (lf 1155085) (lf 7822284264148849655836) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 1035953265735155812) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 882806691967041556) (lf 5302214727) (lf 5302214727)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 8486484153190006341676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482931) (lf 134702523826218) (lf 1482931) (lf 1482931)) (node (lf 48384015122454) (lf 8781559988681230073878) (lf 48384015122454) (lf 48384015122454)) (lf 3318163)) (node (node (lf 119309428007061) (lf 1117024661063729204) (lf 119309428007061) (lf 119309428007061)) (node (lf 104465551409306) (lf 6272631650169745866760) (lf 104465551409306) (lf 104465551409306)) (node (lf 61029808136231) (lf 8191327237512327004198) (lf 61029808136231) (lf 61029808136231)) (lf 1035940073541779532))) (node (node (node (lf 7158066364012550996100) (lf 1080947480969412632) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 136354743484488) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 828753600296828940) (lf 44535120437257) (lf 44535120437257)) (lf 2007267)) (node (node (lf 253969) (lf 8855392004271011168284) (lf 253969) (lf 253969)) (node (lf 1062946280693858444) (lf 134702523547656) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297862) (lf 7674737328758622568468) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3227925)) (node (node (lf 99516339658901) (lf 8043600170231632674868) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 1103500668712976446) (lf 101716973625493) (lf 101716973625493)) (node (lf 51683154083866) (lf 7969885237237047148570) (lf 51683154083866) (lf 51683154083866)) (lf 954846692946640920)) (node (node (lf 1286173) (lf 8486457137089800208438) (lf 1286173) (lf 1286173)) (node (lf 4362584112) (lf 7305676339897124077576) (lf 4362584112) (lf 4362584112)) (node (lf 9076870067985174806694) (lf 7969876242132420296752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 126450951569419))) (node (node (node (lf 11074117765) (lf 1117012564556595224) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 1026932872340865100) (lf 12282355879) (lf 12282355879)) (node (lf 981897982156300426) (lf 8191237151226128269324) (lf 981897982156300426) (lf 981897982156300426)) (lf 16577781943)) (node (node (lf 1433759) (lf 8486313016404165951532) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1103496267310956556) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360118928) (lf 7969732112650693017622) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3162407)) (node (node (lf 1677910035) (lf 981883680853655604) (lf 1677910035) (lf 1677910035)) (node (lf 135802505322647) (lf 6124949611188743929864) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967054545) (lf 7305766427282834440228) (lf 14967054545) (lf 14967054545)) (lf 94565113888779)) (node (node (lf 6375596055) (lf 136351656525878) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 999900281473581064) (lf 15235326147) (lf 15235326147)) (node (lf 58830449360938) (lf 999906881764573252) (lf 58830449360938) (lf 58830449360938)) (lf 7084252369413516525592))) (node (node (node (lf 40133852274697) (lf 7084360458003596869660) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416589961) (lf 1117018066141347924) (lf 12416589961) (lf 12416589961)) (node (lf 112713566560397) (lf 7674521155976508391444) (lf 112713566560397) (lf 112713566560397)) (lf 770110)) (node (node (lf 14026940553) (lf 1035922479140896812) (lf 14026940553) (lf 14026940553)) (node (lf 16174686383) (lf 1103473179177041956) (lf 16174686383) (lf 16174686383)) (node (lf 46734747664404) (lf 972878684648833046) (lf 46734747664404) (lf 46734747664404)) (lf 3195205)) (node (node (lf 48380189523988) (lf 8855392017465150701620) (lf 48380189523988) (lf 48380189523988)) (node (lf 136901614297241) (lf 8781316786604770230280) (lf 136901614297241) (lf 136901614297241)) (node (lf 15504023779) (lf 882806693175001126) (lf 15504023779) (lf 15504023779)) (lf 1026920779659116598)) (node (node (lf 12953297049) (lf 8855392024062220468288) (lf 12953297049) (lf 12953297049)) (node (lf 97926681079912863791333380) (lf 8781541966586139164680) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960495) (lf 7674728344649111994430) (lf 7449960495) (lf 7449960495)) (lf 1116987275788779544)))) (node (node (node (node (lf 1335429) (lf 864774696171208728) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 136353132675144) (lf 55528894341157) (lf 55528894341157)) (node (lf 113263053914246) (lf 8191020978444014092300) (lf 113263053914246) (lf 113263053914246)) (node (lf 16175194289) (lf 8191291226307494019142) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000833945388945089052676) (lf 1026906483658915868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26391299260428) (lf 136354743533668) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731143) (lf 999900282278887444) (lf 7449731143) (lf 7449731143)) (lf 3244301)) (node (node (lf 46731190542357) (lf 8486529189186280128556) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388643) (lf 1103489672657010736) (lf 12282388643) (lf 12282388643)) (node (lf 5973385289) (lf 7305649328194964455450) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 1269787) (lf 981884780365283382) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 7674584199774221926408) (lf 4362592303) (lf 4362592303)) (node (lf 15504007367) (lf 972878685991010346) (lf 15504007367) (lf 15504007367)) (lf 1026937272333533268))) (node (node (node (lf 2483101701) (lf 8412634115505134338072) (lf 2483101701) (lf 2483101701)) (node (lf 15369281669) (lf 131948912394312) (lf 15369281669) (lf 15369281669)) (node (lf 396360752573218824) (lf 828759097855049740) (lf 396360752573218824) (lf 396360752573218824)) (lf 2023635)) (node (node (lf 81605370723245044590002182) (lf 8486529180390187106332) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 1103492968507588616) (lf 4228259887) (lf 4228259887)) (node (lf 62127843385361) (lf 7969903248337021779988) (lf 62127843385361) (lf 62127843385361)) (lf 3211543)) (node (node (lf 117110136316053) (lf 8855256909476329340980) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098977826827436180) (lf 1103512763743715396) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245001371) (lf 828755800930730020) (lf 122610245001371) (lf 122610245001371)) (lf 136349643497496)) (node (node (lf 15944663597068) (lf 8412697182392592056374) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953575601) (lf 7305703361494888349704) (lf 12953575601) (lf 12953575601)) (node (lf 16712081639) (lf 7969930285327948841008) (lf 16712081639) (lf 16712081639)) (lf 136354877718539))) (node (node (node (lf 13221798021) (lf 1117018062114816024) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 8855473095452583051340) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 8191246158425383026700) (lf 44535388921925) (lf 44535388921925)) (lf 17249018073)) (node (node (lf 1187857) (lf 7822239236948668891180) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 1103478675661520916) (lf 16040452263) (lf 16040452263)) (node (lf 745555) (lf 7674593214670058078230) (lf 745555) (lf 745555)) (lf 3326247)) (node (node (lf 84022336846697872777953286) (lf 1080962874132201524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076626847213796245654) (lf 7674476113383164837896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827025) (lf 7453376408669798318116) (lf 1827025) (lf 1827025)) (lf 98965106786356)) (node (node (lf 1564831) (lf 981890277923422272) (lf 1564831) (lf 1564831)) (node (lf 14161633475) (lf 7453340364479616499720) (lf 14161633475) (lf 14161633475)) (node (lf 15906676941) (lf 972886383511928902) (lf 15906676941) (lf 15906676941)) (lf 8486204919017992585240))) (node (node (node (lf 9740205143286557491204) (lf 8043591149838238384156) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 828759099600830600) (lf 1080980466318524500) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130306155323533) (lf 6493992585651732906004) (lf 130306155323533) (lf 130306155323533)) (lf 2105585)) (node (node (lf 1204243) (lf 8043699245025388494892) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 1103490771363348516) (lf 16174686381) (lf 16174686381)) (node (lf 117112149942421) (lf 8191210135125922136086) (lf 117112149942421) (lf 117112149942421)) (lf 3162439)) (node (node (lf 119307280507029) (lf 981883681927544884) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622837) (lf 7010438362724686807048) (lf 16711622837) (lf 16711622837)) (node (lf 15504007331) (lf 972878685722574886) (lf 15504007331) (lf 15504007331)) (lf 981890277923356679)) (node (node (lf 1253521) (lf 981890278997311552) (lf 1253521) (lf 1253521)) (node (lf 125908377247941) (lf 8781587002582412951560) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235982) (lf 7969885257028256448574) (lf 131957436235982) (lf 131957436235982)) (lf 7527082313574408159256))))) (node (node (node (node (node (lf 155653) (lf 810731502924365848) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1117018064799170624) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 6051198665889813790732) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407076245678) (lf 7969885260326791331908) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 221195) (lf 1116991674103791644) (lf 221195) (lf 221195)) (node (lf 11745468587) (lf 8855464095949909688410) (lf 11745468587) (lf 11745468587)) (node (lf 1062962225558880396) (lf 7305658332095684329492) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3195139)) (node (node (lf 10403094675) (lf 8043735273822407524396) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 1103478676869480486) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070629994644) (lf 8781532967083465801750) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3195211)) (node (node (lf 119307280507017) (lf 8855464075059188760628) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819259547) (lf 7969669054559328321544) (lf 12819259547) (lf 12819259547)) (node (lf 55531914428452) (lf 7969876236634862157862) (lf 55531914428452) (lf 55531914428452)) (lf 125353386082376))) (node (node (node (lf 1597575) (lf 8486367048604578218008) (lf 1597575) (lf 1597575)) (node (lf 11611185315) (lf 1026940568519524424) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453701) (lf 7305586270103599759372) (lf 44535120453701) (lf 44535120453701)) (node (lf 16174948529) (lf 8191291228506517274698) (lf 16174948529) (lf 16174948529))) (node (node (lf 112711552835717) (lf 8486421093999130017820) (lf 112711552835717) (lf 112711552835717)) (node (lf 130303739125901) (lf 1103458883646619656) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 7969849205141493235732) (lf 16040730831) (lf 16040730831)) (lf 3211535)) (node (node (lf 83418980840614172431630340) (lf 8855473077860397006892) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 29140413874196) (lf 134703329247300) (lf 29140413874196) (lf 29140413874196)) (node (lf 14564368537) (lf 7969786158045244817434) (lf 14564368537) (lf 14564368537)) (lf 16644104203)) (node (node (lf 10671595675) (lf 7822338321638029361206) (lf 10671595675) (lf 10671595675)) (node (lf 12953575583) (lf 828753600028393480) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 936849889374634032) (lf 15503777959) (lf 15503777959)) (lf 125353386131556))) (node (node (node (lf 2483200005) (lf 8486457120597125791768) (lf 2483200005) (lf 2483200005)) (node (lf 56628540203047) (lf 8486457149184428113996) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918090) (lf 909828289194442764) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1108019663920054450)) (node (node (lf 1695889) (lf 136349911695388) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1103463281961631756) (lf 4228243495) (lf 4228243495)) (node (lf 14027448525) (lf 7305604289999667413014) (lf 14027448525) (lf 14027448525)) (lf 3244315)) (node (node (lf 6641530511650192507012) (lf 8412580087702768582708) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015777091751) (lf 1103500669920936016) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410617757850) (lf 7969786163542802956324) (lf 120410617757850) (lf 120410617757850)) (lf 1026906486007955484)) (node (node (lf 10537312397) (lf 8486529194683838267446) (lf 10537312397) (lf 10537312397)) (node (lf 1597507) (lf 8781442887394336833544) (lf 1597507) (lf 1597507)) (node (lf 2040037) (lf 891817192172601406) (lf 2040037) (lf 2040037)) (lf 16643866635))) (node (node (node (lf 581639) (lf 7527046286976412385308) (lf 581639) (lf 581639)) (node (lf 12416508041) (lf 8486484175180238897236) (lf 12416508041) (lf 12416508041)) (node (lf 43985633099788) (lf 8781587004781436207116) (lf 43985633099788) (lf 43985633099788)) (lf 2105589)) (node (node (lf 5435957257) (lf 1116992774689177644) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 1103503964429336596) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569875) (lf 7969786155846221561878) (lf 14698569875) (lf 14698569875)) (lf 3178801)) (node (node (lf 819742003801809030) (lf 8486421107193269551156) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 101717107974297) (lf 828743704423596040) (lf 101717107974297) (lf 101717107974297)) (node (lf 2105553) (lf 7969930278730879074340) (lf 2105553) (lf 2105553)) (lf 1026919680147488820)) (node (node (lf 12819095703) (lf 8412634137495366893632) (lf 12819095703) (lf 12819095703)) (node (lf 55530505150531) (lf 7674728314962298044424) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129856929895) (lf 972891881070067792) (lf 62129856929895) (lf 62129856929895)) (lf 774702703623634968)))) (node (node (node (node (lf 286739) (lf 7527091320773662916632) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 1080969471202246720) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 828743704692031500) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584202800) (lf 8191291225207982391364) (lf 7584202800) (lf 7584202800))) (node (node (lf 1269899) (lf 8486322014807327686684) (lf 1269899) (lf 1269899)) (node (lf 1417261) (lf 1080983764853407834) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 7305703368091958116372) (lf 5436465223) (lf 5436465223)) (lf 3178761)) (node (node (lf 12013723795) (lf 8855392013067104190508) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 1103496269055787046) (lf 3691421747) (lf 3691421747)) (node (lf 6375923735) (lf 8191246163922941165590) (lf 6375923735) (lf 6375923735)) (lf 3211601)) (node (node (lf 14563877013) (lf 1117019163505508404) (lf 14563877013) (lf 14563877013)) (node (lf 12752142490) (lf 828747002958528520) (lf 12752142490) (lf 12752142490)) (node (lf 15369543845) (lf 8191246172719034187814) (lf 15369543845) (lf 15369543845)) (lf 131950455947336))) (node (node (node (lf 1335443) (lf 954846689523990552) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 1035953265466703944) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120453641) (lf 7969687071156861091852) (lf 44535120453641) (lf 44535120453641)) (lf 679987)) (node (node (lf 7527046280383705464964) (lf 8412670146501176623132) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 1103473177297993736) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 8191237155624174780436) (lf 14966972615) (lf 14966972615)) (lf 3326223)) (node (node (lf 117108525670547) (lf 1117024660526858284) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557064724) (lf 134704671424600) (lf 3557064724) (lf 3557064724)) (node (lf 52232909905995) (lf 972878684917268506) (lf 52232909905995) (lf 52232909905995)) (lf 864774700399067160)) (node (node (lf 14698143899) (lf 1117004869988352054) (lf 14698143899) (lf 14698143899)) (node (lf 1581121) (lf 7674593206973476683784) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 7305766433879904206896) (lf 135805726941383) (lf 135805726941383)) (lf 136354743771236))) (node (node (node (lf 11074084997) (lf 8412697165899917639704) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 981896876067078220) (lf 11745419427) (lf 11745419427)) (node (lf 120410416439491) (lf 1071957875780075532) (lf 120410416439491) (lf 120410416439491)) (lf 2007221)) (node (node (lf 1302663) (lf 7822230229749414133804) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 134702523580428) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 7231862349700968775702) (lf 14027432081) (lf 14027432081)) (lf 3178789)) (node (node (lf 7822230220957683957892) (lf 1116998272784269364) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642841239) (lf 5534653800828964536328) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070927) (lf 972878685588357156) (lf 14967070927) (lf 14967070927)) (lf 954857688331354156)) (node (node (lf 4228112411) (lf 1035927976967716918) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 909828288926007304) (lf 13356277955) (lf 13356277955)) (node (lf 60480320979018) (lf 909834889216999492) (lf 60480320979018) (lf 60480320979018)) (lf 136355549110384))) (node (node (node (lf 1630343) (lf 774704904928591900) (lf 1630343) (lf 1630343)) (node (lf 12416491657) (lf 8486529211176512684116) (lf 12416491657) (lf 12416491657)) (node (lf 130306155323595) (lf 7010438369321756573716) (lf 130306155323595) (lf 130306155323595)) (lf 7449862207)) (node (node (lf 11879456909) (lf 1116998272247398444) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1103490770423824406) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547396) (lf 882806692101259286) (lf 48384216547396) (lf 48384216547396)) (lf 3326257)) (node (node (lf 48929945346069) (lf 8412670159695316156468) (lf 48929945346069) (lf 48929945346069)) (node (lf 136902151184567) (lf 7674512142180183867400) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181475939) (lf 828759099599880230) (lf 7181475939) (lf 7181475939)) (lf 1080962874132037643)) (node (node (lf 1302681) (lf 8043735284817523802176) (lf 1302681) (lf 1302681)) (node (lf 55531042086981) (lf 7674737322161552801800) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449960551) (lf 1071975470918910040) (lf 7449960551) (lf 7449960551)) (lf 8486276976612030644248)))) (node (node (node (node (lf 1106053) (lf 8486322012608304431128) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1035940071326974024) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6912811079) (lf 7453151215494289850380) (lf 6912811079) (lf 6912811079)) (node (lf 132507192107185) (lf 7969903275824812474438) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 42333143932933) (lf 8412580074508629049372) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941055082509) (lf 8855473108646722584676) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 891813891221798932) (lf 6375989323) (lf 6375989323)) (lf 3326217)) (node (node (lf 1220629) (lf 981879283881033772) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 1103489672254357546) (lf 12148170915) (lf 12148170915)) (node (lf 51682952658966) (lf 7969930271034297679894) (lf 51682952658966) (lf 51682952658966)) (lf 3285391)) (node (node (lf 14563877001) (lf 8043645207327418089526) (lf 14563877001) (lf 14563877001)) (node (lf 1564735) (lf 828752500516749320) (lf 1564735) (lf 1564735)) (node (lf 60480052543558) (lf 7305703380186586021930) (lf 60480052543558) (lf 60480052543558)) (lf 112157300195339))) (node (node (node (lf 1089541) (lf 136349642981400) (lf 1089541) (lf 1089541)) (node (lf 15369347237) (lf 126450951569480) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 7305658327697637818380) (lf 48933166948361) (lf 48933166948361)) (lf 2007251)) (node (node (lf 385035) (lf 1117009266290098204) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 1103486371437723656) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7969885233938512265236) (lf 1712209) (lf 1712209)) (lf 3277077)) (node (node (lf 117108525703317) (lf 8412535051706494795828) (lf 117108525703317) (lf 117108525703317)) (node (lf 1098979476296319140) (lf 1103490773510832196) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 50033282596890) (lf 8781623041275036631066) (lf 50033282596890) (lf 50033282596890)) (lf 1026904286984699928)) (node (node (lf 15944730714125) (lf 954863183674900534) (lf 15944730714125) (lf 15944730714125)) (node (lf 532528) (lf 828759097586614280) (lf 532528) (lf 532528)) (node (lf 16175128805) (lf 7674737344151785357360) (lf 16175128805) (lf 16175128805)) (lf 1080990363466727526))) (node (node (node (lf 13221601413) (lf 8486529178191163850776) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 8855464088253328293964) (lf 15503581351) (lf 15503581351)) (node (lf 981896882577490058) (lf 7453376395475658784780) (lf 981896882577490058) (lf 981896882577490058)) (lf 136356019617974)) (node (node (lf 1695903) (lf 810742498040643628) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 1103500665357533196) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 8191093041535610290198) (lf 1728595) (lf 1728595)) (lf 3211559)) (node (node (lf 30238650343447) (lf 1026919677798449204) (lf 30238650343447) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 6493884492663606050824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17248805081) (lf 7305793448880598712356) (lf 17248805081) (lf 17248805081)) (lf 94567328989228)) (node (node (lf 6375858207) (lf 1117024661197946934) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 1071957875511640072) (lf 13624729795) (lf 13624729795)) (node (lf 16175177957) (lf 1071964475802632260) (lf 16175177957) (lf 16175177957)) (lf 702645109585575960))) (node (node (node (lf 9739988966106397196292) (lf 810733699665920028) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515697) (lf 1035944469642133588) (lf 1515697) (lf 1515697)) (node (lf 130305886871693) (lf 7969669061156398088212) (lf 130305886871693) (lf 130305886871693)) (lf 17249018097)) (node (node (lf 1450129) (lf 94565114118188) (lf 1450129) (lf 1450129)) (node (lf 132504104607919) (lf 1103478676735262756) (lf 132504104607919) (lf 132504104607919)) (node (lf 48384216432660) (lf 7231979443291280621590) (lf 48384216432660) (lf 48384216432660)) (lf 3227973)) (node (node (lf 48380189523976) (lf 1117009267900710964) (lf 48380189523976) (lf 48380189523976)) (node (lf 12953526453) (lf 6051207670890045292552) (lf 12953526453) (lf 12953526453)) (node (lf 15369789635) (lf 891813892429758502) (lf 15369789635) (lf 15369789635)) (lf 100064618692662)) (node (node (lf 1286297) (lf 1117009268706017344) (lf 1286297) (lf 1286297)) (node (lf 97926681115943860034904068) (lf 7969903241739952013320) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 110620845065368920025317422) (lf 7969876249829001691198) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 6715425574329711493144)))) (node (node (node (node (lf 1597573) (lf 7527136356769936703512) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 1035944469373550664) (lf 55528894275589) (lf 55528894275589)) (node (lf 1035941177349128326) (lf 8781316788803793485836) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507191877809) (lf 8781587036667273412678) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81000834017446539126980612) (lf 85769021095964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292645) (lf 1117024664284954724) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449862223) (lf 1071957876316946452) (lf 7449862223) (lf 7449862223)) (lf 3260685)) (node (node (lf 46732801155093) (lf 1026915280154820652) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388627) (lf 1103490772168654896) (lf 12282388627) (lf 12282388627)) (node (lf 5973385241) (lf 7969732114849716273178) (lf 5973385241) (lf 5973385241)) (lf 3219847)) (node (node (lf 10404098780955983101962) (lf 1026920777310076982) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362592287) (lf 7969732104954111623176) (lf 4362592287) (lf 4362592287)) (node (lf 16577847527) (lf 7305793452179133595690) (lf 16577847527) (lf 16577847527)) (lf 116557293109332))) (node (node (node (lf 4630585349) (lf 8486421091800106762264) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 16643866696) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 7305703363693911605260) (lf 1663051) (lf 1663051)) (lf 2023603)) (node (node (lf 1187979) (lf 1026906484061798428) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 1103496267042521096) (lf 7449485359) (lf 7449485359)) (node (lf 12396576851988690042896) (lf 7969930269934786052116) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3277079)) (node (node (lf 99516339626117) (lf 1116992775226048564) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098979476296204436) (lf 1103496271203270726) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 120410684874907) (lf 7305676355290286866468) (lf 120410684874907) (lf 120410684874907)) (lf 136349643530264)) (node (node (lf 1946320908) (lf 8486484158687564480566) (lf 1946320908) (lf 1946320908)) (node (lf 17248559295) (lf 7453277314084833198088) (lf 17248559295) (lf 17248559295)) (node (lf 1974503) (lf 8191291214212866113584) (lf 1974503) (lf 1974503)) (lf 136354878021734))) (node (node (node (lf 1105927) (lf 1117019161626460184) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 1117019165116121164) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921869) (lf 8781541968785162420236) (lf 44535388921869) (lf 44535388921869)) (lf 17249018041)) (node (node (lf 1140957193) (lf 8043600165833586163756) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 134702523645972) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 7969741119849947774998) (lf 14698586323) (lf 14698586323)) (lf 3162411)) (node (node (lf 100615582834835) (lf 136351522029620) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 7969624018563054534664) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2105567) (lf 7674737337554715590692) (lf 2105567) (lf 2105567)) (lf 98960878764043)) (node (node (lf 1826975) (lf 1026926274868215872) (lf 1826975) (lf 1826975)) (node (lf 15235375299) (lf 7674701293364533772296) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 999907981276201030) (lf 15906676909) (lf 15906676909)) (lf 702645111867277336))) (node (node (node (lf 9740205143287027277830) (lf 8412526031313100505116) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1400875) (lf 136353669791828) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 828752501322055700) (lf 130305886822541) (lf 130305886822541)) (lf 17248952513)) (node (node (lf 1543675923) (lf 8412634126500250615852) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 1103496268921569316) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307415701) (lf 7305793441184017317910) (lf 119311307415701) (lf 119311307415701)) (lf 3227975)) (node (node (lf 10268893321) (lf 8855419039062914973748) (lf 10268893321) (lf 10268893321)) (node (lf 16711688377) (lf 7231799291609604079624) (lf 16711688377) (lf 16711688377)) (node (lf 1035953273856082082) (lf 999900283486847014) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 105562176831552)) (node (node (lf 1581209) (lf 8855419045659984740416) (lf 1581209) (lf 1581209)) (node (lf 117111747289221) (lf 8191327221019652587528) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436235950) (lf 8191246185913173721150) (lf 131957436235950) (lf 131957436235950)) (lf 7822230218754297856024))))) (node (node (node (node (node (lf 286725) (lf 8855247886883911794712) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 1035933474525855808) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 6124985642184786214924) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1974385) (lf 8191246189211708604484) (lf 1974385) (lf 1974385))) (node (node (lf 352267) (lf 7822239228152575868956) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 1117018066544001114) (lf 11611234467) (lf 11611234467)) (node (lf 1062963875027648652) (lf 7674593213570546450452) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3227907)) (node (node (lf 12013707411) (lf 8412670155297269645356) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 134702523793446) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376071239) (lf 7453376400973216923670) (lf 6376071239) (lf 6376071239)) (lf 3244363)) (node (node (lf 119309428007063) (lf 1117018063993864244) (lf 119309428007063) (lf 119309428007063)) (node (lf 12819194011) (lf 8191029983444245594120) (lf 12819194011) (lf 12819194011)) (node (lf 6778552356) (lf 7453376409769309945894) (lf 6778552356) (lf 6778552356)) (lf 126452897726536))) (node (node (node (lf 1204363) (lf 8855301930079440338968) (lf 1204363) (lf 1204363)) (node (lf 12148056227) (lf 119853881704520) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964805) (lf 7674521151578461880332) (lf 48933166964805) (lf 48933166964805)) (node (lf 9445818464107209818288) (lf 8191327257303536304202) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 112711552966797) (lf 918820093004709916) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 1103463281693196296) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 7305793440084505690132) (lf 13893198023) (lf 13893198023)) (lf 3244303)) (node (node (lf 99516071190675) (lf 1117019162968637484) (lf 99516071190675) (lf 99516071190675)) (node (lf 3557179428) (lf 134703463465030) (lf 3557179428) (lf 3557179428)) (node (lf 16711884953) (lf 882806692369694746) (lf 16711884953) (lf 16711884953)) (lf 702645113813434392)) (node (node (lf 10537361555) (lf 8043699250522946633782) (lf 10537361555) (lf 10537361555)) (node (lf 12819292335) (lf 7231871349203642138632) (lf 12819292335) (lf 12819292335)) (node (lf 131407143526599) (lf 972878686393663536) (lf 131407143526599) (lf 131407143526599)) (lf 125351439925259))) (node (node (node (lf 4630683653) (lf 954846691000483864) (lf 4630683653) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 954875278302806092) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813212455107) (lf 936849886958714892) (lf 113813212455107) (lf 113813212455107)) (lf 2040053)) (node (node (lf 1302667) (lf 1117024659453116444) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 1103472078054785036) (lf 7449468967) (lf 7449468967)) (node (lf 132505178595533) (lf 8191048005539336503318) (lf 132505178595533) (lf 132505178595533)) (lf 3277083)) (node (node (lf 7822122132367603810436) (lf 8486367063997741006900) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015777091735) (lf 1103503968992739416) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 882806693040783396) (lf 1826911) (lf 1826911)) (lf 85770967531548)) (node (node (lf 86321998758028) (lf 1026920777712959542) (lf 86321998758028) (lf 86321998758028)) (node (lf 4765294659) (lf 855785093397463048) (lf 4765294659) (lf 4765294659)) (node (lf 2040049) (lf 936853188446388286) (lf 2040049) (lf 2040049)) (lf 16644137066))) (node (node (node (lf 1122439) (lf 7822194192156302082076) (lf 1122439) (lf 1122439)) (node (lf 1515687) (lf 981901274113589332) (lf 1515687) (lf 1515687)) (node (lf 42336164282380) (lf 8191327223218675843084) (lf 42336164282380) (lf 42336164282380)) (lf 2105581)) (node (node (lf 5436219409) (lf 864785691287486508) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 1103512760522489876) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 981901281160872082) (lf 8191147084731138834454) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211569)) (node (node (lf 819742003734659206) (lf 918833287144243252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614297269) (lf 7010429355525432049672) (lf 136901614297269) (lf 136901614297269)) (node (lf 140752388292816) (lf 8191291207615796346916) (lf 140752388292816) (lf 140752388292816)) (lf 1026919677798285323)) (node (node (lf 14966579351) (lf 918839884214009920) (lf 14966579351) (lf 14966579351)) (node (lf 46734412161093) (lf 7969876220142187741192) (lf 46734412161093) (lf 46734412161093)) (node (lf 7584211051) (lf 999913478834339920) (lf 7584211051) (lf 7584211051)) (lf 7822194189957278826520)))) (node (node (node (node (lf 548883) (lf 7822239225953552613400) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 136352327614528) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 7010429357724455305228) (lf 1630279) (lf 1630279)) (node (lf 62129789599792) (lf 8191327254005001420868) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1400971) (lf 1116992773615435804) (lf 1400971) (lf 1400971)) (node (lf 26941055131685) (lf 136354072445018) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 7674638249566820237332) (lf 6376005711) (lf 6376005711)) (lf 3211529)) (node (node (lf 14161207443) (lf 1117009267363840044) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 1103500667102363686) (lf 3557187603) (lf 3557187603)) (node (lf 51682952757318) (lf 8781541974282720559126) (lf 51682952757318) (lf 51682952757318)) (lf 3244369)) (node (node (lf 101715094446217) (lf 1080962874132480052) (lf 101715094446217) (lf 101715094446217)) (node (lf 12752076954) (lf 7305604282303086018568) (lf 12752076954) (lf 12752076954)) (node (lf 9003074083391570215076) (lf 7969930279830390702118) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 16644104264))) (node (node (node (lf 1597587) (lf 1026904284635660312) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 125351439925320) (lf 125906229436579) (lf 125906229436579)) (node (lf 48933166964745) (lf 828752500785184780) (lf 48933166964745) (lf 48933166964745)) (lf 6577340466)) (node (node (lf 7527046286980976582794) (lf 8486457122796149047324) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 1103475376321282056) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 8781532965983954173972) (lf 16040714439) (lf 16040714439)) (lf 3178773)) (node (node (lf 117110136283283) (lf 819754093060210740) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740181) (lf 134705074077790) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232909840411) (lf 8191210137324945391642) (lf 52232909840411) (lf 52232909840411)) (lf 83571943997464)) (node (node (lf 14698111123) (lf 8043735279319965663286) (lf 14698111123) (lf 14698111123)) (node (lf 4362584112) (lf 7969741112153366380552) (lf 4362584112) (lf 4362584112)) (node (lf 135805726941351) (lf 7305793455477668479024) (lf 135805726941351) (lf 135805726941351)) (lf 136354743484427))) (node (node (node (lf 13221568645) (lf 981868288764755992) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 1117012568046256204) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 7305793435686459179020) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16712130791)) (node (node (lf 1433735) (lf 8043591158634331406380) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 1103489670241091596) (lf 12819243183) (lf 12819243183)) (node (lf 132505178579089) (lf 7305649325995941199894) (lf 132505178579089) (lf 132505178579089)) (lf 3195173)) (node (node (lf 7822230220957885309060) (lf 918833285130944564) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642742935) (lf 5682227753418909384712) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 999900283352629284) (lf 14967070879) (lf 14967070879)) (lf 1026915282100977708)) (node (node (lf 6375596059) (lf 1117019163639726134) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 936849886690279432) (lf 13624713411) (lf 13624713411)) (node (lf 60480320978986) (lf 936856486981271620) (lf 60480320978986) (lf 60480320978986)) (lf 6346382606463792283672))) (node (node (node (lf 1122313) (lf 1116987276057215004) (lf 1122313) (lf 1122313)) (node (lf 1515685) (lf 1026937270387376212) (lf 1515685) (lf 1515685)) (node (lf 114912724082829) (lf 7305586274501646270484) (lf 114912724082829) (lf 114912724082829)) (lf 901214)) (node (node (lf 14026940557) (lf 918828887084433452) (lf 14026940557) (lf 14026940557)) (node (lf 132503030849709) (lf 1103496267982045206) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547348) (lf 891813891356016662) (lf 48384216547348) (lf 48384216547348)) (lf 3244351)) (node (node (lf 48929945346057) (lf 8486457135990288580660) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416639129) (lf 7969660047360073564168) (lf 12416639129) (lf 12416639129)) (node (lf 6778806339) (lf 7305703377987562766374) (lf 6778806339) (lf 6778806339)) (lf 136351522545716)) (node (node (lf 1581215) (lf 8412670166292385923136) (lf 1581215) (lf 1581215)) (node (lf 55530505150469) (lf 7969885227341442498568) (lf 55530505150469) (lf 55530505150469)) (node (lf 61030076833871) (lf 1071978769453793374) (lf 61030076833871) (lf 61030076833871)) (lf 774702705905336344)))) (node (node (node (node (lf 1138821) (lf 8855256894083166552088) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 112157300195400) (lf 1351717) (lf 1351717)) (node (lf 6912860231) (lf 7674512144379207122956) (lf 6912860231) (lf 6912860231)) (node (lf 17248952559) (lf 8191264204709729747014) (lf 17248952559) (lf 17248952559))) (node (node (lf 42334217805837) (lf 1116998271173656604) (lf 42334217805837) (lf 42334217805837)) (node (lf 26391299309604) (lf 1117019166726733924) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731147) (lf 936849887495585812) (lf 7449731147) (lf 7449731147)) (lf 3178765)) (node (node (lf 29139004465171) (lf 8855419034664868462636) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 1103500667370799146) (lf 12148170899) (lf 12148170899)) (node (lf 51682550005782) (lf 8781587010278994346006) (lf 51682550005782) (lf 51682550005782)) (lf 3309935)) (node (node (lf 14564139161) (lf 918834384642572342) (lf 14564139161) (lf 14564139161)) (node (lf 35738356211743) (lf 7305649318299359805448) (lf 35738356211743) (lf 35738356211743)) (node (lf 60480052543526) (lf 7969786166841337839658) (lf 60480052543526) (lf 60480052543526)) (lf 1080976069815566412))) (node (node (node (lf 872488965) (lf 7822338305145354944536) (lf 872488965) (lf 872488965)) (node (lf 12148056197) (lf 1080990361923141704) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852041) (lf 7969741114352389636108) (lf 48933703852041) (lf 48933703852041)) (lf 2007219)) (node (node (lf 385031) (lf 8486484144393913319452) (lf 385031) (lf 385031)) (node (lf 3288719403) (lf 1103489669972656136) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 8191246162823429537812) (lf 62127843434569) (lf 62127843434569)) (lf 3326229)) (node (node (lf 99516071190661) (lf 8486322028001467220020) (lf 99516071190661) (lf 99516071190661)) (node (lf 1098979476296319124) (lf 1103496271069052996) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245066955) (lf 828753601907441700) (lf 122610245066955) (lf 122610245066955)) (lf 1035911486239457304)) (node (node (lf 1946370068) (lf 8855392018564662329398) (lf 1946370068) (lf 1946370068)) (node (lf 106115691389105) (lf 7010555456314998652936) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711999717) (lf 7969885249331675054128) (lf 16711999717) (lf 16711999717)) (lf 1080990361923141643))) (node (node (node (lf 11074183301) (lf 1026904285038542872) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 1117018065604477004) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 7674737324360576057356) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712130777)) (node (node (lf 1695919) (lf 1116991675177533484) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 1103464382010146836) (lf 16040452267) (lf 16040452267)) (node (lf 696403) (lf 828753600967917590) (lf 696403) (lf 696403)) (lf 3227943)) (node (node (lf 2080579607) (lf 1035926877187407924) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361651925158) (lf 7305541231908302716936) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 7969876235535350530084) (lf 1827033) (lf 1827033)) (lf 136350985674796)) (node (node (lf 1302683) (lf 918839882200711232) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 7231979435594699227144) (lf 14161600707) (lf 14161600707)) (node (lf 16175177933) (lf 909835988728627270) (lf 16175177933) (lf 16175177933)) (lf 8043483061248158040088))) (node (node (node (lf 79791760533807327459983364) (lf 7527082315773431414812) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450121) (lf 8855473099850629562452) (lf 1450121) (lf 1450121)) (node (lf 130306155323589) (lf 7305604288900155785236) (lf 130306155323589) (lf 130306155323589)) (lf 2105593)) (node (node (lf 1712273) (lf 1080958476085690412) (lf 1712273) (lf 1712273)) (node (lf 12953460909) (lf 134702523777060) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 7305766419586253045782) (lf 119311307530437) (lf 119311307530437)) (lf 3260741)) (node (node (lf 10268893333) (lf 8412697181293080428596) (lf 10268893333) (lf 10268893333)) (node (lf 136902151184565) (lf 6493929528659879837704) (lf 136902151184565) (lf 136902151184565)) (node (lf 15369789603) (lf 909828290939273254) (lf 15369789603) (lf 15369789603)) (lf 105562176553024)) (node (node (lf 1286289) (lf 8412697187890150195264) (lf 1286289) (lf 1286289)) (node (lf 117111747289283) (lf 7969930263337716285448) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507192058063) (lf 7453376422963449479230) (lf 132507192058063) (lf 132507192058063)) (lf 7084360455804573614104)))) (node (node (node (node (lf 1138823) (lf 7822284261949826400280) (lf 1138823) (lf 1138823)) (node (lf 10773132750418740527108) (lf 116555346772040) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126457193447558) (lf 6051207673089068548108) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177937) (lf 8191327255104513048646) (lf 16175177937) (lf 16175177937))) (node (node (lf 112710479126669) (lf 1080949679992668188) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390292621) (lf 136354877751398) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 7231979442191768993812) (lf 14027448523) (lf 14027448523)) (lf 3293453)) (node (node (lf 46732801187861) (lf 8855464070661142249516) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466531) (lf 1103496269726875696) (lf 1466531) (lf 1466531)) (node (lf 5973286937) (lf 828753601236353050) (lf 5973286937) (lf 5973286937)) (lf 83571943604235)) (node (node (lf 85232590831888008332066826) (lf 100062672257078) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893667069982) (lf 8191093033839028895752) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 16040911047) (lf 7674737340853250474026) (lf 16040911047) (lf 16040911047)) (lf 1080980467862077524))) (node (node (node (lf 1409392645) (lf 1117004867975086104) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 136355548889160) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 7969786150348663422988) (lf 58829979623499) (lf 58829979623499)) (lf 1859795)) (node (node (lf 1187975) (lf 1117018062383251484) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 1103500665089097736) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 8191291198819703324692) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3293463)) (node (node (lf 117108525670533) (lf 864790089333997620) (lf 117108525670533) (lf 117108525670533)) (node (lf 1499191) (lf 1103500669249847366) (lf 1499191) (lf 1499191)) (node (lf 122060489244874) (lf 7969759141945038684196) (lf 122060489244874) (lf 122060489244874)) (lf 810733703893778460)) (node (node (lf 10537361557) (lf 981884781439172662) (lf 10537361557) (lf 10537361557)) (node (lf 12953526449) (lf 7674638242969750470664) (lf 12953526449) (lf 12953526449)) (node (lf 2040039) (lf 8191327243009885143088) (lf 2040039) (lf 2040039)) (lf 131950455947370))) (node (node (node (lf 73735) (lf 136349643259928) (lf 73735) (lf 73735)) (node (lf 1368229) (lf 1080976068272013388) (lf 1368229) (lf 1368229)) (node (lf 42336231399437) (lf 7969903243938975268876) (lf 42336231399437) (lf 42336231399437)) (lf 141303956054201)) (node (node (lf 3288473613) (lf 8412535047308448284716) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1103489670777962516) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 6494019608349008805910) (lf 14295916739) (lf 14295916739)) (lf 3195179)) (node (node (lf 6715326495144419672198) (lf 7822338320538517733428) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653868811560468630) (lf 8190984947447971807240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248755921) (lf 7969885242734605287460) (lf 17248755921) (lf 17248755921)) (lf 918833285130780683)) (node (node (lf 10671579287) (lf 105560230395968) (lf 10671579287) (lf 10671579287)) (node (lf 8338874188302428700867) (lf 7969849198544423469064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906480301) (lf 1071965575314260038) (lf 15906480301) (lf 15906480301)) (lf 8855139800492854706200))) (node (node (node (lf 10268778629) (lf 8486313007608072929308) (lf 10268778629) (lf 10268778629)) (node (lf 10994466657705893576714) (lf 1117024663211212884) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1062963875027697860) (lf 7305649324896429572116) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2105537)) (node (node (lf 1812111379) (lf 8486421102795223040044) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833297) (lf 1103500666968145956) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 7674728322658879438870) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293511)) (node (node (lf 12416393367) (lf 1117012566435643444) (lf 12416393367) (lf 12416393367)) (node (lf 16711622809) (lf 7305586267904576503816) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 1071957877524906022) (lf 1876069) (lf 1876069)) (lf 136352327852096)) (node (node (lf 1581201) (lf 1117012567240949824) (lf 1581201) (lf 1581201)) (node (lf 125907840311429) (lf 8781623031379431981064) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080995317645164718) (lf 7969930293024530235454) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 8043591147639215128600))))))
set_option maxRecDepth 524288 in
private def p28824 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c7c2694eb380a2071477e435d9d86091a1aac3550c7a0d72758c0831d713a4e0418eb09cc3018c749471d80c63aca38dc06d1cc11a0e03286828e3303947774717891a3b9a389c0831dd101e602f807880eb017c03a407b80be01ea03bc05f00ed0676042819c848f018c123409d810602720cfc085033d068604281a08833019420c409981060262221c0890885092e031824a82b701840ad444181121102222c0890889026e041809a8507021c14140138e32004a368c7190da11ace38c86b28e231c6c76d46818e361a02381c71b0e051bc637887108df31bc437c46f38e261c5a342c71d0d091b3e38e86f28d0f1c7436740138d0e004a342c68500251a0634080129d23018c7484ead820201847564e73811e39ca71dc06d1c75113e048844e8163022c05840ad811602b219cc64d06710cee326833a88a3024422844558122115212dc06b04b50a2e047828a8a03192c280415f80d2057a0b3c06902cd02ae04580aa8153022c05440af811602ba0b0c06902c1163e324858e8a0b192c28244ff8c9613fa281c64b0a050cde3268336867b193419e43358c9a0cd2331c6470cc504460468110836302340d8441f80da107a210c06d084139763268e5c9e530f5472d4f27809e3942792c5db0cd53c8e03481d902fe057a751c06902ee3a8a790c10302c701a40b14ec181c63b0278fc47b1c913c760ec816580d2059277ec0eb011602ac05486e79e360802371c06903b205f40af46df8bbe0ab2140c2810dbe1b8c38e87130dce1a7c1738099075a3bf275aceb50dbd3c6e33f8e349e33177c23f441d804200bc20e4f178ac619aa211c06d08453c560ee85509dab0a5410f46ef81ee134a36cced50db11b5e36b87190ddd3c4e0e88ea08e131bc43844f118d2e1b0638d86c09e1f020c06f829500820262344c0130d121b62786c10500653c2e0ec80d89c7f013c71f4f0985ae1812124c06304911aa6078808180ce020205dc6a901753c1e26d8e389e0b135c3174eb19d620272781c2f101b11c5617980d88d6b1c5435a4f018c1212fa77fc6fb0d193bf60d982009df70dbc1ab4ef98ae2173a759ceb301753a4615f8e908e0b1c743824ef7811e0b2c06c44538122114a351c05f01761a8c38d868d00f2001c7494ef585fe036222bc09108ad3bce2a386729de318242614eef886612f2776c3411d413bae25885509dd300dc04e4ee58916017c1e58ee49dcf017c772c42d08311c2e38584be9dc73ac404c4ee181d60362356c6ad01753b7e05d86a30e361a3403c4edd8d221c3a76dc6a301753a4e7498248908f211c36c4ed780be3b5a76cc6910dd101f602f807c9daf00ec03a4ebb80be3a32750c05f1d761c4c36c8247001a001c7504ebb80be1a4c35f8eba9d673acc1254ea5802602ec75286848deb1c6437a47018de21c0276ac7130d913ac675880ba8d4b1a9405d4ea781763a9c0ce4ed38d221a6a13fc08704fd3b4637188478e261a7a3eec7dd0232047445847dd908e047c3ee46898e261a22355c6ab01753b3e2de86049d9b0da41e14ecb84ea0d6a764c4cb0c4d3abe0758eae8d631ac438e868e9d8f152448c4ec5894a0362369c0e90da53a2e06080c71d151b7638d86dc9d871c6436b46918e321a42760c0631d8128261e78486940f281c2f48a089cc7012c7314ec1807201d234cc71d0d311b9637282e89d7f1c7436f4eb39d661b5a494c063125124962f389249d7b02ec04d8eb18d461c6c34b46ff81be0a5417446d381160124054468b8092012c0e346838da61b64341868b0d1a1bfc75846a78d4e02ea758ceb100f11bf638c86fc925308241244925924a17b44944ebb80ea00140ad4eb981320b9c75bc6991d6b1c743734a0d8122127c06c46bd8d7a02ea504ca0d0bda2822759c7190d4d1af635486bd02b51bae34586ea9d63002420c4eaf8116071474546b98e361ae2746c07501763a3434646c78e2a1b1a74ece9d0da53ab60e5815a9d571c6c36946c38e3a1b0a754c4a90aa11bee38d86fa9d4f1b0c752c71d0d493a8e081815e9d43056c03a8e9f8d723a7638d868c9d371c743584e99872a19c272cc0911cb13a5e34586d89d2b15b42e64e938db202ec34586aa9d2308241234e8f85ce1b9605d86e51d1b1c6c3514e8b80a202a2192c115042e0c9204fc09f090d3a0e3268e829d130b7c1d74e8789ae13ba742c4150a1d3a0e18883369d031944323867906da198a73fc4db0a6539f6325831302760cda73dc159068539e633c864706fa198a183c38d071e0c7c14542f5860e0bd406c4e778c2619aa73ac02d005e15f2172c2e5076939ce169828a9ce3176c1fd847e9cdf146c736c4d709d939ae62882951b6539a61c68391011e082c16a828a9ccf024425383d508ad399632683750669106e036841a9cc7019c078818901011af638a86bc9cc3107472fc59b0b46191272ec3130669032e06580d10065396e03684a70835396625484569caf03c40ec817d0401395625880d89ca7122c2604e5181e2393e03381950101393608181469c9703d41844e498aca19aa723c5590cd539161008e438cfe19aa71ec091079e38f2720c06d079a107271fc06701e6020271ec46b093e113a71dc4a1083538e621f85309c6f18d471ac5df0cd538ce21f8534822304440d84e3189be13840194e2f85c61842716c2e3052d) (ReplayFast.packedGroup 6 0x164c6ff8efd1c552d8e5bb816d16c542de036806900ce2ff45c3850b17e142d62f4866e9bdf37742c98dee8e7f0e6433947278e7e1c9a859c737082a1cba858c06b00d20c441ad50af85723982341c683049142b631f8643042942ae18c838ca153077c0c28160a14f0814852c2c70491428e25e8f3b9e761c3a850c04901d2020284fc48b08b611041f886f50e0d42762578422a13703140618604a13311cc1e7844ea12f14bc0d04ed1856e3b4284ac06103a61aaa849c3dd0c891f6605f80bd079e0164019417782ee05823b1c10f02cd1d0e0b0835e8e571cac3a187d9023a22b23a1c119023e210a395c80110fa046c4b647278e4e1ccc08f872a8e7f1d8c39f811d0e851d8e08d81190ec5424604b81bca11f1944846c3710cc513c61f584f10c521612845c3eb211315b42c0508786ca3a0a842c3e90b01420e0ed8ffea10315ac2c04fbf9f7e0ca283fc667090e157c27f507d8bce3a5283dc317025e0cea83cc399076141de2928fc0a0eb0f0c839c2df0c1941c66ea8bd50852377a837cd6b1aee172c6bf4e9d9d3a01e27a7c091011600ac00b8f4f090141b608d9054a0d712e43055069812202342a1506787da1602832c5d50cd5418e186905ca0c30c34194505f811602340e3505d82320ca282dc4cb0905416621f85cca0af0244046904aa0ab135c28e84ee8a23056428e8510a0a7071c828c1150651413e21f85d2a09b0474277504b89ba1512824c4db1c6516662cc8644a08f15b42c150458c9a19aa821c03700ee3b4c389504189b213ba74fce9f02b540fe02a80aca07b17b4338503b8422084c32250398c8a084c1c85037810e0adc355503580c608143405033811212543885031858a0754353502f840a087a816c13706790a7e076829f015940ae07a81db01b140a6238866aa04f03d40ee80d8a04b325c2198c92a04712bc21050218c4a407e25084d2a03b0efc1dc8daca0370134040501989b214ca80bc56d0b0940567ff80d9011a0e42809c2e3075d404660c816f1801403e0b5817119c9403607b80eb182d402e01b845d01353b461488ed0a01310dc2198d00a00f015c0a54ed181323b4413f50058b96110a0cec1cb020206727f8c0411fe1400e795869aa0033b4c04c4f43808e3d0a7ffc08f05aa0362358c43509d601dc35881229ffb1a143474ffb840e0a4c13f4ff98af23fde32986449feb031406186009fe702841574eb5856e0b9c75a827e9fe3117414a809d1d6e0ba2175c60905d53fbe0ef810b02cd3f462538fd09fdb19441b386629fd7025c2344fe98b9e3f9e1ca8fe584fa0e2a7f1c3851ed13f8615380ed01593f7e2ab85409fbb0e8418c838a9fb715ac2c14fd986f60cda7ebc2310669053e33c866a8293053c00c81489fab179c3384fd385aa0eaa3ddc54d08a11ede26e84fe8f67148c7e047a38112021c3d987a31f561eda3d1c7bb0c8e19d43d14fd187aa108a7e7c3eb1cdd3f3626b84f29f97191c33b866a9f9319d43354fc78106021c206c21b0531100e201801d08193f16239840c9f8703bc0564fc189ba14027dfc62b0b013ef618983909f7713742814fb986260cea7dbc0a70356071a7dac3fb0a053ece33f85669f6319ec3354faf8a8e19ba7d6c3fb0b1d3eae2f385d09f5306ac2a04fa78cfa19aa7d2c3e10b013e8e09f85029f4315dc2ba80329deb137429f42ef85de3bd27cfc1f703d603623d1c7a30cd53e760a0833a9f37047c0dd4f998c9619aa7cbc20b05153e5604480871dc13bfe17b83c28f47022404385d50f461ecc770c56d0ba534be26c8534998f022c7704cc380aa02aa504c4531412115a5f0ccc303962f82661ccc71986074c6974cc783a207340ea8cc697c3073c0e68cfa978b106477f8078976f2f845db82c917893e4e06f845f00863a4a5f0c2bd05762f827c8cf911b6e10d46d74f91885210bc6d94f8f809202aa7c6c5df090914e629c81108c37186c1844f8b83a20d040ad4f898b1a101a7c3c0d709a53e160f281609c4b00ec03c4e179c2e123c24c8e129c2f38942468e168b5b00bc08381090846169e2d385ad0c8932ee29585508c2b18541844c7198e205ac0b88d1098e331c40b78cba9f07076c10043d987b20f5c3224f81810e0b047534e9d9d3a09227bfc01902c13df61028ed71d3a091a7bdc31106693de601b843308c201dc7bbced301353dd60bf82009e1701a47854f738ad616127b8c0dd006e01d27b7c2c30d4d18863108e489edb175c3354f6b839a06727b4c3ab1ecf0c641c84f65874a036272ac1e91ca93d8e0b08f61805e106a7afc3d108113d762588f40869b0d4c1a686449eb712b42114e5585ba39527acc4ad08413d5e1e68f55895a106a7a9c4a11e953d46230809a9e9f10242ed84829e9b05fc0b24eb98c4603ac75c46238c46187c33542a9855219aa7a5c3cd08353d2601884069e8f1984294470b8e221c2a7a2c02d04813d0e27581229e830b743014f3f9da20262140c0e3056e021c148803705013cf60e382009e771a4403c4f3981d605a402480809e6f0f1c20c4f358942108a799c1e50206057a798c02d021a0cdc1204f2f872a0ec2796c69100f93cae348807487a70f3420443d187a60f443224f1f80a60aa423e80ac9dfb0b741d54eef861a0c9a370c21f0da21b82774c2b91dcf037c02082951d613b6e08181609d73)) (q (ReplayFast.packedGroup 6 0x2dbe5b780670e5a10b45768b6496df1cb40368c9515db06342b190e68e5b104c034806722021cb45b78aed1a7244342838d3980da019c034910717dd2bb687a806d00d22bb469c84370a12342269cc06d196e151c0348e191b6e342c072848f0572074c1378b710076033405f806d00ba159c33f818b040206cc0e28c5901060a547714aed80d210bc216850d1a291cb603491090e5a10a421790eb15da43fc6804aed88261434396c41300da01ac034872d1b16142466c472da21201b4034872d15da342c21a90ff19f91cb6209910100da1cb42848db68e5b104c0e9910901a2033c05f806d00ba008c15c872d02de2cfc7248e1b1c0a188c75c90ed09a63e3462c8e15092a0a2c7c9873985223682396c2b92212038c20981d322223a84776833f0a1201b465a8b3f1bf64454335818b07721cb430f80d1017e134c2ef8d390e71445606780cd0cfe0eaa888d109082601b40349111085e444e2848ceea22301b40348ddb221f14346795109882601b4034806722122fbc886c50d17094426209806d00d2019c28391078a122dfa5b0c50d16c12dbe0368b6f220e32d421b8cb2a20f10bc2168cbc96df01b40338b6f16d54406036806704ea43d48808bcb17a22acc21390ff1791440687a806d2202376c593843521fe372a880d0f5085210bc8758dd121ff386c72450f580da44045b4cb69085e42e62168de496d3376c5a0c4371bb11ca659f84351669156659e84331669104e85c84130e5210b42178b410ab209d46f24559885210bc875855921ea09d46e84b4188261ca45b490b9168143e61048e60a1af086c1964b41885210bc875855921ae2d02875d0f71671435e21784290cd6386c2ad8e0e968310bc214842d00d601a402e8025002a363c5a28e0b1bca34546dd866b04de038c0c5858b1aca101c01d84590bbe11f46308295220e43e2394cb692172104c2ac806d00d2009400a8b4121ae10d421b8e031bb2342459e826f02de35740c5866b04ea162c6da84070bbe11f4394829518ad435e65b806d00d2017401280151bb6342c70c8b3f08660394702826f1abe062c01d866b0b1609d42038db708b240a42ef847d0572385462c848b221124a615f8928968342e4209855b168142de86b84d29c37034405f84772196134a69cc2e30e511de63bc82e30f3d1dfe3e482e30efd30d6071806d00d634e461a803b052a400c3894b418ab2034405f806d1c3e2d0421a84371c0e43ac70d455980da42dc88690ff221e156413a8db8a21f01b413a8db5086e36da886c42d085e442c2ac90e31bc9442e6f582751b7d42de85b842d085e15742b28e28a16f01b403590ff216e36342ac8cb6a1ff376c6ee84370ab2376285bd0ff0572442c071806d216e09bc6af50b782de10dc85b81d11dd942de33b867f019e033403690b707560dbc39d50ff8572442c071867f019e033403690ff02de10dc7be833f06820eac85b510b80da01a46858d0d086e156468450ff8aba387a85bcdf90ab237f2209d0b916d201b403390b721fe44042098bef196e2fb42188be30aba019c036826f172e01a45bf8ab917da01740128015031619ac2c58275080e2eec22c902908fa177c07382b917d62d5c245804122130a54882d1071d25104e8808067216e01ac034805d004a00548828abf170a2ebc5fb842517ce09bc5ce82050aba062c335858b04ea101c5e0845908fa177c07382b916ba010414a8413220f055c394510580ce01a421591038a162e0a880c06d00ce2f2c5e8842b179d43fe85c855b216d43f600a8fc321f7176433550f98572081414a84139d260274209869b1d8609225d0c06b00ce0ae415b8ba097270a4414a8b92a1ef009400a864b0c92102287ac0d1017e43ae311866b08ee134a85cc5612171439e27e90e6a17342e45b4806721d6155c5fc8bd3084a064c3308be909fa14a2873d0e709fa42fa879d045004200547cc814aa1e30e54877c1ab215543ae03390b900da155c5f850b9a1d642e2876c0d1017e187c23684d2a1d710a4219856100da155c70d50b996d2155c012801521d610b42b18e0d031a13f420490b9080938362b08e0ca1d701b401280151c0e377427e8409080a064c2b190b98bb6439a65fc6491e4932de036806b1b1642e46c44b719abe10dc6ae4b6996e201b40338b6b197e32cc21b806d196e155c65a473180da019c5b58437196a2da40128015080a101c29287310972170c39c4cbf80da2dc42ad8cb696e32dc4217842d197e156c2ab8cbca1d33f042a84cc18b72102265fccc10ac232fa5b8c06716e2019c2ab855b16df2dbc2158b6ca1cf008400a9045029543961628eeca1c709d46dd4e2b84920cfc71550e1806e3a3286fcdd921bb10a46e750dba006026a86cc16b0e75435e2e18406a1ab18b428750d38b1619aa868c5df014e121a857c205215d432606880252191433e1e584408f5b1364276476f8eae1dbc10d87ac8f2710543c950cd8436161a865c025002a175c2c58406a193175c22850c7a1822f2a5e2c011000e2f12862c43319f92da60368b69085a10cc6534b6980da019c5b5842516d1430e1ca8672a18310b42198dcaa17f009400a858b081142f62ee866aa17701b40338bfd085a387a122ced70d1a091438850b18ca20d9c85850b980da01ac033842b086e2ea2715c0cd00da01a468a8e190682) (ReplayFast.packedGroup 6 0x2dc439d8c57086e316239dc205004a005439d829508b208842bf84068e73034405f8025002a42dc235845902d6038c01c80750d1a1a3c35c869904de30d415c873b0ab61ce239dc06d013602740da8aed05221de468d83871a791ce6036805d18b631540e990328da3038c01c806d00d2342c21b81711a1201d434786930d321bac25b8c250da2116404e829504de333a368c06900da01ac66c82b901a202fc012801509a6101c303858d05d20a5466744b7a1ee034475c40738e5243dc111841304ea00e4036811500d2065c2b0866104de1cec0b580731a123384667873919ee1b446128c6f096e070407f8cc48da301a4036806b02d633640cb803900ba020c14a86c90232155c8178d0d0da2123c81846c9852a081415c8ee716d60eb434d86d11d8640bc1238323067e0e0225bc06900da01ac66c82b921ee15846848197017e017400a8c6f03822fc466286c90d8e02140e686eb017612dc24582e91a0e0a3423980ac98df033405f8015040202ac23e8e4297e301a403681b303823dac662473980d201b40358cd904de333c10282b90cc2065c87b80cd017e009400a83b90e72080419f81b3048e1b5434c8b6b184a3c5c2c5847d080d2dae14a80988e7719840cb873a8ef301b40348ccf1aa603f47c5473987723ee41c04729882601b4111872916d619840cb90d90e711d3e137833a8e970b8c1da473980da01a48628d088e5309d4036811501a2033c05f80230e5215847c8850517e231bc30f84d30bb6177c1458c770e721d3c3a583eb0a36381239cc06d0ef2146c39c8c5898ef07f40fc83750e4d1ca62b0872897e301b42b087291c912ece06780bf004a005486583090bbe17742034b6b96d610dc21a8e0296d738142198e188f2f0744872472d89d2048a392c06d05720b1415f8dad070e365225dc08704121a12209c22300ce01b40348b7f08262fb425d8bef0a1210c45f88be30aba01b40338ab9022a034406686ad8cd6185687490be8977019c036841317da01a45bf806b17522f2c55c80d1004a0054356815902ae158c2ab8bf1091e198433586150bbe17742ec840708a22f8c5f5872508b609d42e487971776164425d82b90e391856247806b00da019c5d480cf017e1cb45b582b9058a0b1c5dd901d0c2a2fca5b5cb6b00d601b40338ba9019e017401186a71d863a445d94b6b819e01b40338023010e2eca396c0cf017e01b4033801501c2039c5ab8bbb015a175c1df83088d5b1ab4033806d17963d1c291873a8d5b019c0368197179515662eb8fb08827019c036806916fe156c2b08bf10a122fba140c63f0a05088e14082230e5a104c06780cd00da01a4033805d0046156463b86ad190a2f8c5bf8b6b032e15840e98bed1d66123c5ab804301c2118413a8bbb05723a4c146829117670a2c5d94c858ac214345b04c778502088c396806d00ce2f2c5e484250ac22f3a637c66701a202fc23d90fd09a5197e15c865e96c301a40338b7d154f10945c146ad80ce008400a864d0c962a9c0c9814a8cbf0afc5d845598502088c396806d00d6019c5d48ba7084a15845d642818e5a01b403586ad0cbe10cc14085611b110a06356872d00da0a042ac855f16c22c9c3354c4f804200540a6852502892d862af806d16c22b843354b61832643ca2acc2810d5a088c396806d0ab23c5a140c65f08661ab4396806d16c2313c1408209040a31bc1378d5c98df034406780bf00da008c30f84d304de177c1458d3c989f01b42b08cb296c3197c21982230e5a01b42b090de8e631a3403a42818e5a19840c9826f04ea197c21986ad0e5a01b42b08d5d1b6a197c21980690d5a01b439685611a1200f4209854701a2009407182b905021cc42c882490daa3a5c34c8725212a125470b845108b211d462b8aed852a0272140c0cf019a02fc03680150046187c2eb85d90c264324140473181a2033c06680bf00da009400a80230b92176c2ee84d308a217fc140c28b015a384c70e8d9f0502315a32fc4130e5a088c356806d1b96329c3988e03166a158c335848f01ca01a467e81d300d6360432f815904ea36bc15c8aed048e08141378d5495db01b40358d81057201747618e970d4e40dc0418d9d189e0a9475742818b960a0232fc2230d5a01b43968dcb0cbe329a398c6ad0e5a12d428c84388d5b10b42148413044601a469c850d19fd197e33081930e75088e576872d044613f40c98f4684471cb420982230cbe1434034856118e5197e111842d00ce104c0348b6084472bb4396841300da3a8432f8cb300da019c5b58c8d0cc201a463781d3091e03940358c8500ba009400a873121321a9c35686910da23b0c3788223080e116426086070b9216441378249040a31fa111c57f0b1a31fc01d82051dae088c123816906460cfc1a0838107723282398c06d00ce2dac646866100d231bc0e9848f01ca43dc2a3805d032e31dc3538ec30a5213dc2b1853f205201b40348c6f00d6321401280150e623e240ac8c7f196308141234c77817e01b400a8083011202146098cb118ee070423980aa991b01ac0368c85057209d4646509981a201b4041808918264264658465f95da1cb427e819321ce197c2944f938bd21652776c5e91dc70e643384ea18e5a43dc70d8da18abe19aa576caed1a7315843964b6f96ca32542168c9695db1cb45b78aed192d))) (q (q (ReplayFast.packedGroup 6 0x2daa3d5c5dd0bb23e543d547538f8217643a94b698436160a3c5c75d0eda1d7c5b4878a8f330fb42334795822a0cb23c8c1ab0e491d7e04480870ebe17542ed87951f561e623afc75f0f22175c3d587a70edb02240438faa8ebf3f1c3b685df0ebd2dc618c835696c3047482a476d9f2a1d4a3b3c6670ecd1d7e7ca87948ebb1d743af476b8a46198a3aec08901061d743b58b610ed92dae2dc87a296d302240418b61897211923b3c4ff0c76198a3afc75f0bb61d9a3b5c5d50ecf1dac7ca8766824b13ac0924b558c860d6a5a9c31307191a0e5e2868296a30fb480b4af18ca6107a423cfdb0b0615b452c47b58a923c1a3c9c5e90bce28d23bfc391053a39a23bcca7907da29722fdc0370bf51cee10282c5048d1cc60748f8e8e5b219443483ed10cd1c9626e85408e4319141e8871f8af600ca368c67d0c4d1ae61e4845b0881197e2cf909c8c2b07d40b045fd841a39ca2fdc0dd200201d2238c67b21f510ee2fd80d70bf9104634386d487830154054436b809e0202111c01d0835056e186862e813b164c852407381a2033c2eb85fe80bb027402e807302b610bc034842d1a2a10a46808e1b15e239220adc06900ce2e14215842717062df470d815b0a0e2e1a0adc06900ce2aa4723409d8ac201a4033805d013a01cc012801502b6088c330827516ee0dac2c5840708fa177c1378b4d16ea0a543ab436b80ba01cc0ad90f71e2d088e039805d02b602741118039085a1984034806b19b643dc012801504de158c668820504ea338c07182b90cd6432c2c584070b92116423e8591184e09244238aec82b701a45b08429085a33fa02ec07302b601741b58429085a155c3bf8e0c86d701740ad807300ce15842ab836b084a14345f4436b8aae019c2868bf880bb02740ad805d06d601cc111856104de0f040b5871f007203f40358557082214346c88d67206a1a3476082751b790f060ad805d07c2146421d405d80ba01cc216815b013a158c2ab83c1091a43dc03580670cc209bc33590cb08fa11c42c582750b922d4c5af8b5116aa2d642c881d3040a039c15c80891cc10f060ad85630c290176039836b02b6088c07e809d007e1ae4012801500ba101c2e185b90f2612e420a87b480bb155c0708093091a10b425a80cf0046116424185df0516020c035806700ba09bc13a86d117462f0c5de8bb10cbe074c1e583c08da3019c02e8ba11726441235dc0d1004a11c422846b982b643dc2b190290c2b009487b8724897714ec0d843c189761a921b5c15b032e02720adc07302b610b4217836b04460274871806b1b1e05ac07e80e31d820ae434686b91d5609bc7c58d651bfe3df410283b91c550dae039815b085e10a4875822302d603f408a855b06d6156c0ad8073085210bc2868e0e86d71cec368850d00e6088c01c842f013a01ac6c98c671c4e442c04183cb1d821a3481a826f1ad1056e0ad850b00e5056e1e0809d00e6088c033873117ee10942468be70e420dac5b4861501fa019c02e815b0d7a1aec041808900063a6c5ae8bf508e61cb230ac06700e61cc45fb842517ce088c08a80d1019a074c85d86150ef10dae03380730e622fdc04e822301fa0f04246836b00d62ebc06780cd067e0d041d58bde8e4301ac0338baf05721c825b4c06701ce1c8613a8bc086d701ac0338baf00ba0efc1dc8bc117be0ae4073834103a21af438f836b0e411cc639880728eff1434039473180ce1cc21e0c06700e60f045f3842517ee1cc62ad87388d5b18ec321835e8783088c08a809d00ce1cc455f80d1019a1dfc1e086ad0acd1dfe0398067044602740b4873117ee12340358baf019a02fc02e8025002a08040d9877904ea162c5e084070572039c22c847d16ba055c041803f1d791de60398067157e19ac2ae87398a1a2ff2398c067157e43fa392c01521a6101a04ec07300d2019c04e8b790a1a1c92394c52504011c9604e80670e4a43d42ab8bd28e4b027403980670ac2156c5e8850717a51b4670d80d1017e11e425bcfb109a50276039842d00d2027487a8cf10aae14346f3409d80e610bc034809d0ac233ca04ec073085e158404e4413848209ea04ec0730ab614346f5407380da104c039809d096e43042b08dd8896f0274111806900da01cc677841302d600e42b08dd901ca1cc40398413044601a40368cef02d603f404e85611bb203942ab8ddd03a6123c25b8563164e1b446d183bb176619aa368c06d00d635d402e82b90e22021c0428d99070e34a225bc06900da33bc0358d7500ba0d546e282c506821c8435e409d882601a4036807319de2da46ed855b0a123772039c4130446034405f806d00d2009400a82750e5201cc368900f1b6e10dc6da90b700da12dc61e80dd0072116404e868f00e9027606e806d00d233840358d6f00721a6404d809d04de06d46a18d2305261c946ca8f7d070e0d046d646d180e61ca487b8223082600e40368025002a038c368816b01fa1ce425b8cb705723b04346868f0d263aac74d86870dd609bc5b8820504921644396847d0ef210242bf82210cd60f0432e85c30efd1de639680cd017e005427483fb024606cc054828d05ce0ba41d6860704020dfc2e4472d817e009400a80ab080a06cc396473b804a00542358e3d1f82101239cc6d102d6038c01c806d0e7232dc760868d0d1e1ae434c868704de) (ReplayFast.packedGroup 6 0x1efc84385190ace03dc24f8ad71a85421e743811f117d1efe3df9086a13f359c21e827d0a69426626b83ed09d93fe618c8ff8a12f0f542538450a10f1504321838c8f7f0e1c3df504d83561efa17fc2ff0f163fca759c98d1d66257281bc235055940d60d88f689fe70bfc81b8f810122132c33d866b209a18dc1c590351fe541c6186905589b618ba826c1d703b60e3a81bc09105fe11243af81ad206e4132829c2fb055d4136265867b0ace19ac31b863107163fcc034806b017e033c10083ab032e0d6a7f9c2ef1fe60b74313503788923e9c17e8637055e0e2c23783a31d9f3b3c7064ff385de3fcc06c503589563a82818c46b093e13fc26f84dd08ad40be2d985c8a057193c2d95021818a115a80ec0911c6213fc28083cf025a00ca807c395151e40062a486729f93115c24f848697470244019814517453e8e06a83aa9e1b024427f8501079e3c327c7c3fd1f453bf61b4835499b704140a24cd180ba1e3a3bbc05d0eed2b5e5428ee100ba1e12542c05d0f111d96017801d029514d666d899085ff334417f8ad71dfa09f421e85351f963eac3d585b9154114d677e8765014e09f421e8a850ba618ac29a819b20a53e26826885e9f0300947c04efd9f123bf47e58a7c9dfb136421e8efc9f133f2c5474ad784fa3e247c78ad69f8f09f47704f91899619ec2b34f8f887a1eac7708d670b7a2a5a56bc2ff19a2359c56b8a7d09b2132c33d90d10ace0f8428c84ec9f17066c6974ad79ace2a3a3b2c27d0eca3e243248ad70cd53e263248fb09f03034422b4f7987ba115a3b2c27d087a34e421e827d1ef213643b28285014e0244697819b038e04547cf84f3093e0f848684f7992f63b844bb4a859dc23eac5424ce389b23bf266cc67b0996159c28c84ee8a6b14d42e94cd199c63f2c13e843d19a229fc7d58a7c99a3334467182ff1f9633627a8c30b1e61336613e843d1ea23eac54788c509b2047c66c4f6b872a0e6485589d29ea32a4446384d9023e13bc28d8a3e99a310f413e8ce31f9633427a3c1df021606c2798c19b07193bf62a485309d7315ac0ad4a7b9d7229ea773c6470cd53b463238645071a19441d54ec1993a182464b4ebd8bd241c275cc5e914e93ace2f69070946f179c2f68a369d63179c2f68a769c57179c2f6898a99c738ac6714ea185f6189a739c5490e7d38ae25584c705f619ec31347d3823e04743e94d9980b61022671c2fb05fe366467182a308ae0f3c0128487099e420c1c68e178c6e188a671c2ff08ae366401282b3014219ec335908319c5367608f81bc8e17039c3854d9985fe115c01783fe9acf191c7e44ce38c6e0e321ffc1d703610bfe1ff82fe829f191c0a743ff814e1124225809103560a1c7db85410212190c1c683ff002a2b860fa814a87ff00cc5fc805705650bfe17f83fe947710542ca479f8f2628ea1ffc54109ca18fc31a84d5089609f4048843d050e19ac570867b0cee0ffc3cf8a7c87ff112c048843d19c6359c01983ff1dc235be7d58a9c9acf3eac3e44ce399b2047c4624cd989de146c51e479f9b3a0ffc0198fab0f3d313e02d848695cf047c8304ae5823e13ba570c5410c6a19ac13e87bf15af19dc66c47bf8a8218d47d843ff87fe1e6e11f858e85ff0a1c0d7844905fe19ec33b844b012210f43cd8d668f631464736479b84fa1f0c7d5805d0f191da631583288e8b231c08f8a7e85ff1da4224844b04fa024421e866b05fe338c3a28287035e359a3a2c649002a1e6c6b787b085ff19ac14381af0ed2112422580910996159c3a280bf01420bfc01947458c9209f4048843d1a8601a40368c4f0f361d1408f8ae515ae143457047b180d618cc318806d0b6619246cc87450f7e1ec408f85e915cd384e0fe85289c1f17a43384e0d85fa1b423b4c449089609f4048843d035e0a1c33587691acf350c01984cd0142359a6dec3ff090d0bfe26782ff090e016c1594daf842e0cb26d6c11f06591d1e3a384ee9b3f066c0db475b80ba1d6a6cecee11f5629c26cccee11f561ea26cac3eb202d1d1e31485d28e8b1d1477087468f3b01743c1479b8f3a3b843cd4d91823e06da6b7c1050299359e243805b05f20aca3b4c6490ecb1d9477087689aa7075c06c4d43850a06b406c4d3d85ae3b3a69cc96d1dc225c2694c4ef1a0318b41944ce385ae180266dc5d30ada261a66cc43d19a3264c7d58990999f03948514cb7839a3e02653c1031e61328606f8eb0824b011c0924c8d8792427a642c0df1da131de1f4908085d7039c1754c6f80c640c22d6c4af0b592bb60208aec987b073c84b4c35807640ba613c0e11ea12ff607c902097f30b3c815451189ae14425fac0e11ef11ae624586b88977078c25d417783b205da5f8c10b21512fa60f48efc8e2703743894bc386260e2a099c133210d14e60f18538976717642eb875d1766031405780ad0f16007422a4bb38bb2175c3ae845308a21e2c00e80b08ebb1d745c980ac9763114c22884dd17470f3c2814ba188a611441ed8fa89727006c00e8b6b8516035c22847c18b261a0a29ac6290a691e9e0d585428f1706ac3afc5410c860e423aec0c3018a0a2c01884508ea71e2c3ae8083010e1d7c3e087530baa10343d3475f8eba1e2c5b5875e96ef12c416b80d896d7022404385bd0f461eae2b885d28ebf1d7c3d584590bc2022404385d30ae2)) (q (ReplayFast.packedGroup 6 0x25617e85d50bb2175c0f98095087a428a04ac865012a1134452c0971b39219617e85d90bae07cc43285d50bae228c21e88a50b7622a2452d0d91149219604a844d05fa175c2ea8dad087a1d74843444d812a113443288cb087a17ce1f68e951dc217cc5a8846708c608747fd80e11e7d232e22688651a86025243ec3ed1a01219622682fd0bb2175c0f9809510ca047c21e8ee104fa2e82226c2fd0bb211342ea85bb1241113621e844d21d6175c2ec90d911fd11362ea85d904231d7448d4095812a0bf42ec85d703e610f422687990bae0842226c5d70baa258c43e8097089914f6329809121ce3f7429e8b9320763fe4019444d8bae17544b1843d0899025617e85d90bae07cc17e85d9087a17542eb886311a2025446541f383e61e2a87ec65106da0d5a7e6c9650f322602460d06113950bf62e182fc915b15c42f68a3a85fb171c17e489d920e3a542f688c089e30c0c1e142fd85fa13c44ba8a7d121e21dc53944f18b8613c2370c65306b513c645686e105fa19ec87b867b0996159c28c843d1f9a43f4440886d118a086c293889d0fba13c287fc0d3040143f687e887721fd1f5608e87d4a1ff21bc74a85ed0b7621aa87ec8851d2a17b42dd887e9f9b171c45f48ad85fa3f3487e88ad21fe36b610d8daca1ff171c49546d186061b4287ec2fd1f9a047c21e90fd21fe435c08f910120c21d742dd88e0a1ff43f408f843d20c2272c3ae85bb138943f608f843d21fa3b8413e8fdd21fe435c2e388eca1ff0c6487f85c72203422c47c50fd823e43f48808d9f21cd44062e38a04a1fb0c6421e90fd21ff047c19683290c56174c13e8293051e3e6c1d7819b072a0e4a87ec5c712413f367e690a58b8e26427e6d0a51ace3f32852cd67130d3f36845895c8e2b17b44c64305860a1c524abce9512ae422c2dd895c92af17b484589569df7095c77d4f7384360c9a69cc21b1ee522b62e38a9a912b178c2e646e19a721e2c17e86e1112a21e44588867087a1d744578fcd0b6a22b27e6c8771161225637088951f9a170453e4fcd85fa1b8444a890b148e025c21e8a6f08ce0fa450f48958b861b8417e88948163014c0584895887a225421e875d214a21dc7e650df8b7629b2852c90f118316ec484489592da25d474a85ed0b7625ba43bc21b208d1cb644a895e8dc334e43c582fd0dc221dc39688a710da21a42e188bc90d3086c1f688c50b0a15ac2dd88c08e5b170c17e8d390f161b84396843d10d21e64851c8bf0eba43f2434c43d11521d742dd88a48e5b21a43969088a13f086c7774877887a218c44088770b6a1d7443f4877887a220443b887d0f330fb4770846705262d42370c5c305fa1b8484f811f087a240485180970f32119c1f38a2ea147171c530509388a22b5e1ed90929203240456b891ca13f10f44b388d5012e119c1f389588dc3170c3704b6b8eba249a370c6e105fa2dac08f9091087a1d7486b908794ae16ec5284ba19b3e1d7a5b5c43d16d643ac490875d0b76246a5b5c43d12061d742dd88fe8dc3170c370475d8ae217b42e646e185fa10f4370856d20ce25a42dd90de8dc310f44b188d1012e113623383e712a9025677083ed1d2a0b0c2338b51012e025410386e11ff50846845894e83e72dac5c9875d0bfa02445d081ab01ae035422680cb0a82071c18382110c76052c0bb818b03e60d6c1d54d3985fa170c84f8d39214609f421e90870cfa43dc77088aca10f09f421e8ee1012222b44f78ba10356035c1d88395060d34e684f82fd0b8609f469c90a504fa10f48434d39887a09f42e1909f1a7142964858a47214a29ba843cee1210d43f62dd88baa1ef06ac87ac66b0c6a1502873c31907420e32871c65316e1427e17e85c30eba17f413e9097087a171c84f90e3118a298454d81ab038e0fb42a0811509aa13ca871cee10ba6174445f85690ae2178c0d58a970b6618ec2a0509f85fa171c2e1827d087a427c871892b14c2429454d50e3823e09f421e8d671dc224848488a56a13f14d44488ee10b76427a852c21b209b025c14c4b6b805a00bc5b5489191aa260c4b387bf87da1df604b846685ff01743b842fd8b8e41343be88b505fe41343be87bf05fa22444fa83b3076a0c2c16f90e3064d22464488940912b25b42b6908512a122461d9831920f224c23bec7bf05fe224444a82ff209a1efc17e8091087a1df44f3867b1f621d7c32481ad14020fb485282ef0f623b3e24f8566912b10f47d886370c920e2c1ca8a9b14c20fb474490a491230bfc82687bf05fa3b3c87388911f6219248758894a1cf3ec431b90539e5e0e2a767c2ff0f7e3ec43af864903363b3c7cd809320a53b3e21e90e685fb19f417e90bb055a0abc02980ab018603bc76743b387220e2c0cd839503720ecc04982df055d43ce08f8d00a1cf261c4b483ed08ce439c80b50ed81de02aa875c56d20cd439e10b80930561438e10b82aca1bf258c4b290d98bda3a52869c285063242ac1d48ed0a18b0f742be50bf896a159a3dfc5c30f7d42ee24f84ab0c4d42de27281af0a8142a621e8ee0a14b119c04982b3042e161a84fc9830f562602680cd0109e51efe13e843d0f7e427c77090a39ace29f284fca6f210f1eac7e6ca6d0b7629ca3dfcd67213e09f417f904d087a1efc77088c514c2350e08f8ad787da3f323dfd09f04fa4134048843d0cf6) (ReplayFast.packedGroup 6 0xf3c22a43af80a202a204ac091012a192c1d7809509ba19ec23385230f66159c27f90310b8621a2233c0950c9619ec87d84dd0a82066c3c884670fba22947d385d5112a14944c888c51256229453080970376046442f47dd812a192c33d84dd0a8206b485b87911eda1f72453c92b113b427c4e942f385e609ea233c5c708cd1d7e1af8b7106e60582233c0950c96024423383af9f0219ec1d785670a4a2274229845501ae0354018802f003a0f6c1e788a70ebe2e8a469c9c3213e2462468c6530af61912467c5fd071514f631f863b0a79232e05183fd090d22f61c8838d11630b5414548a783f207f45d148a58c96175c7d3475f8a0606fc33585d905161d7a3d5c62d0f5522762eb85f28a7b09642d94535872a0e3a233c0950c9610f426e87910a82066c29a8fa70bb2175c29e888512d2119c46b453d812a137429a864b1f4e17542ec8791087a14f443788bf043615b477087ab04fa0c347ee888e8a7b025429a90b7113a192c7d385d90bae1754864843d112a2dac29e88e50a4a418c3f9489d812a14d443b889c8f570cac3d58584913b13742a0864b1f4e175c2ea85d90336248452b8097113a216c2928894913b04640dd489589ba13fc7e08869879e219602c84068e8f045483045358b86025429a8747087a1e4426e8541035a21923a3c09509ba1e4485b8541035a1f7229ac0950f221d1c26e85410a6a066c45f892110d219ec26585670a4a216c448c119036d21a645f819b10d2295a29ac19b087a14d446b48658bae15b433d84cb10ca159a29ac885130e14d40db81b9022a0a4c281886d87c2405a434c09703712196292820101ea225431347dd8fba11440188025003a2e8c2928f0c8fbb19ec062849f0e52159a233c09708ce06ec3d5c3e1022a140a3a3c5d9012a17ce3258fb083e7194c39040958b8e025453e85c703e5113632383190ca2191214cc75d121107ce2e181f3012a10f474a85ed0b7a29e2108c3ab071507ce5398095812a399c14c85d90baa175c229845501aa127c018802f003a0f3c120844d0b76232c0a5816103e617cc10887150e8e086c48a87ef023a152465647479ab235542868ccc84232a0c5298a93145e0f9c10845f392f6260c4c489590e2a08462a484151c0d07ce04a8299089a1d1c2eb8455003a00bc229849f1196399c2dd85d901ae00c414585d5048203545d9843d042207cc0fc875d10ee2244395909114a107ce0a581f3038e066c2f98d2f0eba2a02108c43d053217642ea85d7089a16ec43490eb04211d1e2dd843d0bae17642ea889c889b0a6404a85d708a6176406b845500620a2c00e85d5048200bc06a8bb31cce10f4226899115361eac0a681f303fa1f743a3886510d91eae0fa88a5151d11363d580950532199c2ec8bb30baa175c229849f0ace035c22a803105160074120802f01aa399c21e844d1c2617ce0f981b303ea052c0e3819b0be61e643a3811d1a5e20e22f9cd2f0be5113604a82990cce17645d985d50bae114c24f85670a32035c22a80310516007401780d5087a229c0fc81fd0e561132453c1f303ea052c0e3819b1a5e2a1a3d5c43d012a0a642ec85d708a6115406b80310516199c24f85671766175406a8e13003a00bc0f987ab03ea22960a58f8b038d22763ae8fcd11a517ce2f988fa8533171c14c471587da0fac50b4299812a0a6438a8a8f09b202541d7867b132223142b381f50a323e2238ac5c70e2922463ae88ba90d31d7447f47158b8602541d7829910d2224438a43af893e0eba448c67b0ace146444884d9113a07d44528877089a047442d48a5924223e41f584ec913b21bc43b88be9123246443b8a868e2b10f44c385bd0e2a3a52434c67b012a21a42658ea1095628240538ff290d319ec22982fb21751efe12b90e28f5725dc4b08799119d1d7e7b483068e5b0c2c1c542998b860a62368c03105150ebe265845285330a6404a83af0da2171c3964747843631fc640832b0c5a141c277472d823e10f44958a9b151e1efc26c8cd914c11b4621e8ce312f50ebe2e1809503663fcc22a802f08a6035c06a849f095638340f98299003a05340d883cf07ba0f6c21e86d1023e19ec85d82df075e3b4486983830e5a1d1c1f68caf195a19b464f47479352279c7398a4c8e5b2a0c5008e73138d0ebe5078f6b075d1b464bd8967130613641f684f31a5e06d4233429d87da13ca14cc5c303660a747f98299023e025433d84cb0ace14642e3844d10ee4402226d041150d0bf607580a8853b0254229845501ae127c2558031005e0a7414586d101aa035c0d981f2853b025422a83cf07ba00bc22984ab093e035406b8299023e06cc21e8e0d03e609f4770867b21760b7c14e858f05fa16ec3d587470a3628b217ecee114ae281454385d109b238e433683ae8533025421e82fd12ae0a6217ec43d0b8e16d43ae898c83e706c40f9429999c625da0f9d035071d025604a82fd0bae17542ec81f3089a1cb452388b11216025c537821b053209f43af819b03711cb622682fd012a175421e872d10ee17542ec843d113a243a396ca730eba437a226c2fd0bae02542ea872d12e1025617e85d70baa176421e81f3012a113445e888110da21a4453444d8bae17542ec844d1122047c86b8865823e2402226ca531306229448e4095887a113443287990129232e33385270acd)))) (q (q (q (ReplayFast.packedGroup 6 0xcd2098c75f053214b4098454f87da453a296c6370cf63db418c831311d2153c3cc88a70ada28ec26c852d02b6239251dc919206a293a296c7ad07da44a2098c75f05320c641898637061604c42f0866b128214b43cc88d309b21eb41f6910514c11e664b4899111ae1e644bf49418c8615747d4452d94fa29fc535856d0c5e179c74a852d193d153e487914d12e904c60fc831906260c2c4a081310a9e15b454789d31ce6283a2a7d05511a504c618c8313064218dc32181b303563ea42a2854f0122112c0b38fe9019e04c46978381006a028c2ae85570ab631248148de519e634b46e88c2712a73c440ce4941929a26444c98ff3127923a618983210c8606ac7d485450a9a114400e8ae11f150a6614c88e8865725cc4a0893114ce233214cc29906320c4c4da83190626135c7fc429983f20c64189830b05320cac898856d12a628ec78288dc9477086c6ca821b1dde266a195c6370cee3db47e5831906260c8431e830b0c8606ac7d48545087a40a423a81c7022a07d42ab90070cc609d4195856d21163f642e6432b9cd60fac497821b065524be4ad892f14ce24fa4a9d08b12a50a6631b86771eda0c4c18582990ada2da448685bf11e224242f28a3a96d315b482a856d16d225aa14cc6370cee3db431e864303563ea42a2843d0aae198c2df827508760a64758875d1b8227c41718a769cd739ac6ab50a39e1a0e3445e8391068a084c7984ff989da0fac8514fd98bce23da533c73f1c5e28a62a390be8ebf1d7c47481f914ce28a4640911c94cf28a46408a6a945306ac45e8a2903ea3fe2514c38d1cd20cd41b18fd291d342ec7e5475f8ebe23a2500c1a51401289e6408a8e91d323a46408a8f13f706ac45e8391051207ac53348e991d2245433d85d7208a32048978918922b175c33d81ab122a008c45e48e991d227b664089e79522179c3388395229524560d590f7071a0e440fb854d0a9e3ffa474c1ab071a0e4413e82d514ce153c854470d8e0a1c323afcc8103f244044f389150ebe0e541d383a914ce23a44f684d709da0fac51349ed93da3f5448b49eda026135c27683eb145124568a9910111d227b448a89bf151a0e6480949eda202454c47489e713da27ec84f8ee30bce245a4fdc8dd1382086c2f390d293db44044f688dd138245242df89bc93db440447484d7220213bc08a8fd91fe625f2474c9fd13f644b447449e7a202279c3af8395074e0ea45338a69120a404c4f64a679e1a06ac45e81f700460364224854d0f4d279e8a98a6913ce299a8a9c1ab22a307ac503514f87d6286a8a6d09f1371452e893838aa29317948925147899a131406c50e38c86438a8a2d0e30a05450e89b892a936b25c44da909f1215450610d901699031524640471f8af21c7a436c86d0a091d0e6ac838b071a17f40d28742a27f18ec89a4c8189b640041ca8c80a27b06ac1c6513b87ee140a89cc36909e319f42785137843644d61968327022a18ac88485028f57086c26a86290f55446e88d838c8e9f05043a74ccd82c240041ca8ccca267089c11b8032a22f445c734513189b24412897c87712fd44b62f39124a257175c2435123941e0e64891489d913a2642894d09f1359449e13e90c8a24b411c306828f2191448e1d88a0ea24308dc19d511f81ce182415e86e4a23b42645274a1987da0fac50c511b872a400288cc4db0a67152429948cf8632233c5b850d3a1a63a526acc02d1ab133a60ac85e719d104c60d5844b026234ba782c30d1e09445e0df8336a22b3fbc0b1802d064222f2888c0571e893d461ca8f508f3310fc3cc510d84be0d6a861d0c30715442e08e8d28a1a710f4171829b012638b480b85cb07c2434c307510987c21612883c5e7219144162b6862ea203175c6b35039a07222f2854c1ab2152150a875c44b1a5d04c609880a3038d438e7c783f71a5d437e10d90d9864e18ac2c150d3896a1202864c56d0b9d412e0d5904aa177171c2f050a3933e23d484f8958a10f0474830503584362d427fcc01b005a3fe2818c05102951d3e3a783369ff7043c0b14ff982963e2a7fbc055038d279e4f685e713cd3fce2f38ee29fa7076c503c3911fa60e324e6c9cd0e7e281c33749cd93a242d44e64fe987560c1a7f2c4a908a13f3625c8e2e9f9322f400d8f8a9f4f047441a4f8b838e03ac0564f8987ce39ba6dec6490ae63fda36bc5db014636f21cfc6d7073d3dae1a28f6a9403031c5004f8180ba1cba00fc08d003e38327b5c06b0bfa3cfe697838a9e63008c10a828901b13c4e04680c701920eac7064f0d811a00a445e4efb99e635ec5e88da719323724770c2c5068205ac0718f129da305841aa41f1826a07c481f81c69d43152471c4e0d871a0e3c0478d2e9c0f0234047838e9b3b34bc0198d59834e22f26aac4b908d134be18f83210065338e7e4848499b30b2c1454ccd919e0d7a657c3cf08a132b62b885ed1fd219c264fc5e70cdd3206798853298ff10fc3ae4bb38ca63bea5d1c5e713512e862f3860a96d710fc7d58a6f84fa0e2c1ca8fd494a717a43054a4786323f92500c0d303d20c1a4f3cee3135d271e147860c8a6b09f429a49a98a9219ba3afc65106320e2c1c685fd034a069c3af497b872a42aa307c2e30c1d2586171860c92af086c7ed491d80660c7c390490189723faa3eec2950659175620a8f9288cf) (ReplayFast.packedGroup 6 0xcac3cc81f50e9d1e6619586770a3221dc28d892e865719dc28c89b510ee0caa3cac8f10a3e0dfc3f3474f8a3a146c41846d182621d3c18981f511a60cdc1bd84558da2147422a476f8a3a146c3f247579fe62662368c84b0a3e288a22ac51b106904c60fc8130881b33fc5be842d19f90d763218f8f035639aa0f9c05d0e9104c63cc81310c9607cc1ae867b1eda1034321831f0632140427f8135027e0f842e38241070235343b78c2f203a378c20984551256086c4c84455887e25fc8a08918882706ac2a2440d8262192c1ae867b1eda104c6ac81f30f3207ac0fa81610da2289c3dd856d1a821d5c20681eb0c0e06cc0e281bf1cd20e3445e8d1d1862334c1d380230062067426484550d9635946b186f101c2117472947578c9619ec7b681f511a60e0428085051a9a137c02d84068da3171c1aec8a706321b44098835d0826289c09888a706320d7420986d10f3207cc4748d4110da1e64368835d114e0c64098841311d235043ca47438c7613fa209c4dd035622f4018841286bb1b443cc81f302620d74495899104360cb419381150c561036884850486bb07d409887990da2229c0f9840d063235640f5816103ee3c340d98cf306ba06fc0e085010a0a3264624863b09be0ff401f87430eae0e9c1c38d9d0612366c1018c851b4d0d7618c833f03660e3445e83911a5a0e9c10185fd033a0c246bd86c51b4e0ae41ae440d86321f0c78689390a02141431d863f09be0ff43a18f6b0eae367420681c7070e09bc10a440d812607041c8827d081a43242f3892c927307ac0fb83190c9607140df8e69071a22f41c890a3069240ec26284fb090e120433384a90acd23a64c9897f16d625a2469c1eb037e281a453c1310c961e640f986d1114e1784335889d11a6190c18589410a0241443dd48d38262192c3cc81f30da2229c2f0866b113a23543dd88d303ea15741c085491bd523560d587911402281a453c8d5113a07d41c088a691ab190c27f8f8f07ee33447898d2e914f07d488a8cf303d607dc50381ab037e279c2828c9907fa02045e8816b17462182368c1f30262192c7e586770bc21b44321831f0642140427f8f8f07ee40a423b80cb0ace28040df85450aa11b4633b81f3211e1b423e4c677211d1b4609886771f9607cc2f091510ebe151c0d581a50aa2035c25884ad07560e2c0df85fd0516141410983e1205642244e642f3931e252446a8a67127107ce3cc81310c96148c29281f30cf63db417983190da23f240d58a270f7635043e4913f0e851f26179831903e604c4325867b1eda1b447e481a50a461e640d58a270f7635046ac8525226a0e5431d83190762229a368c2f3063204c432581f30cf63db4291879909f21b440d58a271a8e1eee4bf854912fe3c1c4b446d189f20c64786864b0cf63db4291838d117a0e4481c83a9074e008c018827d15e213242098a2708aa155c7cf84b30bc64322209c79107071eec2a242f38262192c0f9867b1eda148c3cc87c90c860e0c179850307c2104c6ca86d1033623a480b914291d3086c88c89188da30e3c36881c6882706ac7ef42f387061f2418f87990262148c292838103e604fc12081bf1cc60e3c2fe82f305150e0e3e4831f0c861e6409885230a4a0e0432581f30cf63db47598383070a07ac7f182cf05b234ec09f8e6308251f263cc81310a4607cc325867b1eda1f247e481ab1b2a35048238a268f931e640988523022a1f241c681ab1b2a350419647c982621e64291852507023f4c75981a503560eac16782d90f92289a0f9c1310c963af447481310a4607cc6688a3a83e707cc09885250a463c143a186530b913c1609885230f322274098852303e60e340d587991b2a234c7828f11974624b2782cf73061a2e8c4ea4d95929a24f4739897e91d31e6409888e903e606fc291852506320e0409f831f04820e3c0fb85fd05160204165827a91d304c427c81f30a461e641c681ab1b2a289a0f9c1310a4607cc3218319070a334475988e9147634ee69d81c691d304c432588e91d7b178478b4eb3818603041d548e98f3207cc18f8131027e090429183190a4a33441c2838303ee020473588e895c3249c10d898c91d313f4291889d0a4a0e04320863d036607ac2b081c511d23f8c21e8e67059e0b7416c85b315c21d74759821b124d39ae321905721d615120f9c1310a461e640f985550f22289c3c885230f8635048234d958f86351e89a8d418436320448c4d3ba07e140a3e4c13f010235023e1c993225a235a0f9cd591e1a04c4291864b0cd6178469d8f8f1a8e0ea41d38d9507221d5c8a381bf0a060fdc81481f30876107c2ab84b31f3d1d5e3e487c3225a1d5a6cac3a71f1e148c292864b04fa0e1c14581f7207200c4468808106922bc46ca84fd08fa071a6cac43b1b2a2a8c54f8ebd1479365686485e70bda2a826a3c1310c9619ac2f08d3b1f1e148c3cc8525070245440d283ab01860b3c16c80811a82227644e892a9a83411c10b827a9a771e64098852309ba0e5480790470762253410d88ec8ebf06fc3af4ccd87be34ba368c055207e101c06186d0985f240c10d896896d30f3420f4ae19a6e35046178d3b1a8e08240218c848993132426890149477190c82f914491d313f40e28480914f33344ff479982621d3e189874e8ebf141423b85668a5b33641c54299a266)) (q (ReplayFast.packedGroup 6 0x45345a2516f838a45b2821c0dd208545b6028814c9f8b0154324864b1f8945ae02c814c9ecb116c7b246bd8d7a0ac288ac055222945a61e78408a2cf06b45a948af872207841c5487f8fb622bc08e887ea2cb03cc6525163803600c420451618ae2416282fc14120bd457e2ed83fb018d1af600b802905f60902160c2c10d7931ee149829118f545760b58c909ecf023c0468f66969f2d3c2978b5e9f7b023c0468fbca2b73f4479a84829acf17646b3428187f60a0457648e989ba0fdc27f855f11d1456601981af1c193e361fb844b1f19455e224854d0a7d1e6e2ee84010f35455615880ed01550c3e2bb822d15d9045e18781170651454e32486330c62191c2e482630b653b4e7698712a2a303c480d514f885a2bea3e8c7f5101e047c3e8514d885a2cfa8a5c0e501c62c7a8a2c46f01de127c269514384c60f0a8a0c435086e2cda89fc2c705722c8a898c205225f0ae4124512d84de2aca894c4790805449e23c8cc299ff039467f511d88ba333a88bd117166a2c942178279156d445e2138435164e09e455c51158c92192c1e951019012086c42d48b5916a047444250f782be00b412d4e59808e39621cfc2c506820e7c12550eb86ea13c2871c37d1dfd35060ef835e913b0b7c6a0435786ae0d6c0f2889d02c1434e14383909e93006c7a450cd81c63b5a85fc4331b6542ee1fd84fe984f12c461349b583c626d279fc05f00c201945bf4023806200a4011801b1e7d42a6292850481d3012407450a380b213fa83ac5e70b9d40ae258902a8adf0a5400880090daa1a643438177044215bc1f28580a0af04140848540a0a30d8c7bd503b899611fa618c08f05ae30c23e0c49b0f8118b606e80788a2712842104343868618b4289503581ee159a815c2dd0c0140763258e42a02b00b40a2500f8056101a04cc03701313ff60b481609ff314ac0d84ed98b1a3c5a173ced905cd3fa616287109fb300dc03b4fc9818203542694fad893e32ba7d2c0970fe53ad600c8fa4840f081c1478eb49f4b00bc2034e8f810e0adc1478e8e9f0b164410282489ee71be4350490b92160e2a0efc10b03bd3dae1e78fe49def199c1564ecf8a9a3b3c29f4bc38c2a2f0c77b83c29ecb122c25f4f1780b60902789c3170066049c19b43dd8c7e15042a283dd1fc93c362e285e09a7734ec7ea4f059c6213fa69dc3951a753c061ca907486c30d847414ea781ce123c7474d418ada35042c1400580b62492000c085000200147534edf871a18dc1c7808f0cd6177c1834ecb81ce3c0275ec05f1dbd3a162d28e408ddb1bc43764a67833e299c03b4e6b821612ea358c0390d610ef61de866a9cb30f1c21384eb07e136766bd83411b91365e07180789b2b35d46b1c50d1af93566320863906b5351e5d28593179535167fe80789a83432410b827d055934fe325864509f20cea69dc2df07851a2610286890e750bae15e82ea9a5b029c7c64aed8bb63eb20bbc0df15d9040e081817686e7194433b837319091b2606e86c8848b018c12246bd80c21af230dc2d10c3533fe219803d00ed1f763ee83b499fb192c666c529165932960258080990b149c3314c3980b21012618c0f71d8930be292850089df046c2774c2785a2409a5becc9917a205ac67940c981a6035430040c781160244242401f811a023c06380c91ed2007a074c0e901592dae2bb8229049e0c6c10a4a678d861a3a2d7c5af0c8928ee02c814a944f00cc0d38e0c9403426c31349fb826a41da4f6c3f909be140a4f3c08d011e0e424e6cdc31ba619b46ea4925812224924dac1e9071925264a48d97187e0a4c6a2494992920a3c14a8c38929330c41488d3e8d7706a435d41df83be05824a0c043184d24e61898336925f077c085815e924b0f3c019444f87b6113a48ac35b1f0a0d5a485c6430c823332482c2dd0c09068e0d181d9022523a6225847e91b737246f5866d1bd9235627281a9070614fc2a084510352032a3b7c76f1949229e01c8076913b0d6c436c10f0c891fbe0958032862f0c5418b80328fcb0c6c18e80328f87136c2a48e848f7738c4019812d0a011e6605384828f2b15243ff476f99f205ac5ef475f820e0424322474f863a0d5a368c4b90c211aee27285408c2b0e8c7b2435da22e0cd2195c35d0a360caa1aec9d90a3e207a195c51d103507ce0fc81310a3207cc18c8f0d1ab20d74195867b0bae132c7b685670c6207dc0f582f303820e4445e838d0bfa008c72a86151d96189a195c1f306ba0c6435d832b144d1aee09881f306ba0c644f685190f910d7618c89fa865704c428c87c903e704c428c81f30cf6175c2658f6d0ace18dc0f58915140e0704179c4831412111c72c41f38da207cc44e82f311da24b47f988e485e722743e1909f225a27520f9c13105e60cac0f988f50a3e07d43f741f38a3207cc1ae86431f1e13fc1fb8f1321c50d767e5835d0cee45440d2875f0aa2035c1d585bf07162494893432b85e604c4368832b1216146c47a432b8ada0cac35d81f50edd1aee46688db20e22412195c6770a32454c31e866303ea1dbc3ca42f38cee3f2c36881310a320cac1ae86bb0e9e19dc469850507c2433417946bb8a323f2c1ae86770d761d3e321831f06423e3c27f83f708ee032c2b38a010aa11aee2b6851911a63e94282435d89ba23541ae84130d7613fa195c6d10262) (ReplayFast.packedGroup 6 0x1c12340b78682091a008c02f030630740d08273181a05fc0088183183a0b6c60380b705ae3024748833f03b6059205bc0110306307416d8c0700c6042c60182d1181646bc05b80d7010a02d407d802f0daa3b0c361834b0d4d06860088183183a0b6c60382d7181208241688c0b235e0b7460780d70216300c087810d016a2b142c885a7182616a436c8248830700440c18c0b05960b346048c0703421b5410385911251081e0d086d50022060c60582cd180e0b2c6048209119a004406b841c8343042c60180110306302c1658c09059a301c10480b701ae02d407d802f1d7e1b0c14181a10b960d120c1c2071826060c603801101ae00bc12a8422840f060c603859d1696017c0858c0300220b6460782d3181246bc06180fb03b6126c65b81b3040e0eb47ba8c0c840f46bc1039192830700bc13091af016e018c0858c03010a02d4353801101ae00bc0ed841b1826164c7d6871d067e060a05bc01101ae030c0858c03021e043405a802f0042009c05981cf039a306c6078e550b3a0b6460e8b4b180e02dc60990f70f8102de562871a8023043c086802f158a004405b871b1825057671d8c16817730542c88fd0816f02ec60e80270042076c00880d9016e301c05a80db0b3a40348c387c1169502ee0088265181e043c0868ac50b322412008c0110b3a2d2c0719198802309946078011181a0d1c6114011891202dc60380630216300c04280b5003202ec35586a70d8e3a5c37e82bf183a0574253849f1826305c2c980110912031420c871708562d2c60f808082bb042c6018085016a122405b8c0700c602ec36382bf183a1a9c37e80c504ca303c07d8019182a30f460d84ad0946304c60b859307963b9420c8b4b1996057404042bf81f612c425582bf183516a60e680b501f600bc87c834b8342124c1a2c52b08ae305215fcc3d182909ce84e8c1284cb042c1ca810d07190986248849b182e38ec60940b78696043c086802d158a096c05b8c130b5616c432240b7958a043c086802d04b602dc60e810b180602d413982651696466c13081cf1836128c60b826322ed098656280b704ca2d2c60e849b00ca021413082be84e7468c013802103b6036406d8ac5021e0434016825b016e307424d80650216300c04280b504c209cc15fd19d1d1909ce013802103b603640e78c1b201a409c8bb426183b605a40b240b5856a09cc60e802d016a09842d0825a84c302d41308c0b05760d12139d1a1016902de2d485ae816b301c1628c0f0572302c01380b500422fe205acc07058e30742558c15095e304c1e584b11836008415f8c090572302c1628c0f016e02d407d802f0032009c6978387180630f4362877f180a0814009803b04e540ce0e981cf1802300c0858ec583b63ab681981608a7b0c6c29e88d08593124416486a68d7f0b4476241dba356076c35f8c171d5a304c06a8433233d076e35f8c1703b6123c0ee8c1aa363007404046a38de212f20edc6bf182e46cc8d88f4d180e07242ce81d703b62d2c6018c0f010a0b1435151b381ca46aa8d8c5911d5a304c06a84209d5b3ab40ee850d183509ce1398b4aa3530d0439d46bfa3561afc0ed8c0e8d7f1afc756c1d918011afe35f856123511afe7a68c0706823ab435f8e971e9a301c1a081c921ca1cec0718c0504d6302a8d7c0e3235546b67a58c129d5b07640eb8c011d5a300a1a2c345181d46ae2ce8b4aa353076480851a787ae140a8d2c49b092e304c7948c14a34709945a5519b81c6466a8d0c2bd233509861308c0ca33f3d2c608519d8076464a8cdc263181509961328c0ca333302c8cbc27518191c2e304870a90db0434436428f82be300213fc2b7051e09fa8c7c50d231d465630482e8a327303412e8c04a1ef10b42178c170aa630627b2cf65183140ce0bf8c0c9ecb061c6064ef1a01a123424584911826305460e859f1fa1307e0c28c18869f461c0328c0b01ce00ec03c868d1d560d3c60382b9040a3a741238c1d067e12c42558c1b182a40cc0e981cf183e30021a7d1871816039c01d80790d2a1bc434686fb09123bc42c89177183a12c42558c1b182a02242868507180230640c090f703be0d3c6018c0f039a3d92778c48901ce3b9460a84ab1de230728c8c0f1201a2d2c8c3803b2311463e0b38c00a317463460081d923154636285850d1832155c60d518b82fa058400c86a8a313039403c427384e630328c3c42d085610945a58c191e4e30428c2c28f05d10d2e1a58c0c868b0d1460651839e52304a87cc08721f146061c38c02a2ff154c60d517d9d3a09b27d6c59309361bf476184190023004404e4e9d81ce0b1c21687c0916311ac7d646e58a76399a101c2b900c63984372820304120a344588c0884db2d2c1368c0c8007000c0058e9ca2f7308c606517984ba30328bbcc0b057a039c21687c122eb301c7a6c2671819332e0f2818382ca30340c18187169610bc60c4c2383923d3260fcfef1805233604e8c128b3b09e460645998b3a1662433c86717ce10b47054867884a10a45fb486390c60a4c1478c2290c7307c1488cca8fc727d444b811f12991f3e3e787e310ce047443147e38232046c46647cf8fce1f3c08f87e2997345d465c845f182d45d6230845b18293d9615d8ebc9e77039479d8f64a2e704744b1517183b205823bcc779152d0b0604382c0a29b))) (q (q (ReplayFast.packedGroup 6 0x332414a8cde8d130f6420d4683803600b40a3461d818643fa30bc94f07da25422d8c0591ebd16be19990068b5721fc2d5811b023e200a2d5c845023225ba2d4c0eb015d169e07f86b08b43015c02981c68b3b3c24482838a893717647cc441d820a06c220cc05121d90ffe08283fe876f03ac1a7c051015505ce08c817286970d9c741434787b2107a1a2c6311e350ce61fe8502864b0c441b2813706710ba6118905085bb177c159428f8c163a5422d908884ff00bc00e814484db09b408d811d110509b6459811912e5097612e88ab023225aa12ec11b023a21ea125c8c70232264a123ccf1192e05ac5e7424596fa0914635817116f109160b7816d16c9080e433843317dd076e33c914321f906862ec85df09a5060e315856907f62bb4192850282bf17742c7415d87c210f469641558cce036e23f8485017703bc05440718bbe1e6201ec0fd06821a22008c48f01c21174297819f0d961b1c384869d0882002404d400b85a21874184400787924012001d175181a000c15c82751815000e0018ef122ea16745a58011180a081400180db000e00f43468eab048e01c436e9197181609fc6048249051e30040058387048a072c601407180223014102803d0d1a3aac12380070006036c2ce8b4b00be05540058710807b0044602859d169600ec00180c5201a098413991ad182100461378c0c8017021c04291811811001e00180070006036c2ce8b4b00be0a3c6008c0f03a2002c3538ec30e221a34062815f18220044603834121ca1c740d080bb0b2201c41398e41182500461478c01181e07442ce8b4b00be000c06d800b0e221a340af8c11181a097401e8c048017303c1478c01000602fc00880870112002c6048c1502ba301410580051822057c3468eab016e45e4603415f800616745a58261201905760448c15051e300460780031e9a301c1a0873b1d561a348c89182807b000c062803c81774034001403da3223a14609400781ea302a001c1831826000c00384ad2066306a003c183182646647a68c070006001c60081d1181e076c0e58c03011a01b40e98c1b1caa30740ae8c170c123ffc60482b9235e00f434986eb230a30341378c04800f057460b82dd0306304c03691991e9a301c15c859d169600440ed8167067e00f43468eab1d22091c1258c09000e16440478fd11c82036460a8c1105ae09b460e403d82ba305c0c18c130b3a2d2c130919e8007057460b82dd0306304c8cc8f4d180e0ae42ce8b4b235e057c608803d08663af400180890175057e0c18c13079a060c609841b02ba305c16e8183182646647a68c07235e12bc2538c1d182a1824044841f0b22057c1018c0e84c300f4219918882bb05740c18c13068e0ba460a8c1d0306304c25081db00da09841a28fff1812172c7a68c070412466415c89290daa3afc141426185d2305404481831826128416e806d23323d3460382b9235e076c1a590f902be09821a5c18318260d1e2c8851282bf0b748cc8f4d180e0ae42ce8b4b235e017c00881db1cc21c74003833f06823a340af8c00868b303c0ea855b18350ba60c1918285bb469460e818318260b4e2cf9022851f004476241838022076c756818282ab0cfc00881db02d205541474265830205820c1c183182e09940ae8c1c84cb16745a591991e9a301c6008183182e0ae48d787c1085e14348bf8c188307103c8cc8f4d180e0ae42ce8b4b235e076c74e8183085a123460e86830b220994604808f05ae03640348c0105a61c8c02f87110d4e3af43468ec3000e01f40ac824685a707441698c0e84cb3d34603859d1696466415c848d235e10b434185911d3a3074207818304ca241460742d3958a074c60d8f5d059b185c73b42659e9a301c1048087091a16745a5842d23320ae48d7805f0022076c16687110d4e1a34761807d048e05a41a08264859b16745a5842d23323d3460382b9235e00440ed81d118020b341238eab0d1a3ff403e42cd83a2300419f917a85970a3417442bf88d6134a139c42d231109b625a843319723cec1e491890bca1a34381844282bf05a40af4207891a109479b41839826301c0c182731809060e15c80652366122400881db22fa307425584b1182a306c0449187040e1aac3888e970d1a463c19f818304d9081e0e98207180109ce16f80d703b6462c1a78b4a82bb465c605815d181909960b08c0082bb158460c91af0c321294139815d18121a3415f8c0705b609920aec59d1696129400881db0a320b2c0ae807c859710d42178c111826167c72042bf80223aac4948e910b220cfc7918c0106823d04607427381ee12940ed808f05ae30c4785806d1802304c2b0850b183109962d085fe84ab0f3432f42078022076c2838f6502c105760b48161202102d607c86be8023004460080b5231a304a05ac255016a169460340b58022300401780b503a63d5460d40b5802230041038341181e02d412a859104ca09cc19f81db181a057460583b707550576017865f016a46bc13282550b2243e460480111802081c1a08c0f02ba080c042918082bb3074017860902b909ce16782d5181630248d790f884cb00bc244841a84c3303c7ff8c0884ab00bc20f4207805e107c7b084ad18360044600848903a6128460b91b3016a129c60a808900c21aac74b85910b4a092c6034183830601e20d0cd970307) (ReplayFast.packedGroup 6 0xdf4035872f19a219e427787350e824114331863b09fe16341f0864f2162085c0128015080e432c039875b0ee6161c0ac87490f511d6e3ad87848e8313bc2918cd08e6b13bc668852300d6334433c86630c9e18ec27785ff042e13fc2c687348e5f13bc2ff806b19a219e401080150a46198c31d81f9028a1402277c5ff0ee201743c184d70f061cbc03581f909de1d02228c4510e5d1e1e2148d828ee301ac668837d00d61dc466886790a3217fc01081f9002a198c31e8337028e411431d84ff04d6386c1e1898f0e6f0e5477947358e6e3f6c39a477180d614640fc8cd10cf2198c31d85ff00d2019c0108015028a259c12287330a361cba3adcfdb0f0d0336066833a8e9301b403487a10f4a10542f28d0e8bff07f4035445182d21e74036806900ce008400a814b0eb6091408e8557193508760a0850281a30e5489e40cf9d561a346cb40cd8c86140a05fc5dd1f3101ae02e806b0f0e16fc3c7406b9bc6164467d806b00ba034406780bf00d2009400a8cd11f021e142e3837b06e209d4137856b0f1a1d6c3b88fdb043608743a48e0302b2033416e8a850bfe114420384d30bca344c6828d1720e23232066ccfb019a02fc1004e038eb633ec8438f809bc717146684cfb80d601741bf878e98f731ec67d42dd814e0b726dcc5dd1f9536762868ce4993731ac64a850d19351e266ce8cf28eef19ec6dc42ff8a06190c19b406b99a21ddc17f806900d601741aa839500ce17142df87850f0e3f6c10b8e8904f50bfe2e382ff0eee01743c68ee30bce1e223bac64f0cc51dce3b990890ee936e62ec90449aa731ec67c4d2d80b23fda66fc4dd0221332e3988cc99e321b4a046c08d1aa530ee1f389628a6f14dc62380e7187514de06f80e11b49113e29b84a9089d0b0607e82c0997338643048db6996f38c42814ca78a1614246dc4c7b98f614342848dfa98f737f42858e0098db13942718032858307441604c3183ba159a268c4d10c4d064e0c984fd0291308e8ae8bc6984305ac10f4b77811e2dda522ca15148a0fac5284c1f812a3bd260ec92d1c1e249a3efc26d0fbe047c403470b89221c2a60dcc7b000530666978a06982f07640b342b7810e0adc35340099bda35346f28ddb001235ea60ac3631d05304e32184df09c244cc7ce4c118a0e142467b43c189060f0423f4c0f814e177c6714bb184fe2ec20afc23502bd303634485b2981742ec31f8aec91130dc444446ff82ee3adc37f4c09802e403a602c0e118092d9e5b3816f18d90536017801d0299301e02d858d07a508ce11282330065097612e8841023e1ffa602c45d09163a4a601c0eb040122d660188b5023604644ba4c0390961f8408f88088497092c43040b7840a045c05b450f89b6143a600c64b1ed9143e2a4850e825304a409c8032860f381c18340b7858a02da5f2c4911d951ba601686e883e715fc0f941318afe04c25f1c493219d126e33e849a96fb177c822419183223292005c0f9001509960ec826496ab175c81d4b4b81ba3f62316c0370c59007e015801e876f07141db43ff837e0ffa46ac0ef224d234618f8f308f47124488f470181be3fc2374c01911a90d76189835c8db70064653401f802e007a355c31b11a11a161e691a687973ca47a98482859703ac66142c7828a052402c87b6831f063c8b2409985220262074c06103a21aaa004c0e900123122074c205013a3aac346804104e62f4408b82771b4d0026102809d0db61c042c982071ba23b0c37482c7042e090c1e58de308e600246d3827b01ce182416580e88797081404e86db0e02164c3d186d500ca0f2c7728bd10d0a42823d1c205013a1b6c3808593010602243d18c491bc616e42de91451bca081c6e8871780aa0f3c23984068d0b398c0be8c9919e6011407e86848013164c8538eab0d1a1c5c004827316951c5e2c990a70db61c0438b8b4b84ee2f4215fc49f057d286616b8f9690cf18ec5aa42038406219c217842b084e2f92101c203143210d42188bec9433380c21b8be28407080c7024991a18e37624c7c523131319dc2b34983827e04b438f47098cf21c22170c2e10bd618324b8c64920c9096612c821482af26442df81570a8e42944c790b51311259e291850092b305841b981668ec71d8c751850091673ca478c415782ae19dc4c848b184ae3bf20abc9910b7e055c4c490a514a6263a440c66d0c1520163db88b11de9055e25a81570ace149c4c84157900a25c425a88b30acd054e0ab81531d49201625a8567100a25644b385191306286444049839322191c71a8ee70bb607cc4c14959a14a263c25c8958958b192485e4a1989ae13ba482c5df1f3123362ec8e429167148c4c8489387c23faa441c56b0b29080e1018e1890ff177417b903690c740d426985668adf0d9455085ed15450d962f385e9153d087e041805f01ba438208bc20500c60a5402080830daa15bc34c86870d0a3c3c08b821e826f0d9478981371d050a6e04b829a8f830b5c30147998cfe41123bfc4fd0d391a4e349886318411cee32886770a464232391c27b05b2096a38ec1e107551c6e1b38f7a8e130ddc19a863d0cc51b762a387248db315ac83346cb87c2420225fc48d097d1b1e02183f11ee6026a362ca1914420fa452446c38232047444946bf8cfe19dc1c04007892e001a34ec0590eca1022349c09310c6)) (q (ReplayFast.packedGroup 6 0x89c7de826b03fe3aa47a683c301960ef41ef85e1088e1852553c54910a528de5538b7e845f08bc1fc8ea88f3f28dc3cf4ea9862e3aa23bac6790ee9360e6bd816f19ad2fbe79487d28e732fbc39c8b84974f2e9c5d684351b052e9e21b8431174d3dd66ed90b917a13dce6ba842d1af13d965ce8d65085a357a6c5c0590811362685f8dba975f2ebc6c284331b1d2ea65d78d8b085a363a3c3c7871751360627a8a7c8d1300bc00e81468197168c1ec80cb0d112ea65d68ba7084a2ea23c3c787086610b46c047878f0e3622684c433085234227b0c723078539362a48a869323152454847d39322393486e8bce862b13f41fb87d285333c6c27f850107ee04bc18a829896832d045e7842b17952d062178b409ebf081408b912e9ebb176c7cc4f4d8c8215e42bd8ea99c320cda702c1fd1c0939de28d8eb09c0b378c7024e4da18210945e44335866a0cdc02b8e4c8bdf15bc2f74e71947a146c53e44ed89da18a42c040158502457c1fd85db13da338c0298015061e02a406280ef08ae39c2601c67b099639dc6188c029cef132c1798f909cab023c04582b08d7b1764047808b0d7a0aba039c3e900e5114611c8450860b0c143134c27a2be0c3c72a90ba98270fec7dd4875872222bc20e481f80620bec11985d91ced078e29d81e31d511f4e18a8336870713741c187248d871f4c361881e8fbf0a0457687d5827e04b46134771a1a22474038426d8fbe09b442445ef887637b22cac7710faa21d210ecc130439105e2b885ef082e16520d1c16302ca04340d14f47883e0f5c27f43158c860c52093c313024d01b6834806c89a319ec268409981ba0262751c4fb1d453cee33c90e28dd300bc3744d4589be44ea0a9c06102a5076e1b681da807b018c01e4cf980be3512364c0370d911c2e15e870a9217381c4854a859f7a2a12468c02911a1169e0b885a68023073c00848e98cce23a2646ce0719190e7e0e8839e8d6305c43584ce58c76303266ec5d90be5334e794847e842322bc108441199f2334c6728cdd170a0aec1028411186938467058db30c123842205c0590815104620882489e6f0fac1f488369e6312942694f238c8a0f4427d8c388b6319342d891211ebd334611382370666334228ac66d0a290c5618a8e1906720c5a69dc5e71a76183278dc3750c86138426f82989e0709447814f138356281a784c1631e421384280412786f2049c49c4f058a721912781c28704290a6e171829a9dfb10f47d54823a0c22712409c8130732208a779c1a7006512760d6849d0a86190c4da449d835a151219ec0950a85087e0e9849d043d04f619a833d027a0c5a012c025062e0cda38ec3131cba3bc438e8e689de30c4c72e8f9707151a0e18a86829dcf05240014ee590da3ee2765c0c506113b163af8146845313841144eb78472414270dc319195908ee0fc8e1a845308ec11480329d5b1e0c74f418d831a159a751c10914753a7e0948c2e9d23100461344c7899e131c06c4e759cea1d7a746c3a122713a2632584dd0c893a1602585029cef0a1c1564e65874e0ea406c4e1982863862730ce550a0213fc1fb81289cab137c3c1812907fa14124c1c63f130614021acc31906b20e32718d0a30a01386e0a48c989c3304bc01947bf87420da43df4325846e0c92706c4cb05ba01c4868805b22d138161898e6506ea08dc73489391c0704140a34de386260dd47eb4d9793c641e44d14c13a0be304a697c5e71479345e0fa84548e13179c3844bb197623f921afcf4706bd344e26e913699f7046419642c79f821edc75a82c699a31e0c2804cc7a0ae0b1a17cc0c31f0d0bb617682f901b10aae1a782aa996f031406a8200988b32dc622845d08b63102622cdcd08c2311265bcc471bc2117c6e74c9b912a412a606c63f0c8630323eac7710fa91a0e341833a97f30c045fc4015802a32da5bbc01516ed023600a808c98db00546364c13802a304a119c015046504a600a81289833005460c4983802a260a09bc015026d0c1600a83048e3f005438f4a0d802a2832002c015000902d600a80b4991b00548ac4c27802a3e825fcc0151e052f0e00a8f04921700544854a85802a2f0a513c015184d249600a8a26923b00544924615802a18523ddc0150f750c5e00a8316913b00548a344c9802a13223f2c0150fc921b600a91329057005469747ef802a38323d4c01512391c8600a87208f4b005484147a1802a409a3cec0151ffd1e3e00a8bf885df0054177478d802a331a3c2c0151f3d0bd600a82f481b3005406c4033802a00ca3c1c0151c611dce23881308ee3047c08d87f88eb70fb4415435983be0d623a4c31306f23f5a3a0ce3503e51cd651f89e3202623e20a7c5df029d1cce32685588e5f10f45aa47278bbe029c1584709913a18322ffc5bf146913be32385c888a30de472e43779446153c5194127824e0a6600a829880e70fb44ec406d802a1e2c7d4828718d901ae0eb81bf040101a606e8f7d1dae02e474f4067802a022c8b680331c6201761fb84fe804b005409e87ee804321b40b0401580ba01ac668801506ee009419e87090a46146408a8e870f050056668806b06fa3344277863b002a00842ff806b00e607e40a2896700d2019c12287330e4e193c03684512166146c65a44ef99a201ac33c866300e7017466885230bfe1142012c06b19a2) (ReplayFast.packedGroup 6 0x1bb40d887250a7e078421e83ab073e0ad449482090daa3afc14187490f3e41f470241b18dda3c8418b81b103c20e4413e900106ea05644e1429d845e1644093827504de099c065837b06f214a427e84f9065e19342cc8143025e3ef438f8d3f0b463c8414e8e350dbe177c2af827d08fe10f41ff8a3f1f5628f21ffc317073f0dd47028fab02b2274a14ecf2109f213f4097864d053a10641cf8835147e278c4d18a3d11f20b8c674439f9e421e1c18b83ff06820e7c4ea874b11c910666d0855308da14fa1ffd1571f7a050c3768eb3015212042258e190f4a085214ec4f909fa06c4745907f0cd61c74745829d072a0ffc1c6441191021b221bac85f0aca432442d429d853a120425a867313223b1c3088fd505c6283a14ec0d508ae11b40188a7503c222f2128c8e5212226b2065c12704de3ee4117812706f60de413a826f04ce0a74197841901963d2412840cb828641ec7de87810b22193419187991786032c2cc8d9706ea3f2466881b1100a151c72385e1051a327c364851f08211b26702866f0bce283c39f89d286eb0b2c3648374883308bc093837b06f209d41378267065e0a740a1907b1f7a1c7c2c8864d064610640188f03042a09f412884fb0f5216642d18ba7147e28cc8838a3c974f2e9c23b8e48974f1b2475783748d9315e428f856590be179c43044198f32017470c429d9b021a0c19781150c9a365c2b28e67053a3f2420c8a07033611546c28db317ce355c62881b70d910a767338d81022a2e9c5dc82030572166c2cf85a3212e3b14322805109aa30346c4885b10960a7441f4c0d9c16355c6288e110e0238222b2cd971b0230342668df30aca38d26f9c06b117936262908cd3937241e44fa4c0d8406166c2d18c0d1d8a1d7c33385df00a2159c45e84bb09013346759854f09a53036669820297533ef470c8ee484a3049c7de8cd11f720c4c83d822f0c9a2f0c12884ff0f6e18ec0d880d5019230321bacf6506ea2ea41028a370daa1a1c19880411da90cc61988b5c8eb720b43ad882e9b031a246c5476383b21d8a675cc3104012f0e0a18bc297e732dc2104a7b8a3e376a3cfc85b10c241f442f474994ae2a744908fcd14091cd66228a56824f0c4c49c8127045e234a38ecceb0e69153e06b8fa288a342048448a9e87b33ac453d42d18b3e172214dc0c3018a180a115c2d10611049e14d83d904563ef46c48127005e0c4c11787330a9e06c4271853f0e3a07ec3a485471cba39f422885bf04e2097c135855b0cde1e7c6f98e770a3629ea2bcc579085610dc5f9457997f610bc70e445188a217242a38fbd024e138c49c81151cba085c2288e7d0af20f7c1f0866f1b023ccc7384d819b023cce2f3823c8e932fa45bb838a8e3b08ac1ec8fbd1b12049c117802f0626153c0d884e30a7e151c3998939022a39f43a48f330a32149c2a9871d018602a424083e11b0219bc27a8f4c8a9f08bc6c4874901a61c721ecc22b1f7a3624093802f0e920c4c117844b0e3a034c0d8422b84560a6e189864d1f7a362409383d907ae00bc11785a30536195433b842103da3b3c0d8429b8a4e1952115cd890536171c2288e7d0806397410b89390c9a16f4138854f0c46080c1158a328a9f100c08a85190c46153a14dcd8908a239f42018e5d042e3ef4093822f04e20a6c33b85270b7e198c31d863907be3dcc101849f0ddd3dce7ba8f7d145a28c44ce8eed13b90a6e72e82711b12114473e84030e923ccc10b8fbd024e00bc0188939062608bc32685c91f020a6c7b98fc90362138c0fd855b0dde14fc06b8a0c853723e44508a1b13c60a6c51f4f81822a14647c085e11b413e06201854f9f021f4c519854f09e93e0620187d314453df62c38fdb07da29127baca1d1442276477689989ee709c406582029e9b179c53f4ea9a2aa0ab2733ce671d5229ca799c23720593c6e2b78a0b1dc6273a765cfdb202e2a7a754c3e707d6295a733c3e907d6292a702c15913a937ce5d483751bda2f446f28e9d1bb5327e42f8c9f10c136c61d889e29b130c4c7eb822f0c3a1c72675c9e30732268a611c6770cc529d62408e670dd9211e06b8eca836306c45034781925e3ccc1c6423d9546411c54e422ba08e161c4238fdb07da29d209ec091011631143c04025827a08ac11e8024975f308c6754ba7974e2eba198c33118c12ee66c48bb9086a10dc6d84bb9977e10c45dc4d899b122f026f1c85907d62122376cde30dda10a42198df89bc737cc5eb842d1be1370648785210fe53426017840896ff34548048b8486eb2f046dd842d1b6d08be0fc8375045d2a166008406946f429c12482b91b811e6632184df1c320cea376cbd9084a2f72223c1df06a90cc621b842d18b10c568898ddc85ff2d047ba422f9cba3814326822f062a3ef411b82271e363aa417f85c70b7a111c2808331098319541e844479c0a0bfc27e8938881b3dcc5d243bd82d633ba17fce05045e08dc0ff85f303de0c547de82271d523c6c11c867f0c9a0bfc27f83310a46155c2b086130b7a1954542864507b243142594317881a342451b4315845e0e8487542998dda1302117ce05077a016c7de822f1bc63ef470283bd00b60c5414c85e10f310c5627e83371f7a0c5c18a879907f217821dece05077a13fc7de8f1a877b38146f182390a460bfc27c8331025e050c33f864d0b92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8a602e8c0b045242ea27cce91035d13ce2c481ae89a3131c89544c1923a120a25dc8c5023e29f2242ca79023e230a22bc6770ed5111e2f3906a82bb42240ae85cc883b000c60d82951911106613f8684882321bc08c87f287ff3e9c4ae41db86320e840ed43df84fe35121abc63f0c860d5a1e5c3eb12bd0ea602e87bb07fa04fc28243a79e520f2c242422b853608aa174c57f148a0fb4174439fa15a13fa12cc25900650dee84485872102055c10d892286c7015c120435f9c56055a1aec62109050d6e1368e0f0b55031e00b802b0812031a1a5c0d301aa181218dc02d0636093c48a43319dba01f2192c04f0811028e0518c4e863f2fbc23f4311834e0e42118c231167d0bd602b8f4502890ba61f48a1c855715ac2ea428b9076210c1f3882e85073cdc3ad425f9876255212ec5011c6213fc75a814484b300a440f423d8af608f20aac57b02a9017626f805c84a712a45d8406780a2019a01ec045007908f618f8f02847306cc12e4237998e3f02118c4291671089e17a8615078504f63e9813c843b179c52c4209863235041c641af8c7e1f54281418d8a0238c466d417b86320e847ee85fd0555055618d82588283158c3dd413b9da63dc209bcc17033104ce53b8415144102761028117013904be20a88ee82570d7c1c6412790a610fc41f4111917a0e7c08840c98b423e2a00acc13002902c6058831301920d8c12b86e102063a0a058c14106f602c406483110ca204cc60a871b0256094a058c0c9031a04bc09d812702821944192831105d20dec2e280b10c9a3dec1ad822702f63ef409b85b11fda2b5c0aa413b8192063409781af028104be0a0865106220dec097813b122a097c38d41af8ca20dec0938230831b05041a580c8828302c439980c91d6e1722065cad7090902c606583131fae0d74058412784be4142058c0cb1cba0c4c7eb8e69046e24e40588e031f7a05040d7886d024e089c63682390c9a0824201818c8413032c72e80b1024e0ffc11c822f06263f5c73489390336045410b856f050608241c58395183a06dc3a588c6841309f41ef8779047a3f6c10440b1819639741898fd7028239a40d781271cfa08741d3828b12723ef411c8237044e31b40588217082210642e384c90cf610743db8ecf07c2167473183a90b0e295c54d88bf152e28cc04b85ed0af20cc220ec3a70992171c208839509fa398c33887d308ad10662f08fcb0b910ffe1b9841c87bf0f7c52b88bf209a248219ac415110508c60938311066a0d6a0a0c2310196049c0a08373083a1c6a118c0cb024e050432883ff062204bc09d891504be08c20a0c2310472085c223814108320fa452e88ad14c1106622b841886ef399c1bb44479d96050220ec65106220cd48864419935228aa1ffc0cb12710f7e2c286290ad613cc53c4283942228141418a0a875324ac84489208177338c02880bb015211fc0628f7886f331a461f8b5d18c2316474e8c3684e700ec1394317983631e20c6c6231cd219ec0c68f590a7615341ef8639119e07ec73242ab888e0e32145c3a922cd094e12f891484634144064421d86223974113839f1de2094c7684213848607962b58596819b17a44b040cb86c6032606580cd0462032417d85d9056607147dc41419536295c54b8c7f150d033606582311f7203242ec82fb0566014415587330156426c26840cb8192170c06582ab0626049c1bd864d019a050410e84c103c9033606480cb0c9a08bc093837b055603343b9837908a9033654d8a97019a40f2065c2ab045e049c1bc831303c203241bd864d0b8609bc13382791f7219ec399841d0be6187c14584f917e613f432a90391a7e084c1ff854721860e1c33784570f0e0c5c37683410832032a22bca3d0bda28e21ffcef5196e424a109c87504260ffa145cc310c3a281c66f821109fe3d24145441d8cf63ee4189864d0d121a0c45e857d0c4619542948f050acd10662f689ce88233f447ac8ef487ff22f420e839f81a60a2c45742ab8b7a0326064812706f608bc1558a1113aa15bc7714375947a286c21f8a2a865f09f42e742ab845e049c1bd80c90ade0aac189832f072a032c1cc838b139e0cee13e8ef8865f049c117837b0192383c78d42ab845e049c1bd8a0f0192282c2b885e7062619c41ca838b04fa41d2064c5b901910a76508907913a90a0e507914911d908264908961140907967dc8237044e0c4c7de822f10da24940d38fd283c324bc50381e507190326093837b019217220d8c0d704b5032609382790191050e2f38a6081930324093826f1f7103260648127045e0cbc46940cd940a0e644e540cb941e0e644e940c9824e0de4117826f04ce032c0a181b1019a03247fa8728819b033419d863d0c8216cc65b8f4a8363049c1bd83790a52032a0a1c12706f2032c117837b04ea09bc13385291e4213e427e812f02860cbc2c8864d1f7a166438f8d3f0b460a746cb81b11e062ea41ef843d03c20e541c6838b097609f410484b505060aac3368d03170e10a468642ab9a0a343c2148b8885070a0c7028860850710441ba42098f0e0c5c1a089d31f5627520f0cf2103c233441c5827d073e33d45bd842919ed078679083170dda0e7c759827d055506c679084f909fa17846d0866b0f0e0c5c2aa81b10682223c4ea88e5139626b404b83e91aa906c679083170f0e) (ReplayFast.packedGroup 6 0x1346b9803705220a8466b8c3302d202f41b58ba502d6320c02c82cf06aa080403581b30aae347c6be8101002235dc1e787ee86ab02f40b4804d1ae60a4466b836b174a05ac64184fd03f217c2167c2cf07760eaa1a9cd8306d62e92150c35519ae0a846bd8d8302da2e947318c82854305a405e83bb160e02c4167836b0ac62e94335816b190601ac4028f69005a0a8466c4291806e05a405e81d9020605940b081df021a0a441a9838c85231d3c1dd8f3c806f01346b98169017a0dac5d28037018735ec6c181710206320a01bc04d1ae609ec2c6805b174a0a440588c3302d22c1c3bf8c8302d6335c20e8d75091a00dc22c845d0186101a01bc037199d10761e683b3083a1e82148c4b502d202f4583836b174a103413d8437079a301c6bd84f709fa320c0b58cd707661e82026cc3301c205a405e8461009a10942198d75174a09c404082771a6e00746b6829502ee197c34f8d7f0dd60af48ca404d9866118402183e1096a013414884850b2e02446bb848107920fc405884e9004e005c0b48761029604746414597974a118402186d7199d12160268ba518661be42cb4291809a2e946b68c330f66118434d870f0e2605dc5f2828d052234dc2428d7e8f43397c20f404d98661e8400e804d0f7234da3dec26519ad1ee623080e104ee35b40bb86a10de22f946bf865f1aea123425e47a182d202f404046d78922123c6bf8a271af91b1e23086c68be302c40a445978d2a18b21d9c10d04c9030e1e78d76817b1b5c0788ba50f7a35ec06083b3106602f406285f101861e846b680f1174a165c3dc904290eb122c6bb43b382d2360c0b883b2906711642f880f71af211746bb84611ed635ca3dec5570be11ee61468295052234dc7cb8d6a8be335f40758c3301e21ee42f88d768f7303c45d2803701ee35e42478597199e03dc6bc80c508b211846578d7284e72e941398d368f671a4431646d781d630ca2f8cba5006e03dc6bc848f223a165e2cb80c50be23d2c6b945f181ee35e421980f11749165e07b80f10819165668f8bf119ad15ee8218177051a0a4469b8485943235aa1d9cedb190505762b6815c873719846db41138b2a20b444c811912a1023665b861d011a3c2c08942dd8e8a264a11ac5710b2d01b60fa85dd0c92392411a80a70bba120c36b806d094e12ac86883fb0c920b747928db90ac6115413a8263001101b62ee8649141219ac2ae806c861f02c44c6830f10ea12143d98a0b118629e41d890611b220e544e7819b21550c3e1cd857b10661ef418786052176158c482439b952e1ecc5058875118620cc2bd85df08b20a343dc83b120f20e541cd839d139e0ed4855831903362a7c1d981b7037215b413e803f01be173c2f88e928af72a7c52e88330af62a843d98a0b1fe6273c18c85e70f6a3f543378a8b072a151c1c58ef504fa3bf2419c7b31416249c44f82e3154220cc058898d15c2436244fc7b3076a282a3eec7dd0379220628c877290eb21d41ca87b314160e644e78319071a066c4409119151522061ca87b3141643bc1cc89ce8af717643d98a0b0cf621d41ca857b0bc60e644e78319153e0e2c13e90c9152e192433548758f660ec4505486d8c9640a22bdc2fb0bb217cc33d8627099615ea42ec285055d1f6644e80708f6702c44c681f911861ecc4e790630fb120ee2b7866e9067170c54b47d983fa21723b4c7690b9d1ece0fe8684857f11ac71e82bf1e92100c75a87d90f651d263a48d52903f02c40ab480589fa28ea108c33f02d2056433081631e3a08420b1c71b16d2107c289802f02c62dfa108c6611a15083e126820f0421107627b8408862f107418b47d580364052043c0871edd1eee52e90b514c51e0e6a88dab052a313209fc13f0f051ea60f4879c8f3f19dc642479b947e1e7c4f081fd0f52227c3cf89e1045e256c3cd89a120c620ca3cfc79f07611ea63cf81f9076227823cfc5c514621e6c4d0839913c208bc4ad879f213e23da3cfc79b13420e641ca8f3b13c11e6e3cd873b14411e6e058895b06e62d8441947999766082214bcfe7052d08fe11f822d00650e4e41583928e6b1d6c6db465580ca022424986a684170ae465840c9979a2f4c2978b8c814703242eb84cb01461e6a064c5c30f32015c10583870191082e3cc805300ae013402d85c7041617f466c8b930caa14642b0813104de1cd232ac1eb03ea1414137865508aa3bea3cdc5c30f33082c05882408f0f18dc1c8470d84361c323c0c67f197d1c36058893c8d731de438686b88ef3122c22d8718897f109425f476f82e23dc23b5cdbf0eb7329c673850719c1154678985508e93304463d47338ede2d9c0b8816d16f51ca600c8d088e3f32dc377471d82d6342a38dc421083e03148d846ed8ca2308a20cc419083d1b867608c8a8dbf369c6a686c985721b2236dc4a50c051a1634283690baa05ea364c11719611a2688087f286af18ec1ab468587420da40f786850ca6095c458874f02c11a160ed86230d070c0c2e446558db60582311c67f1d99188664b8c93084a325230ac26d0bd216aa308c08106d63a120aac28702a904a627f83f90251181631f879b0f0517562ee86491c8516c62928ead0f060fe427f45a1826a0fec854459d9eb23f4420f83d70a7d16667e8851316d211fa2c3c65108ad15ee51c8a791f1229722bcc4c70905)) (q (ReplayFast.packedGroup 6 0x6440708043190600fc04d86a30d41064621581219e5235d2056c0831af6003c6bc80e10086320c01f80111aee117404d86a10de202b45d28121085635d4729827704aa35b43048d7e8243010c641803f1af235dc22e80e101361a84378848b097902b621b84c2810735e40708043190600fc0088083174a02b46bb9003201502b60418ba5001e010c641803f00223ca46ba840d098611642ab8d7d0a1a335c0c0826503be043c2a0846681073c9c007cd790086320c01f80111ae62fd44a08ba50d361acc0078425086235d46bd8291024613a4056400f9af235cc4a0869b0d6600445fa8ba50086320c01f81911af6003c27482910242020c0568d748107250434d86f50dfa1a5c230808300ca0f1c10383f30d0208647ed42918086320c07e80ff0b29003e4a0869b0d66038401f86c7001e048a0c8c9410d361acc07084eb1e86003c36340998086320c0da80ff0d1a1a3c36086990132067a0bcc5611af502660218c83036a02f40e781cd1afa35c425487a50f1e02620a3c5bd0a25050e2958e3c815b02b41e68143009e10242dc8b68828735e405683cd1e5235dc0a38ba501ca010c64180390022050c7298f2b0e1d050e0568d79079a3ca46bb81470042197c6bf8b690836035c05e86070c1235b40bc8191080616dc0a14191874e177c18485bf1c2505e61e680551981051e22c845d080a01546194021879a106c2568d7d091203547948d7716d235e45d280e50086320c01c8011017a2c1c6bd843700ee1a5428486f119ae168c2cd84bd0042116422e81f5198630ca084c01d1ca102b60568d731af20a9c5d281950a5216fc38d40c399fe3b743bc40ad9ae635e4056810903ea35cc6bc8d7b0862010c64184eb1e5235dc22d80c3142504266b98d791af610c40218c8309d6004441641079ae635e4056c2a71749010e14880ad1af6010c6bc80678a1213da021c067174a010c0bc8d75020e35cc5838485092216b46bf4067808602b4083810909fe0a82021c1071ae602b402180bd160e051c6be855d03ba156c6bc8353056e2e940c88485186612441d7834f1afe2df41548b7722de0e7c03342b7809606240588144828f02b42cb40578292051c02b8e5c84e7142c66b4107820e09ca150c043031217c2139cd7502f302b4150410780b202b46bd80bd079a041c5d2808102f2067615b8cd6820f041c7a98d78820f041c61983cd0322117472d8d76832300440568d7b086e2d2c34a86f10d1e1a6406e84bd0922122c6bf8d77012215ec36b8d6c820f02b46bd8043002223546bc8e63174a039421b8331008623546bc80bd069e02b46bd80e5086e0672056c355020e02b46b9805909fa0f341e98c390bb60e9a056c27306aa02f40c88ba5090a122c0564107817a010c58383af069e177c0838da11af1041e05e8043069e0ebc1aa84b5020e13f44594107896a02f4021834f075e0d54459804306aa041c1674355817a06445d28d750ac235e4206848d01ca12146b984fd0d3e116425e83550e1d1a7e2428d7301ca010c00880bd198630e461983cf169635dc34a845d0d451216021801106a633fc76e87188087010c242419d88b211cc43a84bc813335ac04c8d6c8087010c0d981bf1a3e0a440ce855b0ac235f42cbc5091af506760ce8d79174a037400886970d1a402c5a58d771e521032021c0431ae602f40fa836a8087010c06e8ba5009607d43544043817a010c6bd8191036600445d28bf504e5010e148850b1aea06fc021458d8a563c52021cd1f008606cc2c6895301350676360819c8b1b117c05644f78ab635f2261cb4b01ba3dda242c1c51865107625880d886ab2e940088f2c86a702f422c8461069e30ca17ec5071af90b9e2c4875e820f042408383cd160e1e82167c0b122d50ade2848f551af90a9e0088cff0d2a1bc43bc80ac854335ec28582918206335a061ccc9090102b67948d76802302b45d280c3002209ce2b08d7881731a140b240ad802235e42b08d7b002235e40b480bd22ca0204641801902da45c466b404d9efe020201bc149028a042427f4011809a00440b480bd160e0a441508ba5056e05a405e804d0522080405680b3017219fc1d68b0700220a8401b8d75051a391415482a71ada0b9c1394291806e0a446ba40ad809a00440b480bd160e07bc1508ba5015a0ade75782fd190600640b5816119ad02b658380bd02d2004402681ef05422e94072867f075a00dc6ba848d00ca0aa47228d37054a0a9c05642a18e621b9c369429183b2335c0ee8d62815b35b47478d6a809b00440e28c83009a2e940b88d7b01ca070468f80371aea123403280bd160e155c2b18d7d0cd6073c1488d7300aa3c7c23e8fe1015a09cc6b682a50d220adc6b542918022070468f81c5190601345d281711af6155c6be81cf02d6335c0ec8039006e12d420680ff010a35d41e380e5091a01e475e8ccf19f21a5415a845b178a1bc43c68d77098612ac2f58d7e809b3ce40084037802205a48508011096a2e9401b804d19063ca47578f19076d01365d280371ae605a40b58cd703b2077c68f8f291ec635dc2568d7d0a5e1ae201bc01102d202f45838037190605ac0b88cd71af607641d9816506ae397c5b4403782d20edc0e2847d1c8a03547a54011809a35cc00880d51e960a4466b801103ba3652008c291009a35cc0b480bd06a6) (ReplayFast.packedGroup 6 0x2f63fe8eef101d02e62a48a2a8167049c42f40ad90a629ac2908a2a815702c44ae40a5863204aa050ceeb0ab6189a04fc5750b1d026e5af816f1851026628f88a0804320fc7d287e0800b19ec2de8021000a175c265848301320f043358635082502660768a0081131c344e540218bae008482280950a761e1c7b640218bae008400280890cd643d42248637117a0a2404789b5098e175c69e8304811314ec335864d012900862eb866b0bae416c2658635082600142eb80eb078100162eb8089000a127433d897116fa1af417d802105660ab4050828516ee131c3134021800a175c33d866b12e22df435e849d0112008414282a30af1008631b85472185001604485d70a7611240108005013219aa002c63705f626d41c683910f3a0284267800481330bec010844b0122175c119808d85663bdc052828700650086044844b089214ec04885d7005a00641908c8d136a0e443ce82ef050a028415984d10cf600644b880208113022485b90690a7e18d4271808d014a0962046c49d0bae120c1ae885d098d00162eb82af056644ac1438004811302c404a40878bce0572042cf211ff6068a041c0b1127501ee45a8ee680ef046c08c893080a703bc0294067899a027a02acce30152408406d4051833625ea026c051020a070c0a24047882a2282021c031003a0902010ca851b3100466a38bd4801f0d2c0b2400d80ce35e4007800d09ed003e0338d79004235cc0078ba5086a05e2006c0431906003c5d28039002201ec0068d77092a011c0108d7307921a3438185490881011e0338d79009a011c20d801d004235cc0068d77017a2c1c22c845f00aa30ca033c00d1aee00846b9800f174a00440614047804235cc0078ba5009a00346bb80110942030c6bc4021801e01347a98021009a0f3420d865f16d22c1c05580470766060478e83571cbd011e02684ad1afa3d4c6bc84890b22335c02381d3001e2e940728d7f00be00346bb80890086320c0088d6b20de021c1618691212a1a9445386f30e0a17d42a484b90889011e02684ad1afa335c0e9800f174a03946bf805f001a35dc04480470d1a1a4436082c91ae20e1c61e8d1e808f003c5d280e50086320c01c801100e9003e0078d7b009a011c1e680bd009e02040be819c808f010c6418d73008e00346bb83c900ce35e422d800f1af613ac21883f10dee1ad40088077105a284c0be848119ae03f40428f4280ef003c0218504801f019c00680431906004405e81951e4e42846198c45090202c400787fb036606d408f8d1f106e075c66f861080cf158402684a100ce335c0ec817d1ec5019e0338d7a809b35d40418d7b0a0e35f4026809903b200346bb8493160e156c6bc842b00ee2e940be816506ae023203bc00d1aee010c64180110072039406180771ae61a5437884bd08b211741658c32811b010c28081d9190602f410081651d020d8445a4083809a02640ec8043017a09940c08027021e043405c808c809b02640068d770086320c00881b3009a2e9401c809b0156020c68f85570ac235f46bc840d039e14bc0728a66813735ec04c81d900862c1c0fa816506ae1bb42808454809b013404cccd71aea14346be850b0aae35ea042c1b31995015625084b700a711ec0d08fc2809316f47ac400d80a615846bc8121002200346b98049174a33fc34a86f10d1a1bec34880e500be01546198053040e026c66b82650106076400c8d1f010a02b40e78098815b12340068d73012202f435382b501b212ac6bf80870bd60af46b584bf1ada116414f409b8136014a055c043190603ec07e87bc809301546198053017a012472740558086014c02a8c82801b014c0218c83001a30cc02acf291aea015400781b51a3e020c66b809b8a1a02662ab8d7c8107042c13240558ac2014a006c055017a11cc81f83cf00a6101438b80bf001a157c6bc400d817a11cc81f805501560f3c20287170afe13a40218c8301062e9401c81b31e5235d41468091002210b407280770d1e3a6c343812301f6003411f82211a6d020e79380538136010c6418099186635ec00880ad08b211bc2398d791ae6014c5d28cff0d1e1b3c72c81071ae9014e05680991866014c0538d7b010635d42858cd703ce05f405c8e56810702b404c8c3300a6029c239846f08ea020c68f83d51ae635ec6bc843108b2021405e8b0703ba39140be8cd700c2072c13b865f1ada1c2c6bf40538086026461980ad08e614146b980bd1906020c68f80ff08b211bc6bc8053015206cc0088d7b1e861adc37c8e590241014e0218c831af613ac0238431002201240298ba51a6e33fc34786cf1d360fd4092821b11e102b6056801d1fc902b67b58d73089e12a40218c830106347c07f8099186635ec00880bd160e02ac0d98f430d5e1b0422986e907ba14ac0cf80b3039607343588cd71ae22e941a686e2810735ec0418d7d015a335c28586e51ae902b604c8c33010635f40e08e6a8137020c6be40999af602440218c83002202b45d280dd1e5235d42178b4b0136347c0da85a70132003c0a18d72813710f404d8d7d0ab610f404d8d7d1af63ca46ba800f036639ac13940ad9e5235d46bd8273009b02f40ec817d0099026e6bb80839af6141c090403f81ba436a007c0ad1e52003c0418d7b015a35d401f84591ed60bf201fcd791aea12340418d7b015a))) (q (q (ReplayFast.packedGroup 6 0x20a40fc8071105202c40618015016603fc16140b380e220a43c080db002b217c08a80b1116a005442d856d0c9601c4414867f1c6a1a242c140a3a08e217a04ac0a315f101c61038127016621842ec82a90162089c41f84cb014e01c41798094844f217c1548226824f0a8c42d82070166218405880c30fc2049c157883e824f02cc430867b0552214c10383ad024e146415b90411802212a15bc0b119ba22d2151c0b30591081e05988610546217c3f980b1040d02ce05982e70e961fca059c2b710b6181c42f82a90166159474a42e790be177c15b870910b50b3e185862b059729bc83a42c98b862182161d06110310aa615488610586216c3a587f310be0b242ef870885930b0c42d885f0ada0aa42b282c90fc202c4061883f01bb350c06e884a85930aa4430885f0aca3fcc40c90f10ce10b0e1548861056f217c7f98819056b0c6465682a6855b0e541ac42a98b86001441f80b10186216c15487f3055a1f84157cd4319ba212a156c0b10e7a06ac19e84710a9a1e1c14287848553001442d80b10186086c41f885f16a2212c26e9134854f16e418742a38b86216a14cc85f107e089e4298aa71e0d04f64b48885012e235a08dc6bf0cd503b608d87c501da046e05887531f95044608d80c281db3e543d785c30eda1f2a057c4f1074a0e8c2e380af1c2e1322057c1691d1a07fc0fc85c309e20e94181867d075a181c2de80ed0bae176430980af053204443ea8ca506c63d82088c5c30cfa05a420c8f1d022209142ab80950966089c604813c82230dac04086111f76006c08842998a6e052445a84031916325c64e800319260bac2488461053103b62f98627029222d40764273829222d413942a18bae3b2214fc0331056434a148c50509fe42b409f427395ba19aa11dc41111ad07760ee841c809730a42858c5a806f14140258036831b14e40c6419f862e25240b6869282270df4089416380c63fa203bc7d100ee221c08e88708227171c089414f9c3e144c714411384e6044a09cc16902b2058a089c0b103fa053c09c81130eea3a0449d80c302b21e6c0b1c4150a3e058c6858f211969053e0fe814f0cf2198c31d84ff04e6171c2e2814f0646044c0cf81f90292324c3cd851f1bc5067e19181130475053e2e3814f04e604e43ba85c516d2041c20a8a7b03fa21620a7c27302263a040cf85c7029e435c471414f827215ac2bf83e1029e085c2c2414f829e0bdc33c86630c761dd474084031e923d84731850084e709cc09c85e920e509ce09c85e91d3219e41e14027804e3ad211ec29b1e6106c67808670833f044c8304173883e108401881b0827308f419186790cc618ec0fc827303fa04e448285d504b904e633c86630c7609cc27f81f9047a0c8c08987751d0217145b4825d02720a440cf89c5117621540b98106833f435c470886b033e23cc0b9c159168205ca148c2730cf2198c31d81f9047a0c8c2e2825d09fe191c23b8e4284e7171411e81130eea3a041399061136509ce11e81130cf2198c3ba8e81052207e4139888d210e07f43ed42739a86435c5b08273068a07f43f64291847a044c3ba8e81104509ce0fe883c847b02c43ba85c5130208f44b786790cc618ec27f83e103f207f412e834506f508f60588e810cf21dd4331863b022607e40fe893709d2030c0a481590a22147463a85470a923fbc2a08978822707f411e81130cf2198c31e8115066e1dd40fc85aa8227045433c86630c7614040fc85c50b8e18f419b877503fa185408983350e5509660fe80c2847b19e4331863b022a140211ac935023e222a09cce6301e20ce40404055984e168402e801507f6176c09c87b700a908a6058899280af04140df805684430474680420b816225ba013c02d004e3984394420790ee030a0e7c0b10701072e70a850d1a21070e2f28234806f00dc28241a3833e191c33b8e34833f06442e387f10b7e0aac3f6419d8b8e1e6a0c8c831106a171441a81910cf20df42e38d3b0f350646083881b03221e6c7f9880b0bce19c48648395148d06462e38834828b016413f814505ce21920bcc63519c905768af82288287089411e412b840a28da093c5d7180504463218110824b01b47064123823a21f2086c10d019f041c2e280ce8243279c77988bc819f0c642dc8a3d195a0c3a01dc03b019e082a086c1070b8a268a083ca330b8e041c4ee810d133a076c519410d821a041c4ee822f12aa226c83181fd105d043608381f913b9041e086899d0f36041c7768a2c821b04341ca879b1c1e041c516410d945e28cc1b9882f0ca21e6c2f3810d113642ac0cd812106ce0d62090c89112a9043618c913d13522892085c3691dfd041e2df8a3281bb19bc2a380dc81ff0bdc1d0862281f7325c3308cbc81db2b7416640eb8d8621ca06ecef5087a1732044c08911c9036e05880c30d120cb2061c80901ba148c06188010b7e200c06d863b0d9613fa06dc80901b6037429186770b7e423c3fa8803100e39e477687f68187037440480db0186201a06ec8090ff203744008fcf0ff903763fe87f90a36036c40385b7100617a420a80eb0b3a0374330843b1c4103ae3e187fe81bb1fe42ce8803082a036c40385e90876377a06dc5c71011030e33b8523018616dc40140c3818642ec26e87952169030e30390b50a8e1e5443184dd1d9d02fe08984150b55) (ReplayFast.packedGroup 6 0x192c28d8f4c821b191c3258435219a2cec2908f4d14f9041e00580b50b3e16942c88abf16422ccc5a48b0f01c6429c7af8ec315aa45145a184970252156c5a340f994a60c3a05ac64909dd025613780b5164a2acc3258c07000a2c9c2178094816b2acc0028435012b1584596408b8852001200bc6490c8e0b42005c12304ea001405a8435011619a404a83a7222a3ca4005801708fe128417681ed0151002e04586691e5202541d39115001611fa05ac08b0cd202541d3911504ea2c9204ac6490c96100c13a8b25000a022c5fe827508662caa045c275164e09d4002842d1656001421482750116005c3129153016a3f2422c8095027603965928479159902a63238cfc812b05a4083408b84d60a34045800b801638ec00e80f90c8e192c334827517fa0e9c054809502d2115466640958c8e02aa005c0170c4a454c05a81ef0015022e04582751655022e13b808b02d20014324864704ea098c07280950b91022e323864b08aa14a408640178c92192c3268029011e005c015808b081205d412081910362067456741b18c96192433480c70c8e0dda0cecaf905262c520c8c1750c96192400287510eaa422c3a641758cd209ac72a4153965e1434575412384ea09dc559410d84ea2cb2083c1eb0cca191c32586690c9a09ca072c5911566003457b80e5085a3b5c593868d0b3e3aac8538b3081a317b406840ff9526179c54a40d18bd22a6204ac2750c92192c3348ab30c4a2cac0028433085a2c9459384031fa24454241403b965610b45934005800a00ec7e540738bd219c4305866f03aa079430682c5053100ee002819d016201cc04a803b127e177c3a588c880e700ec4a780d10bba055c039810681a3181c7868004807703fc01d809501a200140ce803b0e9623d40868ff311b1043601d874b11ea179c002865106e20ada068d0df11cd01ce2f3828e80770344086803b000a0dc42df8587146a1b6450f403b800a359c3cd85e7021a03441b981910ca20cfc2ef857f012a199c1b885bf0cc6161c21d85190806375403983ef07ca0ba47ed81c304320b9420b82e10c1a054c01d8174821b001406883730ca2359c3cd85df142e179c2df8a1503ca19c41218395041103460028d670f36177c04a80d1132e285c7f989d681a300146b3879b01a2043428c85230a4e064404a800502463fcc15780731cd9043606880051ace04342b680050b0206c41f0837f0ecd06c63cd856d012a160403983ed0ead04360c88095021a048c0d8907900e506c604a800520f20884157412382462662086c57f01a2177c19187b5021a266c44a84dd0a8a06ac12e410d86460c342ef8191012a04944ed810d058d04961cc8e7a821b177c64d40d1812a267c83c89de812b001404a80d10bba177c08385ff000a044c84087150a46287a068c095045e055c086810701a202544cf909f11e903fe0868106812b03fc04a410d8b8a001207fc667000a0df469d40d1800a02542df879306da199c0d84095833a0016002879b1a5e28f404a89e301fe041c06889a30632432413e905281ff03442bf810c81a302544f18399012a36c2067c287045a3aa204ac22f12ba07e44508095019e268c05cd06305d50256117895d012a437c47c4095800a1e6c33f85d5020e02545118905147a179c74a843d06ea0bcc77a409583f208bc4ae88a1023e418407f89a2800b02c44ae85c3020e025447c821b000a22846d6832d1446045408c8327002a18ac88490a8800b001405c809511f2170c083867b016225740028a2b01a2288c6008a1b147a1eac71c40d18b86041c058895d012a23e410d832d03ea0ffa04ac5c30162257466e8a23012a0bec0928377044202ae0fa8014812b00145158cdd144613642e180b112ba228404a854715ca43cc28c8f9106ed025666e8a23147a001451584d90162257471c90f30a62286c1f0872e800b02ac06888f905fa170c083821b03560014182837708060c2404a87868613345c3b94305800a192c4408c9a85fb170c45080d111f2041c6d68d1314450346055832305fa06ac068833c85fb0c8c2e18107000a286c4508d431446034460f42f385e60346068877712b903462ec85f31446170c33d854705fa19ac002863706ee19cc87980d111410bf62e185d90be6288c0838547145628f426b856d0c5e40047a8901885e728f43cd85e71f5d0bbe10d8d4885d707f400a42e7894a1bba065c3d101950b2621e85d0858727d4157c2af0b7e27c215bce99119d0abe4fa82af13b20adc15589f2856f171c4fa42af8b8a27ba04fc3f9013d0556302822d02a9058e3198649205d03b6076816282a703b40a940e981da03a201ec0ed00790aa60768eba854703b4752429981da3a9a113c0ed0f45081e07690ae825303b4637412781da1c4206ec0ed0d4d004e076801281b7181409485008167185c1f483ca81471714426407b8a46044a038c5bf12f100862d783332221005600a82990166005403888290162008443085c300f61a2424d88cd116a0524201837715bd01ee01088610b86028c42d4021802a20fc05987e10162030c42f8071105219fc2f38021158a216c2b680dc8043217c2f38015016602c401080db033616a403d86dd0cdd036e059801500421fcc41f87e10162030c7cd81bb1096045426e850307c224040c840b380e207e4414401580e2)) (q (ReplayFast.packedGroup 6 0x437c48c404998ee0012020c1130a4e148c0208049115626bc83188408093135c08985190a4e148c0208b6115ca1f5a020c0b110f6030c00bd06d12d5002e0d785750aee100409040078082001403e8017000e002c324864b16622c6415e80791656017c5938427164a012413884030c0e2bdc22c86ff01c9017e00380791656002c58c80171662017c03e86470c961284138826915ee00342898f290b222ca47388f5f0b962b3458981ed03ea1e3414286d280f3001403e842b08622c9c03c8b2480bf017c03e4049802e012203ec00704f202a40038279032a2cb2024c0070c62191c1348162802f005c020c279000d005e00280171656010400386490c8e17242cf8b27085610940248b2c802f129400380f30082002c58c86490c8e00142698271002e172457b8b2704d216440068f5f159a03948508427165a154c0c2815280831864003804100fa2c9c084865e80fb001c020800516561094024cf27164901065958b2d00820084593404184aa2c9401dc431000900862158004800f008401d8005009210bc21a8437000e01042658b3c809300ec00280070c92191c3258049156e109c55c8f2916aa399a024c049000e192432580e8809300ec0028007001619943348627157a10ac2188ab904aa2ada01dc07d0076025405a4021800e012401040b5800e002c332866905a6189a04ac0b50077001432486470c9600ec7338041800a1924325840301ba00842a98040807700ec59f8557004100ee0028021085a155c00384cb1689008600386490c96008401d8005012a031c06e80e98996100a06ed1170461031e01080b5828e001a01dcac100762aa404a8509157d02562b080208077191c325803b00be14a455f405f8c8e192c22a403b82fe2aca010c021000e002c33286690c4e191c325800505a6025401d805f22990256010807d8c8e192c55f8ab300bf065c2944041966a2cdc2168ab68043199428c8566800f00140108041000e002c32486310c8e192c02f8abd155a039c15c807d156e100c22c809504f62aac2e482050b2244bc7af86d51d863a5c5528705222a3f1455c816315761234215865517c62afc2a58ac10a5240ac0c38ab501d22aa204ac05f225901f602f912d000e017c55e84251572192432385c90b3e2b0c248859108622afc01080e700822ab4005827b1556041c1038aa903a6155c560405f80420104003800b0c92191c325864d2296017c586807d22822d142e48591165609bc0838afd15de44c47af8eab15a61a3476b816902d60194571407d800e017c03e8b3d085e2d1404a826f165502563248647000e17242c88041161a002c8a580210c962bf48988eab0d1a3b5c0b4852880fb19243258403000e010458680210cd20f3488a8d9922b62b4c57e85911ebd017e01080410c92192c219842d00be2c245858403222a301c12a845915922bcc58882bd0c121bfa02fc42d0866017c1378b250c96301c593405f80420ae421b84330082001c00586490c8e192c13d85c900fa017c57c8aff079a445412a8f57020e362c5638b0316022ba456c849103a6308203ec591085a10dc219800b2296191c32591311d561a3476b816900fa14a459c407d82d2191c32580790a522cfa03cc64b0c92100c334809480430104003800b0c92191c3258b1f15622c148a580210d1a3aac0028433085a2c6c58e8c0704aa172457a913f1f09008600586490c9619341308b1b016a3894316807900fa2bd4565803902d22b6c58c80210eca0524053840a816b002c1308b1b0c92192c334842d08062c7404ad115074d01960e28148808302d40c880070b4a099c020405fa29e2bf2020c03b0009001e02080950016192432380050ac217242c8805f15622afc5558065156e109c55c84a10b3e16945618aad22623d7c36a8aa50e0a03bc8a284d31576116400387a5155d01965558abf00162ac400286490c8e192c334840308f2116406382b3154a0a540bb84c5099a370434d81ed1d86036489882d91559017e3248647012a15842e48591000a019425081230c92191c04a85610b92164403284a11e96001402085610c92191c04a85c90b2201942cf85a500be10d40ba8b0922623aac346810c80bf128402f800b16422d2458780e3057a04ac7af86d51d862b5438280ef228a44542698b43167211640038497162e03740e4879c80cb001400586490c9604a409d806480831584020419184ce2aca083c6470c96061c2944041820e02d42c880950016192432580050252010455f806596422cfc2148b39080611e456a8b2d1ebe099c5874041800a025400586490c9604ec5588ab515720aec0328427156e100c235847908b22aec55284930082037c14a8e9303aa156c560413b800a002c32486470c9619a421a842f166a2c74201847908b20acc5688295027605a46e0412995562bec2178afe820f02542508005020e2aac091caff086a3d2c57c4107816a192400285a50b3e12842c8864b020e048c269840301de04a40bac00b156210d458d4123800a02d42c8800b0c92192c0918ab116462c1421a90a716363aac23c83cd1b161a34565876f15b5048e22c80b50cd2048c1d34129825210d45568f5f154904a65848f5f159d048e0029145222a048c58484351559048e2c88205225e1b5475587050d1a043455b8ac315760f2424b84430c8e) (ReplayFast.packedGroup 6 0x283c10c892b016208440ab405194fa084c4628051040e274a028c0b10172084c50788c502ae12ec02842198e962a8a109c21313a602e489142138172080c00b8a0f1e5e43ba108c5c30413437c05242038172283c101907913a5081e573881e84070c6464040b983f202c40ab88c5017202c40ab89d321ce066c0fe801503f2224446241b183e632fc05241a993a6179c4ea40938126264a084c4dd1d1204244c181a9036103fe35d801681a3034407f41e589ba005a0edc31901b905ee1b4817a83ab3eec00b41a383460ec2086c5df01ca1c9c14383a902820434868414187ee05020e4c43d038714fc00b417b83fa05ea0d7c725002d068e1ca807c814b02945028a9b0346005c72681c3002a072426d8e3914ae0294502906d0cde29cc2f381ae839307e445f41c3814a07220cec1190fb902960ce801709b6393454d8e3914ae02945d18a9c83470674502822f130e068c0e188bf1b3e0674502822f130e068c87388c0839307f4502419d833a070c45f81a320c201444e541a38346070e0e18a0503920e541cc90ef1395072633985470f4e10f43c5827d035602c454d833d1add070e1d681f9140906c626e8fde835f229454e41a3917e045408c811f10b641dc539419d8162261a0a0c3fd0281065e0cb8a710e762a720cbc197033a17747e58a7e833b17140aac155000a22b418741979532171455141559ece0c640aa8dbc832b374c6e6852f1a4d06462df841e830f315c6da82951ab90616101800480b7100c02d87290bbe13020bfd0610d91032e0d187ea800f001c065411b800e046a0bbc0071ce90516003814482eb001c1664163800e0d5a0a9c0071e45051e00383468277001c3a04139800e1dca095c00708e104a6003853c824b001c7d84123800e1d7a090c0070d5504360038da08213001c3904107800e390a079c007205103a60038e4881cb001c33540dd800e191205acedb02c213842814071803600742be402b806200ac2d8404184fe27b200bc0410b8a005c03880dd016a27f206ec01700e227dc02080a30b7e27e2051c2ab0009021e3e98004802f07e400b4071810e02c403880dd12ed01c605880870082171c4be80a30bd201c2051c087008201c41098087014624cc02085c712fa0dc470780410ca20e545b840a38162021c05a897d07323f540ab40938bce055a043c08703ea005a043c0a30082041c074808701ca16dc0494087810e0c340924093808203cc0494107a1be028a079c0cd1379039607489ba814703740518911008219dc0728913016a245c00280070bd2005c835874111f5028e02085bf014603a407980410b8e00140208677211e2a34291908b14d103ce00280410cee423c29180f31512422c53240f3800e00142f4906b1c6a29348458a408147001c02086771c6a01042e3800520f227044d38447137d021e02080a3010e437c3f44087909e010400b828d01e620e46b3885100da021c42640f3800e1fa402080f30cea43ea079c84f10a2179c077d06b000903a606e8319150603946568a8081cb16fc02040dd8b8a0102063cddf0eca107a05ac5c7008101f612b865306321e62020c0050082293c05a807d150d02ee1f48004816b170c5488041149e001425c85b901f1025619a8004808301040528a908083001c0208a870bb62a3c2f3801700da2464721896113fd017e73780048083005c02f8087151d005e0208017012902861f3800480e712e40024017808201cc18c8a91002e2a3c7ea8e1b072a2ecc18740418176010400b837300e602844e086770e96001436880b511b902ee020801706e601cc05089c10cee0b8c46e85c5137616fc00289bd18ee02d603c89a6814341e40204073816a005c2e385bd061e01cc1b785c3150e19ec0028c77149e175c2658f910b3230c417f8277014102d600b85c70b862a1c2928a6b1f9e0012056c51b000901ce2e38094808301040588943002e27fc2938072802f005c00a80a30082005c41080ad20f22042056c017002a1cec00b88410fae02c406190f301530fac00240a5800e1562049c9bb0b82270200bc017000901461d88051036d01f61f49089151d005e00b80930152172400b80ad01522a4403e8a8f20c63f544e1839504ae194c05240a9800e11c400b8093150e01f4056811921ae2462049c07d015a04646d780170b862a4403e80ad023202a40588169016a293c0de8093012e24642ee8a8f05620ca413e862b20e902d61ef8c0b07f6176c1408aed0176158c56240ad8162005c4bf40a9802e02c44bf816900fa02c411c8017015a34a4535407d9172005e03e80170a3e01040b485bf17e622dc20a8ddb0422222200bc07d002e16fc3e481190b8e17140549063137a0aac4e040a9937604e454040738b7e01044fc877b0cee171c2e2908f13fa27dc4ca909f00e501f600b852300fa05a405881490082198465b856101522d947938e5104461882054c06f204a3d2c5b74017816221ec0548523002d02a63e485c7016224cc020894312fa16fc7768978812b01044ff9079138501e60038e34808301e40ed804080fb046408e88aa80f301e402083a1151e02c44bf88b91d1a2a4418c838b04fa179c8648769150e047c2ee901d14d501e648c80b112fe010403c8a87056a2a3a03cc21b1fb61efc18740418082270c45c80b1017225fa02fc0b112fe)))) (q (q (q (ReplayFast.packedGroup 6 0xde0568e86801f003c057805103f2042c044803702f6046a01bc037011302bc0fc810b00a20054058808911ae026c0dc4089815e0144342826d001e022201bc1f9011a02bc058803682374184128410b80a202bc0588885001e05ec13240518cfe01441d0810a80a302bc058810d00a2003c049d06106522754315830b0596001a046c0af0162023408680af011a04f41b4826d00a2151c0d4408d815e04f41b480930236170c052800f21ae023208dc0af0236024c05881570b8602940dec5bd08a1024e05880af037a151c04941bd815e07e409e8369023609b444789ad11ca025c00781bc81130cb43c08088823702bc09e83690162046c2eb8547012609b40d4c1a90cdd024e049866e823704f41b480b1023504f609e867f0e6e0f0a09ec0b1015e003c17b81ef03fe07e4442813d037907fe05782f703fe003c830800f065a16e43df8088841b2de4679824f19dd07be0f783bb05e202bc703889d04fe0bdc0fc8fb317f209cc10681c303ca14a213fce0717f20bc417b820703f209ce1838ff9005a0c84296426d801e4182132d061111d07fe0ff80af060610ec2b7810704ca09d46f482770b162f541218dd484cb0c0418182750bb609dc2c5901f04a72f54117cdd50116377a0ffc0af0d05050e0a1828a815f07e4057411396ca022c64a40af8226146403d85bf06fa02c40078149015e324c05a856101f502d612b8243192a1c6c5b240af80f602c40a4837d001e16fc089851916d2325405780fb04aa3c9c5b240af8ac2044a007c00f03f202c40fe88b50b8e07e4058800f03fa22d42df837d0cfe18541368f0103f202c400781fd116a16fc1ad4047932601cc4b4400f83f201ec05a81fd015e011c00740af815e005205ac11503de02d40ff8557096243a20ffc67f016a178c0ff89a903c907fe08a85e30a0626a40e184ab01e632ba0e7c5e714c502d6117807b03fa005411681f903fa01ec12581cf012602d20e7c07b03fa07e4125867f000e005408c85e7022a19bc2a3854903ca140c0e183e1087a03cc454807308c502d60fc807b021a02d44b4813d0b5201cc634856118c9011e03d81fd002a07e408a822f03fe011c08c822d039d07fe2fc85f703fe0ee40f78e0701b1073e03d800700a20efc0e78969027a16a401b855704a6140462f843f03c9011e117807b110a01ec028886f0b860294003821b114a22a405d9016801f01ec00380b1002a003c08c80470b86014405288770475011e03d824b00f6001c1878571008d003e058807b022a043411d817b00f60434003830f0bda005449e8159013625a409e85a90f6a07942818b69044a31740078c2484c3379c2978d2a84b3079428041c98162251a0c9c023050e1782012c0b1004a25a486f890282af25a42e180bb014902d608688d70137041c45285db02ad00de0868969027a09642d48037013602ec05285c3132601cc6318549016a119204dc0db129a19fc2b381fd002a043409e896911ae221404d85490efa02d60f281c8813725a46318c4b18a601cc0c98f271326000c5af85c302d63ad41328c28806f036c4a6825903fa005408685a9027a25a446b8885096a15840f7889309fe00dc05a81e50a92026c633425992ea036c4a6888520da09620dcd06d12e9055e052899302ae024c892417583ca070a06dc10d02ea04f444281b90762066c1ca839901b505d61308993076a0b7c0ba81ce84c304343a588d6800b10e40024257884a001212ac42d0009093e2178004848710cc0024241886a001211cc3e3000908de29080048467109c0024231886e0012116c51f0009089620a8004843314ac27340178a82005a109c543002d083e2a28016841b112400b42078a9a005a0d5c1ab002d080e2718016831b139400b4041841a0632015c041003a00aa057c0b1015d073e33d82a0835b0c7c002418d849e083a0a1c57f05050436086812b1325043600286070126043405280071d2a10f48359089174225a41f084b51e31043600385c30baa25344c98ff3056a24f2084c5730ca6076a06dd0ab1279033e066830e817314947304047861e011c7c9408da0c22392042c525002901f6190831080a317640834025a10a0012003c21300a2009426e8207000e17743e380e501620154020807d0aaa42ec0c6838280ab1774292805501b638c4067407d80a2001c10380250162177407282130ac608da012c203002d001e028821914c208b4551820700fa009400b8549216a0c3c05385df0172283c3e3873f13a6194c03c810d0632001c607822502810096028820700fa086453080a7000a177c05280b90f8e13740728f8d1f1e27ec83f801507c2147c840830f011a274c0e7808502b20094679877f1f6d023632987e5021101f605c88c5141e01f44e98399011a400400b408d80a20864530822d154602e450783991c1e0c3c10380790f8e137447480b102ae418c00a81431d3d01f6028821914c2081c03c87c700fa005c26e88e922ae08c42a38725216e06b42ef823305da0232118c22d01722a8c50790b503460c3a03ec22d1546152403e421984322a8c116c12b040d08660528219118a02e4507907913a6014403e85470a92088e3c88016843302e4507820720f2274c0958219154501f6339866f072a01f41b2421987620e54855807d03360c3c0dc908108c2294a103c92b0172) (ReplayFast.packedGroup 6 0x1a01bc1e91975005600780510162049400781070412002c00a85250eb202e400d800b0eb2003c476805d014e41e4472803703ca15248008e7f072a135428b819b072605442fe86ac806f002c05284ff024200da00ac1250016029c00a805f10de235c11d822d065206dc86a850f0255017e0078015024a029402f8897129a086c67d405f814a0054092800b014e04c444280990436143c02f4131833a036a08fc0b121be2532046c0a50e96023400341058e9606744c9408d8016298c3da81e50119029e0828257014d041608280ab014a047c49690df0451047e5d08006814f029c05241058b7a089418740ab801e0142053d089000d026e5e88dd10116376a02fc1e5226901064968a63012e231a01bc3e108a1002e007805f0016010453f82290e8a00da020c09b008202c400587e3006d010602f800b0082029c3a5886e814f02c404d800b01b6047c01b409b800e017c7a6804105862584487400b820a026c005809b000e179c4b0409b80be08a402f8a7f16c202aa005c0070bce002c05389eb0f6a19c40d585350135017e09c805f026204e602880b1121e08444ba41318b8602a4052412d84aa090c65a8f571955001611280048257066c2a381ae821b09541de8c948127065412180c880fb01f45e482551b9501f612b82431795019e0898c9280ab083c7f2801680a304ac020c00700a2179c02080a50ada3a54337843d0a8e0b2c167864320aa070a028c007053a386c18781a31421010603e804100a20ad40034051800e0c8c2e18093026101062e18323000e0554049810d00a204b400381310082079403382cf1faa0e54703805520ba0052098ca7f05863fcc4dc409380a20434096811f012504b64479079112d046e0eb8ff8821733c46f2816f1cc62f3a083c0db1299027e04f8b570462315a04fc021049e2d6a019c0331a6208c45c74033804200ca048cdcf179e022c6ec408d816204e2036ca63022a0c8c0d982dd049630bc85481e507c21df421f800680cf28442bf84e90f9a231c0cb89d50732418c00a805520020792019c24f1721002e0368107000e00cc005804180822e8c73989d480832e8c50840338b860492005c06d0632446c0cd806d0016024480c854900d9002e028808d024a170c0338217013e002c2c784010082046c0d38033021609f45b5411b824a01440468067042e1f7c005858f0b8601040f5809f080220ac0588f8b071a07c40968edb02a6201400a8e6315e2194c1a88349061e10ec2f7820d02de0042020c12500ce085c04f8051011a002c2c784010082041c0f58c18808301440928067042e027c046800b0b1e10040d38107000e00cc41585c30b720c3c2b7804106760852005c6410015019e05881070236049404683fb0b4213cc033858f203603a413781ac823704942e1810502360454196894d1326404c7168395148e04c208dcf9900da049402885c3027a3e2c0cd80072092046a09ec4010ac6141209cd137132504c649e8399129904a61038566824b0294028813103ea08b400a410580a2041400384db024a02940f98ea1120504960828051000e170c78841058356001c082830f0bda3be429a8670820b014403680a7035616e405285e10272146407f80ad121d03fe0f281af041e13fc1038cae814f199c02881b08123014448780b112ea049453f810705860b8c04880a504363bbc4dc8319052e0144809890e81230a9c028890f024a29fc2f4810712c20b0a036c1ab00da0236083801e80db0394036808d0c860e341c882d50f0902362ae801680db041c02880d5040e005c0468643087a129c2558a07000e22f409480fe80a301b41ca8051200206aa036c0510356136c082806d014a02441c5830b220a001a048c1f900a206ac0d2801f025601b4052827d000e15b40488287050a177c0538079113a0504243411b839e26a2082c105071609f4142806d014a04ac0fc80510356046c00381a50336007c719856d0ba6432421e87d9039d046e00384d9220e29fa082c051035607e418c810509b2334a082c06d06260434028838906320c2c0d5819b014a001c2b683271c66085c393815b13590146095806d014a0144082838f16a60e3413e82870642001c2b680910bbe029c07481c703ea121c3b888cb147504161ca900100a102462e7904f039d014603680a500a2023400b843d0c860e447e3800680a307e400f809103ee0142048c38f071a0a143218785040e005a028c1f900a2081c3d4809080a302c402840ff8eba0c3a048c00703560e44321863d0c820c641078017087a425c0828be90eba0b642d9830e80fb02c4086406d8b72046c04885c301fe007c003806d061e15bc21d857122c204f42e7827d02ae01f427c8b6902bd055e525867109b20e54396862e827b08942a48e22823702442e1800700da151c2dc830f0ade15c482c87ba821716e4003830f0ade3be2082c391071e07a47f140918122157456240ff854e170c2c8856f000e15c4197887e815f09846f040918356023407f8017012218fc1ed81048137432405285cf0ae20c3c2e8843d0ad206ac04d820f0c86080c0c689e7015e04162ee829f047e34b42c740af8356190c1c8838d05aa170c2fe82070c0205e204dc2c9011b06ac1094089820a3fe2028c079014e177c0d581c703ea157407480171d464342007c1fd001d)) (q (ReplayFast.packedGroup 6 0x55c01281bb18620a6c2588cbb00d6083a0ebcd65049e35720eacdbb049e36d20e9cf5b0acd03ae5fb85fb18c1032e2118e4109be13fa007c00f01d5001e06580068393003c0e441cf801e3e0a0e2c39b000d06f615f80068377262400341b98f3e001a0dbc587000d06d600788128363003c5f941af8dda001a0d6c00f045506a6007854e834f003c67541a5801e07820d1c00f0d8506760078cb68337003c725406b801e01aa0cbc98f000d06564b3800683232564003418d801e187200fc00f003d060e0078eb282ff003c195417b801e281a0bcc44d000d05de7e5800682e3423c0034161801e186a0afc00f1cad0576293800682b7197400341578cee001a0aac659000d054e32b800682a3194400341458c9e001a0a0c00f058504f600789e88273003c4f24131801e280a095c00f0755049600782008247003c40e4121801e209a08fc00f128d0466007894a822f003c4a2410f801e2092085c661000d04263318006820f003c47540fb802e09e400380170cc2001c0078107191e2db4071801706e20dfc65e8f1d18e605bc13385bf190e03ec3cb854f1945041e13a8016820b003c42340fb800e03ec120824f1952390465940ff86fe001a024c049110d03e66ff8dbb1b1e32f45fb8ee11a29036e0b88b82815f36ec6b28d8f17ee34548d4816b022e32f40e28c6080af003c2a785508073012443c4017800e00e429380168073001c2df8007007202e42e38057015e37a45b48dcf0b8a00fa057c4af0c05015e06b8420807f034405483d8807337646f2824f179e005c0be850b19e1005e00380171bca009401c8dd9049e08cc5e78dcf21420dac13b8c470b8e09a4138829b1b4a00346a5809d1bd100e601280390e362f3a01cc025002e37941208b691b9d005e00780b100ae325c0308017196e009421080bf1bb1005e00385c5000e005c03080391b9e050c2df80af010e09c401f40af9fa23d640578480807f352c0d990a104d209dc623800d1b4a0ae408b8ee920f232c201cc06100ae325c7938bcf0072001c7938bcf0366005c32d85c50806116406d803f188d036e23e80e4815f0704057409180f2050a030c523000d015e00380b1019e373c32b8057002e17142df8fd10a46050c24081772061015e08a80b1002e030c0678087214209c413b8c4704d2352c6d2817f0019005e058816900c2005c123810b00ae3ca404880cf900a1dfc00386570b12048a02bc007002e0184123810b02d2148c2ab8057015f02bc1094017800e07640308bcf02d2077c08181611e3a325c08781711bca148c0038651063a03740308557002e02bc79480910b121ca2064cedb01823292030c061067e05a48a890a104d209dc6a58c47001a1b246d24061800e03c40b48f1d22a23294850808106d633c46a58c97003a00d46e7806102da03f46f285571bce074c06481911bb103261e3849904d209dc0068da50a6e081415c82a2817709546af406d81aa031406b84a300d902e65b48f46815716ec00340a7801e32dc2c640a588ae001a024c007009217142e385bf014a26dc4d980a31361029600790790585012600380b10b8e19dc2e285bf014a25cc5388a7712ae0124486807914910296003837101620dcc0a485c70b7e1bb42e280a5013225b4051896e814b210c05188448133003c08c861d196e15843018421192e1b8413b807a812f003c1619079136601244d2408d86e2001a045cb690a26324c1218c96810b02a4840407b96ca095464a40738b8a001a036ca0d02e9017e7fc80c880ab107c043405183560e32026cb690a26370c1218dc6808f011c0268bd9048237ea026c23301162f7a023cdf517ae093c6f840419792374c6768c41043e3752015c8591742215a012c5bf000d00562e380068017001c33b807b0a46002c27f81851c6e359c38f400b800e19dc56280b10016001c33b807b0a46359c482814504b232dc3778863186232ea005c0070cee148c31d890504b9001e05580b1001e00ac02089eb004a2844476801500160fec4a6805f03ca07540c18007022a41d42f389c70659010600a85c3000e00ac00788ed0082225c22c87b5011901060078a11012e002c0398feb08ca0f8421e804100be0792020c00b0a0604540dd819b00be083a015c015001601440f2804d0132170c0158085008e0294039892d118e010403681bb03360152052c04d002a170c005805103ca240c5319079135a04240674085809a00542e1800b00a20794042890314c641e43079013135a042433687ba810b029c02680150b86002c02881e50132021402080970149029e00a85c3013221bc71788c6810b00542e1800b00a20794042892d014b41e4472810901f1021600a85c3001601440f2846907c213fc082808481330144026808d8016088c0d5855701fd0136028801500160fec0f28fb521763d74292907f0aaa01340d7405180a200942a4883a80a301442a489a9002a001c78385b5039d014600a85b900160054187822502ba146428740258b86005605881250132036c104800f00a2005401280a5120602ec0de40258016003c028812501620094292808d11ae10440534025802a0294005808d125a240c46b886f014e01cc05d8115004a11a412c8629036a14ca046c015011a0262053c015014a240c05d8fbe8133003c02880a5001e047c476405f9746) (ReplayFast.packedGroup 6 0x3c05f80190012057400e8dc4806f003c058800900c2057400c8149192200760c181ce801f02c40048061003205740a4800f18d600745b2808b016200240ae80610032003c0a48c6b003a00be03d8561002d0076850800304e209dc1348c7d191602dc006400f80ee0e640d1800f0222050200cc00900c2009400e807322c6006412d82db005d00660588157001201cc00c801d00c2458c20180791e2e07dc13d8161005f02c40ab800902ba158400b801500e60064012801d16d2033c0309163080601e478b8f4f006e00bc09d81b501a204345ea403783521e3c391402f9b8a09545e3401d80320094004806102ba02c42b0801d0eca015200ec01d00121584012801900c20574039802f006e3ca4210848103522ebc0a18dc2806f00242b08019010d00be00a807300121584012801902ae0704072808702ae108406b81a9071e3b7c15285e0803b00242b080170aae006400e81c1010e3ca40498212803b00242b080170aae0064012808705a6107c0b983d7001a020416280370486022c676816b00810066004815d004a1c6c030802f008a1584728801700320074345803d03560e1410c815300e601c406e40459e4e0022017c0091e4e00240ae80250e3642840d985610aae07dc00b802f04ae33bc6218ddd03a203844a0848f04d21a5c076800c805f01bc004815d19da374c286802e807b370c12b8dc4806f15245e940318ad6294c84084b507c23e4c2078184805b297c2f68a5a8053079c0c8402782821d1c2804023835200da00dc04f21421302004c1af001206a401480d5018a035c0398025002a02c40ab8027033a059400d825b004600b46e8869d08060dac03c819b1df500b6004815700520314039802d002e159c0108231095a00be6e5836b179500b62ad84a5098a100c4e64023801206a401682330076005c2ad84a50942008a016c00901ae00940148027033a006c12d800d01aa05940ab81090c7a06a42448dc919e61e2416281d1071a01440e08c99189230845e8827704e21b7a013c009035200a403980b103ea016c0138199005a09c4134800d005e372464c8cf31a9a1e2401e8049047208d2017c009046600ec00b84a10089009e0fa802900120354039802502fa059c01780270062026a016c05b03ea00240d48029033209a4006802d1ba233b46e18341015900b60ab81090c7a00240d4802900e61ca420184c5005a0e3202dc0b100e600a402f8e6302ae042431e863b0012035401281f5005e06142ad849f0386022402d405f8e521a740fa916a805306bc0528743001200a40d480d500e6029431e8051004e04d402d802d1ff201b202dc00901aa05ea028c0c500d60e32014c5010c760292011cddd1bbe19b46e24013829e14bc6994009804601cc0128015016200242ad86ef03ea07b42108013006201141278051033200a401381bd22d6017c0ba4051808a01cc0098031002a156c012827104ee09a4006805108f210ec2838c4b1b5237bc7af8d4e80a308cc67685091ba5011603980130062156c18a403183da07d40af8191004e00a45e582411b9500a6119824f1791004e0f681f50ab601cc6f58ddb221e057c0c88027013500260118169004a005c018817d031209dc13882690026369c64c80e7084233cc00b8025002a00246ed8f410f8212346e487890582366a009c025002e00c4134800d00c609c4011818902fa01fc039803b0042055c0f681b9084218ec6e58cef192a35240ca802701fa01141028029064a100c48e83c508b2375c009856709161c1c65d8440806300c45e8824304aa37447208dda806300ec1188021179239045e540298062108c014402381a6055c0d781090c7a016c01185671976015c028405b82ae30c2011c0250842008c06981af0052063412d8073016204943c680f501e209ec0c2805b1db1008e0698025084201cc05880d9031a055c0cb81af1862069c65d802301ea03c412c800b04b60bd413d40d981a601cc0ab8197014a30c40fb8cbb0c76096427f806b041e03cc43440d3802a1bbc0ab81090c76034c27f847702ed034e00a81570dde03dc0128421087603640e78025084200543778157035e10ec06c855b01a6236c0bf8399015b02b402440d980e6009400a80e5027611dc0688dd51bbe08cc6f640d3835e3c742ad802508421d22040cf291eb2070a01fc1cb1c4d00be0d780b10362107c017814d026d00a6014803e80a70204029823100422f62040cbdd1bf2093c6ff405397be09546fd403f830a09c4039818504f2005c1348015087600fc00480211b9500fe21d8257007600fc710402d82ae046c094402b82ae40d2014c07322c5008e07b80c5004602c406081f7032e07ec65d87d504b1008e07b80f1018a00c403991630836061200dc031005605140aa807322c600a400d802303ee1e140fa8081030a00540c940238056054431e8157005a034c06b82890046015c00a886301b2159a015c15700e6458c018802d0052006c0588109002a009413780ff011a09e413a814b02aa061425a819302ee20ac02981a503ee1e1437781a1051204ec236890b00560e540cf891b1c1e247a0aac1571e6a074a06cc1eb02aa18e431e807302ae13340c98029096a03640c8824d02762344144839104e207d403582450055064e06a80d7098a055c0b8812b032605da0ecc0b11d46))) (q (q (ReplayFast.packedGroup 6 0x4c28282590022003c7848019003600b400a84770ab6134c0d48053802608b42a4801c80a3004c2808643002201440e7838c80a3004c28084e102360962004c0091739011e38e812c8007009405c80010006011a027c061004a156c3b187490942032a026c1d7046202ea013c00f004e17b42f4801513a1009e058804d004e17a400a8118809b009c058801101860e640ac822d044a0d0a024c073002a2612013d07900923ae400984d5004e01242f480a9009e08dc026404f89ea0474026c011002a0482024c5e9009201cc00a813080930c342f4801500e600441cc8e7b10b1011601f80528087023c012829b05ae077436d81ba80832dcc5c4816d17fd000e0c78002807f09e4001401984de000a009c10b0005000602c80b100260004001815b0b160392009c003031606fc66d40018006056c00084fb002621b410740138006004c0ad81710002017402c819700461fba009c003000211dc0ad80e48003000c73180b109f6040c0c580251d6a0edc434825d036606fc1078001096a156c07481eb005a09bc30f82f90dde0b9c244801b000602340958013003200cc5a78bb717c23cfc00b80df024e1a5c787800880672ef45cc8bdb17562d6405b8b808027004c00e80330a5e00fa019cd211a6a349468e809d185900766b48d191b7e380463380b71b25004e0098e148033093c00c80411b0e31546838df70066356a00cc24f003230ac68d8cc5052a0072020c52f1a1a35846c68c5b1bfa00ce080816f068201a2016c27500050006001801b04ea000200dc2670005000600a80031cc6056c27d818b0162097443483b704de06fc10781b3020605c400d81971862008c65d8053091200b401b800104aa08c40e28e211abe385415d8cb90e01000607080531e7e2edc017803d006600840e68001180a2faa01ecb8517822ffc0e88226806f027c1bc402f805e00845cb8295177500be5e08295173900b60168187005e2efc5d68b9b17f602745ad402f830e07540eb824f052a3182016c1b3005200b405780ea805b027c11685fa80532fdc8818bec803b05bc2fd401b800621a40c581d880332e2c1278d22802f1cd43b5875b1b39004607f8002801f0234001400d80f2237a004cb970a0e142c5cf802916e90016001810b0309000e00a800f036e00240ae80b1004a01cc0018011001a100c00d80170eca107c00e802d0152372c002812f11fd0016004800f00e606dc20180250a3202c400c90d700fa00144b2402d803a003c0128009036e02c40ae801b002e1d9420f8073001a100c0088a510272295447e85e9044a0b8c00c8253035a368a00ec0090036000c28c80a109e9006e001800f001201cc0db800d0162057400d87b10011006e0a180a9014245ca00bc009001e01cc0db800d0806000c012815d192602a40508a45016a29542f48017047a3272006c025087602c4004815d001e06dc0128073000600740168149001a2d94045806700f6005c23b801a805b1cac04285aa801b02c4004815d001e06dc0a48011004a428413b827104d2003401b87cf0c2a1e0a00ec00f0012057400e8269007a00b46ac8178805b00240ae90a10192077c0e3401d8006007405483e100e6009421d80d117aa090c1178513002d00760078011000600240ae8151063614643d68319035622f200dc003001e009400e80090b3200b40db8073016205740a481510636324c394802f1c7e006a016c0b10012057400781b7029201cc054872b0226428413b827104d200dc006401d816200240ae800f036e05240018073004a00740a180a901422954451809912c50076004800f00e606dc20180b102ba05240128c930c2a375416980bf1b950046001815700e6009400485190876004400e80a9008201e484c802d0bd20872020c00f036e055c6ea8079080500760ab800f004a10ec0018073036e00240ae80b101a201e42018dd50286028408e8a51193a08940634011801e06dc0ab80b106be01e42018dd50152097a001c00f00e600940db80b1000625b44b980a30415000e0018157001e00940db807308760f6403c84031baa004453880ef1485004617480a30d89000e00781b702820094004815d0006211442480cd0fcd000e00781b700e6009402080031212241c051890c8007003c0398025036e00640088003003a022c03d80672252005a00ec00f036e00240ae80b100c9000e00c8011003a003c0398025036e000c1318105035a0034210804318fa327464a821b0b2629b200ec00f001205740a8831b00e6009405883631e2e022c033400380320094021801d0005010e007800902a20c640a3815d0162033c2b08086803300240ae90a104ee09c4134800d0032032401b4041801e06dc039802500120574022804304e21c6c020813314e20bbc48640438082010a008c043001e06dc0a08073004a0b8c5da826b04c604140d68b950842004410d8a6c8087003c0398025036e02c40998a71121a2f2c10d841f00862e52022c00f004a06dc0a08073001214640b58041026629dc53888830a2a0ec2020c025001e06dc0a0800902ba05443a58909055a383a01ec163001d00de007833f1916000c3648c7c803b31f414a8c8a8033003c0a88d5910ce076a007c009001e060478e800f804a003c004815d00321c6c21081a9009a2f1a00cc00902ba01840588019006e) (ReplayFast.packedGroup 5 0x1cc007800302ae00540028007139226dc2b580a920ce34e44d5807911c5001e002801502ae01cc0018007001204c484f8079020d001e0008003000e001400a807300162d84538400b8002001400a856b00120504833813c8013009c7714007800a00540034005801200140054009800200140ab8073001e004400180bd1086086c84080910fcd0016006800900020504039800f0b22025c00240098012442c001400d802600fc0188003004e01cc0ab801712c2003c771800c802f00045b08140801300540048237000e002411b800b80e6003c0088085036a383a003c00f0022001c40b4009800200540078591028200244db83d91dc500260008141007e004c039800f0062001677689b0800700940028001000600440398015018608dc4b68973210200ec52940058002000c1058011046e030a001c015004a01cc0078009000624d40248eed1301000e012800f002e002c0018004802f00040ab80a9016604ec01c400b8002006400d802d007e01cc00481570026002c201813b09da00e2005cdb317ce36146ab82e30572081461a86cd1d564204124400982ae002408c8013004a047c5298a29216900260398117001202ac0e44009804e0252003d079024100164c580270ce1000e04183990231000600f80090026009405c801900360054039803f02ae000427f800500063e64148813f050e0a242f081eb1139000e009800109fe079401f8025017200140048017022a0044007801500e602c40058eaf039e067405386ef00060074061800721ae06d200ec01309fe07940088013001e3c2400c801b005a014a000c013004a02e40008008802f004c06080c5005632ec0f2800109fd00260098259001203040628cbb0055002602881571f3206cc009850109be1384321850504b2009405c8011001e3c2400c801b005a0054039803f0042008c0cb81eb08ee134c173817b080e12240d481c1006a013c00b80090576038c03a82a90d1e152c0e88699003a012c7878cd480132edc39c8009009614245a640099e7e005c004829501be32847878697073a049a011c0b10022030c0d980130a02137c32182590a0a009405c800f1e12006400d802d002a01cc01f815700460e341c581c103c6010c2ad8037008a06d409d8407006a00cc01780288067013410d85fa805f3cfc019802f176e11746028123072e2032010c05102ae3e6400985010c860964008800f1e1200fc01280b91e7e006400d802d03d605ec0e080550ace015c0f18cbb09621ccc01b805900b6011c020802f007a2edc5b180210c121c045cb404784620954023405b802631c4019405981f603e40b680da80ab)) (q (ReplayFast.packedGroup 1 0x4400180050012215484389c4801300440018005015200241108814801341e40034001800226ca003c00102820014001802500222d8408740058002) (ReplayFast.packedGroup 0 0x588073004a000c0028007001e41e40004003801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28824 : (runProg 6 (evenMask 217) (s28824,get4 s28824 0) p28824).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h93 h94 h100 h107 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s28824 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z805 80),(R Z5639 u117 117),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1758,Z6884,Z1758,Z1758⟩,⟨(R (R Z2875 u117 117) u127 127),Z7791,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4948 u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1046,Z5823,Z1046,Z1046⟩,⟨(R Z1972 u110 110),Z7092,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3317⟩,⟨⟨(R u1 Z398 1),(R Z5264 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),Z6390,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2185 u110 110),Z7268,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3651⟩,⟨⟨(R u80 Z579 80),Z5403,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1443,Z6758,Z1443,Z1443⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7605,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4472 u100 100)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R Z5669 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6905,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2920,Z7829,Z2920,Z2920⟩⟩,⟨⟨Z289,(R (R Z5000 u60 60) u100 100),Z289,Z289⟩,⟨Z1106,(R Z5866 u60 60),Z1106,Z1106⟩,⟨(R u71 Z2010 71),Z7138,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3380⟩,⟨⟨Z461,(R Z5301 u60 60),Z461,Z461⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6518,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2257,Z7328,Z2257,Z2257⟩,Z3915⟩,⟨⟨(R Z625 u29 29),(R Z5451 u100 100),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1580 93),Z6806,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 Z2646 116),Z7669,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4674⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z915,Z5709,Z915,Z915⟩,⟨Z1893,(R Z6993 u28 28),Z1893,Z1893⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z320 71),(R Z5047 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),Z6018,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2054 u48 48),Z7167,(R Z2054 u48 48),(R Z2054 u48 48)⟩,Z3441⟩,⟨⟨Z485,Z5342,Z485,Z485⟩,⟨Z1358,Z6642,Z1358,Z1358⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7512 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R Z4074 u100 100)⟩,⟨⟨(R u80 Z680 80),Z5485,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u80 Z1651 80),Z6835,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2703 116),Z7729,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4901 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R (R Z5748 u60 60) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1937,Z7027,Z1937,Z1937⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z338 7),Z5217,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1191,Z6142,Z1191,Z1191⟩,⟨(R u121 Z2119 121),Z7241,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3521⟩,⟨⟨(R Z541 u107 107),Z5365,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1421,Z6731,Z1421,Z1421⟩,⟨(R u112 (R u80 Z2498 80) 112),Z7549,(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,Z4272⟩,⟨⟨(R u71 Z745 71),(R Z5595 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1712,Z6855,Z1712,Z1712⟩,⟨(R Z2821 u117 117),(R Z7754 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4749 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4797 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5644,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u100 100),Z6889,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2888,Z7804,Z2888,Z2888⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4958,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1060 93),(R Z5828 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1977,Z7107,Z1977,Z1977⟩,Z3325⟩,⟨⟨(R u65 Z422 65),Z5272,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1232,Z6418,Z1232,Z1232⟩,⟨(R u43 Z2196 43),Z7273,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3670⟩,⟨⟨(R u80 Z583 80),(R Z5408 u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u93 Z1490 93),Z6763,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u116 Z2589 116),Z7613,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4836 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z894 84),(R Z5684 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1822,Z6914,Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z7843,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z294,(R Z5010 u60 60),Z294,Z294⟩,⟨Z1121,Z5962,Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z7147,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3386⟩,⟨⟨Z470,(R Z5307 u117 117),Z470,Z470⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6546 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z7355 u28 28),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3982⟩,⟨⟨Z632,(R Z5460 u117 117),Z632,Z632⟩,⟨(R u93 Z1591 93),Z6811,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2652,(R Z7694 u28 28),Z2652,Z2652⟩,Z4682⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4865,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z940 u20 20),Z5714,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,(R Z6997 u28 28),Z1899,Z1899⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z325 71),(R Z5196 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),Z6050,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u112 Z2064 112),Z7203,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3447⟩,⟨⟨Z489,(R Z5348 u117 117),Z489,Z489⟩,⟨Z1374,Z6698,Z1374,Z1374⟩,⟨(R u63 (R u43 Z2413 43) 63),(R Z7524 u28 28),(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,(R Z4206 u100 100)⟩,⟨⟨Z705,Z5496,Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z6840 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z7737 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4722 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4931,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5765,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z7033,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z361 71),Z5239,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u20 20),Z6178,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2136,Z7247,Z2136,Z2136⟩,Z3547⟩,⟨⟨Z546,(R Z5371 u60 60),Z546,Z546⟩,⟨(R u84 Z1425 84),Z6740,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2507,Z7561,Z2507,Z2507⟩,(R Z4298 u117 117)⟩,⟨⟨(R u71 Z751 71),Z5605,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1724,Z6860,Z1724,Z1724⟩,⟨(R u63 Z2830 63),(R Z7762 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5650 u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u43 Z1767 43),Z6893,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7814,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4980,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R Z5835 u60 60),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z7128 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3353⟩,⟨⟨(R u65 Z431 65),Z5286,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z6446,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z7279,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3696⟩,⟨⟨Z587,(R (R Z5413 u60 60) u117 117),Z587,Z587⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z6774,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2613,Z7624,Z2613,Z2613⟩,Z4531⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4845 u100 100) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z901 84),(R Z5695 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1829,Z6955,Z1829,Z1829⟩,(R u121 Z2949 121)⟩,⟨⟨Z298,(R Z5017 u117 117),Z298,Z298⟩,⟨(R Z1127 u94 94),Z5986,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z7152,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3413⟩,⟨⟨Z477,Z5317,Z477,Z477⟩,⟨Z1322,(R Z6566 u28 28),Z1322,Z1322⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7378,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z4006⟩,⟨⟨Z647,Z5467,Z647,Z647⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6818,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2659,Z7707,Z2659,Z2659⟩,(R Z4694 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4880,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),Z5738,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1920 u117 117),Z7012,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z329 71),Z5202,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),Z6074,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 Z2076 112),Z7210,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3491⟩,⟨⟨Z493,(R Z5353 u100 100),Z493,Z493⟩,⟨Z1385,Z6717,Z1385,Z1385⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7530 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4232⟩,⟨⟨(R u7 Z722 7),(R Z5503 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),(R Z6844 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7744 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4736⟩⟩,⟨⟨⟨Z156,Z4937,Z156,Z156⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5776,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1956,Z7047,Z1956,Z1956⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z5248 u100 100),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u84 Z1213 84),Z6218,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z7252 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3613⟩,⟨⟨Z561,(R Z5378 u117 117),Z561,Z561⟩,⟨(R u84 Z1429 84),Z6745,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2518 57),(R Z7588 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4322 u100 100)⟩,⟨⟨(R u80 Z795 80),Z5612,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1734,Z6866,Z1734,Z1734⟩,⟨(R u63 Z2839 63),Z7769,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4811 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,(R Z5660 u100 100),Z873,Z873⟩,⟨Z1788,Z6897,Z1788,Z1788⟩,⟨(R u116 Z2910 116),Z7823,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z268,(R Z4992 u100 100),Z268,Z268⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5857 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1995 7),(R Z7133 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3373⟩,⟨⟨Z452,(R Z5290 u60 60),Z452,Z452⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6494 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2242,Z7287,Z2242,Z2242⟩,Z3854⟩,⟨⟨Z596,(R Z5444 u100 100),Z596,Z596⟩,⟨(R u63 Z1560 63),Z6800,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u116 Z2640 116),(R Z7645 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4543⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4851,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z905 84),(R (R Z5700 u60 60) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1839 u52 52) u164 164),Z6978,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u7 Z314 7),(R Z5034 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),Z6002,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,Z7158,Z2042,Z2042⟩,Z3422⟩,⟨⟨Z481,(R Z5323 u117 117),Z481,Z481⟩,⟨Z1338,Z6614,Z1338,Z1338⟩,⟨Z2334,Z7494,Z2334,Z2334⟩,Z4038⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R Z5471 u60 60),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1638 80),Z6831,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7715,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4701 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4891,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z5743 u117 117),Z958,Z958⟩,⟨Z1924,Z7018,Z1924,Z1924⟩,(R u116 Z3106 116)⟩,⟨⟨(R u71 Z333 71),(R Z5210 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),Z6114,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z7220,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3505⟩,⟨⟨(R u43 Z503 43),(R (R Z5359 u100 100) u117 117),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨Z1390,Z6725,Z1390,Z1390⟩,⟨(R u112 Z2488 112),Z7543,(R u112 Z2488 112),(R u112 Z2488 112)⟩,(R Z4248 u60 60)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5588 u100 100),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1701 65),Z6849,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2813 126),(R Z7749 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4745⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4942,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5781 u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1963,Z7083,Z1963,Z1963⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z370 71),(R (R Z5256 u60 60) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1220 84),Z6370,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2166,Z7261,Z2166,Z2166⟩,Z3641⟩,⟨⟨Z574,Z5392,Z574,Z574⟩,⟨(R u84 Z1434 84),(R Z6754 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2547 121),(R Z7592 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4430⟩,⟨⟨(R u112 (R u80 Z800 80) 112),Z5627,(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1746,Z6875,Z1746,Z1746⟩,⟨Z2858,Z7777,Z2858,Z2858⟩,(R Z4787 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4794,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,Z5640,Z811,Z811⟩,⟨(R Z1759 u100 100),Z6885,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2876 u127 127),Z7798,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4949,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u29 29),(R Z5824 u117 117),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1974 u110 110),(R Z7097 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3318⟩,⟨⟨(R u65 Z415 65),(R Z5266 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),Z6398,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2187 u110 110),Z7269,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3661⟩,⟨⟨Z580,(R Z5404 u117 117),Z580,Z580⟩,⟨(R u93 Z1484 93),Z6759,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7607,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4832,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z888 u20 20),(R (R Z5670 u60 60) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1817 u107 107),Z6906,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2921 116),Z7831,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z291,Z5006,Z291,Z291⟩,⟨Z1108,(R (R Z5869 u60 60) u117 117),Z1108,Z1108⟩,⟨(R u71 Z2012 71),Z7140,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3382⟩,⟨⟨Z462,(R Z5303 u117 117),Z462,Z462⟩,⟨Z1288,Z6530,Z1288,Z1288⟩,⟨(R u112 Z2280 112),Z7346,(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R Z3927 u100 100)⟩,⟨⟨Z626,(R (R Z5452 u60 60) u100 100),Z626,Z626⟩,⟨(R u93 Z1581 93),Z6807,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 Z2647 116),(R Z7690 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4675⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4862,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z917,Z5711,Z917,Z917⟩,⟨Z1894,(R Z6994 u28 28),Z1894,Z1894⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z321 71),(R Z5049 u60 60),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),Z6026,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u48 48),Z7179,(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3443⟩,⟨⟨Z486,Z5344,Z486,Z486⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z6658,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7515,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z4082⟩,⟨⟨Z683,(R Z5486 u60 60),Z683,Z683⟩,⟨(R Z1654 u94 94),Z6836,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7733 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R (R Z4714 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4921,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5750 u60 60),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7028,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z3120⟩,⟨⟨(R u7 Z340 7),Z5219,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,Z6150,Z1197,Z1197⟩,⟨(R u121 Z2126 121),Z7243,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3524⟩,⟨⟨(R Z543 u107 107),Z5367,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1422 84),Z6737,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u112 (R u80 Z2499 80) 112),Z7553,(R u112 (R u80 Z2499 80) 112),(R u112 (R u80 Z2499 80) 112)⟩,Z4274⟩,⟨⟨(R u71 Z746 71),(R (R Z5596 u60 60) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1715,Z6856,Z1715,Z1715⟩,⟨Z2825,(R Z7755 u28 28),Z2825,Z2825⟩,Z4768⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4801 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5645 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,Z6890,Z1763,Z1763⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7808,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4960,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5830 u60 60),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R Z7118 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3326⟩,⟨⟨(R u65 Z424 65),(R Z5273 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z6422,Z1235,Z1235⟩,⟨(R u43 Z2198 43),Z7274,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3689⟩,⟨⟨(R u80 Z584 80),Z5409,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z6768,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u116 Z2598 116),Z7614,(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R (R Z4499 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4838 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z895,(R (R Z5685 u60 60) u100 100),Z895,Z895⟩,⟨Z1823,Z6925,Z1823,Z1823⟩,⟨(R u57 Z2946 57),Z7845,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z295,Z5013,Z295,Z295⟩,⟨(R Z1123 u94 94),Z5974,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z7148,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3388⟩,⟨⟨Z472,(R (R Z5308 u60 60) u117 117),Z472,Z472⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6550 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2295,(R Z7357 u28 28),Z2295,Z2295⟩,Z3986⟩,⟨⟨(R u93 Z635 93),Z5461,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1604 u127 127),Z6812,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2655,(R Z7696 u28 28),Z2655,Z2655⟩,Z4683⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4866 u60 60),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z942 u20 20),(R Z5715 u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,(R Z6998 u28 28),Z1902,Z1902⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z326 71),Z5197,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),Z6058,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u112 Z2070 112),Z7204,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3449⟩,⟨⟨Z490,Z5349,Z490,Z490⟩,⟨Z1375,Z6713,Z1375,Z1375⟩,⟨(R u43 Z2414 43),(R Z7526 u28 28),(R u43 Z2414 43),(R u43 Z2414 43)⟩,Z4214⟩,⟨⟨(R u7 Z716 7),(R Z5497 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z6841 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2735,(R Z7741 u28 28),Z2735,Z2735⟩,(R Z4723 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4932,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5766 u60 60),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1951,(R Z7043 u28 28),Z1951,Z1951⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z5244,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1207 u20 20),(R Z6194 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2151,(R Z7248 u28 28),Z2151,Z2151⟩,Z3550⟩,⟨⟨Z548,Z5374,Z548,Z548⟩,⟨Z1426,Z6741,Z1426,Z1426⟩,⟨(R u57 Z2509 57),(R Z7568 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4299 u117 117)⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R Z5606 u60 60),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1726,Z6863,Z1726,Z1726⟩,⟨Z2832,(R Z7763 u28 28),Z2832,Z2832⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4807,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5653 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,Z6894,Z1771,Z1771⟩,⟨(R u116 Z2905 116),Z7818,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z247,Z4981,Z247,Z247⟩,⟨Z1082,(R Z5853 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R Z7129 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3357⟩,⟨⟨Z436,Z5287,Z436,Z436⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z6454 u28 28),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),Z7282,(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,Z3756⟩,⟨⟨Z588,(R Z5415 u60 60),Z588,Z588⟩,⟨(R (R u93 Z1499 93) u125 125),Z6794,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2632,Z7627,Z2632,Z2632⟩,Z4534⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4846 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z902 84),(R (R Z5696 u60 60) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,(R Z6961 u28 28),Z1831,Z1831⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z304 7),Z5018,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1128 u94 94),(R Z5990 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2024,Z7153,Z2024,Z2024⟩,Z3415⟩,⟨⟨Z478,Z5319,Z478,Z478⟩,⟨Z1328,Z6586,Z1328,Z1328⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7379,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z4010⟩,⟨⟨Z652,Z5468,Z652,Z652⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z6822,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2665,Z7708,Z2665,Z2665⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4881 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z5739 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1921 u117 117),Z7013,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z330 71),Z5203,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z6082,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u100 100),Z7211,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3498⟩,⟨⟨(R u43 Z497 43),(R Z5355 u100 100),(R u43 Z497 43),(R u43 Z497 43)⟩,⟨Z1386,Z6718,Z1386,Z1386⟩,⟨(R u112 Z2485 112),Z7532,(R u112 Z2485 112),(R u112 Z2485 112)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u7 Z723 7),(R (R Z5504 u60 60) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),(R Z6845 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7745 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4738⟩⟩,⟨⟨⟨Z159,Z4939,Z159,Z159⟩,⟨(R u84 Z1013 84),(R Z5777 u60 60),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1957,Z7048,Z1957,Z1957⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z367 71),(R Z5253 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1215 84),Z6350,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7253 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3633⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),Z5379,(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1430,Z6747,Z1430,Z1430⟩,⟨(R u121 Z2535 121),(R Z7589 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4346⟩,⟨⟨(R u80 Z796 80),Z5614,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1735,Z6868,Z1735,Z1735⟩,⟨(R u63 Z2840 63),Z7771,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4782 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4826 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R (R Z5661 u60 60) u100 100),Z882,Z882⟩,⟨(R (R Z1813 u100 100) u107 107),Z6898,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 Z2911 116),Z7824,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z269,(R Z4996 u100 100),Z269,Z269⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5858 u60 60) u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),(R Z7134 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375⟩,⟨⟨Z453,Z5298,Z453,Z453⟩,⟨(R u121 Z1276 121),Z6502,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2244 43),Z7313,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3866⟩,⟨⟨Z599,(R Z5446 u100 100),Z599,Z599⟩,⟨(R u63 Z1562 63),Z6801,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u116 Z2642 116),(R Z7648 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4853,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z906 84),(R (R Z5702 u100 100) u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1844 u52 52) u164 164),(R Z6982 u28 28),(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z317 7),Z5042,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),Z6006,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2049,Z7159,Z2049,Z2049⟩,Z3424⟩,⟨⟨Z482,Z5324,Z482,Z482⟩,⟨(R Z1339 u94 94),Z6626,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2336,(R Z7502 u28 28),Z2336,Z2336⟩,(R Z4042 u60 60)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5482,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1640 80),Z6832,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2697 116),Z7723,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4703 u60 60)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4892 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z5744,Z969,Z969⟩,⟨Z1925,Z7019,Z1925,Z1925⟩,(R u116 Z3114 116)⟩,⟨⟨Z334,Z5212,Z334,Z334⟩,⟨(R u71 Z1174 71),Z6126,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7222,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3506⟩,⟨⟨Z514,(R Z5360 u100 100),Z514,Z514⟩,⟨Z1391,Z6726,Z1391,Z1391⟩,⟨(R u112 (R u80 Z2489 80) 112),Z7546,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,(R Z4266 u100 100)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5590 u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1703 65),Z6850,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2815 126),(R Z7750 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4746⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4944,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1017 84),(R Z5783 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1966,Z7084,Z1966,Z1966⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨Z387,Z5260,Z387,Z387⟩,⟨(R u84 Z1221 84),Z6374,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2171,Z7262,Z2171,Z2171⟩,Z3642⟩,⟨⟨Z576,(R Z5393 u117 117),Z576,Z576⟩,⟨(R u84 Z1435 84),Z6755,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2548 121),(R Z7593 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4437⟩,⟨⟨(R u112 (R u80 Z802 80) 112),(R Z5628 u117 117),(R u112 (R u80 Z802 80) 112),(R u112 (R u80 Z802 80) 112)⟩,⟨Z1755,Z6877,Z1755,Z1755⟩,⟨(R (R Z2872 u117 117) u127 127),Z7778,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4795 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z5641 u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),Z6887,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7799,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4950 u60 60),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1051 93),Z5825,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1975 u110 110),Z7100,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3319⟩,⟨⟨(R u65 Z418 65),Z5269,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),Z6406,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2188 u110 110),Z7271,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3663⟩,⟨⟨Z581,Z5405,Z581,Z581⟩,⟨(R u93 Z1485 93),Z6760,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7608,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z891 84),(R Z5681 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1819,Z6910,Z1819,Z1819⟩,⟨(R u116 Z2923 116),Z7834,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z292,Z5007,Z292,Z292⟩,⟨Z1112,Z5954,Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z7141,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3384⟩,⟨⟨Z464,Z5304,Z464,Z464⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z6538 u28 28),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u112 Z2281 112),Z7349,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R Z3967 u60 60)⟩,⟨⟨(R u93 Z628 93),Z5454,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1582 93),(R Z6808 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u116 Z2649 116),(R Z7692 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4678 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4863,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z935,Z5712,Z935,Z935⟩,⟨Z1895,(R Z6995 u28 28),Z1895,Z1895⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z322 71),(R (R Z5052 u60 60) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z6030,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u112 Z2058 112),Z7181,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3445⟩,⟨⟨Z487,Z5346,Z487,Z487⟩,⟨Z1372,Z6674,Z1372,Z1372⟩,⟨(R (R Z2346 u110 110) u125 125),Z7518,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4098⟩,⟨⟨(R u80 Z689 80),Z5494,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1659,Z6838,Z1659,Z1659⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7734 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R (R Z4715 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4926,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),Z5763,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z7030,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z341 7),(R Z5220 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,Z6158,Z1202,Z1202⟩,⟨(R u121 Z2128 121),Z7244,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3545⟩,⟨⟨(R Z544 u107 107),Z5368,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1423,(R Z6738 u28 28),Z1423,Z1423⟩,⟨(R u112 (R u80 Z2500 80) 112),Z7557,(R u112 (R u80 Z2500 80) 112),(R u112 (R u80 Z2500 80) 112)⟩,Z4290⟩,⟨⟨(R u71 Z748 71),Z5602,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1718,Z6858,Z1718,Z1718⟩,⟨Z2826,(R Z7759 u28 28),Z2826,Z2826⟩,(R Z4772 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4802,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),(R Z5647 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),(R Z6891 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7809,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4961,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R Z5832 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z7121,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3351⟩,⟨⟨(R u65 Z427 65),Z5274,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z6430,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2207 43),Z7275,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3690⟩,⟨⟨(R u80 Z585 80),(R Z5410 u60 60),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6769 u28 28),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u116 Z2602 116),Z7615,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4502 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4839 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R Z5693 u100 100),Z897,Z897⟩,⟨Z1825,Z6928,Z1825,Z1825⟩,(R u57 Z2947 57)⟩,⟨⟨Z296,Z5015,Z296,Z296⟩,⟨(R Z1124 u94 94),Z5978,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z7149,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3390⟩,⟨⟨Z473,(R Z5310 u60 60),Z473,Z473⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6554 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2306,(R Z7358 u28 28),Z2306,Z2306⟩,Z3998⟩,⟨⟨(R u93 Z641 93),(R Z5462 u60 60),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1606,Z6813,Z1606,Z1606⟩,⟨Z2656,Z7698,Z2656,Z2656⟩,(R Z4686 u60 60)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4877,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z944 84),(R Z5728 u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1908,(R Z7000 u28 28),Z1908,Z1908⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z327 71),Z5198,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R Z6062 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u112 Z2071 112),Z7207,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3488⟩,⟨⟨Z491,(R Z5350 u60 60),Z491,Z491⟩,⟨Z1379,Z6714,Z1379,Z1379⟩,⟨(R u112 Z2429 112),(R Z7527 u28 28),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z4216⟩,⟨⟨(R u7 Z719 7),(R Z5499 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),(R Z6842 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7742 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4724 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4933 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1010 84),Z5774,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1953,Z7044,Z1953,Z1953⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z363 71),(R Z5245 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1209 84),Z6206,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7249 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3551⟩,⟨⟨Z550,Z5376,Z550,Z550⟩,⟨Z1427,Z6743,Z1427,Z1427⟩,⟨(R u57 Z2512 57),(R Z7578 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4303⟩,⟨⟨(R u112 (R u80 Z791 80) 112),Z5609,(R u112 (R u80 Z791 80) 112),(R u112 (R u80 Z791 80) 112)⟩,⟨Z1729,Z6864,Z1729,Z1729⟩,⟨(R u63 Z2836 63),(R Z7765 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4808,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z5658 u100 100),Z859,Z859⟩,⟨(R u43 Z1773 43),Z6895,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2908,Z7819,Z2908,Z2908⟩⟩,⟨⟨Z265,Z4985,Z265,Z265⟩,⟨Z1088,Z5854,Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z7130 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3359⟩,⟨⟨Z440,(R Z5288 u117 117),Z440,Z440⟩,⟨(R u121 Z1270 121),Z6462,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R u43 Z2214 43) u59 59) u171 171),Z7283,(R (R (R u43 Z2214 43) u59 59) u171 171),(R (R (R u43 Z2214 43) u59 59) u171 171)⟩,Z3823⟩,⟨⟨(R u80 Z590 80),Z5435,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1553,(R Z6796 u28 28),Z1553,Z1553⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),Z7636,(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨Z35,(R (R Z4847 u60 60) u100 100),Z35,Z35⟩,⟨(R u84 Z903 84),(R (R Z5698 u100 100) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,Z6964,Z1833,Z1833⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z309 7),(R Z5019 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,Z5994,Z1129,Z1129⟩,⟨Z2030,Z7154,Z2030,Z2030⟩,Z3417⟩,⟨⟨Z479,Z5321,Z479,Z479⟩,⟨(R Z1336 u94 94),Z6602,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7394,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4026⟩,⟨⟨Z657,(R Z5469 u117 117),Z657,Z657⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z6829 u28 28),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2693 116),Z7713,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4698⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4889,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),Z5740,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u117 117),Z7016,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u71 Z331 71),(R Z5204 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),Z6086,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z7212,Z2083,Z2083⟩,Z3500⟩,⟨⟨Z499,(R Z5357 u100 100),Z499,Z499⟩,⟨Z1388,Z6720,Z1388,Z1388⟩,⟨(R u112 Z2486 112),Z7539,(R u112 Z2486 112),(R u112 Z2486 112)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z5506 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),(R Z6847 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2809 126),(R Z7747 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4739 u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4940 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5779 u117 117),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1960,Z7049,Z1960,Z1960⟩,(R u126 Z3301 126)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z5254 u100 100) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1217,Z6358,Z1217,Z1217⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7257,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3635⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u140 140),(R Z5380 u60 60),(R (R (R Z571 u16 16) u28 28) u140 140),(R (R (R Z571 u16 16) u28 28) u140 140)⟩,⟨(R u84 Z1431 84),Z6750,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2541 121),(R Z7590 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4354 u117 117)⟩,⟨⟨(R u112 (R u80 Z797 80) 112),(R Z5615 u60 60),(R u112 (R u80 Z797 80) 112),(R u112 (R u80 Z797 80) 112)⟩,⟨Z1738,Z6870,Z1738,Z1738⟩,⟨Z2848,Z7772,Z2848,Z2848⟩,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R Z5667 u100 100),Z884,Z884⟩,⟨(R Z1814 u100 100),Z6900,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2914,Z7826,Z2914,Z2914⟩⟩,⟨⟨Z270,(R (R Z4998 u100 100) u117 117),Z270,Z270⟩,⟨Z1103,(R Z5860 u60 60),Z1103,Z1103⟩,⟨(R u7 Z1997 7),(R Z7136 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3376⟩,⟨⟨Z456,(R Z5299 u117 117),Z456,Z456⟩,⟨(R u121 Z1277 121),Z6506,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2246 43),Z7316,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3868⟩,⟨⟨(R Z620 u29 29),(R Z5448 u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u63 Z1563 63),Z6802,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u116 Z2644 116),Z7660,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4854,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,(R (R (R Z5703 u60 60) u100 100) u117 117),Z907,Z907⟩,⟨Z1871,Z6985,Z1871,Z1871⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z318 71),(R Z5043 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),Z6010,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2052 u48 48),Z7163,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3427⟩,⟨⟨Z483,(R Z5325 u60 60),Z483,Z483⟩,⟨(R Z1340 u94 94),Z6634,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2339,Z7505,Z2339,Z2339⟩,(R Z4044 u60 60)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z5483,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u80 Z1642 80),Z6833,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7724,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,(R Z4704 u60 60)⟩⟩,⟨⟨⟨Z88,(R Z4896 u60 60),Z88,Z88⟩,⟨(R u84 Z998 84),(R Z5745 u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1928,Z7021,Z1928,Z1928⟩,(R u116 Z3115 116)⟩,⟨⟨(R u7 Z335 7),Z5214,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z6130 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z7223,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3517⟩,⟨⟨Z522,(R (R Z5361 u60 60) u100 100),Z522,Z522⟩,⟨Z1392,Z6727,Z1392,Z1392⟩,⟨(R u112 (R u80 Z2490 80) 112),Z7547,(R u112 (R u80 Z2490 80) 112),(R u112 (R u80 Z2490 80) 112)⟩,(R Z4267 u100 100)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5592 u100 100),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1704 65),Z6851,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),(R Z7751 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4946,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1023,(R (R Z5784 u60 60) u117 117),Z1023,Z1023⟩,⟨Z1969,(R Z7085 u28 28),Z1969,Z1969⟩,(R u126 Z3305 126)⟩,⟨⟨(R u1 Z389 1),Z5262,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1223,Z6382,Z1223,Z1223⟩,⟨Z2177,Z7265,Z2177,Z2177⟩,Z3645⟩,⟨⟨(R u80 Z577 80),Z5394,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u84 Z1438 84),Z6756,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2556 u117 117),(R Z7594 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4454 u117 117)⟩,⟨⟨(R u112 (R u80 Z803 80) 112),Z5629,(R u112 (R u80 Z803 80) 112),(R u112 (R u80 Z803 80) 112)⟩,⟨Z1756,Z6878,Z1756,Z1756⟩,⟨(R (R Z2873 u117 117) u127 127),Z7779,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4796,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z5643 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u100 100),Z6888,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2878,Z7800,Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4956,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1054 93),(R Z5826 u60 60),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1976 u110 110),Z7102,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3321⟩,⟨⟨(R u65 Z421 65),Z5271,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1228,(R Z6410 u28 28),Z1228,Z1228⟩,⟨(R u43 Z2194 43),Z7272,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3665⟩,⟨⟨Z582,(R Z5406 u60 60),Z582,Z582⟩,⟨(R u93 Z1487 93),Z6761,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7612,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z892 84),(R (R Z5683 u100 100) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1820,Z6912,Z1820,Z1820⟩,⟨Z2928,Z7837,Z2928,Z2928⟩⟩,⟨⟨Z293,(R Z5008 u117 117),Z293,Z293⟩,⟨Z1118,Z5958,Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z7145,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3385⟩,⟨⟨Z469,(R Z5305 u60 60),Z469,Z469⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6542 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u112 Z2287 112),(R Z7354 u28 28),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3974⟩,⟨⟨(R u93 Z631 93),Z5456,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1590 93),Z6810,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2651,(R Z7693 u28 28),Z2651,Z2651⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4864 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z938 u20 20),(R Z5713 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1898,(R Z6996 u28 28),Z1898,Z1898⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z324 71),(R Z5054 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z6046,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2059,Z7185,Z2059,Z2059⟩,Z3446⟩,⟨⟨Z488,Z5347,Z488,Z488⟩,⟨Z1373,Z6690,Z1373,Z1373⟩,⟨Z2401,(R Z7523 u28 28),Z2401,Z2401⟩,(R Z4106 u117 117)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5495 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u1 Z1663 1),(R Z6839 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7736 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R (R Z4716 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4927,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5764 u117 117),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7031,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z344 7),(R Z5235 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1203 u20 20),Z6166,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2131 u107 107),Z7245,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3546⟩,⟨⟨(R Z545 u107 107),(R Z5369 u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1424,Z6739,Z1424,Z1424⟩,⟨(R u112 (R Z2501 u110 110) 112),Z7558,(R u112 (R Z2501 u110 110) 112),(R u112 (R Z2501 u110 110) 112)⟩,Z4291⟩,⟨⟨(R u71 Z749 71),(R Z5604 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1723,Z6859,Z1723,Z1723⟩,⟨(R u63 Z2827 63),(R Z7760 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4803,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),(R (R Z5648 u60 60) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6892,Z1765,Z1765⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7812,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4964 u60 60),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R Z5833 u60 60) u117 117),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z7123,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3352⟩,⟨⟨(R u65 Z428 65),(R Z5275 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1245 57),Z6434,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z7277,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,Z3691⟩,⟨⟨Z586,(R Z5412 u117 117),Z586,Z586⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z6772,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2611,Z7623,Z2611,Z2611⟩,(R (R Z4506 u60 60) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4843 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,(R (R Z5694 u100 100) u117 117),Z899,Z899⟩,⟨Z1827,(R Z6949 u28 28),Z1827,Z1827⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z297,Z5016,Z297,Z297⟩,⟨(R Z1126 u94 94),Z5982,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z7151,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3412⟩,⟨⟨Z476,(R Z5315 u100 100),Z476,Z476⟩,⟨Z1317,(R Z6558 u28 28),Z1317,Z1317⟩,⟨Z2310,Z7367,Z2310,Z2310⟩,(R Z4002 u100 100)⟩,⟨⟨(R u93 Z644 93),Z5465,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6814,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2657,Z7705,Z2657,Z2657⟩,(R Z4687 u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4879 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R Z5730 u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,Z7009,Z1919,Z1919⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z328 71),Z5200,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),Z6070,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2072,Z7208,Z2072,Z2072⟩,Z3489⟩,⟨⟨Z492,(R Z5352 u100 100),Z492,Z492⟩,⟨Z1384,Z6715,Z1384,Z1384⟩,⟨(R u112 Z2431 112),(R Z7528 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z4230⟩,⟨⟨(R u7 Z720 7),(R Z5501 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z6843 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7743 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4734⟩⟩,⟨⟨⟨Z141,(R Z4935 u60 60),Z141,Z141⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5775 u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1954,Z7046,Z1954,Z1954⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u71 Z364 71),(R Z5247 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1212,Z6214,Z1212,Z1212⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7250 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3609⟩,⟨⟨Z555,Z5377,Z555,Z555⟩,⟨(R u84 Z1428 84),Z6744,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2515 57),Z7581,(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4306 u60 60)⟩,⟨⟨(R u112 (R u80 Z794 80) 112),Z5611,(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨Z1731,Z6865,Z1731,Z1731⟩,⟨Z2837,(R Z7767 u28 28),Z2837,Z2837⟩,(R Z4780 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R Z5659 u100 100) u117 117),Z864,Z864⟩,⟨(R u43 Z1782 43),Z6896,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u116 Z2909 116),Z7820,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z267,(R Z4989 u60 60),Z267,Z267⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5855 u60 60),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),(R Z7132 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3372⟩,⟨⟨Z446,Z5289,Z446,Z446⟩,⟨(R u121 Z1271 121),Z6478,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R u43 Z2215 43) u59 59) u171 171),Z7286,(R (R (R u43 Z2215 43) u59 59) u171 171),(R (R (R u43 Z2215 43) u59 59) u171 171)⟩,Z3824⟩,⟨⟨(R u80 Z591 80),(R Z5443 u100 100),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1559,Z6799,Z1559,Z1559⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),Z7639,(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4849,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z904 84),(R Z5699 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1836,Z6967,Z1836,Z1836⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z312 7),Z5031,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1132 7),Z5998,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,Z7155,Z2036,Z2036⟩,Z3420⟩,⟨⟨Z480,Z5322,Z480,Z480⟩,⟨(R Z1337 u94 94),Z6610,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2332,(R Z7491 u28 28),Z2332,Z2332⟩,Z4030⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5470,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1637,Z6830,Z1637,Z1637⟩,⟨(R u116 Z2694 116),Z7714,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4699⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4890 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R Z5741 u60 60),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u117 117),Z7017,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u116 Z3105 116)⟩,⟨⟨(R u71 Z332 71),(R Z5206 u60 60),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),Z6102,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7217 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3501⟩,⟨⟨(R u43 Z500 43),(R Z5358 u100 100),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1389,Z6724,Z1389,Z1389⟩,⟨(R u112 (R u80 Z2487 80) 112),Z7542,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,(R Z4246 u60 60)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5587 u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1700 65),Z6848,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2812 126),(R Z7748 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4743⟩⟩,⟨⟨⟨Z163,Z4941,Z163,Z163⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5780,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1962,Z7061,Z1962,Z1962⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5255 u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u84 Z1219 84),(R Z6362 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2164,Z7258,Z2164,Z2164⟩,Z3637⟩,⟨⟨(R u80 Z573 80),Z5391,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1433,Z6753,Z1433,Z1433⟩,⟨(R u121 Z2542 121),(R Z7591 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4422 u100 100)⟩,⟨⟨(R u112 (R u80 Z799 80) 112),Z5626,(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1743,Z6874,Z1743,Z1743⟩,⟨Z2857,Z7776,Z2857,Z2857⟩,Z4786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4828,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z885 u20 20),(R (R Z5668 u100 100) u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6903,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u116 Z2916 116),Z7827,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z288,(R Z4999 u100 100),Z288,Z288⟩,⟨Z1105,(R (R Z5864 u60 60) u117 117),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z7137,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3378⟩,⟨⟨Z459,Z5300,Z459,Z459⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6514,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u43 Z2251 43),(R Z7322 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3895⟩,⟨⟨Z621,(R (R Z5450 u100 100) u117 117),Z621,Z621⟩,⟨(R Z1574 u29 29),Z6803,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u116 Z2645 116),Z7668,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4578⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4857 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R (R Z5705 u60 60) u100 100),Z909,Z909⟩,⟨Z1879,Z6988,Z1879,Z1879⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z319 71),(R Z5045 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),Z6014,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,Z7164,Z2053,Z2053⟩,Z3428⟩,⟨⟨Z484,(R Z5340 u100 100),Z484,Z484⟩,⟨Z1341,Z6638,Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u125 125),Z7508,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4058⟩,⟨⟨(R u80 Z679 80),(R Z5484 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1649 80),Z6834,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7727,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R Z4710 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4899 u60 60) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5747 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1931,Z7023,Z1931,Z1931⟩,Z3116⟩,⟨⟨(R u7 Z337 7),Z5216,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z6138,Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z7227,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3519⟩,⟨⟨Z540,Z5363,Z540,Z540⟩,⟨Z1393,Z6728,Z1393,Z1393⟩,⟨(R u112 Z2497 112),Z7548,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z4271⟩,⟨⟨(R u71 Z742 71),(R (R Z5594 u100 100) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1706,Z6852,Z1706,Z1706⟩,⟨(R u126 Z2818 126),(R Z7753 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4748⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4947,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1044 u29 29),(R Z5786 u60 60),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1971 u110 110),Z7088,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R u1 Z392 1),Z5263,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1224,Z6386,Z1224,Z1224⟩,⟨(R Z2183 u110 110),Z7267,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3649⟩,⟨⟨(R u80 Z578 80),(R Z5395 u60 60),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u84 Z1440 84),Z6757,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2560,(R Z7596 u28 28),Z2560,Z2560⟩,(R Z4462 u60 60)⟩,⟨⟨(R u112 (R u80 Z804 80) 112),(R Z5630 u60 60),(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1757,Z6880,Z1757,Z1757⟩,⟨(R Z2874 u117 117),Z7787,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28824 ok28824)
