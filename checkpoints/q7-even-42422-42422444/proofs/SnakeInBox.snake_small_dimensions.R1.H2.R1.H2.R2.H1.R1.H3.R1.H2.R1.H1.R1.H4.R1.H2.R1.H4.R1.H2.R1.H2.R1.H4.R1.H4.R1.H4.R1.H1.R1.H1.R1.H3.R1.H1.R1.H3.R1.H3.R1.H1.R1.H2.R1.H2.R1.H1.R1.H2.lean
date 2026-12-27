import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s36377 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 7379508363183486566428) (lf 2617548835) (lf 2617548835)) (node (lf 864796144299262110) (lf 8486484175180238897236) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332622835744) (lf 828747003226963980) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 352267) (lf 1035913683047514123) (lf 352267) (lf 352267)) (node (lf 1515685) (lf 8412670155297269645356) (lf 1515685) (lf 1515685)) (node (lf 1630279) (lf 16443179028) (lf 1630279) (lf 1630279)) (node (lf 16711983305) (lf 107758045659156) (lf 16711983305) (lf 16711983305))) (node (node (lf 1543675923) (lf 1116998269764829248) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 8265006136212335362102) (lf 62125695672337) (lf 62125695672337)) (node (lf 5436465223) (lf 1103486374122078256) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 7305703374689027883040) (lf 974931) (lf 974931))) (node (node (lf 15944730714125) (lf 900819991233364022) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642742935) (lf 7527172407557188288576) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728707) (lf 6125039683181291503624) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 7674701312056231444522) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 3342681) (lf 1204359) (lf 1204359)) (node (lf 55528357404707) (lf 7822320292945868685340) (lf 55528357404707) (lf 55528357404707)) (node (lf 141300197630113) (lf 9150593986731289870426) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504023779) (lf 828755799320117260) (lf 15504023779) (lf 15504023779))) (node (node (lf 918828891648401540) (lf 1116987273641295879) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816082649251) (lf 7822239241346715402292) (lf 102816082649251) (lf 102816082649251)) (node (lf 40136939708425) (lf 1103478676064174106) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859755) (lf 882806692101259286) (lf 1859755) (lf 1859755))) (node (node (lf 46732801122309) (lf 1008922873824018516) (lf 46732801122309) (lf 46732801122309)) (node (lf 132504104607917) (lf 8265096208204882935862) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 1103490773510832196) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 8191237162221244547104) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 6375612447) (lf 1080966175351767098) (lf 6375612447) (lf 6375612447)) (node (lf 16711622839) (lf 9150539929242110165056) (lf 16711622839) (lf 16711622839)) (node (lf 14967005383) (lf 8191102041038283653128) (lf 14967005383) (lf 14967005383)) (node (lf 3211535) (lf 882802289893998640) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 123154362793995) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 8855446047466539712540) (lf 15369412773) (lf 15369412773)) (node (lf 14161600707) (lf 1103458883646619656) (lf 14161600707) (lf 14161600707)) (node (lf 15906676933) (lf 855760900920426508) (lf 15906676933) (lf 15906676933))) (node (node (lf 1433745) (lf 900819990092513334) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 8043681235024925491252) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 1103503965234642976) (lf 14027399365) (lf 14027399365)) (node (lf 7449927759) (lf 7231862351899992031258) (lf 7449927759) (lf 7449927759))) (node (node (lf 6715326495144419672198) (lf 1035953265466703883) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 9150611981338590085174) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573325) (lf 828739306377019400) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577781943) (lf 101166076330020) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966841503) (lf 1117002668952191048) (lf 14966841503) (lf 14966841503)) (node (lf 34088820228122) (lf 8486421118188385828936) (lf 34088820228122) (lf 34088820228122)) (node (lf 66526963769417) (lf 8781505937789120135176) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162395) (lf 936857586492899398) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1368199) (lf 125354527219812) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 9150422824656682041388) (lf 12282355879) (lf 12282355879)) (node (lf 97926681115943860034904068) (lf 1103466580496564236) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407143526567) (lf 882793492458504212) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 5435957257) (lf 1116994970222804999) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 8412724202890844700724) (lf 7449468967) (lf 7449468967)) (node (lf 43985633050636) (lf 1103486373450989606) (lf 43985633050636) (lf 43985633050636)) (node (lf 7583957040) (lf 7674701303260138422298) (lf 7583957040) (lf 7583957040))) (node (node (lf 85232590957989897410068490) (lf 954857689203769388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 134152768102564) (lf 9150485882748046737466) (lf 134152768102564) (lf 134152768102564)) (node (lf 8265082710607389065360) (lf 7231799291609604079624) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7919616062) (lf 101166210547750) (lf 7919616062) (lf 7919616062))) (node (node (lf 106113677893785) (lf 1026943870544150624) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592311) (lf 8855464086054305038408) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 747674506507747340) (lf 6510338127) (lf 6510338127)) (node (lf 3326247) (lf 8781587032269226901566) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 6863008536317934354460) (lf 11208532131) (lf 11208532131)) (node (lf 35738356162593) (lf 8486511196778003169364) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 7674539165976971395084) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000833945388945089052676) (lf 810742494416699403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450121) (lf 8265123224305089069100) (lf 1450121) (lf 1450121)) (node (lf 12027736542807803314182) (lf 134704133701652) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2040049) (lf 114355115524116) (lf 2040049) (lf 2040049))) (node (node (lf 1812127763) (lf 1026930675263766600) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 7822320307239519846454) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449731143) (lf 134701986283568) (lf 7449731143) (lf 7449731143)) (node (lf 679987) (lf 882806692772347936) (lf 679987) (lf 679987))) (node (node (lf 15944663597068) (lf 1026920780799967286) (lf 15944663597068) (lf 15944663597068)) (node (lf 9076653869361651925142) (lf 8486403099391829803072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48933972369477) (lf 7305631303900850290696) (lf 48933972369477) (lf 48933972369477)) (node (lf 3211529) (lf 855785096081817648) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 10773132750418740527108) (lf 9150485866255372320796) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231053472) (lf 9150621008329054142554) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1892579) (lf 8191120057635816423436) (lf 1892579) (lf 1892579))) (node (node (lf 139271) (lf 918833285130780683) (lf 139271) (lf 139271)) (node (lf 837765199746654370) (lf 7379535397975390371892) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 48933703852101) (lf 1103496268250480666) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941709) (lf 7305793441184017317910) (lf 1941709) (lf 1941709))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 9150539923744552026166) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192783) (lf 1103512763743715396) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007221) (lf 999887084515426336) (lf 2007221) (lf 2007221))) (node (node (lf 4228112407) (lf 981890282084319296) (lf 4228112407) (lf 4228112407)) (node (lf 12416622745) (lf 8855419045659984740416) (lf 12416622745) (lf 12416622745)) (node (lf 14966907031) (lf 7674638242969750470664) (lf 14966907031) (lf 14966907031)) (node (lf 3326223) (lf 999895880608448560) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 98966248153140) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 9150620974244193681436) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 1103469878763061256) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 7674737324360576057356) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695879) (lf 1035927978913873974) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907620) (lf 9150485879449511854132) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 936859236700815496) (lf 1103478676735262756) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194319) (lf 828755800259641370) (lf 16175194319) (lf 16175194319))) (node (node (lf 101715631349897) (lf 1080990361923141643) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550824099) (lf 7379562422871689527354) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353743) (lf 693629111150739464) (lf 132506252353743) (lf 132506252353743)) (node (lf 991350) (lf 7305766427282834440228) (lf 991350) (lf 991350))) (node (node (lf 53330676293661) (lf 1080976070956417100) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911211163) (lf 8486457146985404858440) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 8781532959386884407304) (lf 1794139) (lf 1794139)) (node (lf 3326235) (lf 999913478834339920) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9740205138888510980100) (lf 131951596797963) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 8855301941074556616748) (lf 11879637157) (lf 11879637157)) (node (lf 112713432342661) (lf 134702523580428) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175128805) (lf 747687700647411732) (lf 16175128805) (lf 16175128805))) (node (node (lf 9731940489) (lf 918839882200645643) (lf 9731940489) (lf 9731940489)) (node (lf 12819243183) (lf 9150611980239078457396) (lf 12819243183) (lf 12819243183)) (node (lf 14027432133) (lf 134701315194918) (lf 14027432133) (lf 14027432133)) (node (lf 16175194321) (lf 891797394520850458) (lf 16175194321) (lf 16175194321))) (node (node (lf 102814874558611) (lf 1116987275789402156) (lf 102814874558611) (lf 102814874558611)) (node (lf 65424633159703) (lf 8486457139288823463994) (lf 65424633159703) (lf 65424633159703)) (node (lf 8855446076609772716176) (lf 8191029983444245594120) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17249018049) (lf 855775194571587622) (lf 17249018049) (lf 17249018049))) (node (node (lf 123708011454621) (lf 1035953268822163556) (lf 123708011454621) (lf 123708011454621)) (node (lf 4228309039) (lf 9150666034429723279432) (lf 4228309039) (lf 4228309039)) (node (lf 15101321423) (lf 855760899175251980) (lf 15101321423) (lf 15101321423)) (node (lf 3309867) (lf 891820484265033796) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 4362469408) (lf 8855464092651374805076) (lf 4362469408) (lf 4362469408)) (node (lf 123709957996704) (lf 7231844329804901122060) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 112710479126669) (lf 900814488306286599) (lf 112710479126669) (lf 112710479126669)) (node (lf 90067113590792198824411146) (lf 9150566939844758159404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893181639) (lf 1103489670912180246) (lf 13893181639) (lf 13893181639)) (node (lf 1958125) (lf 7305631311597431685142) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 1117002666804314119) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 8855337975369133785142) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966989007) (lf 134704134553680) (lf 14966989007) (lf 14966989007)) (node (lf 2007251) (lf 999900283084193824) (lf 2007251) (lf 2007251))) (node (node (lf 10738704538) (lf 864793393237590074) (lf 10738704538) (lf 10738704538)) (node (lf 106115288719541) (lf 8043699256020504772672) (lf 106115288719541) (lf 106115288719541)) (node (lf 48384216547396) (lf 7305649318299359805448) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326217) (lf 101166881636400) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 8855392004271011168284) (lf 11611185315) (lf 11611185315)) (node (lf 5570601027) (lf 9150612004428334268512) (lf 5570601027) (lf 5570601027)) (node (lf 1859747) (lf 8191147079233580695564) (lf 1859747) (lf 1859747))) (node (node (lf 385035) (lf 1008905279020367883) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 7379562419573154644020) (lf 24741897609229) (lf 24741897609229)) (node (lf 396360752573235268) (lf 1103473178908606496) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 16175177901) (lf 8191246163922941165590) (lf 16175177901) (lf 16175177901))) (node (node (lf 1252030384766599174) (lf 1080983764853276683) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 3691421747) (lf 8855419040162426601526) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 1103503968455868496) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147447) (lf 7305676355290286866468) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805829783) (lf 1080969473886650432) (lf 10805829783) (lf 10805829783)) (node (lf 16711688377) (lf 8855446067257749012544) (lf 16711688377) (lf 16711688377)) (node (lf 122059885166742) (lf 891813890416492552) (lf 122059885166742) (lf 122059885166742)) (node (lf 3277077) (lf 104465953390654) (lf 3277077) (lf 3277077)))) (node (node (node (lf 882795696314450053) (lf 105563317338123) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 10846928735012479320070) (lf 8043591158634331406380) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042021443) (lf 134702523547656) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911075) (lf 8191291194421656813580) (lf 16040911075) (lf 16040911075))) (node (node (lf 927837191354318982) (lf 1116992771199516683) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1433647) (lf 8265096207105371308084) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 1103490771363348516) (lf 1794253) (lf 1794253)) (node (lf 16040911023) (lf 765696604954247194) (lf 16040911023) (lf 16040911023))) (node (node (lf 101165338640520) (lf 1117024657037197323) (lf 101165338640520) (lf 101165338640520)) (node (lf 29140480991253) (lf 8412580091001303466042) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 882780298318872584) (lf 132506252353741) (lf 132506252353741)) (node (lf 1153058410315284664) (lf 936838888352776228) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 87046201075363972919820304) (lf 1026937273474383956) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 104466155389082) (lf 8486484168583169130568) (lf 104466155389082) (lf 104466155389082)) (node (lf 6107578394) (lf 936823495189987336) (lf 6107578394) (lf 6107578394)) (node (lf 3277089) (lf 7305793463174249873470) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10268778629) (lf 774704900767711243) (lf 10268778629) (lf 10268778629)) (node (lf 11879637129) (lf 8265042159511796252716) (lf 11879637129) (lf 11879637129)) (node (lf 125907840311429) (lf 1103496267310956556) (lf 125907840311429) (lf 125907840311429)) (node (lf 16712081639) (lf 91265370996756) (lf 16712081639) (lf 16712081639))) (node (node (lf 10805715081) (lf 981890277923356683) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 7379535399074901999670) (lf 16040452267) (lf 16040452267)) (node (lf 13758931085) (lf 1103486373719425066) (lf 13758931085) (lf 13758931085)) (node (lf 132507191877809) (lf 7305649331493499338784) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 120409073868947) (lf 954862087250280500) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957927) (lf 8855419042361449857082) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933395) (lf 828747002958528520) (lf 5704933395) (lf 5704933395)) (node (lf 1157561459784024256) (lf 891803991590617126) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 123708011454609) (lf 1117024659184746608) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691405471) (lf 8855419052257054507084) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008928926708908190) (lf 76971719688204) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260721) (lf 999906875724726340) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 1106053) (lf 1106053)) (node (lf 15235113123) (lf 8043645193033766928412) (lf 15235113123) (lf 15235113123)) (node (lf 141300197744817) (lf 9150666041026793046100) (lf 141300197744817) (lf 141300197744817)) (node (lf 1859683) (lf 828753600296828940) (lf 1859683) (lf 1859683))) (node (node (lf 112711552835717) (lf 1008900880973791243) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816082665643) (lf 9150611975841031946284) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486430125394151096454) (lf 1103469879971020826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941675) (lf 7305658333195195957270) (lf 1941675) (lf 1941675))) (node (node (lf 29139004465171) (lf 1035940071326973963) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460909) (lf 8412634131997808754742) (lf 12953460909) (lf 12953460909)) (node (lf 1958095) (lf 1103489673596534846) (lf 1958095) (lf 1958095)) (node (lf 2023603) (lf 8191210140623480274976) (lf 2023603) (lf 2023603))) (node (node (lf 1302559) (lf 981886983549435962) (lf 1302559) (lf 1302559)) (node (lf 12953526455) (lf 8265096213702441074752) (lf 12953526455) (lf 12953526455)) (node (lf 134154714497220) (lf 7231871349203642138632) (lf 134154714497220) (lf 134154714497220)) (node (lf 3260685) (lf 7305766433879904206896) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 8855419025868775440412) (lf 12148121765) (lf 12148121765)) (node (lf 1614019) (lf 8855473108646722584676) (lf 1614019) (lf 1614019)) (node (lf 6778798116) (lf 101164465717260) (lf 6778798116) (lf 6778798116))) (node (node (lf 647215) (lf 1116991672695062580) (lf 647215) (lf 647215)) (node (lf 24741830492172) (lf 8855301945472603127860) (lf 24741830492172) (lf 24741830492172)) (node (lf 110514274869385) (lf 1103489671583268896) (lf 110514274869385) (lf 110514274869385)) (node (lf 1957999) (lf 6272613645666841002010) (lf 1957999) (lf 1957999))) (node (node (lf 10671562903) (lf 1035951066443415563) (lf 10671562903) (lf 10671562903)) (node (lf 3959873587) (lf 8855446061760190873654) (lf 3959873587) (lf 3959873587)) (node (lf 101553310987325458780586000) (lf 630578715964833800) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130791) (lf 855785095276511268) (lf 16712130791) (lf 16712130791))) (node (node (lf 12819095707) (lf 1008916277895102536) (lf 12819095707) (lf 12819095707)) (node (lf 1531963) (lf 9150611986836148224064) (lf 1531963) (lf 1531963)) (node (lf 1108007568218308758) (lf 7305766411889671651336) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227927) (lf 936856486981271620) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 116558433779723) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 7379517379178834346028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 1103496267042521096) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 882790193923571732) (lf 16040911047) (lf 16040911047))) (node (node (lf 3288473613) (lf 981886979388424203) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 8412697181293080428596) (lf 7449485359) (lf 7449485359)) (node (lf 119860593524930) (lf 1103512761596231716) (lf 119860593524930) (lf 119860593524930)) (node (lf 7584202832) (lf 7674638252865355120666) (lf 7584202832) (lf 7584202832))) (node (node (lf 50031738724379) (lf 1035913686403563548) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557064724) (lf 8265042167208377647162) (lf 3557064724) (lf 3557064724)) (node (lf 123709085524113) (lf 999873890375335944) (lf 123709085524113) (lf 123709085524113)) (node (lf 17181868268) (lf 855785095410728998) (lf 17181868268) (lf 17181868268))) (node (node (lf 106113677910169) (lf 1008926173499752538) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356244535) (lf 8486511190180933402696) (lf 35738356244535) (lf 35738356244535)) (node (lf 14698569883) (lf 675616911396077580) (lf 14698569883) (lf 14698569883)) (node (lf 3211559) (lf 7674737351848366751806) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13490135177) (lf 918820090991050763) (lf 13490135177) (lf 13490135177)) (node (lf 12416589989) (lf 9150485875051465343020) (lf 12416589989) (lf 12416589989)) (node (lf 8412634141899923931268) (lf 134700912082964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892553) (lf 12348751892) (lf 1892553) (lf 1892553))) (node (node (lf 14027071633) (lf 1035933476472012864) (lf 14027071633) (lf 14027071633)) (node (lf 1450033) (lf 9150422830154240180278) (lf 1450033) (lf 1450033)) (node (lf 130306155323533) (lf 134701583630378) (lf 130306155323533) (lf 130306155323533)) (node (lf 16174948529) (lf 828755800662294560) (lf 16174948529) (lf 16174948529))) (node (node (lf 981886983952621714) (lf 1080962876816883764) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 101717107859607) (lf 9150593969139103825978) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698586323) (lf 7674539163777948139528) (lf 14698586323) (lf 14698586323)) (node (lf 3227907) (lf 891813892698193962) (lf 3227907) (lf 3227907))) (node (node (lf 8265006124671624773776) (lf 8043555121041219354652) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 105015911309471) (lf 9150611993433217990732) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332689952801) (lf 675616915825278988) (lf 53332689952801) (lf 53332689952801)) (node (lf 3350935) (lf 1071971067906162768) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 8043591149838238384156) (lf 2885984291) (lf 2885984291)) (node (lf 864796144030826654) (lf 8855419056655101018196) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 436900846807679008) (lf 7010456379322219577356) (lf 436900846807679008) (lf 436900846807679008))) (node (node (lf 1155085) (lf 1080949679992307723) (lf 1155085) (lf 1155085)) (node (lf 1351817) (lf 8486457131592242069548) (lf 1351817) (lf 1351817)) (node (lf 56630151028807) (lf 134702925594644) (lf 56630151028807) (lf 56630151028807)) (node (lf 2040037) (lf 936857579513495572) (lf 2040037) (lf 2040037))) (node (node (lf 1812111379) (lf 1116998268757737483) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 8412580088802280210486) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376005711) (lf 1103489672657010736) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 7674638256163890004000) (lf 974899) (lf 974899))) (node (node (lf 18143888187405) (lf 954863186761908278) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802505322647) (lf 7822320312737077985344) (lf 135802505322647) (lf 135802505322647)) (node (lf 1728659) (lf 828750301493461000) (lf 1728659) (lf 1728659)) (node (lf 3326211) (lf 8191210146121038413866) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335431) (lf 3162463) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 8265042150715703230492) (lf 55528894275619) (lf 55528894275619)) (node (lf 869299194036617376) (lf 8486529214475047567450) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876195) (lf 7010528436916257636364) (lf 1876195) (lf 1876195))) (node (node (lf 918828892453732493) (lf 1116987273641295883) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11745452195) (lf 8043600170231632674868) (lf 11745452195) (lf 11745452195)) (node (lf 48933703852103) (lf 134702523695130) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857723248810) (lf 891813891356016662) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 10182836931262867980292) (lf 1035944469373550603) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833297) (lf 8412670160794827784246) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750412365) (lf 1103496271069052996) (lf 53331750412365) (lf 53331750412365)) (node (lf 2040053) (lf 7674737335355692335136) (lf 2040053) (lf 2040053))) (node (node (lf 2080595991) (lf 1116994972370796602) (lf 2080595991) (lf 2080595991)) (node (lf 136901614297241) (lf 8265123235300205346880) (lf 136901614297241) (lf 136901614297241)) (node (lf 14967005335) (lf 7305676339897124077576) (lf 14967005335) (lf 14967005335)) (node (lf 3244303) (lf 7674737344151785357360) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 85772108619804) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 9150593952646429409308) (lf 15369281669) (lf 15369281669)) (node (lf 15235342531) (lf 134699301371912) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 8191210129628363997196) (lf 15369543845) (lf 15369543845))) (node (node (lf 1695889) (lf 981884780365135883) (lf 1695889) (lf 1695889)) (node (lf 130303739125901) (lf 8265042163909842763828) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 1103512761327796256) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927727) (lf 7305649328194964455450) (lf 7449927727) (lf 7449927727))) (node (node (lf 88520954929289) (lf 1080989262411497483) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550856883) (lf 8855473083357955145782) (lf 12550856883) (lf 12550856883)) (node (lf 132505178595533) (lf 7231754255613330292744) (lf 132505178595533) (lf 132505178595533)) (node (lf 2023607) (lf 999900283352629284) (lf 2023607) (lf 2023607))) (node (node (lf 1318945) (lf 954875281389813836) (lf 1318945) (lf 1318945)) (node (lf 32438948806682) (lf 9150503904843137646664) (lf 32438948806682) (lf 32438948806682)) (node (lf 1549291054346960968) (lf 7305793433487435923464) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3195163) (lf 108863999901766) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1630343) (lf 126454038847590) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 7379562415175108132908) (lf 15503581351) (lf 15503581351)) (node (lf 125907840311491) (lf 1103469879031496716) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941351) (lf 891800691847462932) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 1116994970222805003) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 8486511179185817124916) (lf 7449600047) (lf 7449600047)) (node (lf 5369339916) (lf 1103489671985922086) (lf 5369339916) (lf 5369339916)) (node (lf 16175194349) (lf 7305793443383040573466) (lf 16175194349) (lf 16175194349))) (node (node (lf 87421711769747) (lf 981879286968041516) (lf 87421711769747) (lf 87421711769747)) (node (lf 1499191) (lf 9150503897146556252218) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 7305586267904576503816) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7382745150) (lf 999900283486847014) (lf 7382745150) (lf 7382745150))) (node (node (lf 123705863938201) (lf 1035951069798908000) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592303) (lf 9150611991234194735176) (lf 4362592303) (lf 4362592303)) (node (lf 12913153249393756454942) (lf 765688905285664780) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 999903577189843006) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 155659) (lf 155659)) (node (lf 11476967587) (lf 7084369465202851627036) (lf 11476967587) (lf 11476967587)) (node (lf 4362584112) (lf 8855446078252865290324) (lf 4362584112) (lf 4362584112)) (node (lf 141302345490593) (lf 693631314334793740) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 81000834017446539126980612) (lf 819749693805658123) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515657) (lf 8412697176895033917484) (lf 1515657) (lf 1515657)) (node (lf 12027736546106405347334) (lf 134706147213332) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1974473) (lf 999913472794427412) (lf 1974473) (lf 1974473))) (node (node (lf 5570224147) (lf 1035937874518523976) (lf 5570224147) (lf 5570224147)) (node (lf 11216124835161333661712) (lf 8265042165009354391606) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449862223) (lf 1103512762401538096) (lf 7449862223) (lf 7449862223)) (node (lf 64877763379250) (lf 891813892027105312) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 17594132365324) (lf 1035927980054724662) (lf 17594132365324) (lf 17594132365324)) (node (lf 9076626847213796245654) (lf 8855337980866691924032) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972369429) (lf 720650713075810312) (lf 48933972369429) (lf 48933972369429)) (node (lf 3227913) (lf 882806693846089776) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 10773348927599370608674) (lf 9150503880653881835548) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027619828400288) (lf 9150666044325327929434) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15504007363) (lf 828759097855049740) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 954862086109429812) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 8043618184630142189620) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 1103503964831989786) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941677) (lf 882787996242837526) (lf 1941677) (lf 1941677))) (node (node (lf 30238650327059) (lf 1117009263874179083) (lf 30238650327059) (lf 30238650327059)) (node (lf 132504104607889) (lf 8265123229802647207990) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750395977) (lf 1103496271203270726) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 1071944679627096096) (lf 2023543) (lf 2023543))) (node (node (lf 6375596055) (lf 1008911879848591424) (lf 6375596055) (lf 6375596055)) (node (lf 16711622837) (lf 9150566950839874437184) (lf 16711622837) (lf 16711622837)) (node (lf 16577716375) (lf 792708307113869320) (lf 16577716375) (lf 16577716375)) (node (lf 3178773) (lf 882809992917844030) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 100065759780918) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 9150666010240467468316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734143692867) (lf 1103472077786349576) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 891789697939456012) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433759) (lf 1080963975187660854) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907596) (lf 8265060178308352278580) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695949) (lf 134702523777060) (lf 1695949) (lf 1695949)) (node (lf 16175194287) (lf 7010528444612839030810) (lf 16175194287) (lf 16175194287))) (node (node (lf 828750302635278472) (lf 1117019160485757030) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550824083) (lf 7822284280641524072506) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 720650709317615624) (lf 123709085556937) (lf 123709085556937)) (node (lf 991320) (lf 855774095059959844) (lf 991320) (lf 991320))) (node (node (lf 53330676293649) (lf 1117004867975446604) (lf 53330676293649) (lf 53330676293649)) (node (lf 102816351084699) (lf 8855392028460266979400) (lf 102816351084699) (lf 102816351084699)) (node (lf 6308978770) (lf 7674737322161552801800) (lf 6308978770) (lf 6308978770)) (node (lf 3178785) (lf 1071971072872398928) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205138888510980100) (lf 136349643374599) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 9150449846254446313516) (lf 12416508069) (lf 12416508069)) (node (lf 117111478853765) (lf 1103486371706159116) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711999717) (lf 792723697592205332) (lf 16711999717) (lf 16711999717))) (node (node (lf 10805715085) (lf 954868683179196480) (lf 10805715085) (lf 10805715085)) (node (lf 16040468655) (lf 8855473082258443518004) (lf 16040468655) (lf 16040468655)) (node (lf 15906513101) (lf 1103503965637296166) (lf 15906513101) (lf 15906513101)) (node (lf 16175194289) (lf 936833390794637338) (lf 16175194289) (lf 16175194289))) (node (node (lf 120407060603027) (lf 819754098428919860) (lf 120407060603027) (lf 120407060603027)) (node (lf 531458844581576742) (lf 8855392020763685584954) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1728595) (lf 5903651732698609958920) (lf 1728595) (lf 1728595)) (node (lf 17248952545) (lf 7305793449980110340134) (lf 17248952545) (lf 17248952545))) (node (node (lf 106113677861009) (lf 1080989265095950436) (lf 106113677861009) (lf 106113677861009)) (node (lf 96111964126363120197550110) (lf 8043735291414593568844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101321375) (lf 882782497342128140) (lf 15101321375) (lf 15101321375)) (node (lf 3178801) (lf 8191246189211708604484) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 12013854883) (lf 7084387479601361141788) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389105) (lf 9150611997831264501844) (lf 106115691389105) (lf 106115691389105)) (node (lf 140752589668512) (lf 7305631306099873546252) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 112711552868493) (lf 918828887084204043) (lf 112711552868493) (lf 112711552868493)) (node (lf 10994466657705893576714) (lf 8486511174787770613804) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15503794375) (lf 1103490770423824406) (lf 15503794375) (lf 15503794375)) (node (lf 16040960171) (lf 7305649325995941199894) (lf 16040960171) (lf 16040960171))) (node (node (lf 12013756563) (lf 1117002667811340360) (lf 12013756563) (lf 12013756563)) (node (lf 12953460911) (lf 9150485880549023481910) (lf 12953460911) (lf 12953460911)) (node (lf 16040730831) (lf 16443179096) (lf 16040730831) (lf 16040730831)) (node (lf 2007219) (lf 7305766425083811184672) (lf 2007219) (lf 2007219))) (node (node (lf 87971467575436) (lf 900822190256619578) (lf 87971467575436) (lf 87971467575436)) (node (lf 12416639157) (lf 8412634137495366893632) (lf 12416639157) (lf 12416639157)) (node (lf 48384216547348) (lf 7674584199774221926408) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178765) (lf 999900284157935664) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 12148056227) (lf 9150539909450900865052) (lf 12148056227) (lf 12148056227)) (node (lf 5570617411) (lf 8855473106447699329120) (lf 5570617411) (lf 5570617411)) (node (lf 1876069) (lf 855785093665898508) (lf 1876069) (lf 1876069))) (node (node (lf 647179) (lf 1035926877187244043) (lf 647179) (lf 647179)) (node (lf 26941055082509) (lf 7822284277342989189172) (lf 26941055082509) (lf 26941055082509)) (node (lf 396360752573218824) (lf 1103478676466827296) (lf 396360752573218824) (lf 396360752573218824)) (node (lf 15906676941) (lf 936831191771381782) (lf 15906676941) (lf 15906676941))) (node (node (lf 1252030385236402182) (lf 1117012562409111563) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 3959857203) (lf 9150566945342316298294) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192777) (lf 1103512764549021776) (lf 62128917192777) (lf 62128917192777)) (node (lf 974951) (lf 765702102512386084) (lf 974951) (lf 974951))) (node (node (lf 12819112095) (lf 1116998270905679936) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184537) (lf 9150593972437638709312) (lf 136902151184537) (lf 136902151184537)) (node (lf 135254830104726) (lf 936849886690279432) (lf 135254830104726) (lf 135254830104726)) (node (lf 3326229) (lf 999903583229689918) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 109961364430920) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 8264952087519248678956) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734412161093) (lf 1103486371437723656) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007367) (lf 8781587004781436207116) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187857) (lf 864793387331960843) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 8486457135990288580660) (lf 3288719403) (lf 3288719403)) (node (lf 1695939) (lf 1103496268921569316) (lf 1695939) (lf 1695939)) (node (lf 1080995317645164718) (lf 8191120065332397817882) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 828750302635278472) (lf 900805697582202908) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 3557179428) (lf 8855301948771138011194) (lf 3557179428) (lf 3557179428)) (node (lf 123709085556881) (lf 891787497707831304) (lf 123709085556881) (lf 123709085556881)) (node (lf 2105589) (lf 828755801064947750) (lf 2105589) (lf 2105589))) (node (node (lf 10625756967207516225552) (lf 1035944472729141332) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 102816283967642) (lf 8855419050058031251528) (lf 102816283967642) (lf 102816283967642)) (node (lf 14967070931) (lf 999873890375893000) (lf 14967070931) (lf 14967070931)) (node (lf 3326241) (lf 7674728344649111994430) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10268844169) (lf 837755296490422283) (lf 10268844169) (lf 10268844169)) (node (lf 1450151) (lf 8412616112101741101100) (lf 1450151) (lf 1450151)) (node (lf 125908377182341) (lf 134699570364428) (lf 125908377182341) (lf 125908377182341)) (node (lf 1974503) (lf 104465953177620) (lf 1974503) (lf 1974503))) (node (node (lf 11879456905) (lf 1008911876090232839) (lf 11879456905) (lf 11879456905)) (node (lf 12819226791) (lf 7822257256844736544822) (lf 12819226791) (lf 12819226791)) (node (lf 15906480269) (lf 1103489672254357546) (lf 15906480269) (lf 15906480269)) (node (lf 16175177937) (lf 828753601639006240) (lf 16175177937) (lf 16175177937))) (node (node (lf 837756402579759250) (lf 1008905282778824756) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105015777091751) (lf 9150566947541339553850) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586627) (lf 7010456377123196321800) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 936839987864404006) (lf 3162371) (lf 3162371))) (node (node (lf 7084274890716363292816) (lf 6641602571436743295004) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691372719) (lf 9150566957436944203852) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 999876089398591500) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 936857580050448454) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 8265006121918684200988) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 141300197744801) (lf 8412724223781565628506) (lf 141300197744801) (lf 141300197744801)) (node (lf 6913040483) (lf 7305658327697637818380) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552966797) (lf 1026915279751708683) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745468587) (lf 9150620983040286703660) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 1103472078994309146) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 747680007421476886) (lf 1958115) (lf 1958115))) (node (node (lf 46732801122323) (lf 1080976068271767563) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 8486421108292781178934) (lf 11879686289) (lf 11879686289)) (node (lf 14966972615) (lf 1103490773108179006) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 7305793446681575456800) (lf 1859795) (lf 1859795))) (node (node (lf 2214846491) (lf 1008908581313708090) (lf 2214846491) (lf 2214846491)) (node (lf 106115288719513) (lf 8412670166292385923136) (lf 106115288719513) (lf 106115288719513)) (node (lf 16376307922) (lf 7305658325498614562824) (lf 16376307922) (lf 16376307922)) (node (lf 3293453) (lf 855780692129726512) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 10201653259) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 9150566931048665137180) (lf 11611185285) (lf 11611185285)) (node (lf 14161584323) (lf 9150621013826612281444) (lf 14161584323) (lf 14161584323)) (node (lf 55531914428452) (lf 999900281742016524) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 81605370723245044590002182) (lf 1116991671687872523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299260428) (lf 9150449850652492824628) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027399367) (lf 1103490771094913056) (lf 14027399367) (lf 14027399367)) (node (lf 7584211047) (lf 7231844337501482516506) (lf 7584211047) (lf 7584211047))) (node (node (lf 12282175639) (lf 1080987063388209163) (lf 12282175639) (lf 12282175639)) (node (lf 12282405043) (lf 9150593966940080570422) (lf 12282405043) (lf 12282405043)) (node (lf 101553901283135817486237712) (lf 5682227753418909384712) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2040055) (lf 882806693040783396) (lf 2040055) (lf 2040055))) (node (node (lf 14966579355) (lf 1026930676404617288) (lf 14966579355) (lf 14966579355)) (node (lf 34638576050203) (lf 8855473088855513284672) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 7674701293364533772296) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277079) (lf 107764488273988) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 119856969080922) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 7822239236948668891180) (lf 11745419427) (lf 11745419427)) (node (lf 97926090784102505085681668) (lf 134699301928968) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911015) (lf 891797393312530452) (lf 16040911015) (lf 16040911015))) (node (node (lf 5435957261) (lf 1035930177937129530) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 8486484157588052852788) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 1103475378334548006) (lf 1679437) (lf 1679437)) (node (lf 7584202800) (lf 8191147086930162090010) (lf 7584202800) (lf 7584202800))) (node (node (lf 85231410240267290920763402) (lf 1080949682677350428) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098979476296319140) (lf 8412616119798322495546) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 132505178546321) (lf 1071931485487005704) (lf 132505178546321) (lf 132505178546321)) (node (lf 7449862207) (lf 882806693175001126) (lf 7449862207) (lf 7449862207))) (node (node (lf 123705863954585) (lf 1026940572009267290) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592315) (lf 8855446071655795523656) (lf 4362592315) (lf 4362592315)) (node (lf 122060489244826) (lf 693631310173995020) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227943) (lf 891817185730150462) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7379382255801213173892) (lf 981870486713761803) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879620745) (lf 9150503889449974857772) (lf 11879620745) (lf 11879620745)) (node (lf 8412670170696942895236) (lf 134701180551188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712081637) (lf 122058139484180) (lf 16712081637) (lf 16712081637))) (node (node (lf 14027202705) (lf 1035933474257109003) (lf 14027202705) (lf 14027202705)) (node (lf 35737416622125) (lf 7379562420672666271798) (lf 35737416622125) (lf 35737416622125)) (node (lf 130305886822541) (lf 1103503965905731626) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303419117745) (lf 7010528447911373914144) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1286173) (lf 1116991673835913268) (lf 1286173) (lf 1286173)) (node (lf 105015642841255) (lf 9150611983537613340730) (lf 105015642841255) (lf 105015642841255)) (node (lf 14295916739) (lf 693629115311538184) (lf 14295916739) (lf 14295916739)) (node (lf 3252619) (lf 936849888971980842) (lf 3252619) (lf 3252619))) (node (node (lf 8265006124671624741008) (lf 8412490002516081475612) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7084410014100092207262) (lf 9150621000632472748108) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 53332287299617) (lf 5903651734897633214476) (lf 53332287299617) (lf 53332287299617)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 3422855203) (lf 8486313007608072929308) (lf 3422855203) (lf 3422855203)) (node (lf 860289795624386718) (lf 9150566961834990714964) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 53332220182560) (lf 7231817308207136849932) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 42334217805837) (lf 1116978478555529244) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589961) (lf 8855392013067104190508) (lf 12416589961) (lf 12416589961)) (node (lf 12027628456416746422278) (lf 134703328296980) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1876169) (lf 108857557303316) (lf 1876169) (lf 1876169))) (node (node (lf 3422724115) (lf 918844280247222283) (lf 3422724115) (lf 3422724115)) (node (lf 11215908654132681342992) (lf 8855301946572114755638) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747535) (lf 1103490772168654896) (lf 7449747535) (lf 7449747535)) (node (lf 811091) (lf 792721501253402656) (lf 811091) (lf 811091))) (node (node (lf 17594132414484) (lf 981884784526180406) (lf 17594132414484) (lf 17594132414484)) (node (lf 7010591510958326464662) (lf 8265042170506912530496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14698569875) (lf 7010483398720960593928) (lf 14698569875) (lf 14698569875)) (node (lf 3350935) (lf 882798991359115306) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3211615) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 8412616103305648078876) (lf 55528894341157) (lf 55528894341157)) (node (lf 1153027620231119024) (lf 8855464095949909688410) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789635) (lf 7231889365801174908940) (lf 15369789635) (lf 15369789635))) (node (node (lf 918828892453707908) (lf 837768490630152203) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550791339) (lf 8264961099116549947444) (lf 12550791339) (lf 12550791339)) (node (lf 44535120453641) (lf 1103489671180615706) (lf 44535120453641) (lf 44535120453641)) (node (lf 1974509) (lf 936849887629803542) (lf 1974509) (lf 1974509))) (node (node (lf 10182981046450943836164) (lf 1080980467862077524) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460881) (lf 8486457137089800208438) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412361) (lf 134703328460868) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 936836689329520672) (lf 2007269) (lf 2007269))) (node (node (lf 4228112411) (lf 900825488791502912) (lf 4228112411) (lf 4228112411)) (node (lf 12953526453) (lf 8412697187890150195264) (lf 12953526453) (lf 12953526453)) (node (lf 14161600663) (lf 7231916385199915925512) (lf 14161600663) (lf 14161600663)) (node (lf 3260687) (lf 891809489148756016) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 94568201642028) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 8486529180390187106332) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 1103464381204840456) (lf 1728707) (lf 1728707)) (node (lf 9003074083391570215076) (lf 7305793435686459179020) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302663) (lf 1008906381149601846) (lf 1302663) (lf 1302663)) (node (lf 97318390243469) (lf 8486403092794760036404) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 1103473179177041956) (lf 13490495625) (lf 13490495625)) (node (lf 13503521126143398363182) (lf 6272640667264605274138) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 101715631349911) (lf 1117018060974129252) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282388643) (lf 9150620988537844842550) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 7305541231908302716936) (lf 123709085573321) (lf 123709085573321)) (node (lf 2039929) (lf 1071957877390688292) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749213) (lf 1008918476918358092) (lf 35736342749213) (lf 35736342749213)) (node (lf 105015911276715) (lf 8265096218100487585864) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549304248486494280) (lf 7674728314962298044424) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3244315) (lf 1071965575314260038) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122313) (lf 126454038577163) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 7822284272944942678060) (lf 15503646887) (lf 15503646887)) (node (lf 125908377182403) (lf 1103473177566429196) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143297191) (lf 936836688792256532) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 900825483422728199) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 8855446060660679245876) (lf 11879702699) (lf 11879702699)) (node (lf 5167939596) (lf 1103490771497566246) (lf 5167939596) (lf 5167939596)) (node (lf 132507192107185) (lf 7674728324857902694426) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008792731) (lf 1008900884732313644) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638307581975) (lf 8265096210403906191418) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906966672) (lf 7674521149379438624776) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17249018097) (lf 1071957877524906022) (lf 17249018097) (lf 17249018097))) (node (node (lf 106113677893777) (lf 1080987066072694880) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592287) (lf 8855473093253559795784) (lf 4362592287) (lf 4362592287)) (node (lf 15101321435) (lf 792710503452540940) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 1071961172301512766) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 286731) (lf 286731)) (node (lf 12013838499) (lf 7822239228152575868956) (lf 12013838499) (lf 12013838499)) (node (lf 4362584096) (lf 9150593983432754987092) (lf 4362584096) (lf 4362584096)) (node (lf 141302345375905) (lf 8191048000041778364428) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 95117487743109) (lf 837764092583575563) (lf 95117487743109) (lf 95117487743109)) (node (lf 828759099600830600) (lf 8486484153190006341676) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027736546106338197510) (lf 1103472078725873686) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040009) (lf 122052099637268) (lf 2040009) (lf 2040009))) (node (node (lf 10403111059) (lf 1035937872303685643) (lf 10403111059) (lf 10403111059)) (node (lf 11879702701) (lf 8412616117599299239990) (lf 11879702701) (lf 11879702701)) (node (lf 1712335) (lf 134703329247300) (lf 1712335) (lf 1712335)) (node (lf 2023669) (lf 936849888300892192) (lf 2023669) (lf 2023669))) (node (node (lf 88521223397517) (lf 1080963976328511542) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651826838) (lf 9150485886046581620800) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 46734814781461) (lf 6125057697579801018376) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260681) (lf 891813893100847152) (lf 3260681) (lf 3260681)))) (node (node (node (lf 873787397950718084) (lf 3162479) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348923200854310916) (lf 8412670146501176623132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1597507) (lf 8486529217773582450784) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 7305703363693911605260) (lf 15504007331) (lf 15504007331))) (node (node (lf 647185) (lf 954862082686615563) (lf 647185) (lf 647185)) (node (lf 26941055131685) (lf 8264979113515059462196) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 1103512760925143066) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 7674737329858134196246) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256632915856606773254) (lf 1008926169741606923) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8855301943827497320592) (lf 8412697182392592056374) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 62127843418185) (lf 134703462678598) (lf 62127843418185) (lf 62127843418185)) (node (lf 991351) (lf 828753601907441700) (lf 991351) (lf 991351))) (node (node (lf 6375858207) (lf 1026926278358106176) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280857) (lf 8412724209487914467392) (lf 136901614280857) (lf 136901614280857)) (node (lf 16577519767) (lf 855785093397463048) (lf 16577519767) (lf 16577519767)) (node (lf 3195157) (lf 891817192172601406) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 102264782405643) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 7084360466799689891884) (lf 1368103) (lf 1368103)) (node (lf 55530236715075) (lf 1103473177297993736) (lf 55530236715075) (lf 55530236715075)) (node (lf 531485236082262086) (lf 8191246158425383026700) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 1695903) (lf 1080963973643681803) (lf 1695903) (lf 1695903)) (node (lf 1062944631225090188) (lf 8855355988668131672116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14698520771) (lf 1103486373316771876) (lf 14698520771) (lf 14698520771)) (node (lf 132507192058031) (lf 7231889373497756303386) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 87971199107208) (lf 1117019159478976523) (lf 87971199107208) (lf 87971199107208)) (node (lf 6863008549520194945170) (lf 8043645209526441345082) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579145) (lf 738665108095533064) (lf 132505178579145) (lf 132505178579145)) (node (lf 17249018103) (lf 7674737337554715590692) (lf 17249018103) (lf 17249018103))) (node (node (lf 10625612834976808796176) (lf 981901277200597076) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 104466155454634) (lf 9150539933640156676168) (lf 104466155454634) (lf 104466155454634)) (node (lf 51683154083866) (lf 891787498916200456) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211553) (lf 122058139484248) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1188989884648439812) (lf 136349643497592) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1368229) (lf 7527172396562072010796) (lf 1368229) (lf 1368229)) (node (lf 125908377247941) (lf 1103489670241091596) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023753) (lf 891802890870751252) (lf 15504023753) (lf 15504023753))) (node (node (lf 11879456909) (lf 954868679756480523) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 9150620987438333214772) (lf 11745452199) (lf 11745452199)) (node (lf 14027432077) (lf 1103512761730449446) (lf 14027432077) (lf 14027432077)) (node (lf 141303419363537) (lf 8191291202118238208026) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 120409073885339) (lf 864790094702706740) (lf 120409073885339) (lf 120409073885339)) (node (lf 531458844581576726) (lf 9150539925943575281722) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6107603027) (lf 6051225685288554807304) (lf 6107603027) (lf 6107603027)) (node (lf 17248952513) (lf 882796792335859750) (lf 17248952513) (lf 17248952513))) (node (node (lf 123705863905425) (lf 1117018062114979940) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691405495) (lf 8486457149184428113996) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967070927) (lf 891789696731086860) (lf 14967070927) (lf 14967070927)) (node (lf 3211569) (lf 936856480538820676) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3260753) (lf 548899) (lf 548899)) (node (lf 15235080355) (lf 8043618171436002656284) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389089) (lf 8855473099850629562452) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564843680) (lf 8781370831999322030092) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 95118293049477) (lf 954857684640038923) (lf 95118293049477) (lf 95118293049477)) (node (lf 10994520702001000833034) (lf 8855446056262632734764) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 15503777987) (lf 1103496267982045206) (lf 15503777987) (lf 15503777987)) (node (lf 1941731) (lf 738672808166719510) (lf 1941731) (lf 1941731))) (node (node (lf 14161240211) (lf 1008918473160097803) (lf 14161240211) (lf 14161240211)) (node (lf 16174686383) (lf 7822338321638029361206) (lf 16174686383) (lf 16174686383)) (node (lf 1695943) (lf 134705074077790) (lf 1695943) (lf 1695943)) (node (lf 2023651) (lf 7674701306558673305632) (lf 2023651) (lf 2023651))) (node (node (lf 10537353356) (lf 918836588766134330) (lf 10537353356) (lf 10537353356)) (node (lf 101717107974297) (lf 8855355995265201438784) (lf 101717107974297) (lf 101717107974297)) (node (lf 46734747664404) (lf 738665111585325064) (lf 46734747664404) (lf 46734747664404)) (node (lf 3195149) (lf 1071957878195994672) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 8265123215508996046876) (lf 15369281699) (lf 15369281699)) (node (lf 6644359235) (lf 9150621011627589025888) (lf 6644359235) (lf 6644359235)) (node (lf 55531981545509) (lf 891813890684928012) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 385055) (lf 1080962874132037643) (lf 385055) (lf 385055)) (node (lf 26391299309604) (lf 8043645206227906461748) (lf 26391299309604) (lf 26391299309604)) (node (lf 114912455614661) (lf 134702523744288) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676909) (lf 999881586957287446) (lf 15906676909) (lf 15906676909))) (node (node (lf 10268893331) (lf 1026943867054456843) (lf 10268893331) (lf 10268893331)) (node (lf 3557187619) (lf 8412724203990356328502) (lf 3557187619) (lf 3557187619)) (node (lf 53331750363153) (lf 134705073340504) (lf 53331750363153) (lf 53331750363153)) (node (lf 974903) (lf 7305703376888051138596) (lf 974903) (lf 974903))) (node (node (lf 14966595743) (lf 918844285347528776) (lf 14966595743) (lf 14966595743)) (node (lf 16711622809) (lf 8486529200181396406336) (lf 16711622809) (lf 16711622809)) (node (lf 135254024700054) (lf 101164197281800) (lf 135254024700054) (lf 135254024700054)) (node (lf 3162391) (lf 1071961177267748926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 73735) (lf 112160387686476) (lf 73735) (lf 73735)) (node (lf 10847144912192639614982) (lf 9150395803058917769260) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 55530505183301) (lf 1103489669972656136) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007335) (lf 1071933684510818316) (lf 15504007335) (lf 15504007335))) (node (node (lf 1140957193) (lf 918836583665713163) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 8855392017465150701620) (lf 3288719399) (lf 3288719399)) (node (lf 1794255) (lf 134701180977188) (lf 1794255) (lf 1794255)) (node (lf 1974385) (lf 828759098794573850) (lf 1974385) (lf 1974385))) (node (node (lf 101165808427144) (lf 954848893110747164) (lf 101165808427144) (lf 101165808427144)) (node (lf 3557179412) (lf 9150449853951027707962) (lf 3557179412) (lf 3557179412)) (node (lf 132505178579089) (lf 936823494652624904) (lf 132505178579089) (lf 132505178579089)) (node (lf 2105581) (lf 828759099599880230) (lf 2105581) (lf 2105581))) (node (node (lf 106113677910173) (lf 1080980469002928212) (lf 106113677910173) (lf 106113677910173)) (node (lf 855786745484361882) (lf 9150566955237920948296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 1071931485487562760) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195173) (lf 882809986475393086) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110511187435657) (lf 864776894657298443) (lf 110511187435657) (lf 110511187435657)) (node (lf 1515687) (lf 8486403088396713525292) (lf 1515687) (lf 1515687)) (node (lf 8412670172896167502018) (lf 1103512759985618956) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16711999689) (lf 107764488110100) (lf 16711999689) (lf 16711999689))) (node (node (lf 14026940553) (lf 1008911876090232843) (lf 14026940553) (lf 14026940553)) (node (lf 16040452263) (lf 8264979114614571089974) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323589) (lf 1103490771766001706) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057660081) (lf 7305658338692754096160) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 981871590655615122) (lf 1026919681288339508) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091735) (lf 8412724206189379584058) (lf 105015777091735) (lf 105015777091735)) (node (lf 6107586579) (lf 7231817306008113594376) (lf 6107586579) (lf 6107586579)) (node (lf 3187075) (lf 7305703380186586021930) (lf 3187075) (lf 3187075))) (node (node (lf 8264866511433774596240) (lf 7527046286976412385308) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 106115691372703) (lf 9150593979034708475980) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018385) (lf 1071933684510261260) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326257) (lf 999907975236354118) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 8855301932278463594524) (lf 1351717) (lf 1351717)) (node (lf 106115288670369) (lf 8486511200076538052698) (lf 106115288670369) (lf 106115288670369)) (node (lf 6778806339) (lf 747674509863337996) (lf 6778806339) (lf 6778806339))) (node (node (lf 774704907479523460) (lf 1035922479140667403) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11611234467) (lf 9150666019036560490540) (lf 11611234467) (lf 11611234467)) (node (lf 44535120453701) (lf 1103473178505953306) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878251) (lf 7305703369191469744150) (lf 16040878251) (lf 16040878251))) (node (node (lf 29139004465157) (lf 1117004865827602439) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686381) (lf 9150503894947532996662) (lf 16174686381) (lf 16174686381)) (node (lf 16040714439) (lf 1103496270666399806) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7674728328156437577760) (lf 1859763) (lf 1859763))) (node (node (lf 2214846487) (lf 1026922979823222842) (lf 2214846487) (lf 2214846487)) (node (lf 136902151184567) (lf 8486457142587358347328) (lf 136902151184567) (lf 136902151184567)) (node (lf 134154714497220) (lf 7674593206973476683784) (lf 134154714497220) (lf 134154714497220)) (node (lf 3326221) (lf 7305793455477668479024) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 100064618266635) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 8412724189696705167388) (lf 15369347237) (lf 15369347237)) (node (lf 15235326147) (lf 9150666049822886068324) (lf 15235326147) (lf 15235326147)) (node (lf 6778552356) (lf 1071957875780075532) (lf 6778552356) (lf 6778552356))) (node (node (lf 1187975) (lf 837769590141796363) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 7527172400960118521908) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 1103496268653133856) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897071) (lf 7305631313796454940698) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12282159251) (lf 1117015861950873696) (lf 12282159251) (lf 12282159251)) (node (lf 12550840499) (lf 8486529194683838267446) (lf 12550840499) (lf 12550840499)) (node (lf 101553901350691461298487312) (lf 5903588682303826657288) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130743) (lf 891813892295540772) (lf 16712130743) (lf 16712130743))) (node (node (lf 12819095703) (lf 1035937875659374664) (lf 12819095703) (lf 12819095703)) (node (lf 34088820293674) (lf 9150620994035402981440) (lf 34088820293674) (lf 34088820293674)) (node (lf 66526963769429) (lf 855758701897170952) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 999906881764573252) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122439) (lf 123155503964256) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 8043600165833586163756) (lf 12282290339) (lf 12282290339)) (node (lf 97926681079912863791333380) (lf 1103512759717183496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 936833390257324052) (lf 16577781959) (lf 16577781959))) (node (node (lf 2214731785) (lf 1035930175722176523) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 8855419039062914973748) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 1103478676869480486) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129789599792) (lf 891813891624452122) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 85232590831888008332066826) (lf 1116978479696379932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 134152768102578) (lf 8486403096093294919738) (lf 134152768102578) (lf 134152768102578)) (node (lf 132506252353681) (lf 6051207670890045292552) (lf 132506252353681) (lf 132506252353681)) (node (lf 7919747166) (lf 891813892429758502) (lf 7919747166) (lf 7919747166))) (node (node (lf 123708011454623) (lf 1080983767537811546) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356211759) (lf 9150593976835685220424) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826911) (lf 720652908340871180) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 936853182003937342) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106507) (lf 1026906486007955484) (lf 106507) (lf 106507)) (node (lf 1450149) (lf 8043735273822407524396) (lf 1450149) (lf 1450149)) (node (lf 8412670172895966150788) (lf 134701314785300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175112393) (lf 130854232637460) (lf 16175112393) (lf 16175112393))) (node (node (lf 7674638256168252833928) (lf 1080969472745799744) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446959) (lf 7822284278442500816950) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062963875027648652) (lf 1103512761998884906) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 9445818464107209818288) (lf 7305676353091263610912) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143888236565) (lf 837769596450062390) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642841239) (lf 9150620990736868098106) (lf 105015642841239) (lf 105015642841239)) (node (lf 14295916691) (lf 8191047997842755108872) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 101166478983210) (lf 3260675) (lf 3260675))) (node (node (lf 8265006124671490523280) (lf 8486276978811053899804) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 864796144299327662) (lf 9150666036628746534988) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332622901328) (lf 6125012663782550487052) (lf 53332622901328) (lf 53332622901328)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 9150395794262824747036) (lf 2886000675) (lf 2886000675)) (node (lf 1581121) (lf 8412724220483030745172) (lf 1581121) (lf 1581121)) (node (lf 141302345490641) (lf 7305604284502109274124) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 80999653353768227677749252) (lf 1116978477548142603) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515697) (lf 9150539918246993887276) (lf 1515697) (lf 1515697)) (node (lf 98531217785703672605851654) (lf 134703462531092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081609) (lf 999907975236206612) (lf 16712081609) (lf 16712081609))) (node (node (lf 5570207763) (lf 1008916274136809479) (lf 5570207763) (lf 5570207763)) (node (lf 11216124826914795126800) (lf 9150449851752004452406) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6375989319) (lf 1103496269726875696) (lf 6375989319) (lf 6375989319)) (node (lf 811059) (lf 855785095008075808) (lf 811059) (lf 811059))) (node (node (lf 17594132414476) (lf 1008906382290452534) (lf 17594132414476) (lf 17594132414476)) (node (lf 9076653869361651925158) (lf 8412616123096857378880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 7231844327605877866504) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 7674737340853250474026) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3244383) (lf 1335443) (lf 1335443)) (node (lf 55528894275589) (lf 8486403079600620503068) (lf 55528894275589) (lf 55528894275589)) (node (lf 1153027620231119008) (lf 9150612001129799385178) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15369789603) (lf 765688908372852748) (lf 15369789603) (lf 15369789603))) (node (node (lf 139275) (lf 864790088797028363) (lf 139275) (lf 139275)) (node (lf 12550758563) (lf 9150404814656219037748) (lf 12550758563) (lf 12550758563)) (node (lf 48933166964745) (lf 1103490770692259866) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941733) (lf 101165136805910) (lf 1941733) (lf 1941733))) (node (node (lf 10182981059645083369476) (lf 1117009263874179079) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16174817457) (lf 8855392018564662329398) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434569) (lf 1103503967650562116) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007253) (lf 8781587015776552484896) (lf 2007253) (lf 2007253))) (node (node (lf 6375596059) (lf 954868684320047168) (lf 6375596059) (lf 6375596059)) (node (lf 106115288703129) (lf 8486484164185122619456) (lf 106115288703129) (lf 106115288703129)) (node (lf 16577716423) (lf 7305703361494888349704) (lf 16577716423) (lf 16577716423)) (node (lf 3293455) (lf 936845485422542896) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 94568200896523) (lf 11074084997) (lf 11074084997)) (node (lf 125906229502117) (lf 9150611967044938924060) (lf 125906229502117) (lf 125906229502117)) (node (lf 1859779) (lf 1103466580228128776) (lf 1859779) (lf 1859779)) (node (lf 1892455) (lf 882782498684698636) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 1008906378532012043) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 8855337974269622157364) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399305) (lf 1103475378200330276) (lf 14027399305) (lf 14027399305)) (node (lf 16175194343) (lf 828753601236353050) (lf 16175194343) (lf 16175194343))) (node (node (lf 101715094462601) (lf 1117018059967332363) (lf 101715094462601) (lf 101715094462601)) (node (lf 12282388627) (lf 9150666024534118629430) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 630578720528236552) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121139288) (lf 7231979450987862016036) (lf 8121139288) (lf 8121139288))) (node (node (lf 53330676293663) (lf 1026932875427872844) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911276699) (lf 8412670170690432434248) (lf 105015911276699) (lf 105015911276699)) (node (lf 1549304248956297288) (lf 882780299661443080) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3277083) (lf 114361558040656) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1188959098322862084) (lf 131951596986480) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 8043645201829859950636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 1103478675124649996) (lf 117111747322053) (lf 117111747322053)) (node (lf 9076870067985174806694) (lf 999887084514967572) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 900825487650652224) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 9150593965840568942644) (lf 11879702695) (lf 11879702695)) (node (lf 43985633050636) (lf 1103496269055787046) (lf 43985633050636) (lf 43985633050636)) (node (lf 17248952559) (lf 7674737332057157451802) (lf 17248952559) (lf 17248952559))) (node (node (lf 120407194837147) (lf 1035922482496585772) (lf 120407194837147) (lf 120407194837147)) (node (lf 65425170161703) (lf 8412670162993851039802) (lf 65425170161703) (lf 65425170161703)) (node (lf 8855446076609906933904) (lf 675614716802023432) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17249018081) (lf 7231979452087373643814) (lf 17249018081) (lf 17249018081))) (node (node (lf 123705863938193) (lf 1117015863091724384) (lf 123705863938193) (lf 123705863938193)) (node (lf 4228341815) (lf 9150620998433449492552) (lf 4228341815) (lf 4228341815)) (node (lf 123710025195727) (lf 101164465160204) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244331) (lf 7674737355146901635140) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548875) (lf 3178833) (lf 548875) (lf 548875)) (node (lf 15235063971) (lf 8043600157037493141532) (lf 15235063971) (lf 15235063971)) (node (lf 35738289045536) (lf 8486529211176512684116) (lf 35738289045536) (lf 35738289045536)) (node (lf 140752589668560) (lf 8781343810401557757964) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 95118293082253) (lf 864785690750451723) (lf 95118293082253) (lf 95118293082253)) (node (lf 1400875) (lf 8855419034664868462636) (lf 1400875) (lf 1400875)) (node (lf 13490512067) (lf 1103473178237517846) (lf 13490512067) (lf 13490512067)) (node (lf 1117024664420122824) (lf 6272586621870053474326) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 12013723795) (lf 1080973870792310856) (lf 12013723795) (lf 12013723795)) (node (lf 106114751783085) (lf 8486403093894271664182) (lf 106114751783085) (lf 106114751783085)) (node (lf 14027448519) (lf 134703463465030) (lf 14027448519) (lf 14027448519)) (node (lf 2007267) (lf 101165807894560) (lf 2007267) (lf 2007267))) (node (node (lf 87971467575436) (lf 1116992773347541046) (lf 87971467575436) (lf 87971467575436)) (node (lf 9076653868811560468630) (lf 7822338327135587500096) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48933972254741) (lf 7010501413119470108680) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293449) (lf 936849889374634032) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 10773348927599370608644) (lf 8486457122796149047324) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4765294659) (lf 8855464099248444571744) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 792710506137124876) (lf 1859779) (lf 1859779))) (node (node (lf 253963) (lf 981883680853491723) (lf 253963) (lf 253963)) (node (lf 26941055131661) (lf 9150422829054728552500) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933703852041) (lf 1103472079396962336) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177933) (lf 891795195497594902) (lf 16175177933) (lf 16175177933))) (node (node (lf 1252017190627065862) (lf 1035947767908483083) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1466419) (lf 8486484158687564480566) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 134704133767248) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 828755800930730020) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805829787) (lf 1035933477612863552) (lf 10805829787) (lf 10805829787)) (node (lf 12953526425) (lf 8486511185782886891584) (lf 12953526425) (lf 12953526425)) (node (lf 135254830104774) (lf 882806691161735176) (lf 135254830104774) (lf 135254830104774)) (node (lf 3227925) (lf 936853188446388286) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 105563317338119) (lf 13221798021) (lf 13221798021)) (node (lf 56628540203047) (lf 7379508371979579588652) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530505150531) (lf 1103478674856214536) (lf 55530505150531) (lf 55530505150531)) (node (lf 531485236082262054) (lf 936825694213242892) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 1695919) (lf 1116992772206690358) (lf 1695919) (lf 1695919)) (node (lf 1062946280693858444) (lf 9150503893848021368884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1679555) (lf 1103489671851704356) (lf 1679555) (lf 1679555)) (node (lf 16040911055) (lf 7674611231267590848538) (lf 16040911055) (lf 16040911055))) (node (node (lf 101165808427158) (lf 1117024658043895920) (lf 101165808427158) (lf 101165808427158)) (node (lf 1482805) (lf 8265006138411358617658) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 747672307484491784) (lf 114912724066449) (lf 114912724066449)) (node (lf 17249018041) (lf 891802892078989348) (lf 17249018041) (lf 17249018041))) (node (node (lf 10625756950164884652048) (lf 1008922874964869204) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 104466155454618) (lf 8412697192288196706376) (lf 104466155454618) (lf 104466155454618)) (node (lf 6308978714) (lf 8191246156226359771144) (lf 6308978714) (lf 6308978714)) (node (lf 3244321) (lf 130854232637528) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188989885118226438) (lf 136349643374603) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 12416589991) (lf 7822320301741961707564) (lf 12416589991) (lf 12416589991)) (node (lf 117111747289221) (lf 1103490769752735756) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892581) (lf 101166210138132) (lf 1892581) (lf 1892581))) (node (node (lf 14026940557) (lf 981890277923356679) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 9150666023434607001652) (lf 12819226795) (lf 12819226795)) (node (lf 15906480325) (lf 134702523826218) (lf 15906480325) (lf 15906480325)) (node (lf 141303419363505) (lf 8781650062872800903194) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 120409073901723) (lf 900818891721736244) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091763) (lf 8412697184591615311930) (lf 105015777091763) (lf 105015777091763)) (node (lf 5704933443) (lf 6125012661583527231496) (lf 5704933443) (lf 5704933443)) (node (lf 17248821441) (lf 7674737338654227218470) (lf 17248821441) (lf 17248821441))) (node (node (lf 123708011454617) (lf 1117019161626607718) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405487) (lf 9150539935839179931724) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967070879) (lf 936825693675880460) (lf 14967070879) (lf 14967070879)) (node (lf 3244337) (lf 8191291225207982391364) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013887651) (lf 9150422815860589019164) (lf 12013887651) (lf 12013887651)) (node (lf 106115691323553) (lf 9150621005030519259220) (lf 106115691323553) (lf 106115691323553)) (node (lf 140752589553824) (lf 738667310608580620) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 112710479093893) (lf 981879282806915083) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994520702000933650442) (lf 9150593961442522431532) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15503843527) (lf 134700241453078) (lf 15503843527) (lf 15503843527)) (node (lf 15906660523) (lf 828753600967917590) (lf 15906660523) (lf 15906660523))) (node (node (lf 945853788618670227) (lf 1026932871938015243) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 132504104607919) (lf 8043699250522946633782) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827023) (lf 134706147819630) (lf 1827023) (lf 1827023)) (node (lf 2023635) (lf 855771896036704288) (lf 2023635) (lf 2023635))) (node (node (lf 10738704524) (lf 954865385785163834) (lf 10738704524) (lf 10738704524)) (node (lf 136901614297269) (lf 9150503900445091135552) (lf 136901614297269) (lf 136901614297269)) (node (lf 48384216432660) (lf 828753600028393480) (lf 48384216432660) (lf 48384216432660)) (node (lf 3244301) (lf 7231979457584931782704) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 8486484144393913319452) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 9150666047623862812768) (lf 13356277955) (lf 13356277955)) (node (lf 6778798148) (lf 936849886958714892) (lf 6778798148) (lf 6778798148))) (node (node (lf 647199) (lf 1116991671687872519) (lf 647199) (lf 647199)) (node (lf 26391299309580) (lf 8265006135112823734324) (lf 26391299309580) (lf 26391299309580)) (node (lf 13490512069) (lf 1103486373048336416) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 1071939182068957206) (lf 15906480301) (lf 15906480301))) (node (node (lf 100615985504407) (lf 1035951068658057312) (lf 100615985504407) (lf 100615985504407)) (node (lf 3557187603) (lf 8486511180285328752694) (lf 3557187603) (lf 3557187603)) (node (lf 62127843385361) (lf 134706147213400) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986798647) (lf 792723700276658212) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579287) (lf 954873082366558280) (lf 10671579287) (lf 10671579287)) (node (lf 9150449853405433594008) (lf 8855464081656258527296) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 135254830006422) (lf 7231979435594699227144) (lf 135254830006422) (lf 135254830006422)) (node (lf 3211543) (lf 891820490707484740) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 116558434197588) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 6863008545114027376684) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55531042054213) (lf 1103490769484300296) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577847527) (lf 8781650055176219508748) (lf 16577847527) (lf 16577847527))) (node (node (lf 2214731789) (lf 954865381221548043) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 9150539922645040398388) (lf 4228259887) (lf 4228259887)) (node (lf 1794243) (lf 1103503965503078436) (lf 1794243) (lf 1794243)) (node (lf 62129856716849) (lf 7305703371390492999706) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269787) (lf 1026906487148806172) (lf 1269787) (lf 1269787)) (node (lf 29140413874196) (lf 7822320309438543102010) (lf 29140413874196) (lf 29140413874196)) (node (lf 132506252353737) (lf 74772696432648) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007277) (lf 7305703377987562766374) (lf 2007277) (lf 2007277))) (node (node (lf 123705863954589) (lf 1117009266021957716) (lf 123705863954589) (lf 123705863954589)) (node (lf 1564735) (lf 8412724213885960978504) (lf 1564735) (lf 1564735)) (node (lf 14967070875) (lf 8781650052977196253192) (lf 14967070875) (lf 14967070875)) (node (lf 3162407) (lf 8781532989073698357310) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490069641) (lf 900805692213133323) (lf 13490069641) (lf 13490069641)) (node (lf 1368201) (lf 8855337969871575646252) (lf 1368201) (lf 1368201)) (node (lf 7822338331541218279556) (lf 134700240912404) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2040039) (lf 108863999754260) (lf 2040039) (lf 2040039))) (node (node (lf 11879587985) (lf 1026926274868150283) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 8412553067204515938358) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 1103496269324222506) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248952529) (lf 7674593220167616217120) (lf 17248952529) (lf 17248952529))) (node (node (lf 981886983952629915) (lf 1035926880543096884) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 135802505339063) (lf 8486511182484352008250) (lf 135802505339063) (lf 135802505339063)) (node (lf 1745107) (lf 7305604282303086018568) (lf 1745107) (lf 1745107)) (node (lf 3195139) (lf 792726998811541546) (lf 3195139) (lf 3195139))) (node (node (lf 8265006124671624773784) (lf 7822194192156302082076) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 105015911309487) (lf 8486529206778466173004) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018337) (lf 7305586270103599759372) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309887) (lf 999913472794493008) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 9150449837458353291292) (lf 29140078338083) (lf 29140078338083)) (node (lf 141300197695649) (lf 8855446081551400173658) (lf 141300197695649) (lf 141300197695649)) (node (lf 6778806307) (lf 8191102043237306908684) (lf 6778806307) (lf 6778806307))) (node (node (lf 918820095555379332) (lf 1080958476085461003) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550774955) (lf 7379517383576880857140) (lf 12550774955) (lf 12550774955)) (node (lf 48933166964805) (lf 1103475377529241626) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958059) (lf 792716003695263766) (lf 1958059) (lf 1958059))) (node (node (lf 46732801187861) (lf 1117004865827602443) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751766673) (lf 8043735279319965663286) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 134702925807678) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 882793493800976416) (lf 1728691) (lf 1728691))) (node (node (lf 4228128799) (lf 1035930179077980218) (lf 4228128799) (lf 4228128799)) (node (lf 12416639129) (lf 8855392024062220468288) (lf 12416639129) (lf 12416639129)) (node (lf 16376307908) (lf 747672310840082440) (lf 16376307908) (lf 16376307908)) (node (lf 3162383) (lf 7674728336952530599984) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 112159246352395) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 8486511165991677591580) (lf 12148056197) (lf 12148056197)) (node (lf 1630403) (lf 9150666050922397696102) (lf 1630403) (lf 1630403)) (node (lf 15369789637) (lf 7674701295563557027852) (lf 15369789637) (lf 15369789637))) (node (node (lf 1302673) (lf 864791188308672523) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 7822320306140008218676) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512009) (lf 134700912541728) (lf 13490512009) (lf 13490512009)) (node (lf 7584210991) (lf 7674566195271317061658) (lf 7584210991) (lf 7584210991))) (node (node (lf 12282224791) (lf 1117015860944044043) (lf 12282224791) (lf 12282224791)) (node (lf 12148170915) (lf 8855464076158700388406) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 6272523563778688778248) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023655) (lf 936849888569327652) (lf 2023655) (lf 2023655))) (node (node (lf 14966579351) (lf 1080973871933161544) (lf 14966579351) (lf 14966579351)) (node (lf 34088820293658) (lf 9150666030031676768320) (lf 34088820293658) (lf 34088820293658)) (node (lf 66526426865737) (lf 8191210127429340741640) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326231) (lf 1071964475802632260) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 123155503644683) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 9150404810258172526636) (lf 15503515811) (lf 15503515811)) (node (lf 97926681115941660810297348) (lf 134699569807372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15503777959) (lf 101165807435796) (lf 15503777959) (lf 15503777959))) (node (node (lf 3288473609) (lf 1080966172666970123) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 9150566944242804670516) (lf 4228243495) (lf 4228243495)) (node (lf 5369339972) (lf 134702523793446) (lf 5369339972) (lf 5369339972)) (node (lf 62129789599792) (lf 936849887898239002) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 85232590957988797898440714) (lf 900814493675225132) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 134152566751396) (lf 8855337977568157040698) (lf 134152566751396) (lf 134152566751396)) (node (lf 8855446076609906966728) (lf 828744803935240200) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 7919747134) (lf 936849888703545382) (lf 7919747134) (lf 7919747134))) (node (node (lf 88521223381137) (lf 1117012564556841050) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738356211743) (lf 8486529204579442917448) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338139) (lf 738667307118788620) (lf 6510338139) (lf 6510338139)) (node (lf 3309863) (lf 8191291221909447508030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 221195) (lf 1026906483658555403) (lf 221195) (lf 221195)) (node (lf 12416491657) (lf 8265096202707324796972) (lf 12416491657) (lf 12416491657)) (node (lf 8412670172896167501956) (lf 134701985955860) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1974501) (lf 891820483057057812) (lf 1974501) (lf 1974501))) (node (node (lf 1204243) (lf 1080969471201902603) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8043645207327418089526) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695823) (lf 134702523875376) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 828759099197227040) (lf 974947) (lf 974947))) (node (node (lf 18143888236557) (lf 864791194214334518) (lf 18143888236557) (lf 18143888236557)) (node (lf 100617327796375) (lf 9150666026733141884986) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794259) (lf 6051252706886319079432) (lf 1794259) (lf 1794259)) (node (lf 3293443) (lf 999900283755282474) (lf 3293443) (lf 3293443))) (node (node (lf 1335331) (lf 9150359765465805717532) (lf 1335331) (lf 1335331)) (node (lf 864796144299327646) (lf 8412697198885266473044) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332622901280) (lf 6272586616372495335436) (lf 53332622901280) (lf 53332622901280)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p36377 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167e393859e8b3b1c9c2ce435d8e520d721b0c72906c10d6e394835a8ea31c8c3a850438e52410a7ffc0611ffd458617b90e08fc71f8c149515f8e6e1c2a8aec6b30eb1456e02f81b1028a0502882d10500cd456603f810302fa056a037c5fb095e01ba8abc62f0059455627b8562a197037c865515389f218328a8c6b705911fb616b80e308120c123f2c7ed0fc943ee0d290ff21f6073287fc1a500b20d9487f514f8d560b2a8a6c0f90ac51fde41487f68f8320dc3e047df80fa0364159803b010d1dfe00b877f0fbd452e0dd913aa29301840d883790281451e0d880d0a28b00ac23e5143892616d286ad0d5052d406e024901aa0ff1cd438540bb81761b5c83f514185660364840425380b2094a3d2c7a5017544fe0d885b2a10b01641b29084a27b03ec28780d0a27703ec509c51101a1282650483e1142544e618980d08f6320bc3d851378dae14ea89ac409039944ce04090cea257200c3c350afa1f6074a842d0af0175201e16d90848f3f0b94068406b80aa02ec3cf88370f0e01ac002908686470c8c06847a381761e7c3d18837106a1e1c403912b090944c603082e701a144be255853880df01bc896d0d103a5449e0d2807f224d44ae003806aa2530d9484a512782120d9486751258062022a891c78b0fcd448602a84a5090d447e407853a8f531ea405d511d81761e7c41b878700d5446e02a812ea05b17e481651198f3e02ea83fd07f0611421e8438252a19343243ef511180aa444288bc78b0fdd445606e911380aa01ba888c03500cd443e06e82d5212944362048308a16f17e429f509580aa42dc41487df04a200440029094a16f01543c787bd216d42be8578256a21701540995099817642640e9510987ce234a883c7b90f89428600b80bb21421dda3f4c8290fd11ffe41a87fe901b1fe440647a18f4202ea851c3bb0176428c0ad502d817614fc816879ea20b43440e6510380aa0354043806922031e2c3cb50ff821204b2148c081052143f61ed840aa1f71ee43e750f9902e1fe43ce50f78fd24326414879a858b03b416290c8a1eb07840c850f383de185a3c0c781102d1dfe414877ea1e312ec2b147a78f4e02ea877c33306a9413e14082ce8fc71f8c8278304a1db07a421450eb83721012874c33921cf0f9c1df47ad8f5a20e43c450e586660efa871c56d0e15438628980d0a1bf147c2f84a0581d2281286ec05f037a0dd40a050db8292105407881f2a1b30ccc1a950d78526435605d90a10fc9434e41b87e28fb720d43ed50d18f9e1e2e41a878aa197016486550cf80ae42b2866c0cd0809432e01980668f2b20e43ca50c98096027285cc08100b2081c85c82930fb2431e41c87e4a15f42bc3ed50c583d210aa861c059217142ae06c82b3060d2816022809c93fb27f4502822514891f5e02281948f0b20343c0c0bb0f0a1ea23bac7d70fbe1dd43c08787101642aa860c7a3017542ae855806aa17f20d440350bd8be216ba85dc7df1052202a85cc20704a542de0338003025942d6043830521671e543f6c8390fd942c628680d0a15b42b405d47b9906a1ee2857c8350f4542b63d2904702591fce3c087f2a157001c24347b5906e1ed284bc057212d42a602b803501ba41f603380bb20fa1e1a3e3c82f0f8d424684887d6a14f068c09650a5906e1f5a3e1c8390f85200e41b8802a1471f0c850c8390f41427e20b8400a13b1f2c0e7509b81c6073405d9099a0fa1f2a84bc1090ef702ec3d1877b0f7204ba3ddc7bb105e1f7284ac12d00ce424e3da9091906e1e1a847c7cd211b20e43d6508b8f021f7a844c0e50399421e3ef80bb0f021e9a842c20704a1420e0868178a1030c1405d907f8fd641f641b879ea0f702fc06084048b331cb43af43ff8e661d7a1fec3ff01960ff2233c72708ce166210ac213042a1c8283cc7090b9941de09d838aa0eb024427e50738e5e1d1a838c72d0ec141b6394906ca0df0be4205506d86760d72835c73d0e461da41ce8750a0d31ccc3b05067841e00b2832c56d0b99418e39a8760a0c31c9c2bb859aa0bf0724206505d8ed21c8c1d88750865707a430b431786560c5c068505b8dc61d6282cc09103ce064a2bac2ef055115a62b6857508b6005c3fd88370ee5157e2af80c30ad1415e39a83e106d50836106820b07a541562d485a1022d40a621f9028a0a71ca41d2835aa0a31f5c827c8370fd5413605f80c30be1412e031873f093141264049047905e1eea822c4990ca619743905043867a0d6a820c1b50be1083e106820f0e4116c639f85b100c6145424c503f81e206c40a181f2a07b147c068503b8e2a1c6c2d950398bbe180281bc0f10362050c0fa4823906e208a0fec0bd018a07e20fbc1fd017e07da81ac609206714442b35031819607e2817c0f7065940b641b880ea0570bac36950298a2a13622dbc5b70e2e16c2306c60d0eb1409e3038758a04b07cc0fa90238ede1d6280cc439203140862878063096a10dc24c50158a1e405280fc1b50c1214442f8501d80ba143c25e8498a037017407a84c300f5406627490178a1a136280ac4bd0acd404e10882a8a0231adc3ac500f812e079c0cb500d822a06422a2c5450ab20342805c72d0e91402608a8174a00f15ec2be802ca00b1c0c1a9500385fe1b82800c33907b20ef27ffc21105da099a7fec2ff05693fee296853317e9) (ReplayFast.packedGroup 6 0x24e42dd900b129a1c8c03e889d24f2250422b84ef1c8e49ec3ac87690eca23ec4a482ff0a661b8293dc07d09e62464270c52b09c113be93c9061250249ec02784ef08fd4a0693c8941121a41844919273127222742dd900b129a4a0411288b307560d82940c07d1c2e0134278847ea4f72434830892324e624e42dd900b129a1c8c03e804f24f613c42748e4f0eb214cc3b28948a4f7418493d527f81de028293ec04d09e249ee21c8476a4f3402c341894ca4ef1a0c4a0527586620d4a939d00b129a1d9c3918759121a4184491807d0d52246422984e4a4e3177c2ff526f8af2166a936c44909c949ae2bc859ca4d30f6c1e0526780fa02049145265848e0d7a931c33d06bd49860b68194a4bf11b42ce525d8e860e2292dc6b30d5a246490d8948a4b316f43a3525784820d8292ac76f0c1d494e3b58758a4a301e40aa524f8ed6155c30b524d86620f841b6524b88da1912924c74302760e22923c29f07a549160f48426a4870f5c1e752418e8604ec2d9523f8bbe173a917c07f0ad615e4917523d80fe483a91dc76d064e10aa91cc2ef08014576392915ca46f1db43ac52358dfe18da919c6270c4a00b2918c16d064715fc2ed431186220c8a917c5d1125d48b60f381d701a148ae2718918a4530bfc15b5227823e0622912c6910eb1488e38786a2a4430a7c351521f8e4e1d6290ec29f07990f0e19983c2a43701f490b52198632109290bc52f09c5485603f807d242707240c352118a221574068520f8ada1742875c2ef079243aa405c059101642fc84590c1001a094a906c0eb01a1482e026809ea3a703e48e95209a256121a509c1b501f2284a903c183010d44ae8958068a40b011404f5203836e04340b945d58baa4022900c0c30c5246728dec087237a073a8ffc409033e44128fec1a906ca04b28fdc6430b3611f28fcc155028147de06d803d09ba022a8fac1b303f5451e8a3903ea3e7026c0c951f1806a01a28abc63122ad110622184410e4147be4068484a147020416e90a2a1ab020416e83bb21a947b68638296a1ff0d9487f87bb04a147ae1b28101224a201a8f4c4210eb1479e2878498a3cb0804888909104a10cee19d835aa3c712dc24c51e18a0620b28efc05f037a03428eed1010111476e0df8140a3b305140f9509d8f6a42728cbc2db040e020402c90c10f4e1f6c3f49196a28f0c6450246fb80be451a37ac6fb0dea1d628ebc61b0c75475606a803100cd474e30481f882b70eec16e87c121a6056c008829682b70eec0d2815aa3a310048e7c40306860f4a8e6c3f101a1472e17481c1227540f60e0903ca39315dc23351c78bf614e28e2c42f0909470e36480d0a38306f402f9160a37f073c04491bd8f2a1f328ddc43d08f546e628f919ca07b0bdc81e51b78f5e1e5a8dac4af0bf6444c8d9d0d1039d46c63e0815ca1ef0ac487b51af89ba02228d6c7b5231146ae2fd81cea2431bdc89051a98a1e1582890c0eb22411bde37b86f30eb1469e19983bca34b12bc88951a386720efa8d0c82d2139447e416911ea33f163c092519d85ee1b4a8cdc12f220e05728a4d1490f55466610390a521a6465e128829706c60ee41fd5153a2a6444a8cac3b902b5464e3c58068a32310dc24c516781be12bc8b3518f8e521c8c1db516386ea458a8c6c42f090d462e35582c8a313068c084812ea30f10dc25b847aa30b411c09751838d521d628c0c1a3025d45fe013810f06ba092a8bec3d7081945ee321847aa2f30ee420383faa2ef1e2c0335175886e11ea8b9c06722e31e1c3da90b8a1ef00ec101808721ee0a4a8b7c7b9025d1f8e04082ad04061f8a8b6c0f903e945ae8918068887b10f421d8720a2d3069c41651678dae141429d516585ee100a8b1d0dd021e0f4c1fe51538f0e45263da812ea16b036401d82b32169450607c8560a27b14b426f512f88a61642893c7b9025944963ee9047025944862b391530ac50e363a18386870b0e1438c838ca17742ec243406f80aa01ba3f1c2d30fc542d603e90b4a10f01f48a0457380b2421a2b4c5730ad1411603190448eeb016c3ba50a9833a42a22d8c5b10b65446e070912ea16f140c85b510d85ae443288cc2df224d440e03e9102a21f018c89e50b9833a446a41cc19d221d20de2809120906b01f4892483385b642e2033c05500cd01b602a806c80d30154034415b80fe056a128c05904a1022e03e808a85270204149415d80fe05720b0c07f02c1122602d8488890f016c243408780fa021a242c05b0909123602d848c8917016c245425580b2095212cc05904b1095e02c8256825f015c097413180ae04c2099c057026504b602b812c811301f404448318a5e137a14bc081052d0a56040829482bf01fc0af482f828a45223bcc8350ef1207641a881c8f5f20d43d7482d906e44623b9c8370ee520ae41b882c8ff31fe441948298ff220aa410c7f91041205e3fc881690031fe4400481f905220c23fec82f103d1f4641787d08eef20e43bb47d590721ff23c1c8390fa9005e3c180168efb1df400b47798ef2005a3bbc777002d1dce3b98016a20b037402a910487d70eec0d282dd07d5201e02c8806a14f042402b90a6a2b3066c8ac50db8366436a80ac0f5202940d607c903486bf1ca41af426780c2099a2cdc7270b35126603184988283017c0a0407b80ba01ea322c7250c89)) (q (ReplayFast.packedGroup 6 0x1d0c39f88c8871f018c030805f0e2e1c6c38f8667071e23226a5c021018a05e4063806300be0f2420187430b721c6c3514d3d9a7a017424e84a50946371a6a4c1a3212d34f60128019093634f433f847a9a7b126c9c2921e9a7734ec6a58d3902fe352269dcd3b1a7a06046b54d3b830605f469d5387844a18f29c2c02500321abc3208478a36f02248db8124a7074df46d85209802a001490453818faa1e229bfc32108554df625284ab1f6d4dee3c3880309093fd601280190c8211ea6e9c06300ba374c2528ff4a6f344443c3824f10594dde39d936ca6eb018c030805d094612bc6cd537380c601746ea864b1b994dc688b8306a6df0314031805f1d663fcc1b2864b1fba45947fc536581920314031805f26ca17c29b6c06300be15dc2da5367a6ce46ea9b5c73326d31aec3ae536781920314031805f0be21cec9b2c57f0b6944968928258a5df032405e92eea6c702f406493618dee159a6dfc05f00ba35a41b28dbea6bf0f8447c535d87c2418a9adc16d03214d661a1838ea6af1a0c23d52f3819202f497953558f1a20242529353890a001c0345351a12604ca9a7c2d50ae51dd63ba8252a69b0d0c1e7534b885e127c242534984024d1e1708252a68b121c05c8252a68714e48c9d19310254d0602280e900f54cfe00f802500564cf6803859ca677147424c533989e24cde21c84d8a66b040c0c0815ca6670b6406c90c0a66303ac0c6809c888f16042238720a65f175c814532d85b60962995c1a90259466e0d1810902fa466a994c69b0e414c9e30791bb0a894c961cc842692eb023c0c9495792ea255c08f89d0a647017c02e81ef02994c864218857023e212298fc577263b1d0c390531b8e7a0e843a853198e8616ca1cac39520d94c5e0d992968b1b1c142c6863aa62b186c31b53138c460a6c3515311810a139a987c7430b5d4c361a0835ea617177c2e553098d6e026c165530787c21032982c04d01494c0e212930185f21b6a97fc23906c14bf611282b4a5f7116431e52f98a5a1b6297bc61b0e154bd629986d8a5e71ba42b352f18a5e17f2977c6f30acd4bb61128356a5d707bc21552e980f2054a973c4590c6d1ab63568758a5cb1ae43af52e38b7a1d2a970c33106a9450e39f9142a5bf089486c52dd843a4362328c6510e414b6e2ee9062a5b30ed472752d78e621d22873c33902b2439a96ac33902b20efa969c5df0b994b460188069220220d2967c7290eb14b3617c86dea597148437052c98e761da43a852c7809a028210cc21704321c82962c08105a61e9a21dc43b0aee11f43368476a58703ec2b252c180b208043b951e3886e478a95fc64b09154af610082289e430e9c1b04f1f9e3e17d42fd8f209e3f3fc42fc8f1ea57706e41e48172a57303dc95bc1b301a14ad607b92b3836a034215ec2e5057a4ac610582a8a54f1aec5f451bb80be4a9a8b1c04f2375110e22183b722c60a041af52a985fe102a36ec2ff0db9458e19e83fc888706cc0fd873b0ece0ff43a892a908861c7c1e391630d1a19dc957c9390b69110e954873b07fa06cc0fd876703e61c8c3ac875107a605b40b4915b0806033c22185b50b024aaa956d12b09094aae35484d888871cec0fd87670ea2456c955860f0b42110a955c1fb0e76182425d85b30b0219dc24c52a983662372953c0630b6d4a9607c80eb1bdd4a8e28084a52256122a221c73b0e461c842da84430d1a4112950c2ad05214a7e3328266a53b06cc945529ba2ee1e5a94cd101010d467e020919ea52f0bbc06852958d521a8a949c0df00cd4a46256858f0b851eb6256858f0f5a01a2947c3c707f94a3608081091bb54a2e17484028f5b1eb40925285822605e2940c7770f111dee02b877aa247448c148527b855e49e61038290a4db013c016522f8c561d04390522b863e1adc04982ca8fcb0b4c18287e5052125361698203055a0a4a4a4d0b3060d250636b83089273145493d492f83720f2417783fa8aeb0f242ba492387ae0a3c1e6491987da23ee1a183cc9167026c0cb4881910210aa44ec1ef24f122068e5861690cb186c31c447f84720d6a233c7690eb10eb6805894d08ce1d9c1d6893888cf119c440807f00fa061c0e1847f075a24e430b85210a9648aa1d6c07f075a48fc491926f125d0eb623388812016253403f807d0312047c94088b310ca1c641d6835c88cf11fc44e892f00fe01f49078923245e119c2ce926d123123761778402913b402c4a68723113a4a2c4a4489da0162534391807f010225043ac8769113a23ec0ca816d24d223724a0c07d0d4e1aa44a0891909ca11649378922913b402c4a6876712724a3444e809b25094a36805894d0ed2499c47d528b8eca4a263528758a50f147c369528580fa485c48c528381de1592940d00b129a485447d88650ed20ecc3a8527b887e126293cc6170c2610ac8e58426a4ef1ad43ac52738e46496e3b387589f0b1d943ac4e4f8e761d42723c5bb0b2d243603e808109df089415c447fa0c249cc49c84ef1c8e243492d86b708eb11d400f847e921b391c4869061124649cc49c85bb20162534391807d24fa1d643b289490a66393c274855e9c8f2434830892320162534723845724ed391e4869061124649cc49c84ef0b76402c4a6872300fa02047238f8505861d643b289490a663fb4276855e89df2434830892324e6) (q (ReplayFast.packedGroup 6 0x5d40ce84ab01ba018c27885d727123e747f58759107217e4281912906c635dc7e893971081368e031802105aa0b7c16d8f9925763dd26bbc19d01ba00cc029907c992705f40bd8063017a00646e98ee310fb13c404f4843833a46ca27cc87d033a017c03181a11d62324c02e849b1b46409c6bb814d09f2065c4214da380be018c6498d8989364d8a43ec1fd126e0374019849b019202f46c485610ace136c6d186f70936018c02f87251d02324c6908c6f032e04040c18ebd08ae21f26d1c0c9017a126c27685609b1307f449b80dd006636248bb87ce9b1317cc0fe80dd039e35de031893703fa35dc0c1849b1b124d6472284ad1c9536260318c6f1d0935de0bd80bd003213b404f41fd80c6017449b8db103fa37321c7c5f9071d35160c18d449ac7020410387769a8b035c04441fd80ba018c24d8d450b0e16ec2c78dc31ac607f402e806300be0314010814d1b1221746bb85b70bca05d20fecff500ba018c62b81fc9b37182c8dd4d63893635142c3806300ba163c6e18ff50b7e16ec6b1819700ba018c62b87592732018c02e8dcf0c1636469b3893c9ac7126c93e4d4580ba018c02f80c500424ed46c88d451ac635dc0ba818d1b35358e02e8063276a36446a28c57017a00646b1809f013a362435b81fd80c6017c2db8759083e182c0fe4d8980ba018c02f8d89029a05f44214d6380ba018c02f8d630202068c09787b7211a36446a280c902f6049402093391b85366e0a6906110ad364602e806300be358c0808d911aee068c8a493b29b2300e402e806300be358c08080611b360314010817502f205ec09287ab0f5e1ed43cb91fd025e36e405583c9010e36446d153b580c6017c93785b70bca4d9c490c9210b8224a29d9c039030204929d8c125275f1ebc3e24e8d830646fa6d3c71b0b39364615782b11b4e09e46c844f98eaa032405e84f91d1a158a9d6c6e90da54eae1b28838a36746cc03353a98566022a221c41508851e062f188290f7d14f63c0853ca74f1ea441485e2a74b080412853a38d7619329d0c7150b714e7e35d83e107fd4e7638f87190b714e6e253849f1b5d24de49b93998bba46ea9cbc0c7018a1dbc201539581be0b549c9c82d0ef61e1c00180669ee3018c7b89391a722129c2528fc6a7233f0c9c7c4af1f814e2e69684ad1a414e2669584ab1a414e169ac8758a6ef081c2b94e83844a0d62320d3850c823a0c7fa50c385b6430a9bac6bb1f8936866d08562a6b3032405e84f5270a158a492c9250b7e1a0c4a7492591d60bfc492494f929e0bfc480525f894a129c92f8607269e3f1a92fcfcd050e3ea28aac76f018e031402f860b0c0e3c94759883906c60d942018fdca0e70d8c2014f7180c601746d88db5094636ca7a7c0bd093603242b1802500323682746c01924fe3a1e35887589d0b409c8dd4e83a5364ddc3474e81804a0064393872508f539fe37b85629afb05b49a64d5b9e36129478e4d59a36644426aac74326b1354e9b3900b1279354603180611ee24dd47b74d4f9e9e12bc7a649379a9e018c02e8d53126e3a0c2578e84926f01740318d4f1aa63a1c24d89371d0a12b473f805d00c6017c304814d1cc6321c012801920c2179423b8d5909ee396c0c78d511bd924de6be849b019202f49b3893d0ace19cc49b8d550b7e41844904d55a6ce41cc49e4d4f9a9e128424d8d551ab6497c9b14d5b894e12947444d558936353c25084a7094a35526acc0c9018a02f40108175032e1bdc8aa4d578cde11ea6aace8d20c23a2492f8607271a3a026a8c17f1085353e6be805d1ab235446aa849b1a9e4e226aac05f00ba4e2c0a64d4f80ba01846a7806300be4bcc6ad864b126e1cfc333871b0b69354602e8d570946127c6aa8d5110ba0174621849b20c2181c9c64d5780ba355a9c6cff50eb14e2e30493899aae128c6aa4d7d8be635f29b7c809217e411c860800b025d416e38d87150b691b9e373905aa6db0b7c894534f850e3e9a998c25306c64dba94dc73f26d935f61c793671afa17f292fc02500321c9c392847b190946de9778758a2f700c483e509789423ee229ac025003245ea1c7c06300ba0e3c29a8db1095e3f0a774d29b01113af60c191b69ba7374c75e81811c25374e0c1817d1c0d368633f84788a6b35a425584af071e14ac29a849b00c6009400c8da11ba63ba423d8fe89ba7032402f805d1ba6053493790409dd33ba425584af00c63fa2774c4af0c66190c031806100be017400c8eaf1ee23a140a68f4f0066040410091110f0e1e243da87950f0604bc8fe822d03463f6c1558ee9082a4cc40fe8e4b02f602226d0c4af26ce36826ebc57724bd36fe396875c9b431d2c4364d69a6ce35a46bec5c10b7641844944d69871e01740318dcc9a97175c2f84d3d8d6e026c27e47858f0a12321c7c533071e128c9b3874b129d1496100934e871f14d429284a3094a34f43b686e70a661d541c78d4b1ad2018402e8d9e9ad315fc2eb80c7018a018c02f805d1bae16e432587430e7e100c6df88c89a9714cc29a85250946129469e87550eda1b9c1c78323018a031c030805f00ba359c6cf93651af61d0c88c84031b790e3e06480c500c2017c02e80530be236846b48dd705c2192c1c78d7d00fe068c3fcc7a90ff21b121c7c0c9018a17c402e80611b42375c325806300be352c6df838f0b72) (ReplayFast.packedGroup 6 0x16fc9da85b720c2177442b8535029a4c8c0f18d9320e223ac0ba820107c643fc6bc45d5926e014c0fe85d51082181e8309367124216ec2df893c8bab127c080849b00c6017c02e814d0b6e1bc4303883b1b0e067409787b70f7e1ee43ca880d0f9e1754320483b9d024e12378c85d26ce17044364641893e126c06480c700c201742cf8d9910ae16fc436864110c6192c9d68dc88c83032405e805d0c8e19c42468563000e136c6a284ed1a85175602f80630b6e127c24d80c500ba009400c80ad0906218c94d873f10ae16d42dd85bf039e21b40bd817d0cd6175423d8d7480a724dc08081fd0936017c02e80531b1605340ce86410a02120c6e88863025e4a6c3db8dcf10ae1e546e38453008221546a284ed1a8d190602e893700be014c0a6883b1b160da40ce806100ba367c08082871b560b5420ec0e30ef5014e24d805d03fa1bc46e8849d1b8e1904062805d126e0da408081fd0de2374428089251b7a1074063907306d207f4378805d1ba224dc0808501083a21f406280bd03f220f40fd883f00a642b40d58d69073e231241fc06100ba367c16a883e90fb017443e492580ba031405e841d03f220f40308d9f00a60b7c1b281a9215a21f6073883f850e36aa41ec07d00fe351c0c68d7a883b018402e8d9f00a6107420a8dab1b7a0b540738365035242b441d839b10791bc602e8c5b0936032405e88410ace1bc43b691b68de3126c06480bd126e21042b084db0ace018402e8d9f02020da406281f902f620fc6a3803910fa1edc3de87952116022406c8dab0de237549b982792692365243ec05d00c2367c06380c523fa04c48398dbc907f017462d849b1ab51906320805d18b6366c3ac43699ee201741b481fd107e4e6c6da483f80ba0da4628849b019202f49b08f4f09b624dc02e83690936314420f8d410072017c6af81011082360c0ce8d4522de1e5a20fd359019202f427b856124a6158a1b4c36901ba037c06a81fd094a128424d841f1f1e3e2c7158d771dfd107e1b480d503fa1284253849b019202f47b886f90ac638e427b8fba86d324dc01980671ee20da441f849b1d02126c20f483f8936373c49b805f0f0e1ed40fe84a51e1a3a9427dc19d08970404097438f835604ba1b4c1fd0942129c7dd41fd83fa018c1b48d0f071e126c9c8841f90824d8a1b4c38f03fa24dc24d80c9017a018c0128019050e112c1b48fa5095e3e8c6d080631aee38b406a803309b6107c3c48066883f0354031805f1d3a01847ab803300421e54044808b050205ec0c08f351dae0ac46d18f7523ca4aec1b28f9886d3126c2258e81071e24dc0fe803300c6009400c80df1b12040441f8d771aa20b5486587870f121e3c852908d0f061fcc1408d4f0402479412983690c8e21f427d8e1b08f618cc1168759083e1d3c33f89250e8e253a70dc87d018a02f400c858708da04940bd809d05560c1418384070daa07cc1da868e90fb02f40128019013e11dc0bd887c9c2713a480c8df7a4de11da41fc0df0066126c0318dcf1aa2432c3c387890f6a1e543c182811a9e20fc72484af1c9520fe1008025003220fc15984db045a18cc23c4dcf819202f4012801909d2368241fc06300460224045818127520aac157883f1d8615d47984d8981be00cc031849b00be3abc2578ead00ce1e243c787950fe635dc6fb8d8909b6022c15982811d25362602f806300c23a6416a80c9017a009400c856308f21b54321830705663a4a6bbce811ab703248904c938566021a41fc06300be3a4c7a4810123f9112e0fe8063071e20fc225484385fe104241fc83f108318248dd483f80c64e2c6c4444b889612bc2568fe688973fa42558ff2871f018c1c78f0b08960a1c78044f983524db2225c93700c6017c1c78e910202018477a8f0b03fa031401090cb05aa1e1c86987b523fa3c4c225817b09f2384c6e992bb02e63bf41dc927a89f324dc0fe838f00c63c2c225817b00be3a4408080611dea432c3c387b523fa1e3c3f982d501be02f400c809d05561034182444b80c6017c748810100c23bd486587870f6a47f478987890f0642343ca80df0066126c092858709f23c8c4208f1b08a6112c0448e1305023bc496084ed107d21060318025003211dc26d84f70112384a27cc06100c63bd406f849b017a009400c80230a4212ac6ad853508ee11ec77884db0c660804044822d1c260aac156809d1dfa15d40c8438f83fa018c02f84f91082210c1c7819d1d5a12bc757438f83fa24dc031806100be0e3c7b78ead1f4604046bb438f83fa24dc06e8033071e46ca43ec5870249210e42081fd01ba24dc019806300be21f41c7828710863a8a1c7c5f3071d21f627c81fd126e017c0318ead020203740199172908313e40fe893701ba031405e806300c2017c010801902f6060c0be88411ede3ab47248ee7033a02740b982ab077221f416282bf1e9a3e1c888820105b6448a43ec021018a05cc1dc805f00c63ab40308f6f1f46368c86591290f0e3f6486992bb24f23e1a420c937030605ec0fe8063017a017c00c84ab108237dc43e8ea8838b0714182484182f624dc0fe84ab0306018c05e80610032210470d887d1ed5210649b810102f607f42558c930306018c4208e35050e38b46bbd1712195210627c81fd126e21041438f709083368c05e8019013e027435b80c50042)))) (q (q (ReplayFast.packedGroup 6 0x8741a952f382ae0c8a969c50d0a321bf2960c58502e2176a95fc083059d4af608f8e679cce165288fc711223d3d3e21c8f4ea39f05d48e752b987c241c2955c34307f20f32951c72d0e6630ea94fc3d325370f340dc8174a533026416552939c06383c3ad8e0ca4f701fc03e92268e731ce43335279819a100a92fc21d0c794826237859ca40f0e641c252058032244a473c01911cd47ee17791f9837210028f5c1570785474e0138178a37b0cc41ab51b78ed6183a8dac73523670f843af51af82ca064a8bbc73f0ccd45ce0ac83c2a2e31dac7b9516f823e43ba8aac13b0b6d45260db810d02e9448e22285aea24303e42b350b78e3e42da88fc70d0b5d44361eb875ea20f07240c551038ada165279ac3191e693dae10e8f6aa1ff0fe41c450f38e761c82875cab107c22a7a86ac02d0696432e2c18720a193047c97050b78e3216ba856c56d2615428e2ef9062a027039c88f4ff78e463e127fac76b0c293fc62b692d29fd70c7c16744678e46119a7d2c0cb03f53e8e1ed8b7a9f3b0c641674f99809e13f27c3c46909f939f608f85929cf711c412486449ce739cc73e875b1cf53dd6525811f18313dce2a8860e87ff1aec1ff4f71835e03427b7c3211a8d3dae17c82ce9eaf047c1aa4f51823e0d627a7c23d0c893d362dd85bd17c53d263a687209e6b08f41674f318a661812791c1c9177d3c7e0d781f89e370c6c1674d359a6a17d42fd8cc09e271a0c3b84f018b26399e38483549ccb39942fa85fb1e3e163c7334e659cca3fbc2fb8f1c9a6b32fc2fc8d349d1716ec2de8ac89ccb163c74585f71cc93bfe2de897a9dfb03849a14ef5809e47ea778c0d723793b9e0df91f89dc706948514ed781c246d2761c1a521a901be070806e824f01040934d5b81c2356a41dc0e31075180e06b86029d7b1ccc9d14eb781c24d5275ac57f24813ace03e93329d63115498a494181ce2502757c0dd039d3ab607092a29d5706a48f54ea985be43fa42ac6ab10a93a7e08193b29d3b00ec9d44d6380b2358a74dc727263d3a660f186129d2b00d495e4e938a124afa748c0db235d3a3617492b89d0f00e49034e8581ca42da740c0e32219392e0189102924b06ec49245d5837617526a2c0391a8939263b6937e9c8b1aac9894e2d85ea4a7a70dc1c122c937e60da91d29bab0e9492b483581aa20d24abc7671c9d0ece1d992c891530bb4809432b8d4a0cac353894311521aac44f822512ad3726025824a92af01f404082b9113d23de339868b093122be3258774913705b4447c5db0e3e0f4a42cc07f01020f0a195c8a911ee223c457875500fa486c2718dc90a420cac3aa88a9115e23dc44786a700fa139490d8dc909c6148444d90f30d56136c30b81f1014637544ab845910b1226e03e88af09ca2256224859e911f1aac44785dd115e01fc03e9267113613942e7844908b2225c9358894911f1aac353888e91ef37e4454488f80fa020444784ef11ed37e66fc8dc9115e1d5403e84e30a42183a6fcd21b115d375603e80810d32378a44dc6ab0d4e226a6e4c07d01021aac353889909de24d248bc07f0ad615e42e8892c921b07a430a48b185320342457c6a7115e1aa448b48af921a1aac3548892915b0d0c1c348a99b9201f427186a5116a1aa4454852f1162148445687550bca183a456c8af247a22b403f85d11b9f15ac2cd4dc98d5222a2093c58f024d368e3d18001001e4ab26d0c00f0909095690482549b3f4aac3514d9b81be1dd26ccd09100cd365638f838a9b27424c0344d91806647fa6c5c42f0911362607780a29b0f0ab43f64775a4121dd26c1c51f1af707042f84d77840e4cb26bac11f12de16fc4bd4d6992aa254c2df895c9acf1d0c2d4838a9ac3305c22c8bfa929f00c44a74d5b895e17ec29f4d518f7604ca4fdc20105be09424fbc0e9240927d64fa89fb08b227da6a7c5790bb5352e316802c9a8f1db437e4d4387a61012649c6592675253e06a929900cd24f608a85d902f124de1ba90ea924b145c6a54921821a4372462c76b1d0d21f6019929290bb06f4201485b8412099a42ac29f059120fe8838160907b1e0c3ec46078092131403d43698e5e1d220fec3310e15014e32593468033032405e806100be126c49b81fd06d2006430384a7006612842528e9b1d563acc02982871bf23a7c06a883d0ac24bcc26d8eb70c960a0474a93a921924d2241ec05f003207f430384a70936129475984a11d564d6464b9399204e3ad2303c05f00ba126c6b384a3093e35946b093590c0e46ec02f805d188a409a41dc18319251bc60c6809e8c0700e474645d58bae05d220ec19d0839107e1b1892e80a73a0420f401980a607f400c84a5094e17540308f73126e0da49cc8ff70c06185c9a780611ee6040406f90cb05aa1e1c3da90a5050247f47a88fdd23ca080420a93308c0707f425284a722aa497a2eac053003207f425084a700be01742ea814d2732180c83085e510ae216c320c56d0b21180e24d81fd094e12846e78ff08bab2104029d39903fa014c6c88019094e129402f805d26ce21b40a681c30c05014e00c81fd094e1d2a00cc0530c0e07f4029849f094601742ea8dc5093619043788025003241849ab46f180ba3164031805f10da05342db90610c164e32320c49b03fa014c24f84a300ba17546e280611b3a0314031805f0042) (ReplayFast.packedGroup 6 0x38bc1588f369c2f385c15682b31c4d385e70b82af1e65295e1f083db14ad53fe1ed83bea9fb17741914f4f82d63d3a98ec57f2639508617282eb0d453e2617282a89e733e2471982b31e713c16a108f049d2300f474854fb867a0d72a7cc1b7021a0502a7bc43900592d5e5ab8b590b7e2d925abc5bd16ad50be22284d8911f188c4474b0ba85e170458554f587ae49729b2d365237553ce0c68154a49b146c24c4fe38e6a49327d4c3db08193ca67948fe308123ea2a78c1670bb52c2e5848b0b0b7a2c4aa77c33f06b953663a094e30e415326a6494d895e30f6c57854ed833a1dea5abc5c116ad53ae06080bf080153a63a190caa9cf29c42de8a6e867f0cfc1a0802ca9c70d14a7154e594f22a5c2dd8a86911f223c35154e3868e00b2a70c5110ac1537e4db85bd137153763ae87630e66536e5be83db17794e5602c9394a9835304a0d54d996aa0f9c58354d79f5e17ec78354d5828216daa69c3db0ec153463a18583068e1c82a67d0070b3553363a19076a86304ec1c24e8ba8622ca25c2cb85171a2e842dd8bb2970b3a2c2df85bd1709532e7d88f9108123c3a6d1c05b1b452d2e5a583e715f953261f083db15f1531e1ed83bca98b030c06681faa98706cc20054c1836a0642a5fc3a3070d223e3558519047a0b24375888e9d87081c76154bd87b60ffaa5dc52d0dc152de29594b6a97348b406894b5811e065a7a7c5850bb5223e164866f2055009631186ab053e1a8c0128f4f02da223c1e882f7038247427a7d4b51e9d2b36566852b158d52de22985bb1fd952d6355829f013608f416654b3a1a61f2a012c6230d560a7c35185190e4a52bc012871922ba52cc7a7872522ba0a7c31186ab0d461464a57809b26124f94166902b0cda190c2b384fc9e9f0a7c31186ab0d4614647a784d8a39b0fbc8e654b3a95e05b444783d126ca40f2a58c16507a145763559022804b0f4c1e6816502da0fbc068802509b2457420c9308a95f023c18f82caa95b0ec44ab52e982760e7c97454ab92c216fc4af54a98b6a476c2d754a78566253aa52c0c1017e100aa51c2f30519528654d822515d9527e12e838aa64b1dbc0f483ed264948ee1d2923aa9231164a48549d8bca48c2a4dca9d044a2bbaa4cc3a112ad525e19386fca92b087431d549387c24aa2a48c4571785523e2a9854101a152360418196a9170784a3d4d4b8e7e1c84315c62b1a9552260b683cea7b315dc9ec507982ae41e2a43c39927471db49d1548182da52049185485844a520e1a9870727b152062f788dca8ff08cc11f802ca8fb19cc61e547b875e48eaa3cc4970ccd50fe3a1943ea8ef1abc27e54758bbe277aa39d0f90a7151c63578758a8df19dc60e546d812e065aa35c5dd0ec151a60ab8190a8cf0ec496454658e021732a31c52f0c0951862fc8410a8bf0f5c954545d8d1a2e0aa2dc3a30ea1516633b8a74a8af0894a2ac3530e0e18e2a29c5330bf951461128352a89f16ec22b8640a89b16cc2da851b0be1138e2fc84e2a89716043905449a11a2012a23c04d03295116197931291bb0f4c46e83cea8871d5421545ff8b7a17faa20c52f200550fe1cf9076a87b0ebc0aa512f8b7644baa1dc191032a03ac050541587da5052a1cc01d005611daa1bc5bd0b7e26e2a1ac7310e5e2c92a19c7350ebd50c659d85bb16253a2ea188b98957f2afc5648ae70b762b5a55fd4331d16170455f5433958616fc56854318b822e0aa17cb210b7e2c2aa16c9e7138216ec4eb542b8032214a150d41f0799008e011821b05420342a14c0f920e9509e31382350c89509629785331579508e39a875c9fbf06cc0c84f19a83e0f3a78acf151fbe17ec78c4f158bee17d478a54218bf23e9a78bcf171fba17e47f1541f86920d2c016541d8c4e086aa0dc191032a03ac0fd5419824a423c0e754178d0630aaa0ac7431159504e3358c1ca8234f041a9540f8d761b62a06d00b1841502e8058c0ca8131c1c1a954078dfe1d7aa02c6190c71500e17f93a8a803020c0ca46df8eb61b7a9ffc3d726994ff6297808509c54fee35d86daa7f314bc37053f78d721b6a9fac6bb27e70bfc36d53f185660d629f7c5df26d54fb62ef8760a7d74b8459d53e9812e11bc27e53e78e4e4f963579236a7c71c741e653e186863a6a9efc52b09bd4f669ec863aa7bb021490953db8e7e1c82316c39f26c1097e12f862d04354f66224859ca7af0d0c1fb83cca487055c92153d587c2102a9e9c72306861cf43904f6f8d623dba9e8c40307994f3e1a183d4a79b0be49c553cb83c2065a9e4c5bb08ae16429e3c04f08f54f160e18610a787114c2dd8640a6c309949b053c1865e0f322a6c54d1a794efe18e9308a77b11642c853bb81d602728e7c175239e0f429dcc5570c214ede08f84591ccd4ed639e839d070d4ece8058a32a75310449d482baa75b0f5c83753a983060d629d1c32708494e6e2ec8720a72f032c0f95391844a3d429c6c3271a8d4e2e0e18410a7131cfc24985aea0ff0cc483f538583de184a9bfc22524e94bee11292faa6e705b43ac87110bb54d8e1a183ed079d4d863a088aca6b31c5c2ed5357810a13929aac01911814d3e025809ea68f0cc4989534384ca199a999c1c9260d4c7e98f8356a6630c74164532d85f20b22991c1c907a60f340ab83d72426103c04182f905954c7e3848594a627)) (q (ReplayFast.packedGroup 6 0x1c94a7282251e9b304c7a68c30abc71c8c39391b51709578639487230e4e2afc039952f1616577c5c2814d02523f8aaedc5bf2bb5577e0f5947aaa5f0e7ca9755dd97ae3d345e355db8b82301aaecc7250e4e45d289fc70d0e2206d489f53278bd24c9aaebc97b044a27b2aeac7230e4e275aae9c5bd13c557462de89e4ab9f0784a1e5531873e54c2ae6c70d0e2204e42d981b502992b8639287290b7a047c5704a3d8e4a1c9c51685bd1479572e386871100be018c2da55c98e4627baae3c0ed032d57160f68616ab87010497140bb81ce02eaae0c73507ce1d7aadfc6ab2b7b18a435155bb87624862996c3d92002102c147932caa67037c8884fa189563e82a94d5290059293628f953293e729344f981c914a53cce0dd8f32ab7315fca1755b780aa037c16987a4a16b102416b90b4a22f445c88855b58e8604ec2da541982020674a0c55b392aa28349748a20aa430114a9055b187ce0ce41de539ba7360f4a8e9c62923a5356e00380e100d21e4440b878f0fe6003c28286d7128244746ad83df081956be1598015000e1f643ca87831d3a08b430e844f0c6d22be28488aeab5b03540344ebb8bbe51943ae4e638c1e03e43094e119c2232640c18c609c2306040be8c629c0b38140c0817d1c21381670281831d75396e72d8dec9cc30a242154e599cb205fc7304e5b9cc605fc72d50bb8a1210bc24f90baab4f0604ad355ab893e10bcad4c2070a1242eaad3c49f0b1e2882ad2c7d10fe1568e01880868433086415455a18a2e175c99b559f8a2e4cdaacec5c902e9445e88b8304ab370b5c84c55998fa2074aacbc5dd20e156563e79593903a170aac8c7fd0b85563e040807f1bfd02ee16c80ba8fcb080c15687e4a15f0674857812cab1b0804129558b90021e72ac4c6ab24e5561e3469340a35703c40fdc1b103f53c5e07291aa9e2b3c5478b541ba83606c40c8558581e207eaac1c00f0ae700542b951c78946471aac0c50b0a0a17f27f2c6a71fc955fe3aa82c8aafb4d04146557b8d620b22abcc7b9089555de1d793a2aaeb176c28b8439239a3c62ab9c13b02a54dc606f937100d145160279145049555c6027824aaadf145c26c556d8e3e1c642d9496592ca16f44b048258bc605743e18824aad71aa42335569851e469a520c3f50845286e5208a1aaacb0c6442a43e9835a0fa48404a41aad229048058a430cee28fc35d93012ac955a63449562a6070f5c98155678b0616d2ab2d5630cee0ec43b48a3f084a0f5c1ff86891481558e8058a42aac30e6c0f0842287230e44836433b87220cea840c0e70a064202aafc04f29ed4a0e2769282aabb1ac491b4f6b89ce1b8431e80831ed5556e5859275157d366e16a8d9aaab3284c28785aeaaaf06bc07c90b0a26f039c89b509f8366427a88ec0552239555632f91e28feb039c183853b102e1fd2a8cc033020605f406e815d2a3201a2aa9c1ab08955546283934aaa9f14049a5554d85da0342aa5c10303360572aa4c5f703423abaaa3c10d0ba9550e2768d89013e012c42a47ad80661eb29b3c41b0eb14b8e217849f0b1e116a95cc0ef0a1a13b404f801f09b13f9631186a291d714bc30048b99ec20d947d848ab81be01a2442c78d00d117fe3149220818f1c7c1e740c58e7603142ff8d53018e16f4442906111d5221606387430e7e46ec2ee92b906d22322063c5ff115646ec2ee874326ba233a062c5ff110a22ac9b380c9018e031403180610e861cfc90288cf1296100c1f08fdb1ed2192c7f2868b0da522ae39d8900910b1cac3a345938a12080485d410b821604042c945ff8bfe1c5c2cd45ff8e76354c2ff88b925c622aa2ffcd53110a46ec2ee840700be0174aa3954902a6215c2ff85bd003239e46da8ea7023e550aaa4c3af25c6215aaa3d1bb0bba017c02e81c30bfe551c0a845ff8bfe215aaa3c1c30bba17fc1d78856910b1cec494886d0e761d0c467833100be01740a681e11eae2212aa2c3af02a5550e06e819d039a1f3c3c587b900d2000c0975541823e165aa9fc71d0e2a0e2aa9ec33907b20daa9f1d221053e4f8a910c6ab24411dfe100877f13f520ee01c883a9d6f140475b494185b225028e9c6a523a524363b7890c9cf71adc73d524b8d66492a74ec0d91d3954ee3b38e989d0f035c743545b8e7a1d9ca2d537980b24de244ec76f1139466616d91989ab303746ac536f80ae4dba85dc64b2176014aa9cc4ab006e01a2a9bc7dd0f1a019c0028252a55b3adc25290472172004c00192ac9a9301fc6a45067808e419a9f8d3f108210c7e18f830f01a154d61a0835caa670bac95a553180f254be09d81509fd7023c7f5552d809a063aa95c13d0b6a49342d95529a9c653a2a93c13b2482549638f925caa471c5c38c8116aa17507c01681690b06542aa90c0e90141547e1ed8aa8aa3b1c7438a83888c4f189c11a951b84ba086aa8cc7c30f11545e3318720aa2b07a40cb497d87b625f2745c1c108012c2e5858e8aaa2748e40d981b903253e960608fa4aa2306bc0bc550f868e05e2a86c02d02d23c62a85c135022d54261a194cca8971d0ca2555078d96508437e55058d961a8aa81c5e506450f06147815707815406156840aa67f119499f51d38d8e1a8a865c73f21953efe8e982a89f7b3eac7de875b1f7d3dde0bc81929e6f17c44928f3383820f3a70bce171eee) (q (ReplayFast.packedGroup 6 0xa0413a839f029a126c09a88b1192203bc26089f3197632e46598cb1189232bc2c7804101be0b5410090bb23ca01b4661878d23821ff465b85c506ce1d224f9c17b093605f427689f29933200c3fd4c47a5c64e0403649f381de1d5c6c4809f05560b240178c99194a327464d820113e601b462349f38f1e1fcc4f9869f217632b264cc0ef2a86480a648c13500f2077c0aa802305020a1c4588a3d8fba13224f9cd05194e1fb44978d1a8fbb0134392872708721f72458c17b029a017c24d8757096e12ec2d48a3d09b61454ae68c9113e6326416480931162480a648ccc11972312465e80411a6a324264cc17d13fa311c6548cab006632462818efc947b05ec04187112052176c0ab920310aa061c4f9c7230ea6185c39389f3281627f62fb85fb1a6127ce3a9861702f61ca42c7811f1cca340c4f98ae505fe2ada3eec4f108f91b3627b920a804701e40ef81550046065c39287230eae1ca46248c410cf20a04143818318960b3c62789fd05660da44ff402380f2077c0aa814d093600cc03687890f2a1b340118e110fba28f414082870b5231bc66887df1a0928f6019849b00da1e2484681030246467c3c687d1032e1d4c3098c99147a12dc6488c6e8047065c02f870d0e2206dcaa39203021a16bc248848f0e1e1c4c25b827505020a1c02884bb01fa008c0164c999a4e552465c46cd83be065c03c814d0e1a1c4424086cd2a8e16ba366c49b006601b43c4908d0f2a077c03c81550ea638443ee81030d9a467c30b85211932035426f80889933130463646cd83be384424d803300da1e24846807902aa1e543ee81030246065c366858f147a32446368c630982066c76b8c7099234e1c4a74a3d8e4a1c8c51e8a468fbb32646308281050e3a1c64d82b319411b36019806d0f1a1ff439385c525ae56ca0efc079093604d438687110d9a5734a6e87dd0b6a05140ef8c51006601b43c4908d230231a474f8ca31922551a8c0c51701d64a0c8c084c883bf537403c95cd0d9a163c0ef80330072315462080eb286a07e20efc7110e1a1f742da814500f2077c62854358a2e13c4a1a41df8b1e1f74a6e86cd00f2126c09a806d0f121e540ef84c901f214446fc856502f6136c9418c6d01aa02220efd4dd0a2e1f74388870d0b6a051468780790d9a1f7424d806d098219e43c888170f121e54388870d0b6a0514a9894dd2b9a1c9439391810182034c07580f703be564421c847d09b6551caf38c711952060404455e78b1e3ab428085390b7a4c54af1c7250e461ca4574811f148d564600e804f04ce0a328c0c1f9230250d6392872708724cdc23e85d7288d46062788c91924a06523eed4dd2a6201e42d481510fba163c622849b006601b43c387b521a612dc14082871922333c681810123021fc46528d19125e25346794c45896e31523eec7dd00661c9c249953109361f74036878d0ffa1714a1a87488fe306a422547dd80f253742d481512a6204d424d8c45097609d41408287020231646268c4b189e1f7482387fd02624b5c2e247dd81ce080416a87250e4e1ca43ee87f104a20d946298e1b18ba1b5c6088ad5044a0c1aa6ec07909361c3438885af0b660514a6e8c511a2a12ec019806d1a221e342fa9590a9bb163c957c4b71a193ade07b82ce8d9b126c2f986cd0c123adc95785c3103220743fe87b510261e3403c84c9093654c42d48151050e53746488c95188a57860709538a9bb112c0d480ab016e444c62c8c53189e14fc70d86d718b94abe03c8eb70be6126c2c78c55006601b489fc78d0ffa3dca75bc4b7227e1ff403c86cd0c121c3438885b5028a343c6888eb718a144fe2f9849b1ee7402c2e346cd8ea6183c3868711065312ec2d74135a55e076c345813483b707bca3d4135a55e0ca438687530e22572c89f949703b6034436685b30c263dcc2d7813503c605cca81902883b71d4c0ed85eb0c25525e3a985e90a92183a366c5dd227e525c35c86cd1b7e1c8ca6e55058e1e1d5ca8254978ea60c543ab86fd255e1794304913f0bd6525c84181910b521c9c392855108ea56ac805955b8e461c9c3948bcd1592490608f8a28a27f572c92092af06521c4c1e6913f0bd617a415280d0a27f1d4c309860f054a44fa920d2af0652556c1cf95df0e1a1c4c38895cb248241dc2f482f301a1556e957955b2bbf1d4c0ed81c10c25571646e83fcab2f0f5cacb55abab56348468684a705163152ad5c49f095a343c1458c56ab4f4a5c351555b8e1e1c4c3ab83fd080623741e493a385ee1a8a957c70d0e221a2c33993a3255d525e0a6828b029d4e8e39387230e1a1d4c3ab87290e2204ec9d1900b292e16bc287851d0dfa0c74af2955aa92f1d4c3ab85dd0a3e1444a4b95a6a74719cc49c83292745569e39387232b8a2c2a9d1c7270e4604e4ae580d1062a04d43a987572bbe2e141d7947b03c24e8c81b83ef05de0bcc17b81730dfa158427684e92bc2578cad58ce3193a569c63255e38e4e31d469495a71959578662b8ca71a4231bc06a810303021eb2ad5ccef2b563432aefc7110e4e1c8c38685af0bba04ec58584072b89290e521811f18195716391872726ba2e1289fd13f2b961c34388955901a10ca6ae2868b065157163a9855d2b890ca6aef832900e61d4c39187270eae54bc58595e101f21bf435c95e2abcb1ca43918727157e) (ReplayFast.packedGroup 6 0x482a09ac8031031008e24b8023026a163c80587250e461c9c4f683150be63114a1643158e4621b438787530eae279c2f594970d160c5463486172a0e48b2634c7250e4e154423a86e91a510c563a983150c2e148463443158d721c8c436868b292e1c343a987570e2248b418a86fd0ce6182463ac9390b5d31a639187530c2e065c2a8808309ce272a2f5c72313ce1d4c4f88c6918ea17ac3708c8d136654540f48617192313b4077850d0ac5323617c87230e4a27b43ab82ff0c7a25a410e82cf1ed6026c4e545eb8eae1ae4387872310da1a8c3a985210dae183c30b85eb0bd2079c0f4922d0f3e4a5c4d982a51a020f6c4d14c758e461c944f687530db2148430785dd246a1d72634c7230e4a27b4622c679262a27ba570d31515d9286e8058ad693fb18043ad86d892b3089443244978046125a43ec1e90c25053614f8918826b008c39387290e46053443e813512e121f6011814d023e125e80595d4829b1c9c391895d1ad219e41b48958826b35d4394872312f619e4082c36912ed008e01183af020a01e40a8815503d6053409a875304e61094179849723bd077e1398424826b041401183af00f2573c0aa814d0cf207bc20381350e1a1d4c394871103be0c4c212828d07ae08742d785dd10fa163c4fe85bd14362b8408f886515c527f631e95e290fb1c8c393907118320ffc60b41df820a008c1d780792b9605540a881b1029a07ac386871103be034224bc70d0e22077e28b85ae829b041425d8023075e01e40a8849b255e3144688858f008201b43c687fd0b8617d42d48d14820b008c1d781350e4a1c3c3a987230eae0414031814d00e61a3c32c8289092e10ac21281d92b4d05361d7815102aa06c40f5872300c61c9438787530eae1a3c32c849701a20c4cad38424820b008c1d781350e4a1c3439187111a1e1a3c323814d020a05546288ead1a2240d42d7414d875e1d4c730870d0e22050c2da4023829a008c03881df0e4e1c941b3c43908f5077e0a6828b0e46008c09a814d00e6077c392868f050609dc1448ccb0c8e343424f84a91a1e344466f8cff092e158c10082d509b6094c3ec87951d3a13b463441df829a077c1458d0c83bf053401187130e461c9c2c78bcd051609dca668c74829b077c09a8023020a27f40a6887d147a01b43c390a510060e7c39287230e4e1a3c13a8281050e191c1b38c450b1e2f3463ad2d7161131163238d2119c6333c32c8c752b1928f625684af1a4521f601181df13fa053409a87250e46311451e84ad0d1e197c32c8281050e191c6718d29199e340c9a4909110f928f60ef813500460414036878d0ffa1e1c8528c450a1e27f40a687250e461c9c3ab868f0cbe196414082870c8e32346718cdd0b1e2f2c5c185c305fe17cc51e4c8d8e461c9c63a825304ae0804667858f25ae2f3263ac2e105aa342a622c02303be27f40a68135020a1c9439195ab00da1e1c40190a50d1e09d414082870c8e0d9c6728cd11a0a288e100845f85aa094a1b3cd8b0916122467180b9002a094a0a6cc910e4e117c1b384af144649f40a64a238e1a1c440a285b4829b1c343a987230e4e1ca4388814d0c2e065c55f955b144616bc2de95471c2228821b3c1050892117c1b387890f2a1c9c392847509b60a041438cd31a0e1f7474e8c7088bf1c9c392847509b604143a987230e525764026804f127231140a68617032e16a455f845f144612bc65e8c711a622f160d0860294472f1408f8a22988b051462284af00da1e1c3c487910f6a42943ca881718ea32342258659050e02dc66c9137199131d632f86470cb20a1c63a8cdd2692342a63ace9d22ce31d2622c64700aa32546698c710cbe1964143810100fa03546738d331a0e019c10093492b5e4a024fec1df026a008c08289fd18890d9e392872700da019c25784a701aa34ac690836718dd32463938725189313a423a4c458e4a1c8c3938d0d0d1e11d43238c451a1e3ab42748d10988b191caec86590cbe01340278d1719be31a4665934901aa36624fec1df00461c8c393858f095a31120efc02313e6077c6288c550b1e312c09a87250e461a3c32387270eae09d41438c4d189e0b5410082530fb21f843ca880d13fa31242548c591922310416782b31d3a11545404c918a1e03bc276856298931c8c3938c45a0162f3251eca6f0ace157c04982ce93fb315462b95ab1b15077e4f98c4b026a008c39287230d1e191c393847509b6314413a8287189a313c16a820104a61f643f08795101a3a74620804d03be461c62b49f3850231420efc7250e4e077c24f84a318aa31641b3c4f708e9077e39287271b16122462a842d08f5041639380330072010462a927d1881008e03c813503be05340aa802304ea0a041438367020a27cc51e84b70b52311465c8ccf1a4e117c0d08d5893e71c8c3a98617029a1c9c224858f099216a4a05845f9a6a27f465e4105893603bc25d84c108be0104082445f98aa32e46718d031a42037416a88af1b2234a48e08d18820b163c4f98c57197634146688ce500da037416a820123ca1e1c3c487ad214a1f540098107020a094c22f861b22bd27ce2c780ef09da27cc0368c49189a312c62782012176038c62e91c10a26314c2b2819f081217ccaca81cc93e71e1c3c688030ffa4d2c2e184ff116317cc2b2436780f2077c0aa8023050e))))) (q (q (q (ReplayFast.packedGroup 6 0x364e7b58def212648046f0911900fe00040058ddb036e06e46ec8de91b2647f288cd0a71bba3dac6f79093049e48046f081992c0601ac6f982df05aa17e4889878d0fa2102c0e950a79ed637bc849824f240237840cc91c1035e06cc69c8ddb1bd201fc16f806aa1270384afa424fabea429c9008de105be093c6f490932bf1429e32390a71bda033488c92ada3c637aa88cc0372bf9429e88c90a6a38b12748e250a79ed637bc8538dd9036237740df8df30bf237c430884a3027226e288ccf6b1bde14048538dd9036e376c03f81992402378402c81b11bba03940de8de905be430485f81bf1be60334065849b205a1b542458e930c8e1b4c6fa50a79ed637bc8538ddd0a02039495695f4a14f3dac6f78501240237848e081af036634e46ed8de901c244627b5d5f51ed637a40d981bd037237746ec928d214e4e5682390b8a14f3dac6f481c11be606f46ec81b9251a06cc6ee80dd2bfe4e546f690a71bb601fc9008de100b206643c691111bbe58143d250a78a16429c6fa5605a402378416a9604a72b3dac6f481b91bb601fc0d98ddd01ba07046f981bd1bb24a349008de10332141c1c79395208e37943c691112c1557fe24d84c11bd600dc6c9838e9ed73dacaca50a7887e324a7b5d0a71bb206c46ee80dd037e37cc0cc84091ed6074c2fb8df09ed7429c6ec81b11bba03740db8ddb00fe48046f082df00b206643e687cb218e20b4aff8f6b1be9581e36c8e80a14f48046f0836505be58248538ddd01ba4eac8f29606ac1709f46ef56098f7a422c9008de106ca06649b689fb01be581e6ef960584fa3792849d093222557f69008de100b2066483e807f1bb606dc0dc95fcac0748046f08199037e07046ec9601a6da37a2affc0ad017248046f081990a1637cc0df81c12bfb44a46f44f6b815a02e49008de1033244a40db8ddb0d3e378c1038f6aabf7037cafa50a7836206bc85355f9837a06e4853d0a71bb157deaad8de8abeb470469c55f384ea3782853d0a71bb509be1378de6abe3038488e55ef81ee1beaaf6c2731bc909c61388422ab2b3794a1ac2871bcd207e6fa86d70a0a039c32382d11f46376402b81a9002237841768de3103e4b12008c1a900ae0d9489290c1219e1f6c0088258a24b002c0069124a0a31b5c07382d105e60bbc6f08de3286a377c86190512b29404e36b9012abd737d406780c10a0a14242858def1bda37cc24a84930c52474c6cf85e50acd57a607d8def0a02140c9ed8deca1234244034518598be14042818ded230a37ca8bcc4131c350a4616982ad222e45e414854e985e6317c01381132bd21c84a74873f04cd57a601382f30cc2556c133502d8a0640b2af3cde704d6377a13fc27f1bbd1bae008825284ab129412a86470dd61b4aaf1c05d01e60342aecc19f05ae20b212bd09104ad57561289091222549b621e926cab9b0ab46f155cb80220942ad9c0e100d156a66f282851bcd569e2518df0ab2b0ab4183559186f2379aac6c5090915556e1b98de6a6ef02049bb55079bc624bc6ed5435a92e50d2a6fc64b0a1242fc3ed848729bb0054029549781ce0b8425288aea86f0ab441947f985aa01643fc481f903e1b12a1acd3904ff09fc6f3542d9bb24f6e2d48df2a25344a46ec538189b64e046f481a50352376c6ec954703ce24929c0c0ab016a066462f91b926ce100436a869f077214ec6f191ed10214d4e2218de6a5c709ac6f352d19bca0b6407384a5115e4abe6f0920184ea379a0a3c147225734e449bc4a71be1110e49b8ddd22b605140868ddb034a37a420a94a5088524de0cc819b0342067c6ed8df31bd253e40a385a91a7237c46f684a7126e42fc3c59352926f24dc6f194f90fce1fbc8958de105e609ac13783af1bbe37941fd8203055a0ee4148512b8b5224dc6f18ded29f2051c69c8df1094e168c2d5805f18be44ac6fa82f7207a386c202840708260f1c6f2872106121b54900512bab523a4c003912aa503014c6f651c18516379a8c9c64b085e14242464fa38b52195e3ad8df28ca3195c3284dd1896e324a6e3cdd11b8e12947f64dd1893a12846e849cfa85a537ca1b85c1139d3be62fc8ef899431ac418e8ca096a33e8c5dc4b0397360f6c5b34af795ee2c0c1f38b5095ef0f841ed8af6a30b16842d38214a3032c041f38b4ea2bf03740e651379742287c08f8aba92cb25944b450bb8b5a1c824fac18113e93dae1dd82969e6b33540118c7a9daf14042fd84a30a7d3ab608090ce999302046644ea9809e11f2732c0d525a139860d191849cb708047544e1181c212bc8c9853e9ba7008c6214da7a1f214ea6ccc04d2bb135d63bd936f1ad3004c242497f87a606e41e6497d92fa25fa6acc31d1a67087442a47398c521ce257ac3db07c22bd2698c11302e5349e2c7849f136d2bc61f08af09a470074015847a9a3715dc9ed4d19810a047c0c54d158d6a3cd2680d50303e9332616e90ce998308741634cbb8392104265ccdd31cb532de0bf81ce869b00ac014834c995b1ac47fb4cab88da369c9254ca7857e0ba41e981b901a132963118029053e0d2c91083d30a3205c426c4ca3853e215416680ed013d328611c82c8993b0cdc08c8354993706848824c958ea6185a646c519233931a64f3852f13953116880883495af2b5c22c8ace8bd7105470d449781c2037c683431589e2) (ReplayFast.packedGroup 6 0x1eec3fcc6d50dae46e46fa47e5a1261eee29d84db265d1ea6014851500d615cc69c90930932126c6ec80ff22a515ce01485150f51096684980290a2a12640358dd90356140c12c84bf1a71096601485150932126c0358dd92a2e03fc097877b208e000444241318a2a57d412c8de52bf600a42b984990c8e545c0988383a08e54dc131c65f1bc1096612c8def005215cc24c8021049e0e0c07d910f1ed61e7caf54259805215cc24c86472a2e424c6f891c11a721eec09884af1bca1ef4823826321161e346f08069000a09623ddcdf10262411c257878d0ca915ce24d8131208e1e348e08d390ae637841318de50cab57ec8894263849e317c1c182e7215e098a2b9d1c11a7204c4823878d0f7a422c24d95170caa15cc6f280ad070515ce24d95170ae601a232ac8ab0ae70014128413180d6376407f8130870701ac6ec80572a2e03fc014838305ce0ba41728de11bd2378c0d48081224e43048498def09761264323932b0f7635da1c1c06b1bb2545c07f80290042093c62f80d12bc6034c07b8d391bba067409690cf208e01fc000878d1bb601a408981150d350b1e1378de084c738b46fa411186ca0942035c38300d637d417a8de102220bc46f182eb1bca0bdc6f488071bce0d8c0868ddb077657ec08783d50502377c16382ad14ae1f92088c38300d637d417a8de1021a376c17b8de905e2378c1dd82072a2e3b0a035c38300d6379417282e71bc6378408887d904c6191c861426382221f641c1806b1bca0b9c6f082e51bc6081c940838300d637941738de100b215cc0868ddb00fe545c08895f70f42424c6f780cf005212ec24c4111821a376c1c1806b1bca0ba46f482e51bc60eec1738de1040e545c8f6406b822237b40358de1238234e402a810d1bb60e0cafd8573019e01fca8b802904c657dc24c90c1093609fe3c59112822301ac6f091c11a7201540868ddb07060bcc6f482ed1bc60eecafd80c101fe093c2848ee302f6044420384091bba47646f34111abf61f94af3406babf615cc1c180cf021a376c03f80290caa37cc285806b1a7209fc6f681110c8e1ea625f8498822357ec088427fabf6192c088c52504fd01ae2b98059021a376c03f9517218242fc3d3908b00d637b43258d4300a501ae2b9810d1bb601fca8b8383019e0444087802918be01ac34dc49b208901ae035911d0c8e00dc9564655abee57ecafa857300b204346ed807f2a2e43042d48ded126e537a2b9c383018204346ed9517004202ac0d381a51be637a481e91c105e637d469c8de10b5237b449b88ae870704346ed85731bda0e0c0d393da8707008412794dd01a21a6c6ee92a5070637d4af78de50dae141406986551bc204346ed807f0f521fe234dc3831bea57dc34d47a98ae637b4a6e810d1bb601fc08795170052191c24c905523c612ec25f8df11be637ac6f791191a711a6e0868ddb033601fca8b8021049e537406880d30caa378402c87a9102e15cc6f683831bea043c014869b0c8e1aec24c9055093612ec6f98e851bdd1a6e32a8de12a2e008412794dd01a2034c2b98ded0222043c62f93771bc61a8485d4573870637d4010824f29ba034406986551bc204346ed807f2a2e192c284869b1bba066c40585729a870054246469b81a647049528657ab4e22bc69c438398be093c086810f0222195c6f4869b0d3e1c841c18d42a9bb53748e08d3901be5652a6ec4ff0cae37a4a8b94dd1bce0dd422154dd89fe19546f08059021a376c03f95170f4e430484590bf0a3237d428a850d1bda37bc32594dd09fe569c2434ec3a3da1f6232bc6572bf2043432a8de1021e0444aff8ddb00b21a7c7618de2abff317caff8df30a0e37b434d90baabff317c34d85ab0e4157f634f8de2abf3008412780d3212603442898dee8caf00841278df52bf2034c84980d11bde144432b55f99bea04346ed81a50caa378402c807f2a2e57dc86090bf1f4637b432585738ae61232afbc10f021a142c2848df320aa37b232ad5910ca94b4613992d08cab0444087802704ce317c39f86550e41545e16895171bea009cafc95f70cb6099aafbd5f904de379416b95f69c5b009c716869b29a1545ea8b95f8abdb0f246ed551785b257b2330c6612a2d57e66f082db1bc60b8434f8df4ab5302d40d6844306ea37a288dc49b0bea140c8498817105214e426d9029096e17246f5911b0bc54dbe26d9028a237018c0d081ad1bba37a428a8e8d1bca124c28a80370bea140c70886d50dae46746fa511980aa17d42819093105a203c88d90e189b640a42e493a6a05b068481650af8a0a14246f7910f1bd90b8e28282e32181429e29c84db205242162e485e29ed70bac8704d9381ba01a23dfd36f090916668458d76849f57d41278f6b1bde12bc6f8424f9ed637bc849824f0a0637cc2cc96031a7116666f892011bc23dac6f7824f0a0637cc0e08de9037e37641b281b51bba06ec94690930bf656a4857424f9ed637bc84992011bc2066412790a71bba44646c98de9037a06e40e08dd9251a37cc2fc8df10ef604bc17087bf104216642e34d939ed637bc849824f1b2634e488c90a71bba48046f0805903320b7c3d287d1210a37640df8df30bf2074cad4c4092b5142169008de11ed637bc849911903320b7c84251199ed637bc84992011bc201fc0588ddb036e06e46ec80111bd1)) (q (ReplayFast.packedGroup 6 0x6a46ec95952402378416a95fb06c64d4a32ad1d30ae516662cc8de68ca70aac1834599ab5206ac6ec457389821236274856286e71294ad942f5806a4242176c501093a4632171cded1bc214646fa94972be909be1378df1095e146c0308055049e37942d48dd90caa1e2c171837301a10b8e84982f305da0bd46f48de31bea06a404082e286f33b9c6f94373891a37946f3812d84d6377c3c787f30f0e434c01083731bd215cc6ec8379105e04b40cf8ddc8ae71e1c86983731bd209ac6ef878f0fe61ed40d4812d06c604ca096c0d3018204b41338fff230a378c9528d871bb90dce060826b1bbe034c127837304ce3ffc0ff82911bc51236af3803501a601a213fd5fb04fd0fae21b95fb0a7e1b5c6e88df482571e4440b878f0fe61e1c3da84af05aa57ec12785151272478c6f5911b1be616a46ec83831bd21fe4184840702560fac839813287d702dc0d187e51bb504ae01b8787214a1e2425782d52bf6015417782f71bc637d404088070a0a20b46ad812b1ac50e0e6ec81a922510dc625384ad1bda40846f542858c461912131cde72be650d46f28de704c63774afd86b90a42093c16a828b050234e46ef820123ca44441b187870f1e434c3f982852c0e37a414895fc85cf4aec6ed42858d720bdcb038de884c737c407c95fb0a261a7c1738de30f0e434c14282631bc10b9e8e08d390a26444c25684a71bd637b432c91e2850b008412790a5100e0d8c8ad8dd906ca37a417b84152331098e12780612a9a09b46f1894d1bbd04be21b8dd0825b01547ff885b1bc6377c04082dd006a41f2094c6ab059d045607d8f6a80d7377469c80ad016e02e408a806100d637846f28de7025237a48bc8363212904a605680b700c24db46f04115849e04a4175913a80d701ac05680b70042093c0308de110724eac00c83631bd2444c70d878d080e045420287d1251a376c1dc81d30be604ba094cddd1a72379403584ff049e04b46f081291bd2098c14292110cb61b4a142c3631bba102469c80b709fe093c62f85f1124a376c88587bd0fee0fac6f1869d263a0dc46f342639bd2102469c80ad01724b8c6ef865b222e3ffcae641299bba34e40968de100d604a4492824f00d64a346ed812f0772556c2024129825213fc127948f242246e433286632b7216d2096c06b015a02dc05c824f10724eac1b18de91c36101420383b9025a4a346ed812f0be648440e991b904b31f443239536825f02dc6c185c9107e42e2096c021022b2494a8a85d480d70bd417b8de1275637a2010c24f004200a40358dd9025e37b412c8ddb022a13fc28485070a0237d46f98def0bae136480f89251bba523c17a82eb05ee37846f28de923824eac69c411584b2376c0358dd92a2e03fc010824f050a37cc09682631bea194c28f80d1022a37bc952914b1bba10746f24115825a0a146f982631bea194c246806b1bb2545c07f811529da377208ac12d050a37cc246812f1bda4704ad38d39022a20343c89112822b04bc6f681151bc2569c01082631bea0a146f98a4d1bca470469c8d9b0c8e01ac6ec951700ae04b424686530f4606a46f491b90dc6093c28f80d104b2376c0148485002a175c9c084d884c704b41428df3004209646ed82631bca452c6f7812f1bda04546f0848d2a2e470432b4263825e37b408a8de10c960a146f9812d091a01ac6ec95170042098c0ce8ddd2382284c69c94971bdd04b608a8de1025e37b40358dd92a2e0b9c09683831bea192c0088de905d20bbc6f28de320a2430c6f787e1101a464c80c8dea825b033c08a8de1050a37cc0978ded00d6376407f80ab212657ec6f78de50ae60bac172812d1bea378c3de864b0b310e0e08a8de100d63764a8b80ff05ee0bc46f48de303520d9489942e7850a37cc12c85d71bb5045608a82e71bca57ec0358dd905e637a40d482ed1bc60204a8b8382822b0a146f982591bb60454089806b1bb2545c07f802718be123432e8df50cc2194c1338363219e06a4a748de88cbb197413b8d39025e4b446f6465d850a37cc246806b1bb200841278def142614446ee80d1033a03d469c82851be609646ed812f1bda545c6d184a11bd6175c80c448d8042093c069909301a214446f74285a55e12346ee865d1bca04bc6f6869b1bea192c0358dd92a2e379c3d480dd05091ea60d58262891b1a6c6fa865d1bca1234174875b1bd1123612c8ddb0042123484995571bdd1a6e32e8de500d637640d5951701fe0bacafc86530ef50a161428d388cbb57ec246c06b1bb206ac0978ded2a2e098c3258df5091a194e04095fc891b01ac6ec951703560e0e07f877a84c7202cac1848c84b301ac0ab9523025e559a098c65b1be904be12c8263238234e412c864702620d8c0358dd90052317c1b2812f1bd2379c05581ab033a068c6f98ddd1bb6146c20a8113022a24bc6f190c3214a1e1c34d9112825f545c09782590c8e01ac6ec813106ca37a41c182590cba194c09883630052006c0108027049e317c86a840487070ba41778de51bc657ec9bb412fabea02b405b82590c8e01ac6ec951701fe0e0c097457380d63764010824f239603ec6f4913106ca378212cc0290a2a126412c84bb1bdd096601485150932126c0358dd90042424c12c8df30ae634e43d480b7033a06a40d18ddd1bd2376c7468de5096e37aca9c8791102e) (q (ReplayFast.packedGroup 6 0x36006801101a6470469c8021026201ac95285030a0a04b46f98df51bc20e0c6f385eb1bd101ae01091c1028e004407e8ddd00d637b40068dd91a7202ec6f0812b0f0e1ed485284bb1272191c37590b88257377405d8de1001a37648e08d39028e004407e802100d637b406980670256000c6f590210c8e4e54a9b40bbabce470469c81471bca04c400880d30182093c88887870f1e434c3f982151bc6361c05d8de8842b04c4010806b1bda197c7ff41478262008405b800d1bb2004406980c1238234e412780fb215e37bc6fa8503025a37cc6f08de722f25802098c02106c604c46f080b7001a376400880d32382425469c413186c602dc0068dd90022034c8e08d3925c6377c9a89110825b01ac6f691c11a72140c2828df31bea1994137406b801a376400891c10a0214242838def254a37d40358df28043008495740bb84060a42010c0bb001a376400880d30182470469c8021049e051c6ef8201042a1e1c3c690d3214a1f4412883631bce04b46f282911bc604c420384151bba06748af90a902f601fc1734131a38234e412781471bbe080400880d3018202ec10a8787214a09441b190d3025a37941488de304a600346ec8131125e4de40d18dda842b051c6ef91c11a7200d400880d300cd051e1408de6826300346ec801101a6470469c808100fe02bc6f18ddb083e4252096c0bb001a376400880d3238234e407b8ddd033a42546f38363082604b4040807f2a0d04b60068dd9002203dc6ee819d01a6470469c8055272504ae8e08d39006e004406991c100ce34e205dd2af001a37646f481a90022034c8e0936d1a71003610a812b214a004405d80fb1bde034c06180c1238234e462f812d06c61d0c0988de1064a201c0a38de3068600341708df50d3a1c8412a85a51bd900360988de1025642940968363100e378c00880bb064a051c3a1821501ee377406991c11a7201548f282511bbe003413c882d115a066caf64215802257a405d41478262378409590a5025a0d8c4038de3002202ec15e8ddf13f653ac6f44131ab2204b605d82c7049e00840a08011017603dc6ee80fb1bde034c06091c11a7204b46f685a91be205546f981a1075e09e4201806f1bbe37a41f183e123c904b60958803002202ec07b8ddd01f637bc06991c11a72008425285011d2637d434f8de305b6368c0d0844306f104ae3c38011017603ec6f780d32382198469c40bb9be2379405d8de105aa470469c801101a604ac2578def026209641b8412b825a37b42d48df31be2470469c8de50176378400880d304fe1f3c40981311bde140c2fa853f07d61b5c6f58df52bc219640954131825a37b42d48df31be2379400880d301f237740d085f703a6379c20384091bd20dd4a52412d9bca02ec6f082d5025a1e1c40190a50262051c32b8253002a12220a3c12d0f0e200c0988de50176378416a91c1002242940108def01fa1404242801504a20d8c8ad8de682634704895412da38234e400880d31be2129c88940bb8042093c05d9591028102ee00880c118be04ec05d8ded0b4a16b410a865f04cd02ee00880d3238234e405d87872222579a05dcde50022034c8e08d391006379c0a3826b1bbe44440968647091614240984011ab2a57ec1718ded090202ec008851b0b3237ca008c0111bde0b8c6f68063238234e4aca92011bc257ec12782631bd24a5c6f186550c8e430c85287870cc346946f84655802237bc1718ded238234e4aca92011bc257ec6f884af0256444a131c0bb05c619546f640bb802237bc24082e31bda018caca92011bc20b548e08d392bf6093c05d8de304c637ac01b84ab2bc244743c3878f001a42943f982510a2a4a5c0688de905e237d41f0894084c702ec6f180111bde0b8c6f680632b2a093c28a929701a237a4178881f05c637b428a91e2817700446f7848105c637b4aca92011bc20b548e08d392bf601541278081040e4ddc96290c10c8e1fa43c595e11bd610dc131933b093237d406780bb052e101c1ed91971bd1098e8e08d392b2a126c13f401184c6004232ac1a9035a50b2008c2e31bda19743238df50caa37a41718ded09025654afd92011bc20b540088fa31bb119561718ded0a1e018c8e08d392b2a48046f0824f252e378c25d89390c8e19548618deb214a00dc3c388ab095a37c2240c2e31bda12046f786610cbb12ec49c44818cba37ccaca92011bc20b54afd91c11a7212041c18de905c637b40318505207a37d2330c24f05c637b40318661216213fcaca92011bc20b54afd91c11a7212041c18de9252e57aa330c65d1be656549008de105aa57ec8e08d3909020e0c6f482e31bda018c81e465dab2a48046f082d52bf6470469c8481070637a41718ded00c6093c281850b1bde45846fa448185c637b42d48df30a06142c2408dee8caf192c24042e3a38234e449b82e31bde56549008de105aa470469c95fb115e12061318df485c756549008de1238234e4a4b8df52bfa48046f091c11a72565416a85012bf612943ba8647292e37d424082e30cae37a417b865d0cc2477c6ec466198be06ac6f986e7237119769008de1010214048e08d39094a565416a95fb00aa1e8a32bd2011bc2081c0408501238234e4252959505aa57ec02a87a30a02470469c84a52b2a48046f082d50cae09443f090a50f0e22ac00391ee8caf) (ReplayFast.packedGroup 6 0x7bc7f2814321b606cc35187570d4a20cc8a58e1700ba365403894d89c2f0174038915293eb0ffc54d48338eaa1d44a2d87192b891a560ab81490f52256c07881b303f20fcc20d82ef09a20bdc7f282f305d249bc0a190db07ae1a5435586a50646174c727914b13ee191c8a1828308ea20cc8318b0a9067385c4198f6d1c3a27d4738483390663df28a5c0790d1d340638e86312295256e07881b300ba135406847a9829203c40d981571a011c564ad811f12f11a5617b82ef24464d9a0a4c4d50f521c7438787150d2a05228a5c11700e200b20a4d3670366055c8a581492a065612809c5052025452e9b381b300ba03c406882f302ae540c6f8838b29020ff23d4c15700ba03c43d484d504aa13448a586a2a2a70ff4a0f88dc8f5313543d4514b8d561f5ca1d513b85060d82899c08105a64302898c0fb0acd00ee7e78f411f8e3f0c01d8f60a2571c7c2bd857d28fe0d7a894c23d0521449e14e86312a35448e39993eca2370f5c82f5119837605da660c0831981444603c9572a21f04ec1cf925ca1673a7485990aaa217538c01686311d3543fe28c84d8a1af17a430950d1851e56fa867c71d0e3642ee09e8116a16b01740a84e63a49a416a0d8c613028a06c47315095a12a1f3a857d029285e16d26cad52505e63652505c04f0c86461a504ca0b141142a6118823b0059427e07183052b4a074a84ac7b92311282e1ed83e71415398e73181f30c25424e4eb895d023e25ea848c3d92345423e229852b0b76165c302818309cd420e0e48fa8a0ef418c87485dd25e541ce33b8938a0cf1a8439042dd85be0b747a9505593ca26c40e4895a9e4730dc7918a4a8b6315fc19192030b61414638c85b4a03f05f47d44ff387b643927f4c3e720c520de0cd88369fcf066ca8c46eb806e1baa088c2df02213e8e0ce910a8ae714342b94ed781ca3b5a68dc7271a353dae04095b69e6f03bcaa14ee38ede4e1243ec76f10f93b0e3b686568f5301743d44e938a0247123bfc6b7259d0e061c0877e9c5b0ea497f4df5864255ea6f9c0312b5937c60a191aa9bdf0ba484f4ded8a1a4a0a6f5c17d2a9537a603e958e9bcf06dc84146cd81de1b326f2c05d20cd378e28b8f369b9710fc8914dc7803645fa3c0c781089532de99a93af1d3d1bc607586f0906f035c65b47e1876a255a329c7b90fb6572c8fe42ed855e568a01dc03b05da38e201dc20100a642943c3803b06e636d411482891f210bb610080530fc2203432582ed1f761f6c3f782e1043a093427888371f220a3407386d70ca654826e1c04d087213c423c48378c964d248528787106e001c1b98dc2906f192c9a487e1101a20dc6e1c2891b691236286848c883310643ac494981b225240434d958e2e3652163c2c71b8e129c251849f1b890b1e1638dc3095a12a46e54dc39fce12bc6e142c7858e3fa26f0d3831f811af617e86bd0db5377e17c92ca9bbb164438286369bb70c940f2842a9bb3177c2fe4dd18d6e0f2c94c941e8d5b1c943564dcd8eda487a6cdc6b91b7d22063b7888105cd360e1c49149079d35de0ac85cc9ac715b4a3485cc9ab70994903449389261cfc2bb85ae9a87078c30a4d398e4a49da64ec1572a05317ea9e8833200129be3939252858f0b1c7f9477780fa015406a917a8453080402c82b3007601f43ec95af0f2a1e0c3bb87df193a08a252bc4d501a217bca784a4d810a0aea4fdc16d2875274e17886d29323020486b497da9ae3ec210dc2a7043524de35d864e910b3d4c1dd8f5890b70bcc13348398c364b9a41ac3ed06864922417c1eb0f790a163538284903f207c41788390be616f4a728679106a2a6a41fc449262920e633b88350d1a29d241ac6bb0db217d49b5482f903e29bc3468a870cf22a0c35d940f0bea36fa40fc5f3093616ec2e0853329ca19dca078a82901748d43b04807a0e21d2c2fb840c8ff300f422d958b01111fde30c86ff25ca1a8a3f5c57929051fa61eb86b90fcb17743b147bd864a10aa377d00b24091b9637786e50eb11eee06093968f5303c498b40ad8b86206440e88030f9e121405b80ad039d1e8e28385f7090a04d42e14793a052405c264477f837a0bcc1fd4775897646a2375c4ad2a9243446c946e79e2e423c8cf46e382061eb2365c3730a024dea363c04b03291a7612e94cc8d3711642ca427184e2481a332c39f04c20fcca184663853e3294012929e8cc31aac23346578d62487a32ad233048e0a421cbc39720d917ae3b59288808f1cfc1329077286204eca84871f0e261c742d985b529d6146c0e0849501a253641748071008e0a322d6c0cf05d60b946cf4599859a146499c448b87520d82244c6ab053e0b32240c52f0db104de09b834321fd110e36385fe883f1b2c8e14047808e054220ac6b7059d104e54e8a970a5e29ea1f5d5d313a50e0e28b92b286f3152c27e43718686543a173c76f24890b8e0d69080858f371c2558dcc83bf1da40ef93b4857b1e4c3c387eb106a56b4296830685231ad4322427f8d723f92137c7af024909ae224925e848b09141af4263817a557ca1440c5818a4d9212cc503035a20b212ac2f7256d093e4be83e107ce264210ac1832169051e08083650efd04c607291e0825b0134a7b412b8a321b4a05dc9cf1cf101ae27680a28043025ca86401189e24b1a006d2af1bce003416a82871bc9)))) (q (q (ReplayFast.packedGroup 6 0x53e4a0d5139844a29e27efc1b91fbd3dc61929138803300647b8514b8032452a86dc01921b5442e00c910aa257006489550a9803242a252bc01914ad220600c88809ba300646e84655803219521c1c019070518ae00c862a9a9700646a540478032011a20fc019083d008600c8020a1630064858412d803204b28f7c01924d947b600c955e822b006408a425580320952653c019194d479600c94d8a3c7006491950d58032435289cc0192271478600c933c85430064150431f80320c7a8ecc0192ae9473600c9556a3970064aac51c5803253ba8e1c0192a19470600c950aa3770064a7b51ab803247328d4c019299d0cfe00c833ea34b0064a4751998032538a8cbc0192971464e00c947ea31b0064a0f4f1980323c628c2c019262d1e7e00c879ea2ff006495a517b80324a5a746c0191d19227600c889c862300641885179803248328bbc0192459284e00c8a12a07b006481e431780320c5a068c01901a1151600c8544805b006401650078032401a8afcbc3032e185c04185212285456e33b89bca2af11644da50dda4ea431610e90b5882a4f344595053909248826e6cbe91786218c6e68bdca0a32fa45c68e6da55229e2735c729251132ee17f8cba9cd3006404d88b31a7a555c0ca4dcd8a5e3fb26a9c28f0d453536a3490e4993b1adc04d82cc925308746fa4913821e43720c7c083031d23261d989ba915f03bc2b1486d8e3a0d0c70d86a2814b0294982804b0509219ea1080ed0659218e5e6949117c5218600c84d70059215e9b986991135214e39088498032455a422d241179921060478d5084ff0a3c13f4739875e108a377c28f056d0326355875880bf54440cb40198e7200641d887392592006202ec68508f9006602f805d08921ce400c83190192211442486ef270e2182377c6850ddd018e1d2884080bf006413e805e80bb032437780190e720c9c17c806300ba132429086e110cd210613e83608b270e941b042e185c2327229ac42f08b50316217859280bf1ce4031805f11fa414a05ec3a700c31dbc0f784268033006405e8061018a1ce43b781e910fa565c2144019803201864368739075e431490240198e72018402e8019043a0a34429839911921d2200cd061003103268af8738803302f429a85210e72018c030805d0192214c1d7828100321a2c9908d4d1cd639a473680df05aa22bc36c88668193017c85a932110c502f629a8739074a02f43b78841085502f629a80c9017a215c489868b23921592489c739019202f42b392ef1b99215e6a987390a6a148406480bd10ae41444948567122616ec91d81c30c09215e6a9852110ae4e642fe48579aa61ce402f805d0b7a46ec42b85dd2a8a070c300494b848e0b3a4a2c52f281d2326398872f0cf2232229ad00b0a6920fe7e18f610c963f3a29ac53500c601748ad84c9128a19e441f894aa2b71a1429a50c580c2017414686850cf208744a28865129541463428679128a252c39c83a500c20174146821d10c914d683085349b7f1abc90f45358a6a214e39c83af285514d602f805d02a2018c030805d10a60a3429a82c69b371dbc8624d638bba21f2298c531214135562ef8d62921f1aac351490b8d4e1d62356c76b0d5924260ab909091cf42943c388aa91b7140424248cf8b921362465c5c902b9230614092628e73006439c88cf1216230446548cf8e721a3433c88c11295232e33b86791225230639c88c100c6017c8dd905b0bba366a460c8e700c2017c8dd85dd20e20f5c9af83db1192355446d473986d2230439c886c91831a3439c942a90970f64a8090008e731ce41cf87390032212c46083b51225230600c884b25ae230220ac09b0829212e42588e700c6017c2db85dd26b9212e9cc87391096018c02f905b1b3623249b5868b1195212e1da88ce8e731ce442588e6920306840e7484b80c2017c8ad886d2376177483883d707c20e144254863a3761774031805f20b642d403180611cee39bc6cd88630c9636fa45cc8b91d4d23f638f905091f3167438f835c8e73239c39c805f00c200641c283d700ba1a0c34686771212242c432821d20de0a3239cc68911f21a344738019121e46d403180610d721aec39c890a91f31a349aa48e791fa239c031805f2376416c2ee88f90d1a240247ccd9b26d623e26cdc06300c2366c8bb48fd91fa1a2c473497583ca25d28b4c2a707a5458614f924707a21c741a181c122ca488210cc721079608628afc3af22b520be1d7882ea2b7017402f81509c57456c71b80e71c55456e06c80db1f1d35d661385df18611efe6ba800f0f7d454e2e98517285d0dc61b883cd02f133260808cc8a2971d0c2da905b0e3e436a8a1c45909cd2d4e1f38b52a1b7512ca94507d83c606421bcc6b706f140ee0d981f89edb141436b853e999306a46644e7181ee105c19641b18ece15fc4ab873b0bca06c42d94e638c2e06d43074e1d8a32488270bc623225103f60f680fc8abb157437e4d958d5618c414e86a29aa30a7c8a7411183520d946a881109a6301fc8b44d0183720f1c6984bf781be015416c850920f92fb65e08bed08ae2fda64ec0d5115d256e05f80cd0acd20ce731903a8d2b16fc2de8a708293055c0a486950bba327481b93590f5315fc2d9469582ae01743d4814309ae1a5438d8d008d2b1ea40ab814912b60bbc17b84d70d2a) (ReplayFast.packedGroup 6 0xe942c9823f06ba3a96267833e83b30e440ec4de19d4a3ebc1b28f5e83b30e949648de0827304e40ec95449bc339ac6f08dd50d1d37867cf8e6b0abe0e946a5836106ba375411f8475074e0cfc24a8de09f3f0e946d5c36104660d741a0836123da167a6d4d535028136966d58da5095a12bc7cf4da59b5212a46d24dab9f4236aa9dacfdd09563f524e4d3b5139212842558fd8a76b3f4c6db84a51fa1432e3148d1ba196346c01653afa95625a2821c02908f50cee19d9043080937362af8dcc93cb2fa45e1852f17b926d64df89b50a5e26e24e4cdb9093a36ea4e2c9c913ca14b44e2537da6fa365a4e4c52b0a6627229d5c4cf26a13e763558f9ca7333fec5fe8c19296e30da9becf5d094a3d7a095c12b0d4545b60958fa790921a8a379c6f30c1a45b27d0cfa11f4d426606b909885633cb470c82b11ea507d606080cb03e9425e06e81d28f7b1dbc3de4de19bc24df484b8db2a71f4e3c6d984a31b614e3e253938e88bf0804114845ea72f14ac5fe537da6fa12746d750cd819e43329cac52d08a64c4299fc4571bb948d63a1813b2469407e8f18785a3323a6a219c05b08661e1258fcff3203e43ba506cafd141a2bcc58f815929fd499622484e6a253087465545318bba4f12227c44f0a61426e297848128c64bc4370958105b2068484d4247a3c644a2122c247048a499499f8473067d4e4e14795b09bbf377c20a47158e2a27529c2c71925c54c3638c92e3091e0cfa148c31d0d620a428e5cfff051944ae07294188cab44ac2ce429185920b3c7ff957c848b4c3432a82910e3a0912310c0cf2395155631085548abb1dac2ae4f6d81ce3db2176c0d505d944960589124a38f03948e353838aa251da738c2e91ce116663b495ba873b166435141df873a077a15ec0db0579051e02c81469cc30424730501385b2404a412c1a710494e0622993de94af15fc52b46cb894a1b2a138c39904e144960579124a6f7038caec4131834204c2651c6ab1945445e06f9116a38f14048e3488f8d56223a34ac69529c9372e39d8dca889b113430e8636a6f314b48014695a9ce1a542e08a7e934f269c2df89a4a6ef1ac45374f1b8d6e024c78d536d92fe4f429aac73f0e3a4d5419f5365a2ee064241ec83d04a5270e22b8455138511ae235859ca6bf469430a53598b7e27529aac4950ccd4d4e11f8360a6a30ea48e2446b88d646a2790c23f1e414cf60f78154a65707bca1e49ad863224224c4c98907c226b2990c2d526e14c5e0dc9164a60b05a401652f382ca0a9406852ef8e621cbc59e52eb966e16f459252e786c208fc8e252e38e3e0d04a5452d5838206f42db46258c4a0b22968c0eb0595122e120848aa58b0ea4a7d52bb8096065a419c58310654ade35a9022a56b57444ea52b3848608d4016494b8d6a252a957c0c1019e1592956c46324594a96392862329a12ab655683db156d20ce3a1952a8c4b4d3c16545558c4a20ca2a1c5550a86034294fc31d10a94a6618e829f26114a5e1f69486a51b006c050455b83aa109a2a3c5470ab60342941c3f707f20342237c59b200e11bc2cf46038c060aea023c39f008d4a060f88399064a108a93bc3ed084d497e1f6839926c148b68cc90daa0c70bfc87e43678aa2105469e804f06cd29de9bf8a769a970e94a7d4d1b8b02352a3dec1f10f7922061d78880925346ac1504909875e48ca44ec3af11391dfe3148d1a874f0e9c8058b1316c2242492f8bdd0efe4914831477f874e402c5f18b1316c20c8c4848a29179a1dfc564922d17991dfe3b687290efe29e48c1949126ae2f0a3bfc76d0efe5244ad8828f125218f292fd06114522f3490290c91591481639485ea92130e9c191900b16262d841f3873512122f7490293ed20c548165f18e6b159248143b686b106421d6492f926da5ba105292fcbcd17c6524423a8d0d075e2702735c76d1cd549161f390a2a4834dfc53c4909a0160e9c19181db13810c8e805924117ba2e345b08b1307ce1cd49f6876117aa17744848322a483402c1d3876b171a2d8458983e70e6a184a39cc1ef0e7148d62f287a88c2710340e18612a2731dac2a886168c2751ac309506397aa353e1f390630bba353c8d143a7a0c20e9a876d3ed17b9353e0ab8d4ea0ef0c64abe8f9c908b1dbc87643a7874e402c5f18be916262d84564833920ee2114ae086b90d760d5cad88be721a244e283bcb1307ce2f3491a907717a948d61f383390e6a15b438587610c3227042ee85df0ebe2f74ad886b903c60a3c30987550d4548ce3b792eaa45b0ce47ab43a7874e402c5898b6122bf0f9c83b4b57a1d20ef60ab94fd0ec10e9e1d3900b16262d841f39232874f48b41d38bcd17c62c4c5b08bd50e6a0ce41f3856d0ec21c2c2ef86190ebe0ef45ee86b9051e07a43b786a30d52457a1d3d22d0e9648d41d389cf10fa17744c08b5720e148ee3149294a46b22044e781e1246922060f4888110f92d5e1eb83e716ae02f44c9523396262d845ea92d5145148b691992ff245948d60c88de7029d48b6578922ca4670ea45a4522da01641425a4d00b13812bee36786d101a12bc65788afb15e20f9c5a45223a1b22d8290cc3af24314846186831b01a140c6060903083e7030c06681f2863f059418f405f80be0652906c62927c1377e6ef8d3ca40b436489cd139159148060de85b8a3fb)) (q (ReplayFast.packedGroup 6 0x91411c43a5867653241d2927d12950e9695489f484734aa411c8a9a867753241ff8bbc84830144120926284734e7c4c7405186c2014405e807307560cec11c900b074a532435583ff177e2d1c9968b7e874b1aac5de8b45265a2df219dc07307560d8402880bd2016532419d83a507fe2a745df8b4716fe123e4258864874b2ef461f8b4529262a6a1b0c8c100e50d0604282b684a71dc48bb819280a319e403983ab0d1e01cc1458253068208e40398051050e10541afd06108e90d06028825300e60a04931835f20c211d41a084d10749014605e80730756014411c926306460ff412982ab0caa191c1a7828704ea105480594c9047e36dc7a38f671f2e3a5410082d510790cfe5dc82ff15310cee54c83610675014631482530caa01cc1d483ab017a0a1c140827506be1c6419f80510d9e143c333405186be0144752927f229a065a028c051012e22ba19fd26307fa0cfc247824f1391123e931835f067e19649aa8051012e0ff42c494c9047e123c7e984af1b6d16266d283fd0b1247143a54589891e1bdc9ac89a7275e1b5c801433fa0160cfa1b0cbb907c22d0219dcc3d25522ee2129c07304ea0a041438361017a0eac1d4906104a6498c191824f07fa11d419d902909ae1622129d26306be191c3548253059e026475242538646093c1fe825320161bfa129cf691f363d2c16a820104a608a472084ed1b86123a37fd3af13e24aa44d946f393da115c4eb43a58dfe013402f436180e60eac05e86f300e60eac1d4855f20c2273c23a83a50e964e6411f8fec86bb26dc8ab89ba86b7012403d433b86ba0d6c19d435d9fa236dc2538fd486b712b424f8db8852350ec1ad805e80e753ec039835c84671aec4f7407384664b9c00f87190e3e01cc148836104721bfe1a0805f1d4a50ec1adc0a1017e05e219fcdcd20a10a462f292e7087e16ba039d4fb00e508be067927880e74b9c117807304660a4400f80290056133c3528fa709ae0cfa148c67305210cfe15480c10142017a117c4cf0dfe0cfa115c22b000a08ba19fc35b0cee10e43a3868d2276157c47c80bd058e0d8410e833e86b708cc21c8747017a0d6c26984d7005237b42b280bf01f23dda039c6ff00e50a4611c8e2d0d160a423a3c24105091bfe21f92e68b1b165c2c685908de71ca43b8918280e701cc26792e68917030406186d286b71bcc1b04073846614649738029003e0d6c71680730d1219dc36980cb09ae05e4a1d407386b60d8424592e70872146405e86f300e61a2c3a340738ac24504039815488ff24942dc435b86b64e1423f435b8e524b9c9c2844706b6090421c80bd0dfe1cfc50686e90de71bcc1918283058d283628c86d30196135c6e390df0b6d1d1e95786790da51cb6aee95db1e9907b603981ed02a50cfe19f872d17be2f84586939f170d1cb631e886508b22fb237fc73b088d0cfe5e48bcb17064e7c5844233867e4b1411943a588ea0e9237bcdc11fae12ac7f04233a5fe08ca2d8d00b299108fe7fd90cd182508ce11f9205067e1bdc11945898bca16c2119d257047e255c11980bd0b122bdc37f8b7b187a2ee4a5e8c3a8dff4b5c59e83ff167d08ce33b80bd046619e41914233867e4d4c2c48dab06c208cc7d080bd15ee1bfc39686290e5216fc5a08d1b0e3e1c64900472d8e963e7a37fcb67145a2ffc8738b228b13283419f93531b5602f485e868d06c208747d0863d0c72219437f87071ac21d1c8c9858908b21cb497b8d6125ae2c6a396c72d1ac21cdc58e50bd847e255c85e51c5a99216fc5a550bd8d1e283633c8a0c96972d2c1ed83e115e5283619f8dab0cee4d4c05e832306c23e8410e833f26a642f431c870706ba1c7c8e28719141947162df94910c79283605e91c5141a480639a87610bba16bc24a9350a38b53242df9193a5ae283285ec74b1ff618f211fc23f067e19dc34492d90e761d54973802b003e18bc2c08dd51f42032c067843f217908fe11f833f0def464c1b0423f86c236ac37b8241047e087480591c509ae19e47cf863d10ca358237bc361047e0cfc9d5900b017a53246d5920106c20ff412084750ce602f4191872912721bdc14189c8a40302f480594c906c209041918dab07fa0cfc8c984750abe4e647ee8fd31ff63d328c9c23f27554336229845717f13fee22a845717dd3e8626b935093cb3fec4f24f21a3760a12735c54b0d5213f26e3cdc7028137368058b8d07c22c4a6a5c7670ea1123e9da8dbc867f0d8411f835d0e320cfc21f92e2874b402c6e64391819602fc196433b9b7a12847ed40bd87220e942479233017a0c4c031807903de054c0de827d0675123e6a583a520da39ac1d2835d0e321c7c1b083911e424d44031848f0b5e09f47d08425219a135c6bd4fa180c61d5433c823907223c849a8862f0056018c03c93ab087213249578dd5855204aa1c8c3a500c60e441b0835d047e4c326d4c7190e3e070490046f3850613221f5c74b06d20faa2c9c45918311086210819280c70e9489d806283b31aa409540638722375473583a506ba018cae783410e321c7c1d292e725923e84a54406387220e940ec806324661dbc21581dd03e2164c39486f30d4a107c9c645938b2607643b783a500c648cc21581dd1b520d7438f8719068216d41d289570482464c7d0c4950d1d3e7e5238c2716f6439c5a041d983b2) (q (ReplayFast.packedGroup 6 0x2e4a4c3c98707c226aa166c29b0599410e00d9042a38b111c26c51939c6a35042528e369f370d8c9a08289050638e47c88f4105aa3e6a893c23d20ed1bfe4f286fe9fd70c6411e84149f3708a49d24e89abae25a2103c059040d26463678fe485b7145c2f84207840e0b6c4c84c6998d227c231fc72508c611c431f922c9c2f4b443124583a326160a4cdcd150d0a266c34e92a5025a385a4cdd193063208f43418d150d6a19bc392855f13ca41dc12e82611d12266c7f5809514ae20cc7cd91e306fe436a744c683224e273c8498e88a32734543928099238a1a748c951c59a2a026411e86850d6a1c9483b825d2327188c9568e16a24f08f42324e618ed23982817c7412685160e68a87bd2416385a1a3c3470b05376e3119127050926d65f38a9b187e4de45fd490d8e7a352a052c67f121a255c3379061136a424c4e480a5145229245258473145502966ed80a50019376e4b480851395272639286b3204524363b781e91b36376c2ad927706263dc481785e913924694486473983de1dbc3ae875f0bba0f5c30a87390a424b328c0c449043a0a128b6c6230255455e02593baa29b15b42e5510b899e442a8a0c4cf005a4acc89dc4710509449ea1c8dd4a223118c2389198a1f750848b650e7982e047c5244841950e047c4ff436186860c743588d51243a491c14f808f07f243541b0431b8686487492383f721aa1e1418d8840a1ab18bc0b488492152025424450cd82b22b7a0ecc6a903b2164c958828c83bf0d0c1f681dea17b4dac4cf4ae188922b8285dc6a525a603427f0c3451fc1427ea23859ca0a32beca3c502f8ede366c2ad84d51ee1156e1fa855aa05b48248d4500183c251b27fdc533281d3fb61a1921c93cb279461b939717d13f86118912695c32b8498a8a9a95c34e1c57045318a9639ac04185cb0a62062a34ec3450d392b0e1a18ac29faf2bec94a4fa19f4e146412a4c99865a40bcae34535993214d27cfc29d1d49160e2c190ba9f371d0c419944d0b0200b202fc09500bd0b8e16f82e29f331c7c86d4f978d524fa4799c4cf1b5537363b58d4303c61aa49298e6328da065c389870f1b9a02447994f878c624a5223dc04908f53ddea36847a9e673ccc20f4f69812e3e627b3c0971f0d3d360b483d29e9705a47d34f479aa209f42444ea59e9e21822a7c54f20e938b604d8e2d032d398e0b481909cc30c642154e5981ca43ea716c1e503aa0c64984829b1c0b132c068431f863e35426e6c4cf252a0a9c0164dc7899617c259ecb3d1a593706a5791aa88570ebc2154dab8e8a470a4fad4f902820d2c1e749c9939227d40bc4da582b23fc268dc29f10aa12242678099231a0a841178b4e994f0cbc10e8bfe96170a7c26793e3243a0f443728dd08e970a7c9b64745854e0a82398c7450e921cc43a580730cf22c2a651c3af00f20c6416486792395328614f921d1c3a48ac8d54c45853e17fc368936c84370d2410d4bffa43a4eb442a4bf58c5247925f6c5c920512f2e38d85da96cf0f5c9f649378c3624da4e3c9c713a2114c4dd435d93860d723fac6d70fe926d61cc89b4843718c410d4833805220ca329c3650ca50af601882bc828f00fc0a34b5781ca40b2436c3c510d9194e16f8652969f03b46534b3d8942349258dc0832a292c26355885509123fac04a831f2356387438e884902d2491a580c29f1946218c00d801f24d62bd438e929b248d2bd670e84d8863f0a7c1e893e30a320c7a3c2c6ab053e48844bf8afb025511ce35d92f881fb1db494440758ab201d407e434d869a111a09ec743027a160ca264465850a188c23984650f092b0e12e821a94830d0c8874a2d873610ae0f0842a941b0e6c0f0911080bf006c02f49f5a51a54524e4c1e90321125668d802d0e3e12542dc4555827615524e2c39b246526d60f789a78276053a4cdc1d51481252e3538725204523e615391a88867141c21948c18a5a509456141f18ede351c30b8e6303e2107a1cec29f073922be62291d490df0b5c204909e90c7328c0268488907b1cfc86a4781840208a4029474783561e02397d009229216ca039c0730e951bfe2af8fc68def30c452381c917710e4e606845917e90146028839320d9199e17c92be84830bdc1204233846627c232ac81f152d08fe11f88628b2709741308dd48b13164c5fe448f950e2fbc0428a328757381472c800c87531a8c31784d8874b27144da4373806a0dca1b0c41f0d450c8e267802c848347e474585da8397093405ec61b0c9d01ce3a4872f0e624baa028c0510cfe01cc902805080e702f403983a906c201440e58ca1051e090419183a52002261a1d2c36100e60ea44cd4323969e56c4580424180e60eac1b0824100a2072c650828f017a0ea419189a32002263a191cb072b622d52120c073075602f41b0874b0b82090419141cb80e602f41b083a9049e072a19dcaf52301072e03983ab00a20ea419d807307560e9405e836100a20ea433981cb16f22cec5d98c31186a123c54b41cb8b12263c4d183390e6a10343af840b0396071cac082d910de21ac3d2836d1cc2468a2c4cb0716aa1cd49f68b5717550e9603983ab00a20ea43a5833ba0c21a2c4e74245843a1632120c68b00a301cc1d583a900a2402c4f84239851e531a028c0bd00e60eac120900b29920144342866f0e8e0a1c1d4833b074a) (ReplayFast.packedGroup 6 0xb644a484e6868b1ae43f286e9236d0c3ea03863685cf29241488b1f17790a8e18e86b114de1dac37e85210aae154460b8be717f6114c27380831aa10a461a282a316fa0a4419086b1061e0b9c7b783f3186a15742a491aa87e70a441518b7d061e0fbc1f8834505ce3dbc2a18bfb0a8e2f9c1f98a49211e3b0c60b42e7861e0b9c5a2873507ae4b921f9c291291627ba187c9ef2aee0a461518b7d068a0a44187921d053e4f8c26783d10a3240ac6e8430f868a0a8c5be8291061e1aac14f93e30a32122c8158624861f0a441518b7d068a0fcc14c830f07a20fd40c6914e87eb0a441a283f3061e108c1d789ee87e70a441518b7d068a1aac90e829f0e3a04aa148c2a316fa0d141f7829118761ad414f916c85230a8c5be83ef068a1aac14f8291280a04aa19cc73507ce1d7c35c93931fc90a8e4f782a318520d141738b45248a26b461a42a38546305c1738d4f16890a8e12d82a305ce2d1487489ef02ae43d2151c58705ce2d1419c834521ce0d5c15195b0868b0fd4210834527ce2fea1a2c42104e20fcc61a83450a5610921a2c34508aa10965f3868b08410d1654d834526222922210c34507e630d41fa8c3f08422fec2978a9b14922fec042889509cd10861fa842118760144570859e8843375c1fac25b068a439c17392e116890fce44e89ee87d711241bdc59f1ac10d161a2888113dd0d161bd8c17068a2fec61a83eb18761a149c08be687d72a6c0288aed05ce4dfc5a2437b9536014457682e7168a0dec39380fd187e0144576834517f60b9c5a29275043a0a143428449227a2f9a1bfc6b91aa656c21bdd37f18750d1661a82e7168a0d145be84d11852428c1eb84cf1b5640044f743458e6a0f9c9f684d118510b9e17381df16fa27bc1ca8aed21b2528405d8c3a85cf077c5be82e713de0e54576833303c20c640c8956102ae0f5c1df4313a0c2305a173c2e703be2df402890ef15d90b9e0288aed20c2439a151c28f0523087418c918a84e319fc61d425b80a22bb211aca11023e2ca2109c5d72add0766a078978827b096c109936c80cb07841d785171ee206fc09e806502a504f6144813c8333402c5a3413d880e0c9c0bd83af03c2145c7b88199038206ec0df82e7084e10846f68273027a07646af82351ad635cc6b790890ca61f3a11ad0952112361472d8d8083b336746dd8d651cb635e209ec1e1075e145c7b881bf080e0c9c0e081bb05ce109c2108ded04e636cc0bd827d1b1e36346ae8d6d1cb235fa05dc0bb0cfe02941cc80512016266a05dc68506264a94138839900a20c4c33f866f254a1a0c31180a503be00740158235068a189c12e901f12720a4415189cf01763d847cd81d9027a0772189c6a70c460e640ef867f0cca1a743378dd484e345043428683014a0e6433f8291256619bc138429188ca402c4e786fe84e31a0c95286a70c461c94052839900a2077c015801f0b02512c138837f224e0c8c790864309ae167405d829107d6424a138c01f0e4a19fc419874307320c4c015827122960e1421b8d68862700b48cc949e84e30fcc35386230732077c015944b1baa0dec893413d84e20c9452b81df014a04f40bc831907322124189930f0e221c7c86d825d071a37bc0c843139b8e0a42138c319064e0e641fa855b027e1d542c941dda016424a052c39903be07741f983f512ae09c419383251bde3dc42f48425014a1a3c2a28610814b0144138839906321a1480580a484e307741f9839903be366c83082710626188c35386850cde160c09589c92562376a212c7430a3d0c4e3a181dd07ea0fcc18980d1084a147e314826520a110961cc876f03ba0fcc1fa8271062603444ab93270d1d0c4e1cc87bc84e30e640ee83f507e61dbc3de90ba822b045428f861483bb29dc0ee83990ede09c402882e720c2255c940842506263dc41c185192016424c7394a7787321dbc21345938732077c903951d1ab6164a138c399027607bc138815287db210452a41df96222d7c9b18343158e1dbc49289190d3e1a841cc814d07da077c53b95610846063474d8b8b12ca3ce45e9875b1e863e4c1598e3a97a73d147ca82b31c792e2e7e78fcd0eb63ec253bc39914ed2d7e1cc826d28292c461a1839907da4974563875312321a841a19363263a4522563c39907da109453bc273282926fe0f280d090c7188c73d872509a20a7c91084cf054246346469247194225fc622900917e90ece1d9900b17d10ece4df8a7716220ecc5c592d90cee218c9ae4a7794ee0e8c1d98e4f008e2f94431906894ef1a0c5f08b5f16220f845c58063158e29dc5af8b1107c2495a5afc3d717a62d7c4df8343074649225e9c3db20d62e2a431c5dd0ece2f6c2ef8bd30e7615fc63a439d8d6a188c0128285073a1344431525787ae16645c55233a54e2f9a916c3a126c1248e49182b4876f2a7c1128a5886df0dbc1db522b971a0f6c5b051cf853e473a905d51f15614816390820f022647b2900c2d5274941363aa84fc9f6b16d42db857f209938ce393920917e90b867ac8dad1f5a38cc1708fb4a3cb168482251e38416014412542398e0e08e43fb51d782da1d6438983d29def089477b51cb844a475a77bc051154d168e2d185ab041d036606c91329ad309b41424b93878e4a121c7c7b51006141c6b4838e963300dc03495e101ba3bda4d5cb1907c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d7c281853d1026203c85f86271b4204c229fc53f0b263864313c0ed0c4d164e7b1853f0b26365c07986279eaa0b641698615896a3d922c9c0871ebe140c30a8f5501ee164a30ac53d038a204c2d1c78b1be5164e05a80871ebe140c29e80d30b261e1c3c88823102e429a2c9cef3006214f46c9458381e2156c779453f810e3d7c7b1850300ee386407480ed01d63d540e28d971de6021c7af853d01a60154409880f0f1604c40008068838b14f40438f5f01a614fc7b686d5038a3d9203bc0871ebe3d8c281853d01a601f403b8e9700ae06ac2c14077810e3d7c7b185030a7a034c06180c100ee3bcc07895ef1b2e3d5401880691dfa1e4426e88171eb63db40978f6480ef3d8c0d0807d010e3d7c281853d01a601dc2c1c82d274e203c2e4936f0a7101de0e1853d010e01546cb80770c22241a29ec0871ebe030c66f849b1ec212bc25484a31b2e3d6c7ae80f301d203c421b812f1eaa38647798f650dae17ec16c85931ec6160c0d090450a7a169402b8e968b27021c7af8f61095e365c2518f5d01e23bcc2fd80e91c32034c2d48e9709f7067427d8e6e8b07021c7af8f6109523d6c2578d970092128c7ae8437233246340788ef30bf603cc308840508460cec7ac453d810e3d7c281807d01a6438429e44fb8306427427d4405817e03048c69199080911e621c869f08f23d4c321894d1e59021e07780f51c32365c04391d48aeb478c7a941cd825e3d72043c0871eca03e477981cd0342067c7b187e91eb107363c687d10f121e543c387c101ea365c07c8ef301de386407d8f5501a60304737818310763a1c0e682ed1e5a0aac2048f532562082c7ac83b90aea4564763455d9cca0abc25ac69f1ea5071632c848a810f3d840e28f5b01f63d5416c80f51b2e01540778e19006201f407c8ef301a612b46c98787010e3d8c28581a11059021e06980fb01ea03bc70c80f91de607147ad8d97006212b46c984b50f1a1f443c487950f1601547aa80c30182337c2ae8ec702fe066c1768089010e07347598f5309b60aac204850922a64ac47ac8f5d078a10fc25d90448abb1e243ca878701f63d5416c80f51b2e01540778e1900fa03e477980d30aba4dec4168f59033a3a5c2eb95471bce05ec17683c91ea515760778e1901f23bcc3c487950a123d7499784db0ab512d63c487951eaa3cb441d8e6e838b03ec7aa82d901ea365c02a80ef1c3200c403e80f91de6034c66f84b51eba14247b084a71b261e1c3c4878f26f620b43ca87f31eb206840cd819d1ec63b1c74b855d1e5a1f7c15981c48abb043407a80f91dce1d0c1be85a323dd156e6a28e6e896b12d40618437209603e4779855b0b523a5c274901904261724763919b1cdd156e07a8d9701f23bcc7b080fb1eaa0b6402a80ef1c3201f406980bf1ec617dc28581a123424e9c0bd817f0b921cbc76345578cee30222a4c195051e47aa1bdc16d053e0dea1f9c73d297d08c61188ea483e71aac167918b012a3e7a08bc1f30f76006437d811686f33dd457742e7895e3bf2148c8b3052219fc39291831fd63c4a148c88f09960a6c8bb4271804a218a12dc1c90822199c883424584b6418412290e704e229241898c1684e309145249061182e09c414882e716fa30ec1f9805115da439c733844908ae35845f3854b06f2020c0c581890386055c8b086108a8f055c9a643f3986a0a445de82451492072413882e716fa417c98383d707e5147ea10862488cb15f48544271848a292454d8271182e014457690e7272230ec189ce6723023d42138c291177a2a6c18982ff187e09c40288aed2942109e1a9870727b10c4e0288aed15360a445de824514920c4c61d94a127510c4e1898bfb0d6611b4a13842704864782213c31319562fea189c05115360a445de82451492136c52694a118761a1433f89b485470a3c9e0424585ce2df41518291177a091461f8a9b05fe0c4c61d805115da528497e840b07d70a3c1eb941085470fac151437ba2c2226a151c2a317f60dec224842686f70fac1bd82a317f6109e1228c3f106230d21f5c05107d62bb21bdc31306f630ea189c245187e0b9c5be802515360a445de8725054630d43b8918328822fea122c25b048a109c54d867d28ae30ea122c2450625109e1738b7d253e0d8410e92751689091633f8c3b17ce0a8c61a82e716fa16ec22b8051084e091494f4427a94216321f5c29105ce2df45de846521ba0f5c4f78a4116890a8e12d82a307d630a4213856d0625109e1488bbd05ce2df41eb83e1168a0d0c1e781570ba10fae1eb82e716fa0a445de8d7d07c22d12151c291177a0d3c2138bfb0a3e30ec20681c307d630fc15194a106a61c1c31d8455249e2f9a1f5c291177a109c28f8c3b08160be49548a9b07d60a445de92a90d562a6a1f5c2e716fa0fac14f88550fee525228fc291177a0b9c5be86ad187e4aa40128a9a884f0a445de8427187e4aa454d8465881a070c459442785ce2df43b594710aa23734ae444258eaa023c75b94b48843436410e840b234e0be4147957a85cf096c1488bbd07b60b9c1facfa9038635321a2d0fd05f249b2151c291177a0a8c1eb834507c20fce7f68b44868b0a8c14894da85471dac35886d505564ddc60b834505460c745be86fd0a42155c2a88be700a22fec576845322de231469c8c3b08ea43646948d03044e) (ReplayFast.packedGroup 6 0x3b1c0d38217055206040819194811701dc3cb80bf0182030c8bc8e1901e2365c0188075010e3d7c06991f701163d6c06cc4db266d01de05f80c1018645e470c80f11b2e14f42d140758006001c38f85c90bb601d40bd80871ebe000c7b18503000e02fc0898d0102e63d641e581ad1ea601dc70c80e901da03ac6cb8f551de63dac2fc84090fa2425a03bc00700ea05ec08980bf02e60f2c7a980811a023d6416e80031ec606b403b8d9701e204247794077810e3d7c0018f630a0614f401895f080eb021c7af80031ec611e403a8ef301e638640018f63021e02d403b80d91eb9043e0438f5f0a7a000c7b1850301e6386403a8ef301e2365c2f185a3104d01d60438f5f00063d8c28180d300e903fe26e94731d2103ce0438f5f00063d8c28180d301d63bcc03ac5f90342178c41487d3039d01be003871d0e321c7c0608cdf05560abc03a4003810e3d7c0378f5b01e6365caf0878710061ed47498f5d0b523d8474b80031eb21fc473740f3810e3d7c06980e901e203cc70c8ef31eba16a47b08e970bf613ea079c06f1eb603a470c80871ebe13747498583100901be0438f5f00de141428081cd1ec901d610c8f5280df3d840378075000e1c6438f804901e616d421b840481e70124003837d0872463483d407580de001c6cb807501e63a5c1be810f1dcd03ce03a8ef30a7a000c823878d2229000e03a8ef3033a001c29e80871ebe034c7d190b923120d8c0018ec7251e101c07f4075800e14f406180bf018245e470c8df30f0e1ed403a8e9723123b1c68083c703ca47e203ac00706fa043c8ed81eb294901be003871d0e321c7c29e80871ebe030c0608cdf1eb201bc70c80751de603c48bf8d971eaa0b5c07981a503523b1c74b85a91eba37cc3c3880311b610b4109920509b60dca079cd97006201f429e80d3223901d67ac81c30266365c07984231ec204cc6cb80f31eaa102416b819f00de386429e80871ebe17ec03e909911e6239403a884e8267067c0378e1900fa001c29e80871ebe034c02a80311ec217ec07f8d930f0e1e343da882d0fa20b741ee88371d5e04cc763817b1d2e0f2c901406f810e3d7c07480ed01d6365c7aa8ef30812067c0378f6081ff17ec8968d92800f14f40438f5f01a6001c7b080ff1b2e074470c80ed01d63d5477985fb057a09040e28d931eb21e34204819f2b310af666f85050a023d947ae85a10b4e4ca20e2c1d11c3207147ad804d1ec203fc6cb80eb1de6021c7af85fb01da3d54003853d01a6337c1208d931c221e4436a86d7102e3d9429c91b909b610ec328424181fe365c0198e6e838b3d8407f8d9703a238640758ef3010e3d7c2fd80ed1eaa001c29e84b516321e343c887d1102e071405b9097080e10247ac8d672949074612080c3000e03040e88ef322fe3d5407f8d971ec214f40438f5f1be639943c882af102e3d4c8b3869f1ec90906061800701820744779917f1eaa03fc6cb807d00aa177429e80871ebe034c26d84dd1eb610e41098ec704823d9428282d90dae37cc3c3882b105a1b140d290688483136c00380871ebe13747ad843904263b1cacf9153018603040e88ef322fe3d5407f8d970d3e1a447a982d3055e090414a90d30579090666f83b907763d649b3824083a303fc6cb80311ec2001c29e80871ebe17ec6c987890f1a1e543e888371d8e07447ad855b09b656820e8c0ff1b2e00c429e8d930f121e540438f5f09ba156a07fc0e901e2386477980ff0213060c73740ff81d238640438f5f01fe3d6c26e8f6101e23bcc2fd853d01a63a443cc879d0fa2205c29c80b71e2d03fe07f8f5d000e030c66f84370972479207fc0e91c3201f40788ef301e63d547b08007010e3d7c0698cdf0b263d6c024861509b610e48a9959f04261724763817f033607440ae80ff0212214c2d58e9683a3140402d85fb0f921f1c3e088170f4a1f2c76b82fd03a118560438f5f01e23bcc7b091c71022160e3ca80e90b0638622c9c0f11de603a470c80871ebe13748e38813217e553a1b9cf551e5a0dcc8808e9c8a7f568476344b581d2365c7ae853d01a600dc0348787010e3d7c242c8031d25001e0438f5f1ec6001c23cc5f51ec1001e7b1853f1eba001c70c84791de603660788d97006212140438f5f0a0614f477e80f71eaa03c46cb80871ebe140c29e84dd0d3e3d6c7a980d90b461f9a06cc2af05a6016c149894d03fe3cb48f685a301b2069c0d58ec7021a3a5a23cc48500fa016c0438f5f0a0614f406981a1096a04c486087a1101e164c86385391b2e136c26e80f31eb63d5402484c508f112d624286151b2e03cc7aa82d3096918560d080871ebe140c29e80d30186164c40988270a72136c26e8f5b210a4cda2c9c0310a7a1e2c6c944859eca12147aa80f301ee3bcc02d853d010e3d7c2c986bf1d0a204c361853d217e56322c9cd9700623bcc03e80871ebe14f409887871b25121603e805b010e3d7c29e82d90dae3db45ab88131de61e2c0788df31b2d001e29f8f5d000e3d8a1b9cd9706e63cb2003c0eb1de606840768f5500b6021c7af85030a7a034c00387910f16205c8998f6d0c29001e0758ef3034203b47aa805b010e3d7c281853d01a6164c7b68f650d3e3d4c8998007217e1212003c0eb1de603a46cb853d000e364a242c53d010e3d7c28184848b2703ac779805b010e)) (q (ReplayFast.packedGroup 6 0x1d42748f5b0b1e13ac26d843f0a2a412c49c808300ee3d8c3d480890ace17cc3068bc51de502d66cb80d5002502267b18e6f1ec23d6c2c79061270619c44e7900b179a303425685f71b2e050c77940778b9239bc2d485d71d2e3b1c0d18cb680eb145473f40678006337c25d84ed0a2a32442f58560809f200c28a85191eba3d9435d958c80273d840098f5f0bea365c2578e6f006644fc03440139ec239bc6cb803300061434009804f0ac2126c0348787100613040018f611eb655443ba8f5c809f39bc019800319be136c27684e909d638647ad84ad01fe05ec0c181811de63b1c78f91e926ce3d547ac855d0eb63d92009c5f31ec239bc6cb803300ce1e343fe801325223d6a009c013000615ca009cd9700263cb400186d50df215443748f551eca037c16c95330f1e1fcc85583071c320aac96340138c8613041af8e6f19be136c27b84f51c32004c0c1860d1de500c60d687768027035473780331dd1001e03b8f550062365c0038013009e190c03a8e4b05560abc2ba407784fa004a018c2830027004c7968e6f0062040474b80071ebe036c01c80030512181c7aa814305661f7c7b08ef30f3617ec77882150fe602d40d08f59060e3d8c81e80768027004c4a78d9680270af46cb8e6f0062040474b81031d8e06dc00980071ebe036c01c808300060ac43cf80670f0e200c16e851511b63d72018c00700623d7c7378039010601f40018f610872022c0448d9700aa03fc6f98e4b09b61e1c3c482ab211a049409185870b160d3c12a8f5d06e63cb415e82b106a2089410f82e50ee60cb421a837d08ea11f433c868d003a3e240ef83bb25de1c2a1ddc9ed2b9e291a1bed00b0d061a144f2933d13810dce321914484ab39bc01c8f5f000e3d8404580891b2e37cc3c687fd01fe00c425b83b30a5e3dca044c0070092022425c810f927241840874149887237dc81440899ebe001c7b0808b1cde00e404484db04aa04943d587b30f8220840a48f6304df17d42e14149887239bc109959f1d8e17246f593351de606940a48f5884ab001c21c808909b601242c384c508ed02267af800701b639bc01c80890f2e1ebc092858704a9022e25181ab1eb901de36b8f64800f3d7c7ad800709523d82003cf5f1eb639bc7b08e910f2e1ebc06d858f233e004c00340319ebe036c73780391ec200c47ad84a90b1e3a440038797002609ba018c08b086e3d8436a8f5f1cde00e40d580311ec617d428180771c22136c6cb9029009212e46fb4031811606ac7b08f5f00060dcc77985fb0062365c02484b900f616a40a74373811606ac21b82eb1b2e12e4176c67312710bae73780391be603fc26d9029042617240848ec681173d7c36a8f611eba1404737803908720bac77982ed1ec616dc2fa8e111b2e050c04542ed8daa3d847ae85011cde00e4251807708720bac77984db01b6000c28b9153070606d483082d11dea3cb487b8f530f3e0af412ac4c504a90bae2808e6f0072128c03b84db01b617ec76b88150fa2073c41b81a11d8e084c7b142dd8936000c0d5937d0df2123215ecd971e5a529c7aa405da0c20af402684f10872017215ed06124f9095693e8e1901b60af421c8f5d0a0239bc001804900f611dc26d8f6104aa050c7798d4521f2471a12acf5d00063a5c2db905b029e145c1c182d10f7e35240d48ec71eb2175c8c282551b3d0af67ae84a31ec106ae24d84391272000c0d582bd1ebe1234334835e857b148424d807520c2012423b41ab893624e421c84e900ea41840248d56803301f47378003020206ac3bd844b05a21edc00c87951a8a3bca084ce6f0302040c3c387890f821e540ae8e6f0302000c0d381a51ec63d6428b91851d1a04220f5ce6f02fa040c7b081eb233e365c1208f5a8553000c858850d1cde1f148ac82a91eaa1e7c1748884855339bc081819b0f8a05742e48003216206747b280e3039e3d8480c8f5b1cde040c0e6919f0bee1eac7b188030b523d74284934a833b0bac17b8f55033a3d62120c4390092130c70941eb9cde066c78b8f5f039a0374aa486e31ec63d6c2d490191eba17242538fe6839b066c73781031d2e07346cb80dd2af21b8c3e28f5b02ba07462e49018839b070c0a78e971cde040c80d8f5b233e07168d687aa833b038c89a41359cde040c28388250b9240647ad8133aaa251248cf410f8cde45d2018c0d51be600c43c68f630fa22402084cf5305da3d5203ac0751ebd03fe6f980d523b903ce16880d0806303940188df30f121e343ca87d1011220dc26d853e807b3a4c01e84dd0a6903a609a85c481a70acc457408b8006181a043d2b513e101de06d8da7011101d66cb84af1ec101be24287fa800f13743fc400380ee38640748d9700aa03b47aa80031ec601bc77981a1010e3d7c2fc80750a06001c29e80d3017e03647a9808b0556445443787870f1a1e447ac87d1102e2e4c0e98e851d8e0bf469840d980aa068428191330f164452045c0771c3203a46cb805501da3d540018f6300de3bcc0d080871ebe17e428180070e3a1c6438f80d30182337c10b82a904320f147638f5900fe1024acd40779cde021c7af80031ec601bc77985f90a0614f40698039030603fc7ad807728e6022203bc07501860362037c0031ec6001c06180bf018245e407b8e191eaa39bc03b87c501160aac157806f1ea6) (q (ReplayFast.packedGroup 6 0x39bc00180150ba601d400c858f1eb613c4963804d00dd01d600a85d30012001c70c8e6f000600bc0208f5b09e24b1c037d1d922c100661dc8e6f00123b1c08180071c32000c00c8ef300de1f143c587af00ea04947ad817b062901d60da80030706005428b8e6f00123b1c08180071c323d848cf817b00ea365caf08f5f09da3cdc3048df9062e159203ac045140a27dc14c84cd231a0f4a037c1b500060e0c00a85c9077239bc0048ec70206001c70c8f6102c2057c05b81a3034a05ec74b8f59207a0ba41f78f651eaa3cdc81f81f91ebe365c2f986d71c2100561dc851700123b1c0038e191ec239bc00193391eb601042c780191de600541c1404f80de570a00cc10302fa4ec48ac40159cde3d840038e190a2e4ce47ad858f008253ec1dc80091d8e040c00182d1054a3d4c00a81250f56434c0ad8075052a3d640ff8203055640f47968fe51b9100560038e19000605ec00a809f003e55ba00ace6f00123b1c0be8ef3000e38640bd84cf002a1c748c685ad008a012c1464015854a0f5492382e922ae28141464009800e38647b0800300323d7c0048f630a2e175c0dd80d126720b447ad84a9002a05ec2ea81770036044c04f809d243a136c155903d05d23d947aa85050fe9005600c8f5f1ec2001c70c80091ec6145c2eb93391eb612a4737858f008206ec00180d1009e3a5c080919f0f561ecc86988031002553c7ae902909b6116c00a80752232063477985fb225501d616883b9054a0a5c7a9404f80123d8c2eb8517000e38640019547021a379c0c6804f1dce0d0c941838c809f001c70c80091ec6551c0c68ef30bae379c086851726723d6c0dd800301a200647af8f61008a013c26d84f300ea0a946d5903d1f4d01d62548e6f0b1e0104216843f08b63d743ff8813238d013e0038e191ec200647af80091ec6551c0c68ef30bf6175c28b93391eb612a4737858f2ade4cbc21680ad1eb9002600c8f5f000e38647b08e6f0bea00e403d8089031a3bcc0d0807501ca073c3e787cb0fa61ee440b95531d2e06dc08680091eb613c40458e85009e000c03b80d0801303942fa81a1039e1f4c40b87cf0f5e1f2c73780030952467c74280090016013c0798130811301ec0038e1900323d7c01c8f611cde27dc2788f5b0b3e163c2548a2100f2255203dc0071c3200647af80391ec217d42818e6f02f627dc26d84f11eb6163c254807b0a72564c409407b80323d7c7b080071c3205ec01c89f709e23d6c2548e6f0082136c50285f50a06055c05480a701ca039c7798f5502460afc1628e971ea63cb410187470ad2174201ccd9701c2004a00cc0071c32000c66f84ed00323d8c01c817b13ee36246cb801301be03747aa8ef30d5647a43068f1e807300e42ec8cdf0006001c70c80191ec613b47b0807b29e206bc4fb86cd1de6365c3758f5a80f700e49378cdf0006001c70c80191ec613b42868f611cde42c403d89f71b121b346cb80131eb6402c06f858f14663d543559273195a4b0a03dc03919be000c0038e1900323d8c2768f61031a3d3c77981a100ea01dc6cb80dd002501de16880452a4200b4155829b03fe36547a982932966067203ac5f71cde10b421c843f1eb63d742c7849f015900e666f8003000e386400c8f6309da14347b08e6f25724ce481484d9031a3d6c7ae842d1de6163c24f87a2803313b42eb81bb042600a400f862f02f202843559221204e437a003cf611cde020c01c80191de6035c0c18089000e3d8c03a8ec70bae40647ad858f00ee3a5ca0c85f3124901de0cb954680eb006477980891ec639bc0c180071ec2040c0cd81cd037e00f43d7919f03d63d6c3e690190f86232a01ec7cf055100667b08e6f0032365c06a803d1eba129c6f980751d8e06043718109000e07447ad40758032365c7b0803d1eba129c6f9878d0ffa1e1c40180b51ec639bc2eb807520323d6c2c78d8b06d2171203ac019016a3d8c2eb8d971ec200f47ae84a70a2e001c0bd95472082095474b403d803202d47b181b500060e0c28b8d971ec210fc01e8ec70bae01d4003817b201205d40bb95470036044c15281511252045a03ac609124900f621f80d51cde060437182eb03563d6a00ccf611cde000c66f803d087e01ec7ad858f003212f480e807500ee03fc74b80db1d8e071474f40db8c5206bc8e6810f1fae0a94a884019807a01ec7ad8515010639bc66f8f5f000e13740bd81811d8e06bc0918e97043e00647b1932f0bae39ac2f8401981b6140c00c421f887e1454825810f0baa1ea40ba410f9272009c00d8113219501ee25c8049021d00f67b08f5d007a3d6c1208f5f0946087a01ecf5d1ec20af403d8e971cde070c2c7849f055e00f4158821f1ec64d2c81a85090dd23d9203dcf611cde000c0a1807b00923d6c2cf8d26857b126c263821e8563163c40487fd0c02170a157d5532092554210fcf5d1ec239bc7af800702f6060476381231d2e09541578f630bea087a157c5d70a2e410212accdf0be6087c7b185d70c16175401491832add087e1c788191ee5048eaa3903f24aa40da07fc1431ec239bc0018cdf127201ec2d280490cde19dc2ce8f5b139e163c4db89d10952270c7af84eb0c19022605a8e6f00723d840018cdf01ae06840c185f7237e001c0e784db04821f3c7ad90bf2aa23d7425e807480ef39bc7b08cdf0006) (ReplayFast.packedGroup 6 0x10409a81eb844a07aa10fc981134a014436a821f13260f6c3558041044f102c86c82f9043a55a4164421f87423fb418d83d712a6417c4ab89b88427177c3b141f98d120eca0f5c86522b507663448b4882930f849ea840d06060522072c76701c907461d189a6839b1aac16641c58a1e43c20dfc631158501ae077806a800f03e400341b7873e1a720d5c39b1069069e8058aee834b148c22741a38e7e12520cec29106cd060e24d93ae82f319241b541779fca05d61478ffc82b70f6c11c4135826a056c0934161806a239c900415d971a0bfc53c415b82b61a0c33792a503be188c1a1872528964acc33f839d0766402c5c68a7924664fca0adc68302b6402c33f8b6107662704337824524661ccca5e87391719056e805867f01761dc41d98b8d245634e47364151963e2e3209ac1270d06402c5894133918a0a7c38995050e95049e093868902662e1c80588c917c504ce09a8b0d076604cc0ad4135826a05420add39f17bd05465eb815b068605440ae81c9144a35f41e78bcf02ae3fc48308bc682bb0ecc0a8834310864874539415b96b60f6c5eb840d100e070c5f183a1134e26ea0a8c3d707660ffc0998bde82930cc48da935d24ea415c28581a10a4904ce8058132826b402ca4c8be2826719dc5f14127a0162f8a092c0a5074d045e59b83e1175d043e082810f0cc2045a091c4552279045e8058ae7022e19dc5714117820a1a245728ab7022e4e7c55241178d122b941ff810f07ae3fb4556410f82462adc0878ae5022e2b8c9fa8a528247048c0878ae5022e2b8c8058ae72ad62b2c460940e8247402c3468ae6822f402c33b8ae6821f402c3448ae682130e6413286ab20ed04168058ae682030894a01406780ce0e7207fc11f001103ce079900b16f103ce33b868316ea1a345ac8b77262a112422b859f001103a61f486da81cb1da419d40e19a660d4a050c0a114bd013ea4d8c3c808303944b780e112f203a44b985330082013a074c04f0e76013c07087670cee4c6c4b5897712f241749cf896c81cb1a3402740e181c21a244bd40418daa076402040e18ce6041206eccc12425036e52a8a8707da399a06bc97124ea260a06ac051159102de11a8aa6816b3ec47d684a71b5902b653083db14d502ae152854281534b845a040a3a3560f32050cef7168102762688b3281172bec2ff4089a126003203dd521032d01de2ec900880eb08f41ce406f8e4a4ada033c23704923294430405d8aa641d202bc15727fd013e805897a808319dc4bb403d843a006604d85491939005606f894d006a45aa009c09505950026a05801317321a2433b86830012301a009d40b0aae502c0288ad1080e00646058013002900e613f82b480331a24a0540158d06301a009cb9928aa08741128a7f00262c84a5e8b6506862ffa009d455044e089410e83310e6e4b840098b6507b2468c205840d06da0c0c0be9418802729fc5ff88550e3a0be49fb922080133024605801314fe0024a05401380a22564568400998121aec399910d0b31001e30494e08007001c70c8013008a00640018f5b09e212e40a44003800605ec00c843f0a2a002476380151ec6069c7378103000e38647b0858f233e1eac3d987c1104205742e484d909da3d7c254826e8007001c70c8013008a00547b180091d8e3d847378003013e13b42788f5f1eb612a42fa858f0b8617d428184a9008a000c04f84db1cde040c40d8819103a42343da8813233e554c29c817d1d2e039c77991471ea900660038e19002601147b08e6f00063d7400c809f09b613b42788f5f009e3d6a00cc0151ec63d847ae8e6f00123b1c08180071c3205ec099805d1eb5004e00a8f6300123b1c0038e191ec2000c66f8d97002600e406f8f5f1eaa143427680671eba129c00c817b026a1bd445840199cde1b348058f5b0b1e03a4aa840159cde00247638103000e38647b0800319be005426d84ed09e213cc7af8f5b007a026c0208d972bc203843c487ad0faa05f4ae18ef31eba06d400c9024808300540038e1909e23d6c2768f5f09b63d847378041009e3d72020c015000e386401e809b1cde3d842788f5b0b1e13b47af84a90b3e13cc0048ec7087e010425f8a2080833d6c7b08f5f0952136c03f8e6f0006337c0be8ef3036a40940a18e9700ae068c25f828919263d548098f64807b001c70c801509e2167c7ad80031cde0024763810309b613b47af806f013a05ec01e8ef31ec2467c3d8878d2bc2365c02084a90b1e1ecc400845b0862570c7ae87ab0f8217742e584bf02ba03fc0d18e9680df39bc7b0858f008212a4022804b1b2e3cb4af087890faa4234ae18461024e3d741128961003316a40a840158a2e39bc0048ec70206001c70c8f61000600647ad801501460284a90817b003e365c8cf86e309b21eac05585c92361005673780191eb6010428b80091d8e040c03f80071c323d8400182ab002a007c022804b09b2365c79685c900aa12b47f38ef307060b4414d8f5304060a4c3f3878b0ef257842178f5f00ce3d7200ac0191eb6005473780091d8e040c0038e191ec2000c04f817b233e01bc3d5403d9cde3d840048ec70206467c3d7819b0dce3d7c01e81bf039901be355817b1d8e000c66f819101920e0c14d8f5302b63d6481e841b0d463e9c86783fc8033001c02e8e18802b00240038e191ec2)))) (q (q (ReplayFast.packedGroup 6 0x6ec78242c38d321a8434488670bee17e416181d107fa1d6c7ee42c38bee3c140dac84710a20bfc43441af8d3e00441c781af031a0ac40da85f90bee3fe20d7c38f0d3e01f40d78e530bea39520d7c0110e7601f41c786990d3e0b0c70a91cd035e3fdc957893d09a2379c2d942c38d3e01f42fb8e54858303042688fbe836b3c9c2fa8f2a802306d434f81b5001601fc03e86990d4200447068eef05623bb434488671db606ee36b82ae802306d434c81bb00210afe276927e837701fc03e81bb056237ec70585f7071d0ac62868ded09da03bc34385608377002c3918f850a1a37b48908675065900460da86a10d32002c03f807d037638241c78689055e219c76c82b11d7e03ac0088e5d0b3e3b94775858f103e0bfc47642b180fe17dc77541bb80160e3c0dd8689055d06ee29781bb24ce23a42ef84d111e106ee44984d10bbe225a0dac07f010237a476981b5037637b4276850d0d4a0ea45e586a283e719dc1d641b580fe02047698de9036a1d946f681bb9d9e01fc040838f0bea3b420dac723244905ae040807f02c70e84764411387423882005c1b502d6002c08980cf019a146420081f309960daa089c1b502d6002c08981bb1bd20ac464e93092422058c11842b186d637a2118c4cf215106ee39d816b00161a7c39181bb247207cc942893d20cd07ce0da811300fe01f494941bb836a05ac34f811300fe01f4a899293022606bc0cb41b5822607cc0dd81b5032507ce00582da839b01f404083a31c4105ae089816b053e387486a8de882d7354414f8de902ca4842005c37b09a2002a0b3c16711fd002e656811300fe01f404083bb071a002c6ff95131c06059c90d83c482cf0f6c46f400b8afe1cec0b5816720c232b4089872302f601f426b823114ae07cc0e6829b1c8a3794754800b001908c626b8723019205ac854842483e72bec35584d50d3e40ac1654113995a01fc04081f3022608c41be88f48227044c0f9808f012a0afc04d8915011e02540bd80a7000201fc04092470d560ac4012829f0e3a0d0c1a5833d025a24d47d383d11d9a38744638fa1021e116417b91df1d724b84a0c8e8e857f01fc04092470d560a7c1a58ded1f4e3b3c1e88fa1207a3ae42fc8ed283e7044c1cd8ded03e623fc03f808106f60db20f9c09b00fe02041bd83bb05860f1c7678ee105820afc1778e8b03e50f1e03f80810a5e49a446a42c381360b0c29783c587b62352161c72300fe020476782c30eb21d3c76f43bb80fe020446983c300a2229a1cdc37b071f23d41c6c07f01020df693480f286e701fc0409268855f01fc0408372846301fc04082e911e249a446c41138226249404a8231124a026c157892506d7379c81487230e764e742dc91c5019a24f2157c09b056202540b48dcb0059044e1b587650eaa044c14cc08f012a05940b4829f10aa022c42490fa82270dac089874d09ae379c21f844508fd044e1b589250eca1d540c680950136044cabf82af1d4a00b48148de7053240349d042af811e026c1578d9502ce135457d902a8227063404a8723053a1a84016900d02263d221b9c8ff06db49a446f436b8e4603221b3ce1f1cae192c726431580a20c52005c0a7001601f40408d3f1c4e1eb4712432d875a01fc03e80811bfe22a434f8dfd1c1e192c25d8e0685d71a24341894281db03b4a5682ea862b0cac93942eb862e0d3c19582eb204603b2175c7570e4e24ac175888701da1dbc03f807d244e4b3c45d42eb81da01fc04082eb065a014445d915d0e1e0c541afce1d06750d467ef80d086771aac14f8dc0865b228c076894b128e014405288bb26fe2342175c0ed108a0c6445180ed108a0be403e8081056d0a5642c831681db0a54076946712660ba603f923e852b519c49f40ed85d201441758887127e0cb4268891f065603b490d895081db05b403f807d01021db491b93730e26327c6308517052a1a7c07680ef1a8d0cb602888bb10b2238a175c2eb062f014445d42eb80fe01f418b88a3244e24ac175926a862f49ec495893f00fa3b0c4a8921709a2247a18ac3c311c50bae224807d010213bc4a3935708da247a174c0510656119a02fc71b0afa15e42bd82b115ea017c01642e1991231fc36b8c8a852753e414942dda01608fa137c6bb04dd095612a810e859b4fac08742c58d620c8470b8e48857b433455742b180560abe3558631053a0a62154cb411862309c150d24516f50a6687f86a2852f3e347d684091e15021ea078086852b46ac1e7429387a6244c1e8427f8c86458a137d3030ebd03fe07f8a3e816b02d4170426580a2069a12ad0ef01e5092630081c3032e167c04192648483188c487916d0916147a11cc05115a5080e1698203254108de0b484cf10921aa415093170d4507ae10f873b03d603cc11c85dd0bbe26642bf85af046e41ca11cc2391342087c33b90bc83d7087c34681eb133a1a0c10f41eb8482014402081d903d6089431e844908ae167c4cb41eb83d6087a120c99503b209044ce821f0d12048c4d0424183b2265410f867f134214b4a07866b133d08e6344821e846f1a3410fd00b134507ae0f586b724e507ae0ec867712ce4c540f584490b3e25820f5c457262a19dc4b341d983d607641d941eb96921a0c391821f0ed203244af8063008207ac093421f934a087c33b939f1379087e10f895f00a2) (ReplayFast.packedGroup 6 0x10493a898f02c60a9c2374163868603b435492ab27ae0f4c8d2816927d2442a0a7c0ed053e3274267821d00a2010423294828073188c138924b12d2087417f803927e504b633789ec81db03b483089d681db2574028804101da27b49c8896902273d5c6538f5081db0144020811f062502ce028804101da27b405989f102262574080896900fe087c26889cb276e275c2bc9483043a2c02089c07f043e527420380b30ee201fc10f816d2982215a076c0b3080e1c940768771121503b6076807f293a087a076c0510082257493789d721260c4a059c67f00fe087c26889cb00a2010420389ed016625a41bd895d276e275c075c5791ab2520a059c9ed00fe087c0288041044a0d4c1ac9275065e263c059935b2912498407584d5250502ce0288041044a1fac84940b19d124362057d06312d1029e3378244810b19fc4f6407f80a2010403f8081963e257203fc3db00a20fd4020407d853e4c8a03dcacf140e021452a404583ea284a008c0010b2215c42b790a08003402c000400f80ce198a005c29f04e20902000c0510002418400840018002003c022800b242a2262005c045001e01ec44f8689001501ee022800f108e0114007800b28b6222c33b939f07590116022800b00fa020493384ef05d50116028800b0d12499c45a400181da000443a800f10e2002c93386891105004600080ed00fe01f443a88a7244e23b2007c011008a003c03d8009122e166a03dd23d12590116ac4800a8023003c000807f002248fc43d4011a42a003c076807f247e23c2007c4d1001e011490a8045000201f400884d110f201ec90b888280f70004268887900ce21fc0058443075a3ac43438876808b1aac005872301da011492d88f4808b1aac005804509a2019c9398915126a01f4272844908b249ac00440458d56002c000837310e603cc3b392cf114a01fc03e922724de235a008c00101da01fc040887324d221d2007c00b01da23a40078cad11fd003e07680010016486c0d888f48017003c000888700fe01f4937800a801f003c499400b9256489c18b40018002002c45180ed120601f4040922912a219fc4a384ef062d002e00580ed06f6000400889328017000400588e280230004007c07f241e4184495400b852a000607683150002044c0a7800b118619dc34483ad273e24c2005c14f001601f4040868905d22264914893a800300440b180010792249400783a32a4d003e0b3872300220d0c39e84470226002c0b186a127a600041e48165054e0a940a780a7016602bc058807d07420e242d286891932003c0c69585239a350471a91931b45003e016946d2996065c80b807b271e04b43c981d8800306540b3872300220d0c39e84470226058c153802d008a025c81490170742003c000807f1ae23b743658ede82cf00440b4834682c70044005811300a20e841a183d302d21cf4391807d010238842238de3031a3dfc0b18f2f02ce025c0269017050a06ec49a8899044a043a0b3c72306861cf422381bf0059058e040872306861cf4223807d1c42012c15f802d03760824a84885e8227014400881630742044a0b1c00b09a2053c1958ff702c6226449d9493118d058e1958ff702c6224c90d889e82c70cac7fb807d010248a4466891b07c21cd43b084e3260d053e47a814f11e21344474805106563fdc90d88fe829f0ba447a4113868601fc03e948902da0fe41fb8e0109aa45e40c8401180fe044c00888d321d222fa008c0110bba044c0b3935d1179044e0058051029e044c44688591111053e4698859114d044e00581131152004449285dd00fe1a240b388df05fe102c1eb884d07460fcc76a82171f11044e008892500fe0204089816311a601fc04083fd117e0f9c76541138022249403f8081022605ac1fe88bd07c23b2a089c5dd00fe0204a6983db0e661cd476583fd038210041798ec91d8a0dd48928e8e802302040a781130022234c42681af07fa22f41f08f82835f0e8c7bf40118102044c0a7801100fa38a40c681af036a0ff445f83e71f0506d60e88850835f044c0b3d4d30e6607ca089c14f00220204089818d02ce06d41c781af072e0cac7fb8ded074206ea0b3c0110226053c0c681b907fa059a0dcc08103a20e5c1958ff71bda0e3c0dc81bb9df23dea0dcc73b1e2a06e4490893d0b65044e008814f0e7601f404081131c460ff40dc81cd127a388449085b2822706d408981ae836b0f8488441af917e0f6c45e411380fa0204089416781023bec1588f810bf20e3a0a7c0110016053c0d7838f02ce1a6439187590d421a24433818d23f61d3c1dd8f291e2217ec7e4416780161a7c0a781af0d120e3c00891fb00fa390c72b8e5102ce14cc29786d71c620b941c8868d1f7e134448241af829e002c34f88a9002201f428682b1035e19c41d6865d06cd06be03e8e57001622a40dd81af0abe0b042b341af80fa19d425d83670759053e0058011035e053c34481b50377256c15786750d760eb20dac93d0d421c8c0da84d1250a43ca0dac93d0d421c8c957873b0431053e344814f035e1a8400580110e4606d47c48391042e24f487941b5871e47ec03e81b50bea38bc72086d702cd06d603e875b1c7d053e0d786a10d32002c008818d05621a241c78867058606d41da818d29e6053ca9084d11bcd06d60c681bb0bea06d478141bb9e4a)) (q (ReplayFast.packedGroup 6 0x48ac5c68b6100a22b24162842114f10cb61628a79064227144e042c580a20cb456441f5a5be049a081c67f074d019e06a806714f217241a782c502f619fc0938225068e0ee4268816d062e092c081857902bf427c8d44103824e24445e6823f08ea18ec98f8ec10c3e1874081812102be1f1c0fa434780ce29e4196c67f024e08949114315a4ea44a45e642c58cfe28a40338a79024e4e449378bcc80cf0354162806714522d841998f57179a2c7c7618b8c858b1ac40338b6121b20874075c31d23160b3c14d831480cf1344358829f00ce2e343b68df523ae0a04162406789a2019c093840706f628a408980eb17990cae13a8d1284971b1c1254091812250a40c94317869245a218ac08f14ad0ac62df82b0862709c400742eb96f60894557406580ca10aa174d3f30d76029a172c6c304110b6e2e085bb1809085e8da935d0a160f84198840b081a49d482b80e30342085a15fc2db057e19dc5ce42e381ce140c0f842bfa0162e8415f945c85871ccc35d861b10ca480432742bf857e2e7c35d82e305860b6a171c2bf02922e7a161d49905830afc5cf8afd05862e0c1718b9d05822e8439182e517360ba43b386bb25f22e3c8088a6500a24dfc55942e985862e0c15f8b9f00120b8c7fd8b9c85cb0b043418ba085c719dc16dd00b17410b0e3468ba105834b5c57e42bf8ce62e74344836917410ae6599927515bd0ac62e0800882934bd4004400180020522157c0011d59069600081a48543000484d4295800210ca12cc00117ed04c60008130828f00040a3424980020962121c00116ad090600090128467000488e421f8002420210bc0010a490826000841c83eb00043be40178002005a0f9c001105907c600087a6839b00043bc407f80fe344a0ddc55f08ea279411f8fb88297052c01c41b9a84a2b320bbc52f0dba02bc35c821d02ed06d69a380ae83631aec0d7d5bd0489065639d85810b6906361508c3082d71a0c4ed41678d0630920acc5bb267d042633b8c0081d319dc56d40b39eae3012042c679048901fe0118c8080eb05940c8405f8106450a01cc05f13da00e44d9894b13ce01d404289ca80eb01fc4f880391366017c4f6894b13ce0144020807503d60ccc98980af850a1124418407580be27b4353803913661c9481189e70166257402f89ed015e272c03f89f100ea4ff44b440b380fe02bc63489e713e2017c4f689cb004a02cc12189fb13be51d4856824913ad02ce1428685089244f40ec40af807226cc02f89ed1392279c042c4d100fe27c402f89ed28ea4dac053405f8002017c4e5807f13e20144020886b010a257405780b306b20564849811d02321d743af91c9035a076422686d90c721b6c29b85270c3e0b5c85040b380a218cc744821d007226cc18c885503d602bc03f80e92b82263c33c8108815f02144ae805f13961aa403f863300a2010435c823309a218a44ef86a3051e02bc744829f22e607aa057c05100820d6484988950c79021602f89cb0d5201fc31980391366014405789d701d218a471689691d12056404286b90d4602cc14789e716360ae20acc051200a0102042c05f139600e44d980511c5a25a4020875d09a251d44f380a5010903a600089f100a2010401c886b048a08cc1ff861b0e66503c327936b12b20b8c36d40b389a242b44ef40af8aee01fc4f8803913661aa4393902313ce1344a3a936b048a277c90484cf1c66263c2e78fe92146055c10f83d71e31017e0288041015e1aac3198e890166017c1ac40b38166014402080af0d5618cc74484db00fe279c63480e913ae04b622c80eda81218ea074c24924de51d2059c051008202bc35586331d1200e44d980a524ea263a058c29f0c52022c1af94b0815f136c03f89f1007226cc05780b1131e0294634867904661b62057c00100fe27c401c8051008221ac0578629048a08cc9b583ff281e256407440af815e07ac1bf95c0815f01443198039136602cc10e95651d1102169bf898e80ff01fc05789e7007226cc3b68051010a087433f8e890642134442a84151b7e277c0f5895d1b4a275a042c085007226cc3b680ed0e4e03244b48051008219cc4ac824481db00e44d9868b03b202bc352876d139e133c076867f0eb233549e38d2481db19fc37940b380a249d402040af807226cc03f85510d4a0c9c0f8407f8cfe27b44e58673048a1a2c75881d880bf418484940398166091401c89cb00a201fc10f80af13da219498a8839043a3a2422489d71602017c2ce40af8072272c05789f100fe087c03a868512d24de40ec40b3825a00e405789f1139619e4058c12303b102be339824500fe087c01c89cb016201d44f68eb1015d02c601c867f12d2014402089cb13da472c22484590b3e275a057c68b138102061ed8226807300e40f580b113e201440208081068a02ba040c05101020102058c67f007207ac05989df00a201041ed80b112ba056487240b1807207ac0288041068a02c201cc051008200e44f8867f13da03b414f8e8928a903b602880ed007227c49df89ed1d12474c0a7c865048900e607680b313be00e44eb814f02ce25a404d930905f24e2c0cb4167a5520f5c1e8816382ae483a0a7c0ed00a20a3c14f896905fe0ad4954821d1d120f5c142913b08c636aa01cc6d5029e00e44f6414f8d52487c36a84070ee2053c02886331d12) (q (ReplayFast.packedGroup 6 0x46409280370156284c30492af09b601146818d05189e34246238c7e808b1c94391868f097604640928037008a049c66840458232049401b87250e461a3c24d813301be01a43c487951426182495784db09761d4c74e8135008a31ba09ac119024a00dc09341338e4a1c8c34784bb0232049401b812718ad00de01b8c550086312a093ca130c124abc26d87230e4a1a3c24d81250232049c6258ccf19aa037c03487890faa570c63d41279426182495784db05a204942ee81190ea601cc0998045824e1824509809b008a486481841278c12070c2ee852120161c8c3928245024e180461841278e461ca4093413389b61c8c392868f0936046405587570e520b3c6368c41085e037c03487890faa11748058245024f4daca4d40738e4e1c8c392868f093602ac3ab808305663a7485982cf0f2e1e2c6f98c5b12ca1954628839f00e50496392872309821a3a08ec02318b50466140807e81ab0b5412b88aa806f00dc01a8cce817b13e464140b1a01600e2055c28700fd018e68884a51a1d016602c8063024a49ca02cd061023202c409380bd0156014402c8bd9158a2f245e881d901aa515c53a40d580b20144562806301aa2d746d28a27023a39845c4411d824a020206ac0630746542413b952e817b02ac08c81d90afe24e4ada40ab8232016458780ab1712014410b8ac480170094005405980b202ac06a83b30d761ccc099805115624e7c3af8a9f07ae3fb4905405981aa04741d986bb0e6604cc1558865281e1d7c3ae8223035a02f436d805905be053c171810321160942099c0b1024e05744488151026a018c0838689076604cc35d86db07fe1af418182c307ca422c0f841078e66186c0fe91b525c20f847f1840d27aa041c36186c104110576093895902a304d40288a4f00c61a249fa83b2826b018c09a87690e660ec4344826f0765053e35d87330ebe1b643ae81ad017a1b6c16f821e826b298c058812700a2256455841338c361aec399864d0a0e4daa092c06303f20144092875500c61c8c8c14125824a02ac558813305fe1aac52741338d56049452780ab1562053ca2f8125149e2af409981350686018c39e8723079a0f3c14782a50d2e055c10c856b068228046be85cd1581053e05581251562053c3ad93f2829f049405592a9156104d6055812515621aac52790eb255104ce35580ab024a01445588aa9149e0f6c06a92a90765049608e80ab024a04cc3548b808267018c0fc81250d5604cc3548a6c82674fcc09286bb0d52018c33b8bc0824b018c0fc80ab069e1aac0928133020604d452c83b725523ff41a983d705462bc209ac0630742515c031890d14e104ce35580ab0265049629781248267515c53141258d56018c36c86bb28ae516208ec0b1024d046633b806281ab1a2403140b18d06018a055d46700c5023e04780951fda0d0c94192471c3a05a4424407d8372043a033c3cf079a3e5c0b280aa80c7402c06a806700c62e341d9807d145202c4355810316260c6c08e4103a73e0002058c06700c60ecc081812714f2057411280b08207018c5c681030d6a046408ecb612456089a08cc07d14520094081c063171a019c1d982e914f102c603383b300c62e3486c92a9056a0fac5b0407d80fa018c0a8407d96c2040c09380b114f201f4589834300c62e340898fe117fe2f3410e823b200e520a081c07d0c6604d2058c063171a019c1d98101026a01f6033806307662e3403e815d27a901f60318b8d07c21cd414f807d00c62e3482f8bdd0eaa184a03ec73500c62e3403383b3273e46cc12286b92b79018e03e8a2900c62b248308bcd023e02c48778b608163018c56481df25c22c4a03ec07d024e040c5b080631592077c5899241053e2c2435594af043a02c40a7407d80ce0ecc03e8bdd00c62b2405d8b13036a2f0c2688bd5215a0c52081c063159201f4081811900ce0ecc5ee80bb162606d45e1924509a22f5208cc1f514f1040e0318ac900ce0ecc03e8bdd0632436410e80191f3a462c5e189e50106025414e80af09ce11248f0823e80fb01f44a5812480fb018c564807d14f24c94589894b26fe049a03ec07d07ae019c1d983ff048a0cec3148e1c80fb21140f4876f00ea435c7b84067820604cc94b8051159219fc093811914f208940338a292722109c5e6406780fa1dac03385dd1d322702033c07d00ce2f3439385ea80cf01f40338bd520ca055c83e89c0823301f433f812700a22b240338bd526ee2f342b68119118a0c740ce8bc3047e4ef40118e66823301f49bb8bcd0cfe01445648a290232177495e9171047d0466099810308863fb412283d720d101f60998b8d02060d0c5ee82c514520464358807c823329e45c68bdd058a28a40338bd50266014456483631222177c09a81c9044a417c300835906a60f941f1811d02321c1c3818335082218ec3ae81a504810b160338bd517ba04cc0288ac902060d0c1628a790cfe177c093822506a61c2438185cd0643490c9f642c582660d84081413381aa0b14589873500ce2f54198813321c62f32162c2c50cfe049c081861b08860912099c1330eda195c162413396262e341f0873500ce2f5487682c50266040a162cb130cfe049c53c805126fe2b22081c103058a29e4033832d06ce28a41a3876d064228b44e0436797ba2d845ea8da520c22f32196c32d068f) (ReplayFast.packedGroup 6 0x444c3c787f3060e0aac39187290e4a41c406a400585aa444c3c787f3061200149ae95d481bf02ac24b8ce71962047406f80690f0e1e3c3c887b50fe6205c7408e8519c233ac092839f1c3633b416c85051eda25040e38232824b463c1b183751f46323a08eccb100b202ac3a984070852037c034878f0f221fcc40b89411d0a33b467586792371037e0198c7c81a7070c0558037018a125c0368059024e013c069867901be047403493710f1e0b5c3f9840d06150476019803518f5037e39287230e520aac06f900b01ab30f4a4d80d481bf1c8c39481a70e4a33141128c3d06d230e2069c28101a503563918729034e1c9461e80df023a4dfc06a411d80663a0a06fc7250e46219461e40d38e461ca40d380ab006e031424b806d024e013c392828d00060b54889878f0fe60c1c035c2ab201630f403581ff26fe5752062c11d188502e68058f22810f402c61b406d824e013c3928723093601b4626808718aa02e4625868f0c8e117c3ee8c40817301b44f94087806e01b462c84a918b501b601b806d010e28f46974087806e01b424d808705023442043c7250e4600dc3478647009e339c0938cd308be1f74638406d8936049c02787250e4e12ac252806d19c6339423a8d99141604bc26d8c65198a33b416c86d7216501b625284ab00da0a0468687271416343a036c127095e126c39287230d1e335432384a5095e12ac24d8a230fb21e5469287250e4e11d426d8e9d1a5a36646394063809e00dc0558c5919ce341c669849705ea288a027c037009e09d4688404f84ea09b4055803703a6125c03187250e461a3c24d804f1ffe33fc665801519dd013e80587250e461a3c24d8ccb23e21e4440b8035015633fc12e82610e1e1d5c122812b009e01b436b869f1a2d01b639287230e4e30640368c3c809f1c9438787230eae1ca41558dd503be01cc17f804e80e71c94391872902662ee2036d371017220e429d406b8e461c9461e87270eae1ca4ab88dc91a1a13f42c4406383a600dc32f867904ea018c02c404599b233348dc8cd6806f1c3438880370a1e034a01bc0730936011408c803719aa130425d8d25037201ac1958ce880d734b43868711018a049469b403780d601cc24d80450232021c0a884c1006e037c0c1819d00da02ac40190a5034a04d40cf41a5998a430c6634183893606943c38803214a060c24d80ab036a067e6828cdd1a0610bc0cf41b5893604d651181351b16338a06fc11900e60114035808702a2130401b849b01be09d40ce81a50f0e200c6878d8b1a1906960558d93115632ca0cec0f92309037e06f806d8f0e01b206fc4c10936200c0c180df19e6362c67a4183893633446c58cce81bf200c869849b0156037c6828d8b1a05037e24d870d0e22037c1698203055a01a41dc878f0fe60c1420383810b69054625d8072810f01cc25d8151008a1c3438885af25aa01146bd85210ea61c8c393871109a24abc2b280872b6a20bc2014151808a01cc0a8870f0eae156488f81c122f61a8a0a8c6470e1a1c44092d1b90b5d01ae03984bb00d61c3438880d38a2216ba035c0730976130408c8045093619e48ce8c5d03a601aa039c045023202ac392872300b21a3c32380d3189e316c625807318aa127c62b865f189a117c6488c4080e7312c62d80ab189e016439287230e4e1d5c23a84f709b60b3c620807305663a742a0855303061e5caef87db01a2288c1798c4c81a7046479a87250e460464055868f0c8e034c32f812502a23664011815d18fd054602c87250e460464347864701a6197c09284ad034a32440a8412581560492069c05901561c94393819d01a606d20e9c27518a104d60558d0514463392022c0450cf204d2036c49b00d906e624d86470156316c6848d2d098200d406f8d2500d210bc3c38803214a121c2848d370cb633a40cfc201268904d609a80450c8e046405587250e4e01640ce819f18b606d66848d2d0942349423a84f718e6344c22f827519d1067e02c87250e4e034c62b849f18923152069c05901561c9439384ad094e3484682847509ee136c0698c6e833b312c66884a719a904d608c8f35008a1c9425d80590cbe196428786470e4e04d40cf856308ea03bc0ce81a58156313c2568d02833f016402286470156067c6278d0b19ba12b49a48d03214a13dc3c391d518cd067e02286471922008c0ae419d82a212b4626845f1881057663e845f00190546671845f18d904d605580450976197c32381259a1233a422f8c9118e501ce02c872705625792022c0450e1a1c94391871106521a3a035cc5518ae312c0628c4c808b046409280370a421c94391868f093612ec0228127026a01ac2a5807301be01a43c4878d0f1e1e543e887f302a2136c055875308523a740ce815d09da318a0cec4ed18d5057606f87250e461c9c394819f08121fb48ff81d3057e05ec2de86f70267089455d40738e461c94347854b09b604646298c4b05ae01cc2768c4080d70464093813300d505466688ccd195e067c74082590db104d666a8c5b1a3e34b465f80df05ae067c03482330f1e14243f98d371b0e1a7c67c41338046335462d8d1f197e0b5c20482151b22445c639817b05563622035c03718f6320c63c8c4305ae067c2049117220a0aac159817b00d60032093c0ab1a12008c63f40458e461c9434784bb0936))))) (q (q (q (ReplayFast.packedGroup 6 0x2f6002812500c6402c1a180bd01be2eac533812f07ae0fdc1fc9247239e402400d802917ea0ffc5d340dfa0160d0c06f8c210e7a04c4002812501be402c05e8a8900c60d0c1eb83f707f2491c8e79009003600a45fa83ff1839037e8058125017a0d0c08e831301bd04be1a183cf22921cf409740df952218cc06f411d839204745488a8b0e7a10341eb83a1245a22b4546824d0e6624da098c3cf229204be1d08388817b018c02880bd021e32ec55a40bd80c604bca2b80bd19764fd4a098c1a825f2eac65d8c20824b014456e8125151e04bca2b8c24825f402ca0b41278d1a0162092c0631752307c51c811d839204668be8fec81bf1a0c54540d9874228ea05ec683174902ce002901080c7519c805805115be28ec0318b73066641840594063817a053403140d58cfe309a069ca91018b014496f8ade817b2a440288adf00c602f405d8c26817b089443290d9048a497c5b94063a0c2018a055c05115be515c5484063a016519c028806315bd029e8648b3280ff1aecae040738d0a016423980a680db4e54035c68500b1018e51d8b332192301202ac6891849013e0e18fa8808b255c60d4037804e0a9c1a4831709a24a6a01ac1e328da3cca011c4590c750016002828b00fd001e2548058800b001c3458004800f00d400385a90045001e003803700b2015425384af000a013c2a88d2a804700dc02c8055000e00140118551006a146c38685e5215d008e05587530eae008a003c03700b201542538035000a02ac38687530eae1c4403185b5000e008e37e812f1479001e38680370e4e1c8c388803500b2015425380630b6a008c392872d0e522afc4e7806b000e1dd40a980ef1d06011434a406b806e016402a870d0e4e1c4401a84a700c616d42888023095a02ac6428c7f09ee464450595550c8e057479a4063804616a464340559ba600da022c0ab0eae413a01bcc5b006e0bb4002403780b21c943938045006d013e02c87250e4e00de23a8036808b016401b8d2d00b212942748d2e806b1c3438880350b5d00dead58b3c806b001401a80370a1e10fc3398498806f1c4438685af097600d601b803518b500de01a8d2f000a005405580050ea61d5c37e80350e1a1c4425580371a4900d601a800518b21d4c05587570dfa1c34388868b00b228f401bc12f0b5d00d66e98005095e00563458058800b1c34388807f00d600540a285b300fe01ac00a8145075e0e7c00280ab006e031424b8127009e00d40118d2f19d2325c36b8d3709f2386c68f40358156125c63e82e118ee386c05e401580da03140558037092e01ac889878f0fe601fc1d7839f000a0164093804f192a005433c803501a6011436b87230e4e1ca402a830505aa0b5c6768ce10e620b348dc8d3480ab402c0394045809e01b403f806b073e0ebc01b8c95002a00d406980ab0232031424b91130f1e1fcc0938ce700c60b540b083050e6e1d24039403580da0164055804f023219e400a8037018a125c88987890f061e1c0028055024e0bfc022803519ce05849708e94806b049c002803700da01ac64a807f073e0314055849722261c8c00a80550f0e402c17e8729006a0b3429481c703e500d6391806d00b202ac02781190cf200dc0938005018a125c88987890f06005402a8787008a00d406a900b048a32c406f816081ab0bfc115822d040a0d52022c2fd195e334c20486d702620112069c7230e52035455d91bd160d005603f8281006e01b402c806b192a031403f83af073e0014093804f0e4a1c8c33c80d301aa091400a8cb1195e058406c833f01bf00dc0368005024e1cdc36b80c50156125c88987871006186c98a8e930c99036636b8cc301561d5c34f82c8802b325400a80d58e4e1cc200ac7230e4e1ca41228015226e4e7c05b40158156125c889878d0ffa1e1c0bd81911b2200544978d1f0bf6171a00ac6d7002a33b46708cdb2372036467540158dae015416a813101aa005402240d599e233f48dc8cfa81a701b4055804f018a00dc24b806b22261e243c187870f82434c03f83af073e00140938ce7197a334c80580d302f606446c88d1d125e253467b40d399a602ac39187270eae1ca489b82ff08120fb474a8d1d059224bc654822722b101ae39180b080d319e402c4033a0160912002c0ab006e031424b805500da049c02787250e461ca40d380d300660a346888003196a0b54121800500d64c82019c0d30e461ca40d380ab006e031424b806d024e013c06f82d501aa101c1cc830903321fbc3c591f100d200cc8de40d5824e00dc027806d018a034c06f872301aa463c1b18161023a04cc0928135a0162efa099c281195d049616a8055048610248388723007104761408cd281ab049c01b804f00da031406980df05aa02ac24b839f22261e1c3c787f3060e049408e8cbd1d0204cc83880d482671c8c39481a7214a177430892750e461ca40d387250e4e08945118c11187a30bc39b9258823b049c01b804f00da031406980df05aa02ac24b91130f1e1fcc184878700aa04740998249081904ce1cf81250156125c16a91130f1e1fcc9ae830881ab02ac24b82d522261e3c3f9830705561c8c394872501a904760558037018a125c093804f00da034c06f82d522261e3c3f9805504863a0408e41258e46066208ec0ab006e031424b8127009e01b406980df05aa) (ReplayFast.packedGroup 6 0x112422a845717d6377c53e411d8d764c5422b81488217006402a80970822070c0e8409780aa006404b86891661025e00c811d012e2cac00c86bb0d1a4bd402c40978032018ca9d86890cee1774598936b165d0116062804500321a240818c24808b03140228b2c80ab00640b5805528ae258a039c3db0841015683080192b12018c02a898500321aac344831b010207aa02ac33107c227644e68fe320ae102c206935d05aa17842fb810b0411011600c8683003201542f983a10089015600c809700aa00640928063012e01cc00c867b151e0a4424d855f02622fc429589dd0746418460185bb1f8d04c660f867f183504963408058812f031403180731516025c5b780d987b60fd204bc0630daa0c6a039c073012e0bfc0628c1b01b2308c39986bb0dba51843ae40d98cee006206ac68d003103163418018812f019c0b3801880e7526400c40678d120062010c3d714810066805809700322fcc0108c2700ce01cc02c8021184e4c54042407380e600846138c2b0032048c5f94073843a01cc358831d059e020c00c8bf30042309c22a80ab09c23082055c0050bd5025e06c805115be43645b9807300c60c6c0288adf21b22dcc039836100c501ce0288adf00322fcc0108c27152208941a987070c76019e22484590b3e301200ac4550029008633f8c2b003201cc5f94019803230ac06a8005003230ac357923700422dcc5d5806300ce2a441a2812480cf00840628b728043001400c8c2b0d5e018c9298c210cfe309c94c8a9100a22b7c11282b9004230141a987070e1218ec9e4844900b2132c2a780d28043018c00c8c2b0d5e19fc61392991522014456f822505720d0c03383f907ee150c9f491a9004e442a00cc019184e1a1400c8c270c46018c35986d500421914265821d012e2dcc05380ab0ee2017406980d9966649d409240d386864a0c1e692f3079d02ae00c8c271392308433780591ff6091204bc019184e1acc31180210c8a087404b4021800a01640318019184e0a4454886b3089211b4010902305d22eaa010cc05184214cc16d8ffb1e62164436c86e10bfa068435f8301052a12c200cc063003202ac35b8d3d0a421b64083829b1cd100660108b7301a600845b9806304d6014400c8ade812f014486c8ade8043018c06c8021012e026c5488449270e04960288ade812f029c03186d5012e132c09882a501a2059409282528263029c3aa80630042132c04b84891522133c31986d5020e4fcc5d58125014624a4068871d08d21a3c36886a2812f133c05387550daa018c0608097054e18c41a4825f0255025e04b8771201e4c1482c409783ca065a010c0a70eaa018c6ef8a91012e0a9c15284cf0996008429084ed20062eac09290b12852065a092c1d5235d0086053875500c6413483a802125062ccc028937f15bd025e053875500c6133c08386d927e614845d5904d20ea025c2658928820f1ae40d840d9814e1d5403180d9003a006c7b492bb0d8e148413181650db242c435c86bb054a06ba06cc0a70eaa018c31980d91522478c2678dab231a0f5c1e983ff02d209147d386b90ebe4fcc39a8bab24be2cca06cc0a70eaa018c04d829f1aa2133c17c918d0db6491c35c8f4a814f00148c14063a016029c09280d9020e2ccc615810300c5041e80580a7147603640838bf320c2301495e8f51276e112410e8285184d04be2968058820f041c09781b708dd04be092900b014e30ac51d80d900c6301458f8b73025e309c0808113152104be80580a7147603646028f51043a4af422481070d661a142aa8644814f04cc0318107014e516c092812f1662283c3b380d90d062cb4346810100b252ec0988a5c8267018c08380a728b604940978b310ece0bfc52e8683165a1a3433b8059165e3ac4098c0b3162d04be053810701b20494198812f14723d5c601859b076a1c5c6a5412f80c6040c06cc051020e029c8058adf28b62a8c09280d900c5049680580510d122b7c33f900b0d12309c51d9061180a047c73380df88ae0052031c06300a22ad48058bab0cee037a08cd4bb00b1041e08389dd20161a2401c410780a2018c02089a9020e040c4c24107a016029ca4c803881c3115c02c405780ae061206fc063174e23bc05387670d121a0c98d8ba9174a2bfc9bf814e817b041c10b40a7814e1a2405e40a780c6029c8058baa814f503405e867f2016309c06f8b7320c2014456f8a3b180a029c9c88a90814f28ec0288adf0392046405340df80a2037c8418a0281bf402c58f8a3a817b02f407080df16e2018c5d490831471037e03180bd00a2037c5a68a19156a0ccc7ab9061057d037e07080bd024a28541ed900b147619dc06f412583920494093c40d024e14cc4fe412583923ea48058b7281c301440878063017a03cc5d18b1f146902f605e80e1183e018c5d180510206043a06ccadd0cee4e7c56d40bd81b2038405e806300a204949998ab4824b018c19893331eae418416040e181b202f40708b2a823b19dc59740dd879a0f44197815701ba0d4a070c0511546018c57f8b310392417c65d83d714ba4874208832f05f2038206cc0bd141e014450180631432040c51c40bda01602f408e8a3b0e7a03641a18d82823b0f5c05e80631432049408e92a913f1047600283f907ee0f5c0318343248e473c804801b00522fd406fc3ff146d)) (q (ReplayFast.packedGroup 6 0xb2e8058588858f402c20942c5a01644da161d00b116d0b0680588a08573402c5aa42b5a0162eca158d00b17dd0aa68058b1c8547402c53d4295a0162b3a13fd00b172d09be8058bfc84db402c48e426ba01628aa12fd00b1495096680589fe84af402c55d4253a0162aba128d00b154d09368058b068493402c5944245a0162a1a121d00b153909068058a96847f402c5354233a0162cea116d00b16c508ae8058a60844f402c5bf4219a0162be210ad00b16d9083e80588e08413402c52f4205a016287a101d00b142d07e68058a5483eb402c50341f1a01628420f5d00b1831079680589268073402c39a875f07ae015401c41d3879247ea0dccf4f003106ae2bc8018831b0d0c062415986c20c6a0a9c0792b9d047603c932a81d71aac07541138d523d9c79940cb818a3874a17829f02a502a631480c101960a6c7eb408f89a20062042c11d03390176354805d0996034a03fc1b702cd01860ac805880af114c02c403580c200d402b8b7b03ea2d047f48061006a01fc6b18bb880ff291c0dc906100fd0186030803880ff015c5bd916f1825018602b8b7b03720ccc03f8061148e49bc0e9407f80fe41846ba801900b230c402b8b7b006a2ee4609872d1b4a514c523948b187901fea9880571682063400c8085048a1a2c02b8b7b00fe30f2042c05716f62d041f3857f25b64e2202bc05700a202a202bc03900a200d45dc8085110235d400c9061182615b402b4085806a2ee40d58b410032291c04790611aea03f4609856d187a304c57487351cfa1d74042872c811f00d444e8bb880af172c00c40358372015c0e1808f20c2304c01a8a47022644e40e54057806a291c8308c13023e015c101408f806a291c8308c13023e023c54c840718621bdc0e04113811e2a644f68203187a040c95480211681023e1018035148e044c0fc40358406101c047803503d607c48f981e3007100d6101808f015630f454c82ff080e102c08183d716820d0c1e7803503c9080e2038b5116f60fd458f8a4683974af4345823e83834fc488340a9807201845238ae903822ee49378c13023e06ac05441c18382080c4f6805115d2072c97092351681015e9708b4100ae10320e5c0610395080e10183e116820d0c1eb910f13d9080e0308c3120be291a0e9cf57182507062038b5116f6074c618950302ae07020e9c0612106291a030c0611772014457481d316f62d441fa41d380c22ee4a4e808e80c3074c268806083a71dbc0538061110200e2030c1d3186201845bd816d21ea00e20e9c4d103a507fe0f088b283a72fe401c81ff03a62dea0ffc1e1008a30c40a88c3d06320ebc211944307ae018c041921683f3418460941f5814a2ee2030c06116821cd41f385f3077243a41de82a880c301844f641d990964362030ca9907720e54574833321b207645dc8b5100c2102a0ecc39f03c24f2ca90813b0295023e0478c3103b207e454c8761255251f4951408f83ea07e4047906f1aa107d65a080510e6a07e461893ed03f2101c00c935d0afe17740fa85da83f341841eb840716a20f845a08343079e055c6be8019186207648328c128217042c6d541f598622ee4574815703e600640b68ff316f507ce2ef946527d900d60538bb90daa1dc495483d7006a27b20f2c1e50eaa03240f28755293a00640558c3d177205940b4815715324aa417f83d707c2210c5a081c306e21a5c9f08c130c2e419429086de83e307940f880ab187907c65dc81f11682040c0dc41f197721d541a183cf07ae4aa40648a9883cb527400c8131177207ac0f283d707c20f3c1a18b4083d7527400c815720c2483c60941e5829a30f40988bb925522a642e49161248e40a485b41d98be617749188d7483a705b414f837b07a225d426a91aa810b1aec04241cb948e047c9378c12838343940dcc05115d106d635b8130835f0b1c2648058807b00f486c4005800a0d320d2c00504fd068e0029162833f0014585419d800a2fd2064c0050191064e00281a281fb001407e4185800a20f20c1c005118905ae002914a82cf001486d4161800a10620aec0050dc9054e002939a82a30014aae414d800a494a0a4c00529a10516002944a826700149f24131800a408a092c00508810476002922e8217001421e4109800a083a074c0050c1903560028758818b00143904097800a1c6c7cc4067a1fa018615694c680ab0ebc0304045800a457200cc019012e011402a800501aa016404b80450032019c296853317222e8c3b3918280cf025c02280c500ce2ea2062c097008a0064a078677174d025ea33801880ab1a245d4404580a2011402a80c515b10156028805480c7064c1e082ca80ab011400c868915ba015435d80e880ab011400c80e90e66072c0228055154600643448add07420ffc00c873d008a0f5c1ed88ad15550156028804500ce2b7402a949314a10156028804500aa2aac0338add05561cd49cf8c5e80ab0d8c203805500c61c7491086b92369018e14f86ab079a4db411782f707510156031834906960d8c20380550645018e031809b06c6101c3a5830d1aa1015611d8d1a808b015405e804480ab006434480190d1a006402a809728b6042460f804500b241840ac8c028213015404b804520c2042c17f9455043a0064a2d868d00b2047409286370e0a04249e4946e8213042400c412580c6) (q (ReplayFast.packedGroup 6 0x1541f783f107ae076c17181df016e045408e876f0e6a1d842ee807b023e4d7c08c826a822b4184032805103ba26b4174811d27660f0417c8327064a0b8c08a81df00aa02dc8d580390d72132c158812f06824c441478fe505b90456830806500a207744d682e914364ecc1e0832705f21dbc10a83c503020aec15b8225022a0e4c81543c580ca014483090e9014a02da15bc2e9056e0aec14782251fca00d21e0c05120c2019448481dc823b014403290610d1a04740ee43bf83263b8a032c87d0ede01941ded4ad01610eee0d3812f05290ace71b8f8f05663cfa1d9d4a5045e159a1bec7430319022614a867f002a00d203dc18704ae0d34005837d1b1201ec0c382571dc64184044437d830e495412b434d8d5204c20c3c00b03f2061c0d392a9001607e40c381a705fe0eec03d82b7051e0f5c1ed83e104a623ec128418780160eec03d81f5069a061c206815707ae0f6c1f0837d04a50d3600583b30cfe00d41dd807b052a070c9dc834d09ce14847fa43bb801607e41d983bb034e0ef40e182ff259618421dec00b108607e21ddd1710767043c1d983bb011e177c7f885cd1b9e286a1ddc1f5021e002c0fc93dd05290ece0ab83b3076f04fc00c43b3801607e40fa810f03920ecc42181a6876707d40e49271207219fc3458673006a001c98a8032800b00144674059896601621d8c48300b10eb624e80588753128c02c43a7894201621d1c4a500b10e6e2538058872312ac02c4389895a01621c0c53300b10dfe24f805886f712bc02c435d8b760162187c5c90be100662ed8018857b135400c416f82de0062149c5d90031091e26b8018843f179c00c42118bda00620dac5ef0031064e2f2801882e305c400c416d82da00620a8c585003104fe2bf8018822b033408a406b842201aa03ac1d500e904f648c82928247105c94e40eb8c56064a035c25d027901a67bb8474809f18cc1ae400b809e069c03586b900160b449f1400b8016013c0d386b102a2095c1298123021e04fc00c806907b600d43b0839702b6418416b863b043a03ac82f81f4827f0f6c9f687012615048e0278183034d01ae02781a700d6060c087406b80d6006402781a702a2095c10983d707c20f6c75d82510a8e094a035c069009e069c0a8813e80d3013c0d386b10e021a2c268906100b2053414a8a1b225e043a027c00b009e00d403480590246134414a40698cf201aa031c6790065013e10f810f00321aac0318107053e094c8308a1b241e055c15e81f5008a095c027819080c7087c087806304ae06d414a806900d5018e031837b07fe0c3c019406380c601aa09fc25706f61d7a031c6b90d9e1b44830821f021e006450d856d0702094cae08251048e177403181f5057a483a031c6290292094c355821f021e01148bb919704ae04fc1ed90fd05f23f8403180950325091e3b1837b008a095a10fc019215a0e42034d2f900d101ae005803505560b0c01987330c361aeca07864f07fe4dac36d82df035a0dec10f400b8cfe069c337806b0d6a1b54005406fa4fa091a035c25300d619fc03783a3034d01ae1cd829520c2286c087837f03ea423c035437fa0c20dfc1cd8295071219fc0d34389821e094c1d3838922be09421c4c10f1d6a1774978936b07122afa1d3c52f14363bfc30281c3291a485a1bfc67f034e00641bf810f04a601141d1c257297a0c0a1cdc67f052209c40fa84d100320af4830920f14350e5e2ef808e872b13448568018872719bc01a438f86663fcc1df823f07ae521a1c0c6ab053e041c2e88157248e0f441a183d7286609421bfc38f06fe41841c08a1a871f0a4414a838f0723418450d43818ada0e041488295278601aa1c7d3c300b2177c1c6d36b071319b4019438184a6177c6bb81f486ff0dfc12b85df053e1aac0ef8107284609421bfc1f50392177c47582950d6e0a7c083837b04250df69a6825086f70f5c1ed91b504a63fb4128430f8cde00d433c8059061e0dec97c829486f706d497a810e861f17fc129825707b6418450d8457061d0de69fc810e86eb1a1401a4373a5c20aa21b8d2e105290db6224836b9c8e01620bac22527e61ae40ba95bc81030204101436984920f9c10a40ff81fe043a1b3c0df26290d867588058869b115402c434786660cc410c433fa5c20822196c295044a0a8a168d06105a10cae9a78b0085a30a7c35882d126610c56295805885a30c5414f818307ae19fc01a91d300661ccc30d821d0c761d843af82d10bba1ae48919221003218bc96090a886530d2c7a64315a5320c520c4c3d706860f4c2058157040a0b140c443158d160c5418dc67f00690c5602c84d100320a7c0c1815123a600cc1eb861b0c6618dc22b8009006a513c15f905f27650c4e4328032861b12448aa430b85fe0462184c1c9038107f633f9457006905e61f0873503fa085c19881790ebd0c161ff83038cde00ca180c04701610bf652080b085eb402c5214035a01600d20e5d00b0395041e8058106813b402c04e42eba0160baa0d8d00b036101ee805807a8377402c0dd42f3a016123a0a5d00b029502de80580b6857b402c15e40a1a0160282176d00b12d10226805808881b7402c06d40ada01602b2174d00b07d908d6805823485c7402c1bc42e1a016526a16dd00b10810b668058f7485af402c56b42d1a0160e4a166d00b13c9) (ReplayFast.packedGroup 6 0x17435480ab0026008401a80d300660356a2b81a704ae19e40c740d3806a191c0b289590319005600a80ec80bb03540288035029a008409e818502a2044c0d382ff031a132c9ea825106861d0406992a900ba403c1eb810a830b053409e8035004207140c281d726fe06620ebd3f302ea06c635d8032830b00840d38251273e46d401990030d7206c43148521099e0a9c9f48184838b00d40a6813d004248340c6920d00662564010413d8262095c01a94570041035600981310156008401a813d062e035438f832f067a07140a881ab88d606aa0e2c1c5052a0cb41a941c588b25004272413d827a055c0e281d3a41e05420e2c0510262055c055813d004200d42e885cf0ad61774a4281ab04ae124c0c6402d805a0a9c7d38519119d06ce035821a835752140d38257031f0eec801418d834e03a69fa803281ab063406a81ab031a03a409883d3079e0bbc30881d722ee1a8428a818f079e0f4c1778403033f0c5c0b340e981d206420c6c18d07a61a5c3498755079e0bbc055819103ce07a40eb84030c1e15140e2902f0d1d06361e983cf05de06448bb86090a3606340c7d4470fae06ba0c6c013287504f60b680c7027a1a641e9413d82da0c5c12380c70156004c38f833d06960064125821f0d3200b41e881910fae07a40f191771ce204f20b4c05104ad0086009818f031a05a4062823f004202ac121805103f2074c3aa81b30546084c01a80bd04120174224819e8427188c959864508e200b48c6806b054e50720d9c23f00a207e4081820920c206cc0eac0350cde1a14019812f281d074e11f80ab048601440fc80d5014e1a9c1518103006a082483081b3848a11640cfd31505da011c019418f8026031411f80210156090c02881f90056007c317810304120d0c0b3418d8026008483e82ec818b0194010c0130482063406285df00424184122817702ae4192062c0130189063600980c7018b1a9c01a9061048a1aa41518459004203f416384de804b4fa48d488f9046e0c5a010c013004a1dc41208755018e06341a180b100421d0431480c50ad64c2a010c0330042448a0c6c0130cfe00d40c6823e804b029c01280c7243e05442b6801326160902012c013054608fc35286a7058e004c01a8025031b082405e805103f10096009824104860d0c0c6802527de1dfc019418d802600d41218407048a1164a0780330e8218a40c6856b0b22011c4b24113831e044c1eb82fc8227067c1128407014e1d54063818f07ae0bf407680e1022642b42a582b6833f089493a812d0551063e1128407018e49d40c7819f215a0ada0cfc14d255206620c7c0c706860bf420681c3031e058c1e9418f851e0f240c784ee82a3004c1228051143606cc0f581510066067c09882bf05fe074c01a822524ea09241a1892300264aa412241d3860605460098245036607ac39986bb02a204c49f982be8367004c12280511436031c0a6867f001200d42ef81d320f251420cfc629018e00242ef85cb247e15ac380815727da0df4124817707c20afa0a8c009018e177c9b44091836605dc00981b302a203540cf87710cfe00d40ea8241044a0adc076834308920f3c04884cb06a1075606a87710cfe00d40d9819f03aa074a0f9d53106b9075685680c683a7004c063824528a20cbc3818b67079d06ce0ab80c70366483c00441b3818e055c91f40c782da031a0cfc051021e286c0cf81571fe205b20cfc0c700a2043c2ef914d143505de0bb80d5019a4d8c28a85170322106c0f083cf13ea4e720bbc15102ee0642063c0d5018e067c0d9871f079e0f4c1779364836700640d5c60b0321067e10f83b6818f03540a882bd018d054615283d307a21c749d140c7832205dc3b88177048e0c5c06380bf01f2067c8e1802d294a47440a886a106f9067ea2387d711ee06ba063c0d1070606cc063801882ef07544df4165847e256412b40a384120664051823282bf09044ac810e814709340bb82a8804b05b40d5831702bd004e0098045004a05940b480a303a60564355928b22ca067a051c0a32439058615f81eb02060922051c013067a002c197802503064c4c3558299091100960098025014504f61b794a28147028c1a192468147004c022819103c604f405188dd0e320d2c0a085b2827b004c0eb819081471c7c9234025808a4582009c01302da0a7c06483d1057a0b4419d87708027004c012829f248e0f4438e83d705a2488404386b904250096012803500261aac14f924707a2041c38e833d06860f5c1af800b04260ada009c16502d207cc18c81610d560a7c58490d51aa252bc00990a91c3a0d7c378843f061e028c211939d075e04f20f9c21103e6009401a8159056d07ce0ab81f327c61ae475d41f382ae0f5c0f941b5827e06d400c421180a2002a0cfc01320a5058614f86ab0136029c0cf93090ee2058418f41b5836a0844068419f81661d94168819e856f0ad405e823283df0a8c741829483b719bc050418180aa43ba08cc3591a66046208ec0e1006904661a38354822b4fec0d3404f809e271a02ac06500a2418402a81ef295a077202ad4ad00a2015408a825300ca014483080a5016e0f9c39a946b00f5045608a805500ca047c101806500a241840ee89ad05d2047405280b707ce56c439a828f0ebe1ae47f2803501c24e1a02ac05120c201940ee890905f2)))) (q (q (ReplayFast.packedGroup 6 0x6f413d8279029501ee0098f47003f0a7c1e6834906964f8c28c83d1008601ec0b7801f01430264191401f813e007c467407b853e0f341a593e30a320f44355808b2b3a40ac047862480870a7c1e6834b07a202fc046959d048e4632007c211069e19fc0058271001e1c640554023827e064c98c4015808a0036069906100f6005c006801500461abc09880430cfe029c01a40438cfe00d4830820903e24e441244023801a19fc01a801700f60d3c83080230086029c05b8249014211641ab87070c75029e19880bd069e08fc16292ec80870d3c154832d24e9008e0068015002e01ec1a7805502be19fc830802304b209148648208804700d4830822500861c1c19880230491010e01a822500aa0d5a00ac00d002e01ec8308043014e02e433f8035020a044c12282250029044e22c812d044a0b6c120868b06d504161a7816306e102e600681330085029e0f88249014e04cc15440a7841234640e1947b0161010e830807b069e005c02180b703e208cc12683090411010e006807b20c20cc402182db008f514418d4043a5c201ea01cc357043a1a141b68284801b003400b819920c201ec16c92e0802f003403d834f20c2005c16d81fd05c5005e0ef8343002e096411f803900860904058911b2491010e830807b001a1d0c0ef80170072091412c8243068619fc058813b287e072c09b81ed04c2381201cc39f0161005e006807b002e02c41a1813b073e011c0f6925d250617a4186893922a9005e00b867f02a1005e12f8135010e02e40e0400d8086005c01c834300f60d3c053807b06b2005c01c834300f6418410e8225037e00d4311828502ce112431f804d1cce0bcc00640a7a0c20774162813b073e53d4954404383be00e200bd06100f60b6c12282c1069e036c1aa83591e0211240218707066a0cdc10e8285006a03842288679002e00cc406936b2aa23af201cc07b0072029c1048103047d029e03d8039014e0414089906104924e4401a411380ea0932082c34f20c2040c16292e0814f07c408182048073041403d9061014e044c1ac821d044a00d41428449220619bc01986bb26d6177c00480390491044e08980a7020a01ec0a6c3590daa089401a808f015f19bc34282cd02ed029e082807b20c2091410483310e6a05f408980a70d7600cc78086790d29029e120820906620d3c1ab808f014e087415180af029905f6122856d0e16440c1ab8449043a18d40bcc2850069041603d906105b6418402a82f5069e02dc39a81050eba177c047848102c70ac408f826a814f029c36c4105a0c21aec01986790cde00d411293870c720b74382930b011d029e33c838080f7014403d867320c2286c019867f06ce00d203dc1a720c2286c0fa81f900f6043c053936b006619e41ae81630bf9029e2ef81a7011e4ff414a407ba0c2041408980a70bba01ea089c1931dc60ef2053c0550ede286c88180a702260a520bbd40f006504168308257030e177450d81f503f24d74128834302ee069c65d82ff2552210c08283d7032641940ab817f0dde4f3a0bbd061030e177450d81f5016205dc0e181c9021e19fc0c98035227241942b6829502fa1a6a0bbc40d07ae443a0b2d4550069058e0878381034d046618c811882bf0dcc14a4153804e0d24106820b12fe56720a8ce83006905360198035128a07ba0a4c241006a043c96f80f2828b4b7c01a413d834e07e409e906304ad04f61a6810f20c20e5450d412fab62570414781068113069c03d800b03f24aa443e825680bb136c044807b0cfe017412980350d4a03f412b815b0c6d045640580348227136c50d82d70112015c01a838d034d03560ab816d2122094a069c0250d4e00b2063c203023e0852055c623019651141ce409186ba3762016c02d018e4184069402d804a01a4063906102a200b409a90ad056a02c40f18e630d0a024413f8057025e52342734091899e084a016c0c720c20544034802d0ada02440cc817904c90246012802100eb19bc07440698cfe0092016c343005a0f3c1eb802526c601a420681c30c460d0c01680250292051495986452a5a067a034c305026900b60ab80c720c2074a012d06100a2009404880c6804b0144010803500d20094016801d00261a94055803501aa01d2055c577035500b6034805101561a9401680250042042e06a8034815701a4028805d005a031c3398771243e02460a890ad015500b6016821d062600d2016c033004a00d402880910d4a031c01691a902a215b439992f701563fc4197832081570174034803500420ad4089810e805b009c015802c812301a40d9801300d20144019805d004a008401a8091200e05940af80ab10ca510419640aba90a069a048c051002600d4019861b004a024417082cb0c750246034803300ba009401a802112b2095c14a82ff06f101d6019816500ea0bfc4328225022901d60d382cb2395009602e809100d2017405386a90ee215dc90480750dda00948858027205901d6904902d11f23e1a034c0b100ba077c203817b075e4184a4581e1012201d400d801f005e01c40a9814b00d20b342af82dd1dce3c747f78c9b1b8901d683081e1015601d4069c15102c605da03ac0d303c20ebca21807509a63dc2069c05d20c202440f080ab075e4704013802d288609f4139821a81231aa404840ab82da064202ec06500a2) (q (ReplayFast.packedGroup 6 0x5e2012c00b0042047c3558f571cce00943848449050a00d40708531011d009608f801b000a0d3c12d808a8043008400580052766004400782450202019a010c00b069e008410a400b82d2014400281870bba002c0fc936b26ba00cc12892a920c60f5c129862d0161008e019866f0cf2018401a4021857e00149d98b1f143500160288069008e0084002822b03f202b41fa4005802200f4012800501921dc4180803326d61774058813b22aa2fb40114069808e00840088025047e0ae402880b104ae436410e86ab01921dc483e815707860a3c16481072601011e155800d008e00f413f802502d20ae486c822503a9019e03a8034808f034c0128005007a0bfc20583db008e08b202ec07b00ad011e0589531061500f6012804700a200f402e825720c607e202ec0470162017400290d9043a0a1488884710c4601fa02ec047007a1aa4002803500ba0894122823f016254c40ad80e10c6d017686c8046807b0144023803d0015011e0288025008e00b4115802d0572094c07486a900b9011e0128291006a011c01986bb10ca08749808414808f00b4129804701be03cc05484cb22ee22ca023c02d218a0ae2016c6a9005900960088265002204d406980d9044d00160698025002205842d88011008e00940348077000a019c0cc4005802200941a380470b6201a403b80a104120bfc20794bd29fe00cc0cd800509b602740ed90ad0c060d62002c047002200941a783470b6201a403b80a1041253fc0ab94c7051e52f401982a900e61cac051810b13220012051c2a9027e00640c98233014620c401a807b01c102862d8810300ef04d4126823f0e6a01cc13f803f8e6a00fc0d8875e80e71d7c35c91a7051e3f9497d803480d316c40088047004a01a409a824d0e6a1d7c35c86bb234e434401940698b62011c1fa802480cf07641214047804a0044023822680bb05d41c940478572040c10c4025804a034c0288252804b0144012403f8e6a1d7c35c95b1051e48ea012c00b04ae094400881a707b24aa40fc401180a201dc0758025008e043c02e806904a60044128924526ba03540504011801607e4129810f07b6286c1618fa921fa070c07181c705f602c4974867f157e00d408a85970b1a178401f822100210176087800b03ea00348418252808f03ac0288025008e017403b806721b2011c1dc85b100ba03ac01290e5234e43bc206840b055a0904104924523363f8a033c33321b201cc033824480e702c41dc95310cfe052486c867f006a088c877811b007e0ccc1ae86410b2251442b782c1071e07347d487c51bd5011e02e80eb004a01dc0398069042a03cc11580b1019607cc2c88709008d01ce02e800d00ee036c10a405d804a01dc02e80730155036e95e8202819708642d8935d236a4b847f1821727aa10342f0811b05c902ae00d80ab01e501ce03980ea81571a2c33f835d1bba00d202ec01b015603aa012c0eb00a2009450d805d048a006c055c073042901760128051143619fc01a8077270d0096075807700a20094055825307b6017414a855104a60f6c3b5867f022a17740c38d430161017633f805d0bba0452055c00b001900960758025077217cc03b86d507b6036c7f9815701da047c06580aa81db1654881856b0e0251ac00c40db8cfe00d42f986d502f6436411280ab86663ea487e8ff3298e038c0cd82d3060e56940e740258cfe00d403b80db004a060c115867f0155036e03b8051257a03b410182250036036a075c1050cfe00d407582b900a2095c86c8225030608fa082c2bf00ee19fc01a868b170a3772075c01b001902ae9c3803480ef01440558257021a08fc00d82b900ee02ac086823f057e03ac082827e821b02ac0288257022601a408682b8822701440558257055602de15f820522de003415c40ab80a202dc03480ab042a286c0398245021b19fc0a2410588b20c6a075c4490522153408e40df81620d4c1978703068e0e7c92494cd07ae53ac13093ed23f206d2065c203011a0ccc03340b7815602dc02893b314362c7c05cc00d042902de028801b001602ac10a8b1f276502ae33f80df0069029e1249245001102862ee83b6813f077c0074093843a023686c80c706b1022e17a8254810b45bc12f407b88b20dd203bc2c521dd012e01a82dd1bb9010e0cc803785c646f2014d5650037003c1688013053e4f8c90e834b003600a405f82310d620c743124029a7c61b2420f83110086354200dc29f02ba462a007c01b1aa2122413c801b1aa20a7c00793d7091209ec1a18029029603dc3c282692a7d00a600d8489001e0d0c9238013021a08ec014401b801e0a7c7f686ab0026020c00d906d006e0264046832b0c4a0be40c440378026003c00d8343248e3fb4014810d009627dc378814a80530d0c923829f27ae4aac3558849025601dc042401b801e0d0c9238013006e006c014817100f6027c06188ce80f7003c7f6804b8126132c94140378026012c01b80a08097004c1a1829f1fda0ddc35580cb109202341438624801f0a7c355801300f608bca5280a7001e1ccc0198c452b7e1b44045871f06960d24680886d10ba36a4075843f0132233c00c400f814e01eca528013001e0a7c355803501562154312821d0096133c8c68c45062502ae053807b045e0f5c14f8b4f0e3a4b9448740a780f612246a881232516) (ReplayFast.packedGroup 6 0x21e00a94a4810b0054a624083a6360012040d53b000901fe727800480f71d3c00240798ece001203bc73d000901d639d800480e700545d7406f802a0afa036c015172901a600a8a1c80cf00541fe4065802a2eda031c0151759017e00a83fa80bb00540fb405b802a26c202cc0151571015600a89ae80a700545da404f802a2eea025c0151609011e3a88004808b00545344043802a2ec200fc01f146100fe1da8004807b005407b81fa807300548fa403796864c5459f403581c24c52019c0050d1a001433b8939000a3f1c7e0837f1f7200cc3418dc2806700147e3839b1b661a241448e2b1c6e3e3c02d803305063cfc159827700060b54100845f04524e9402983b11f9600d417882f71ef63ebc10383df0fc500d600a836300060b543699287045e3f247d78de1035a050c84384091e1900ce0028fc7001a00cc7e0839b06fe36cc7dc934106b60a2471b868904ee0a0c2458f8f00063cfc3c08fca8067003449c402d92ae0012014c0b3009d007e00280150052007c15f801916460e8434489571822002465d8a810cee303c1ff83d71fda2c0a014c01f0052006400a8005057e0f8433b83ff181d00a60028689000a1a0c608401f80a2001400f800912ae0e84002801f001200a43f0804080530054002801f00120afc3f080bd1305009600a82bf017a2c941b08b1480470e84002401f80a2002c00a82bf0392008c983801e8047005415f81c90be600840114013802a004a011c005002a0afc7d4840d16d60f5c1a183a12492004e38a80128043005400282bf0392049a00fc015057e07245938aa102022c7c2068a5b08222bcc1eb82f9053e037200dc3ab19720e9c69d40198d06001200bc68d00090056a338004802707dc82a8e5e802300440098db907123f6a009c37f074e36f2008cfd51b6e0e6c7e8400f852e0dfca65400d8cee0012005c689000b4184028800f00161b540088005001a094c0098035027a0b5c98a8033002a09441cc80a50cf206ea00ac00f00161b5401a8011001a094c50d813d05ae4c5401983e71fd2177433c8089157e012a009c051001e094c005800501761a9c097825080230844007c015001e006411580050632004c079800b042a004410180c7002e08747ce80830316070c05883af08460f5c1ff8022803300140ef8013002200640049563219208ca00cc011000a00340ef800b0daa0a7c3558019046a041c39a875d0ebe0e5c1eb8163003e14bc9668d508033001400681df02310056155800d002a005e007821500223d441014015801e004c079800b069e0bac3428016802700140228013014a0012009c00500aa0cfc00780b9069e002c009800500aa003c1de800d077e0d1c10c856d22060d5c83f8449043a0bac30c806d0c8a1acc11640138022003c0068202801f0ccc00783550022001402a82f4801f00441a7800f03ba43ba007c5f3077200540098369014e0924872813f001d004e00580130032091200ac013001600448b78259002a006686c82252a6200d400bc381003100560058011002645bc12c85f303e21cd492283e7029a01cc01f81628027001418c80130d6e005401a801700f204e433c803310ca087478d9151059e328c14d829d01a2026404b84912b69005e01a80050d6e0aac005840702ca018410e81e522a20b3c0a784cf053a009404c8033012e067200ac00b0cde1a140198381281d004e00585f30daa02bc00883b9012600d400282ab0016101c00982b104da01840a780628027002c0028319006a17cc2978013000a0ebc00586d52a6206ea009c6ab0252017c01240118016001400880450026005c079821500360a4435a823d1a2a005404a80211bb217f42ee81b90d0a01ba010c35d01622834651401b8022004c00b8215000a0114079800b006a006c11684591061006e008800503fe02c200bd2dd0022001418c918b051e0f0c0ab819103c202c2008c0050022252c00b40198cde05dc005401780320ccc00b800b002205ec00284070d4e02ec0108381004a00e41ae8121003617f4302821d03424414142844900b10096005812f0491008609782328037436400cc0170016034c0bd8005080e0854079820f06ba0e04048808f054208b200bc68500210056079852f045900460b2800500ca00d41128245000a090405883af03c24944030400b801603f4002400b8022003404f8199001600b4014821d00a200dc0d3401184ca089c0f5808503d600140058011010e02c40f08d55011d00460028015044e01440c081a68017001400580bb0021002e002805103d609bc0d3805d01620ebc00580450022399c0dd8a0d05c50046002805103d6069c0058045010e0aac0cc90ad027e004411380c5005208740214011a1d2003e7f481570bba0062005c051034e00341138333001600d4170835280170034113800501760ce40cc40058022002c1328017000a004400582d921de003c113401780220014005826505b243bc00682268017005c00d800b000a02da00dc00b069e001400b82c5002243bc00782b8802f00140058025002e006c0464017800a009400590d90042040c7a88359046a005c101402580420014005821d004a003410e834f007a45bc95e822b08920a14175403d8406418c12c40258016001400d86ab0102002c00d8021004a047c7ab916f1cce1c2411684490d36))) (q (ReplayFast.packedGroup 6 0x1e830800b0032003459f8b43006a2c9a001c02d0016012c0008033018a41840058043000200cc2af800d009e0064032805100b20014037895906ba0384aa080451f62164403480150171000600c800d0016001c8308017005a000400180110012006c01a806280370f8401a8b348023005c1c0831500160034003802d0002000c830800500320144008806d0096019402c806f017225641ae80e12a8216440228069002b15b40b691f28023005c1c0800b000e0004830801907c22cfc0308b2680070044058838107c22d0a000c02d00a2005c0038521000a0034005801d00360044001897d1866000459b40038016003400380170a42021c0528015233a00e400182890506009496a803b22f60ea47bc8f8d286e3cf2012c00d002e24e200ec017001a009400e89390016003400380a5233a00540168017000a006441f802707524dd4617401d802e003449c801c804b005c01280070a420014006800b12fa029400a919d1272009e41f85fb004d00968308017005a0094005800700a2043c02180bd167100961c0803500110056033806b10b50046027838100e5001e00c800d002e00148308833015e001c2248d23002200e401e80c3002a01348c3804706f63f0a00ac00d002e00640058833000a02bc00390611a4611d4008803909fe030c01e84db0892029c0288197002624e48dd8381008e3f0c01782e6802301248dd4007800a02bc00b800b0106029c2908007011e41341d240058022001405380cf002a54bc0424007804a001c1bd8dae804b3eec1c88db4802b01dc13b808d00550016008850d002200cc265801720c200b40028025000e00440528019001a002c028807d002a02ac7d8402580ae0c54004401581c20092002c02d0022029400b800b0062001401b8033206a143c7db8079002900de1d48fb70a3a146c7de4005802e41840168031002202140528019006e0014019801d07520dec8ba807100b9001600880cf001a006400b90611a46099c23a802d014a144c28784f7016a0234002847a806f0044067800d0032005c8308d2304ce000c01680310016017c01990350a1e01e403a86210e3e069414682f9006e0f84037835d01624c5403140378dc200da03cc08d0b6d017e0088019002e418404283a906f60174141808d00e211ec8c3842d1d4639dc0a38f3c80bb14546d84031802200b404280a520c2033c00b8019001a3eec7d88d2304ce000c16f805d028636d40188033007a14547e14031802e418400c8475002213fc005903509ee3f340188e3880bb01d4830801700323a9c08882011e82068c50588fc808f3edc1ad8db0807b0ea41d18db48037043c1c08aea8023005c0058011005a448200ac37f073636ba008c01b0022005c006800b006600e4078807102860a241418277000600f47c88f411d4e39e40738201008e126403a8099013a049408887552ada3ec48dc8014808f3a9c019800d001600ec7e1919d13a614047d888b919923df201ec033005a00f43aa807e807b005c1d4800d007209dc00180110286002c01e919d13a6011c00e8f791d463aac73b4047801a005c21f933a807b005c1d48007001a00e413b800305060a24008814300e203c400d8019002a00f48309187093239d47d58ea11e7610b40a3403d803a0b7c00e8ea31f8a39dc7c6836503521414023401580ce461400a83291f4d006e0088017001a002c041808b0eaa4484019803901e2023413b83852a7e46148ce86a28023005c006800b00ea00b403f91210eaa00cc00d8833002209dc01cc0391b6a0e441d18fbb23223f0a01cc00706f60ea46d791911b61004605b80170056023405d8011011a00f414680bb00ba005c0058263074900ae1c583850686028200dc017001600b48908033016e017400690610032017c00d8267014600e200dc02b0932006a02fc00700be278c98a89e080bf0e041ae89d4807300e445c8fb1015a0e044c64039810e00e2023c0e7055d00767d683a91f61006e00d81af0506006414582770436019c00e809500fe02447dd40279e1e0ea4785401d803a3f6c7ee83ad1fa9007600e8fd906fe3f4a00ec00707523f42008d0610016011c00880c30056003424c80270032348c0d7801d010e01ac03b8023014e0a34040815302120a4c106401d802200ac00e8744808f030c015800d093203ec0d7906100370064691401180220074015919900ee008c12e8089070d004600c800b20c2030c015800d0932009c69181af0022011c0404011818600ac0068499035e03bc05f80c100be004403c802702e6006c04b409181660d740484079a0c203e407880c30056006469181af001a1262023c07500f2011c1408275043600ac006809300f2479c063409380f2011c0118067007e0a2c00c8d2301260042040c0810ace03bc89081968103143c28880cd0996157c03c808101065352063d24d0c1d025604880e10129005600a903a818b00541d940bb802a07ea05cc01516a500160ca8004816f00547d240b381ca0012058c015022d01ae00a806a815f074400240ad802a261a055c015135502a600a8988814f243400240a5802a08ba051c01523f9028600a94c2813f005482a409da5b2001204cc7e10009025e00a8a08812b005457b4093802a093a048c0151695023eac38004811b00546f8408ba8b60012044c01529d5) (q (ReplayFast.packedGroup 4 0x2c00c800d000200cc2af800506ba3c3c0e4806113d22914ab981b70021004e00390610006029c006800b1866005460a4011827651b480a816a800f0004a0780070006029c830800d0016006400080330abe0014028801b002a043c6178959152a133c8f38011027622cc009401b803e2b546088959150a0d1404d8f4716d5005600c800d0016000c0538001006600141ae8f0f002a24e47dd801101c204ec4f540158abe408427b80110276065c04f40078006029c830800b000200cc2af8019001a0014028806f281e010c032805906ba03844ac8f0f1f7601148108011027622cc04f4003800200640068003000e4184016806f281e003e039806100a5001e00080330016001c01680c4800f0004019800500320034005906100ea00b44ad80072042410c0088141001e16bc81980f502a9003e83080050032160423d8154800f0004019802d001a24e42868001006600140059131001e001a008c0751f6a40cc2db40079f563e2c2048f088007000c0008033001a002c01680c520c2001c008801518660d7460a4015800200cc005802d018a0014001800720c200441f08f070abe0064028801500122b5460885f724ea25647d9821d150a3c6c81940158006001c005802d000200cc0628011003201441ae810f017a30ba008c3e11f61) (ReplayFast.packedGroup 3 0x288019001a000c002800113d20014000898b001202f40034009801a000400280548003000400580088003000400b800e8003418400b80010032000c002800701ae2744112931500522582007c0190006001401a80a907fd002600c8003000a001c4c689eb017a016a003c0050081000603d8000800b00fc00040038046000600b8003014e00640069061000e0004007806e8003001c00180a720c20064028800b000200cc2af800d000a043c0048c2d28ae038431e8a931cce087485a80fe800b004c003800320c200640068005181e08e40109457145e0364541815916d100160038003014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36377 : (runProg 6 (evenMask 217) (s36377,get4 s36377 0) p36377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h63 h64 h74 h84 h94 h101 h107 h108 h110 h116 h117 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := (R u101 Z1871 101)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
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
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36377 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),Z4940,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1603 u127 127),Z5763,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6922 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4103,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5271,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1765,(R (R Z6130 u28 28) u74 74),Z1765,Z1765⟩,⟨(R u116 Z2706 116),(R (R Z7148 u74 74) u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4462,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,Z5436,Z1198,Z1198⟩,⟨(R u7 Z1984 7),Z6498,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z7437,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z657,(R Z4801 u12 12),Z657,Z657⟩,⟨Z1384,Z5587,Z1384,Z1384⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6780,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3326,Z7655,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3732,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z871,Z4992,Z871,Z871⟩,⟨Z1652,Z5821,Z1652,Z1652⟩,⟨(R u121 Z2535 121),(R Z6972 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4245,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1060,Z5317,Z1060,Z1060⟩,⟨Z1822,Z6250,Z1822,Z1822⟩,⟨(R u117 (R u101 Z2764 101) 117),(R Z7249 u28 28),(R u117 (R u101 Z2764 101) 117),(R u117 (R u101 Z2764 101) 117)⟩⟩,⟨⟨Z460,Z4562,Z460,Z460⟩,⟨Z1223,Z5466,Z1223,Z1223⟩,⟨Z2030,Z6602,Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),Z7465,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4823 u12 12),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1429 84),Z5615,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2226 107),Z6815,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3384,(R Z7708 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3947,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),Z5039,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1700 65),Z5954,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2598 116),(R Z7005 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4322,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z5355,Z1108,Z1108⟩,⟨(R u116 Z1856 116),Z6338,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u63 Z2842 63),Z7312,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z540,Z4675,Z540,Z540⟩,⟨(R u121 Z1271 121),Z5497,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2058,(R Z6721 u28 28),Z2058,Z2058⟩,⟨(R u121 Z3059 121),(R (R Z7527 u28 28) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4847 u12 12),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5658,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2259,Z6855,Z2259,Z2259⟩,⟨Z3441,(R Z7749 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),Z5233,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1738,Z6038,Z1738,Z1738⟩,⟨Z2652,(R Z7074 u74 74),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z341 7),Z4413,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5397,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1946 u37 37) u46 46) u166 166),Z6414,(R (R (R Z1946 u37 37) u46 46) u166 166),(R (R (R Z1946 u37 37) u46 46) u166 166)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7365,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z625,(R Z4774 u12 12),Z625,Z625⟩,⟨(R (R Z1340 u74 74) u94 94),Z5530,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2078,Z6756,Z2078,Z2078⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z7593 u28 28) u108 108),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z796,(R Z4883 u12 12),Z796,Z796⟩,⟨(R u63 Z1560 63),Z5695,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2409 63),(R Z6888 u74 74),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3506,Z7790,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),Z4952,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1614,Z5769,Z1614,Z1614⟩,⟨Z2489,Z6927,Z2489,Z2489⟩⟩,⟨⟨Z269,Z4191,Z269,Z269⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5285,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1789 u43 43),(R Z6150 u74 74),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7163 u74 74) u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4490,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),Z5444,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6518 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2947 57),(R Z7445 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4807 u12 12),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1390,Z5593,Z1390,Z1390⟩,⟨Z2138,Z6786,Z2138,Z2138⟩,⟨Z3352,(R Z7688 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z885 u20 20),Z5000,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1656 u94 94),Z5830,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6979,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4271,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1070 u69 69),Z5328,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1829,Z6274,Z1829,Z1829⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7265,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨(R u84 Z1227 84),Z5471,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2038,Z6626,Z2038,Z2038⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7483 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4830 u12 12),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1434 84),Z5629,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u107 Z2233 107),Z6834,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3390,(R Z7727 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3986 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,Z5049,Z909,Z909⟩,⟨Z1712,Z5970,Z1712,Z1712⟩,⟨Z2626,Z7017,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z329 71),Z4350,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),Z5361,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1866 u108 108),Z6358,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u117 Z2854 117),(R Z7333 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z589,Z4699,Z589,Z589⟩,⟨(R u121 Z1279 121),Z5509,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2064,(R Z6732 u74 74),Z2064,Z2064⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z7532,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z774,(R Z4856 u12 12),Z774,Z774⟩,⟨Z1487,Z5667,Z1487,Z1487⟩,⟨Z2295,Z6862,Z2295,Z2295⟩,⟨Z3449,(R Z7760 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4039 u12 12),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z997 84),Z5244,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1751,(R Z6062 u28 28),Z1751,Z1751⟩,⟨(R u116 Z2693 116),(R Z7082 u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4427,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1163 71),Z5406,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u101 Z1951 101),(R Z6434 u108 108),(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u116 Z2910 116),(R Z7379 u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z631,(R Z4782 u12 12),Z631,Z631⟩,⟨Z1361,Z5546,Z1361,Z1361⟩,⟨Z2082,Z6761,Z2082,Z2082⟩,⟨(R u126 Z3303 126),(R Z7601 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z800,(R Z4889 u12 12),Z800,Z800⟩,⟨(R u63 Z1571 63),Z5705,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u107 Z2432 107),(R Z6892 u74 74),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3524,(R Z7799 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5776,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6938,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨Z288,Z4205,Z288,Z288⟩,⟨Z1044,Z5290,Z1044,Z1044⟩,⟨(R u107 Z1796 107),Z6202,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u117 (R u101 Z2748 101) 117),Z7195,(R u117 (R u101 Z2748 101) 117),(R u117 (R u101 Z2748 101) 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4505,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z5451,Z1212,Z1212⟩,⟨(R u71 Z2012 71),(R Z6550 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2952 121),(R Z7450 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R Z4813 u12 12),(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z1421,Z5600,Z1421,Z1421⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6799,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3359,(R (R Z7693 u28 28) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z891 84),Z5018,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1668 1),Z5841,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6989,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4287,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,Z5340,Z1082,Z1082⟩,⟨(R (R Z1839 u52 52) u164 164),Z6298,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u126 Z2813 126),Z7275,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4639,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u57 Z1239 57),Z5485,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2045,Z6678,Z2045,Z2045⟩,⟨(R u57 Z3022 57),Z7505,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4835 u12 12),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1438 84),Z5635,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6841 u28 28),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3417,(R (R Z7737 u28 28) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z3999 u12 12),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z938 u20 20),Z5200,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1720,(R Z5990 u28 28),Z1720,Z1720⟩,⟨(R u116 Z2640 116),Z7028,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4363,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1129,Z5375,Z1129,Z1129⟩,⟨(R u117 (R u101 Z1905 101) 117),Z6374,(R u117 (R u101 Z1905 101) 117),(R u117 (R u101 Z1905 101) 117)⟩,⟨(R u117 Z2864 117),(R Z7339 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4723,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,⟨Z1296,Z5515,Z1296,Z1296⟩,⟨Z2070,(R Z6740 u74 74),Z2070,Z2070⟩,⟨(R Z3120 u108 108),(R Z7557 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z782,(R Z4862 u12 12),Z782,Z782⟩,⟨(R (R Z1497 u94 94) u125 125),Z5682,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R Z6874 u108 108),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u37 37) u46 46) u61 61) u173 173)⟩,⟨Z3472,Z7769,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4055,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1002 84),Z5251,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1757,Z6082,Z1757,Z1757⟩,⟨(R u116 Z2697 116),(R (R Z7103 u74 74) u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z365 71),Z4439,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),Z5419,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u101 Z1957 101),Z6458,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2914,Z7404,Z2914,Z2914⟩⟩,⟨⟨Z644,(R Z4789 u12 12),Z644,Z644⟩,⟨Z1369,Z5563,Z1369,Z1369⟩,⟨(R u57 Z2093 57),(R Z6769 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3315 u127 127),(R Z7614 u108 108),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z804,(R Z4901 u12 12),Z804,Z804⟩,⟨Z1582,Z5729,Z1582,Z1582⟩,⟨(R Z2451 u127 127),(R (R Z6897 u74 74) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3548,(R Z7812 u108 108),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z856 65),Z4983,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1641,Z5786,Z1641,Z1641⟩,⟨Z2507,(R Z6961 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z292,Z4227,Z292,Z292⟩,⟨Z1051,Z5301,Z1051,Z1051⟩,⟨Z1814,Z6234,Z1814,Z1814⟩,⟨(R u117 (R u101 Z2755 101) 117),Z7220,(R u117 (R u101 Z2755 101) 117),(R u117 (R u101 Z2755 101) 117)⟩⟩,⟨⟨Z446,Z4535,Z446,Z446⟩,⟨(R u84 Z1219 84),Z5458,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u101 (R u71 Z2019 71) 101),Z6570,(R u101 (R u71 Z2019 71) 101),(R u101 (R u71 Z2019 71) 101)⟩,⟨(R u121 Z2957 121),Z7458,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z705,(R Z4818 u12 12),Z705,Z705⟩,⟨(R u84 Z1425 84),Z5610,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2183 u108 108) u110 110),Z6810,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3376,Z7698,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),Z5033,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5854,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z6997 u28 28) u108 108),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z316 7),Z4306,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5349,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1848,Z6318,Z1848,Z1848⟩,⟨Z2825,Z7295,Z2825,Z2825⟩⟩,⟨⟨(R u107 Z526 107),Z4655,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u57 Z1248 57),Z5491,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2052,(R Z6713 u74 74),Z2052,Z2052⟩,⟨(R u121 Z3046 121),(R Z7522 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4842 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1447,Z5641,Z1447,Z1447⟩,⟨(R u107 Z2241 107),Z6849,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3425,(R Z7743 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4011 u12 12),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5210,Z943,Z943⟩,⟨Z1729,Z6010,Z1729,Z1729⟩,⟨(R u116 Z2645 116),(R Z7060 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4391,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5391,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u101 (R Z1919 u69 69) 101),Z6398,(R u101 (R Z1919 u69 69) 101),(R u101 (R Z1919 u69 69) 101)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7348,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z609,(R Z4746 u12 12),Z609,Z609⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5525,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2074,(R Z6745 u74 74),Z2074,Z2074⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7588 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z790,(R Z4876 u12 12),Z790,Z790⟩,⟨Z1554,Z5688,Z1554,Z1554⟩,⟨(R u101 Z2339 101),(R Z6884 u74 74),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3500,Z7777,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4079,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1007 84),Z5256,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1761,(R Z6110 u74 74),Z1761,Z1761⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R (R Z7133 u28 28) u74 74) u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4450,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1182,Z5429,Z1182,Z1182⟩,⟨Z1966,(R Z6478 u108 108),Z1966,Z1966⟩,⟨(R u116 Z2923 116),(R Z7424 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R Z651 u69 69),(R Z4796 u12 12),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1375,Z5570,Z1375,Z1375⟩,⟨(R u121 Z2115 121),Z6774,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3321,(R Z7645 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z808,Z4929,Z808,Z808⟩,⟨Z1591,Z5741,Z1591,Z1591⟩,⟨Z2463,(R Z6913 u108 108),Z2463,Z2463⟩,⟨Z3613,(R Z7845 u108 108),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),Z4944,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1604 u127 127),Z5765,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2479 u64 64) u176 176),Z6923,(R (R Z2479 u64 64) u176 176),(R (R Z2479 u64 64) u176 176)⟩⟩,⟨⟨Z247,Z4111,Z247,Z247⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5272,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1771,(R Z6134 u74 74),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7153 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4463,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,Z5437,Z1202,Z1202⟩,⟨(R u7 Z1986 7),Z6502,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z7439,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z663,(R Z4803 u12 12),Z663,Z663⟩,⟨Z1386,Z5588,Z1386,Z1386⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6783 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3327,Z7657,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3750,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,Z4995,Z873,Z873⟩,⟨(R Z1653 u94 94),Z5823,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6973,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z297 u69 69),Z4247,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u117 Z1062 117),Z5319,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1823,(R Z6254 u28 28),Z1823,Z1823⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7250 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),Z4571,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1224,Z5467,Z1224,Z1224⟩,⟨Z2032,Z6610,Z2032,Z2032⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7469,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4824 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1430,Z5625,Z1430,Z1430⟩,⟨(R u107 Z2228 107),Z6822,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3385,Z7713,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3974 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),Z5040,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1701 65),(R Z5958 u74 74),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),Z7006,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4339,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1112,Z5356,Z1112,Z1112⟩,⟨Z1857,Z6346,Z1857,Z1857⟩,⟨(R u63 Z2843 63),Z7313,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z577,Z4683,Z577,Z577⟩,⟨(R u121 Z1274 121),Z5500,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2059,Z6723,Z2059,Z2059⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7528 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z758,(R Z4849 u12 12),Z758,Z758⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5661,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2264 u12 12) u43 43),Z6856,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3443,(R (R Z7750 u28 28) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4030 u12 12),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),Z5235,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1744,Z6042,Z1744,Z1744⟩,⟨Z2657,(R Z7075 u74 74),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z4415,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5398,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),Z6418,(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2905 116),Z7370,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z626,(R Z4776 u12 12),Z626,Z626⟩,⟨Z1341,Z5540,Z1341,Z1341⟩,⟨Z2079,Z6757,Z2079,Z2079⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7594 u28 28),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z797,(R Z4884 u12 12),Z797,Z797⟩,⟨(R u63 Z1562 63),Z5696,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R Z2423 u43 43),(R Z6889 u74 74),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3517,(R Z7791 u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4953,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5771,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2490,(R Z6928 u108 108),Z2490,Z2490⟩⟩,⟨⟨Z270,Z4195,Z270,Z270⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5286,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1790 u43 43),(R Z6166 u74 74),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7164 u74 74),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u1 Z402 1),Z4494,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1208 u20 20),Z5447,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1997 7),Z6530,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7446 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4808 u12 12),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1391,Z5595,Z1391,Z1391⟩,⟨Z2140,(R Z6789 u108 108),Z2140,Z2140⟩,⟨Z3353,(R Z7689 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z886 u20 20),Z5010,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1658 u94 94),Z5835,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2547 121),(R Z6982 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4274,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,Z5332,Z1076,Z1076⟩,⟨Z1831,Z6282,Z1831,Z1831⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7268 u108 108),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨Z505,Z4583,Z505,Z505⟩,⟨Z1228,Z5481,Z1228,Z1228⟩,⟨Z2041,Z6634,Z2041,Z2041⟩,⟨Z3018,(R Z7485 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z723 7),(R Z4831 u12 12),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1435 84),Z5630,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u107 Z2234 107),(R Z6835 u108 108),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3412,(R Z7733 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3990 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,Z5054,Z915,Z915⟩,⟨Z1714,Z5974,Z1714,Z1714⟩,⟨Z2632,(R Z7018 u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z330 71),Z4358,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),Z5366,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u117 (R u101 Z1900 101) 117),(R Z6362 u28 28),(R u117 (R u101 Z1900 101) 117),(R u117 (R u101 Z1900 101) 117)⟩,⟨(R u117 Z2855 117),Z7334,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R Z593 u74 74),Z4702,(R Z593 u74 74),(R Z593 u74 74)⟩,⟨(R u121 Z1280 121),Z5511,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2067,(R Z6733 u74 74),Z2067,Z2067⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7535 u108 108),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z778,(R Z4857 u12 12),Z778,Z778⟩,⟨Z1490,Z5669,Z1490,Z1490⟩,⟨(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),Z6864,(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2316 u37 37) u46 46) u61 61) u173 173)⟩,⟨Z3469,(R Z7762 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4041 u12 12),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z998 84),Z5245,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1753,Z6066,Z1753,Z1753⟩,⟨(R u116 Z2694 116),(R Z7084 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z362 71),Z4430,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1165 71),Z5409,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u101 Z1953 101),Z6438,(R u101 Z1953 101),(R u101 Z1953 101)⟩,⟨(R u116 Z2911 116),(R Z7388 u108 108),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z632,(R Z4784 u12 12),Z632,Z632⟩,⟨(R (R Z1363 u28 28) u155 155),Z5548,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2083,Z6764,Z2083,Z2083⟩,⟨(R u126 Z3304 126),Z7605,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z801,(R Z4891 u12 12),Z801,Z801⟩,⟨Z1574,Z5709,Z1574,Z1574⟩,⟨(R u107 Z2434 107),(R Z6893 u74 74),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3545,Z7800,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z851 65),Z4966,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1637,Z5777,Z1637,Z1637⟩,⟨(R (R Z2503 u108 108) u110 110),Z6939,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨Z289,Z4211,Z289,Z289⟩,⟨(R Z1046 u53 53),Z5293,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u107 Z1799 107),Z6206,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2749 117),Z7208,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1213 84),Z5452,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2013 71),(R (R Z6554 u28 28) u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2953 121),Z7454,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4814 u12 12),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1422 84),Z5602,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6801,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R Z7694 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z892 84),Z5019,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1674 1),Z5844,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2560,(R Z6992 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z310 7),Z4295,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1088,Z5342,Z1088,Z1088⟩,⟨(R (R Z1844 u52 52) u164 164),Z6306,(R (R Z1844 u52 52) u164 164),(R (R Z1844 u52 52) u164 164)⟩,⟨(R u126 Z2815 126),(R Z7283 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4643,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u57 Z1242 57),Z5486,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2047,Z6686,Z2047,Z2047⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7508 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4836 u12 12),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1439,Z5636,Z1439,Z1439⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6843 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3420,(R Z7738 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,(R Z4002 u12 12),Z88,Z88⟩,⟨(R Z940 u20 20),Z5201,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1723,Z5994,Z1723,Z1723⟩,⟨(R u116 Z2642 116),Z7030,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z334,Z4371,Z334,Z334⟩,⟨(R u7 Z1132 7),Z5377,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 (R u101 Z1909 101) 117),Z6382,(R u117 (R u101 Z1909 101) 117),(R u117 (R u101 Z1909 101) 117)⟩,⟨(R Z2876 u127 127),Z7340,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4739 u12 12),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5518,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2071,(R Z6741 u74 74),Z2071,Z2071⟩,⟨(R u126 Z3200 126),(R Z7568 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4863 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5684,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u101 Z2332 101),(R Z6878 u108 108),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3475,Z7771,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4067,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5252,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1758,(R Z6086 u108 108),Z1758,Z1758⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z7128 u28 28) u74 74),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4441,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1172 71),Z5421,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u101 Z1960 101),Z6462,(R u101 Z1960 101),(R u101 Z1960 101)⟩,⟨(R u116 Z2916 116),(R Z7413 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z646 u69 69),(R Z4792 u12 12),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1372,Z5564,Z1372,Z1372⟩,⟨(R u57 Z2100 57),Z6770,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,(R Z7623 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z805,Z4921,Z805,Z805⟩,⟨Z1584,Z5730,Z1584,Z1584⟩,⟨Z2454,(R Z6898 u74 74),Z2454,Z2454⟩,⟨Z3550,(R Z7823 u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z4984,Z859,Z859⟩,⟨Z1642,Z5817,Z1642,Z1642⟩,⟨(R u57 Z2509 57),Z6964,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z293,Z4231,Z293,Z293⟩,⟨(R u117 Z1053 117),Z5305,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1818,Z6238,Z1818,Z1818⟩,⟨(R u117 (R u101 Z2757 101) 117),(R Z7223 u108 108),(R u117 (R u101 Z2757 101) 117),(R u117 (R u101 Z2757 101) 117)⟩⟩,⟨⟨Z450,Z4543,Z450,Z450⟩,⟨(R u84 Z1220 84),Z5459,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2021 71),Z6574,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z7461,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4819 u12 12),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1426,Z5611,Z1426,Z1426⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z6811,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨Z3378,(R Z7701 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3895 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),Z5034,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1694 65),Z5855,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6998 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z317 7),Z4307,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5350,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1850 116),Z6322,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u63 Z2830 63),Z7299,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u107 Z529 107),Z4663,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u121 Z1265 121),Z5492,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2053,Z6715,Z2053,Z2053⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7523 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4843 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1461,Z5644,Z1461,Z1461⟩,⟨Z2253,Z6851,Z2253,Z2253⟩,⟨Z3427,(R (R Z7744 u28 28) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4018 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z944 84),Z5212,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1734,(R Z6014 u108 108),Z1734,Z1734⟩,⟨(R u116 Z2646 116),(R Z7061 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4402,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),Z5392,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1924,Z6402,Z1924,Z1924⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7350,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z620,(R Z4748 u12 12),Z620,Z620⟩,⟨(R Z1336 u94 94),Z5526,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2075,(R Z6747 u74 74),Z2075,Z2075⟩,⟨(R u63 Z3231 63),(R Z7589 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z791,(R Z4877 u12 12),Z791,Z791⟩,⟨(R u63 Z1557 63),Z5690,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6885 u74 74),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3501,(R Z7778 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z189,Z4091,Z189,Z189⟩,⟨(R u84 Z1008 84),Z5266,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1762,(R Z6114 u74 74),Z1762,Z1762⟩,⟨(R u116 Z2703 116),(R (R Z7134 u28 28) u74 74),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4451,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1184,Z5431,Z1184,Z1184⟩,⟨Z1969,Z6482,Z1969,Z1969⟩,⟨Z2924,Z7425,Z2924,Z2924⟩⟩,⟨⟨Z652,(R Z4797 u12 12),Z652,Z652⟩,⟨Z1378,Z5575,Z1378,Z1378⟩,⟨(R u121 Z2117 121),(R Z6775 u108 108),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3322,(R Z7647 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z809,Z4931,Z809,Z809⟩,⟨Z1600,Z5745,Z1600,Z1600⟩,⟨Z2472,Z6917,Z2472,Z2472⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),Z4947,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1605 u127 127),Z5766,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6924,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z267,Z4114,Z267,Z267⟩,⟨(R u84 Z1013 84),Z5274,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1787 u43 43),(R Z6138 u74 74),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z7154 u74 74) u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u1 Z395 1),Z4471,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1203 u20 20),Z5440,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1987 7),Z6506,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2945 57),(R Z7440 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4805 u12 12),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1388,Z5591,Z1388,Z1388⟩,⟨(R u121 Z2128 121),Z6784,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3328,(R Z7663 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3752,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z4996,Z882,Z882⟩,⟨(R Z1654 u94 94),Z5825,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2541 121),Z6974,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4259,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u117 Z1064 117),Z5320,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1825,Z6262,Z1825,Z1825⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7252 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4578,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1225 84),Z5468,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2035,(R Z6614 u108 108),Z2035,Z2035⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7479 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4826 u12 12),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1431 84),Z5626,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u107 Z2230 107),Z6831,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3386,(R Z7714 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3982 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z5042,Z907,Z907⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5962,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2611,Z7009,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z327 71),Z4342,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1114,Z5358,Z1114,Z1114⟩,⟨(R u116 Z1860 116),Z6350,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2848 u53 53),Z7320,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z578,Z4686,Z578,Z578⟩,⟨(R u121 Z1276 121),Z5501,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,Z6724,Z2061,Z2061⟩,⟨Z3071,(R Z7530 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z761,(R Z4852 u12 12),Z761,Z761⟩,⟨Z1484,Z5665,Z1484,Z1484⟩,⟨(R (R Z2266 u12 12) u43 43),Z6858,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3445,(R Z7753 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z141,(R Z4031 u12 12),Z141,Z141⟩,⟨(R u84 Z952 84),Z5237,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1746,Z6050,Z1746,Z1746⟩,⟨Z2658,(R Z7077 u74 74),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),Z4421,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z5400,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),Z6422,(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u37 37) u46 46) u54 54) u166 166)⟩,⟨Z2908,Z7372,Z2908,Z2908⟩⟩,⟨⟨Z628,(R Z4777 u12 12),Z628,Z628⟩,⟨Z1358,Z5544,Z1358,Z1358⟩,⟨Z2080,Z6759,Z2080,Z2080⟩,⟨(R u126 Z3301 126),(R Z7596 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z798,(R Z4886 u12 12),Z798,Z798⟩,⟨(R u63 Z1563 63),Z5699,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u107 Z2428 107),(R Z6890 u74 74),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3519,(R Z7793 u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4956,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5772,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2500,Z6929,Z2500,Z2500⟩⟩,⟨⟨Z285,Z4199,Z285,Z285⟩,⟨(R u84 Z1017 84),Z5287,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1791 u43 43),Z6178,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R (R Z7167 u74 74) u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4495,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1209 84),Z5448,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u101 (R u71 Z2007 71) 101),(R Z6538 u28 28),(R u101 (R u71 Z2007 71) 101),(R u101 (R u71 Z2007 71) 101)⟩,⟨(R u121 Z2949 121),(R Z7448 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z680,(R Z4810 u12 12),Z680,Z680⟩,⟨Z1392,Z5596,Z1392,Z1392⟩,⟨Z2145,Z6793,Z2145,Z2145⟩,⟨Z3355,(R Z7690 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3818,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z887 u20 20),Z5015,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1659,Z5838,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6985,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4275,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1077,Z5333,Z1077,Z1077⟩,⟨Z1833,Z6290,Z1833,Z1833⟩,⟨(R u126 Z2809 126),Z7273,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4623,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1232,Z5482,Z1232,Z1232⟩,⟨Z2042,(R Z6638 u108 108),Z2042,Z2042⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7491 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4832 u12 12),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1436,Z5632,Z1436,Z1436⟩,⟨(R u107 Z2235 107),(R Z6839 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3413,(R Z7734 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3995 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,Z5195,Z917,Z917⟩,⟨Z1715,Z5978,Z1715,Z1715⟩,⟨(R (R Z2634 u52 52) u179 179),Z7019,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z331 71),Z4359,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),Z5370,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u101 Z1902 101),Z6366,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2858,Z7335,Z2858,Z2858⟩⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4703,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,⟨Z1282,Z5513,Z1282,Z1282⟩,⟨Z2068,(R Z6734 u74 74),Z2068,Z2068⟩,⟨(R u116 Z3102 116),Z7547,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4860 u12 12),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5670,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6865 u108 108),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3470,(R (R Z7763 u28 28) u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4042 u12 12),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5247,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1755,Z6070,Z1755,Z1755⟩,⟨(R u116 Z2695 116),(R Z7088 u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4431,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),Z5410,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u101 Z1954 101),Z6446,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2912,Z7389,Z2912,Z2912⟩⟩,⟨⟨Z635,(R Z4786 u12 12),Z635,Z635⟩,⟨(R (R Z1364 u28 28) u155 155),Z5549,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2089 57),Z6765,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3305 126),(R Z7608 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z802,(R Z4892 u12 12),Z802,Z802⟩,⟨Z1580,Z5712,Z1580,Z1580⟩,⟨(R u107 Z2438 107),(R Z6894 u74 74),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3546,(R Z7808 u108 108),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3692,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z853 65),Z4971,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1638,Z5780,Z1638,Z1638⟩,⟨(R Z2504 u110 110),Z6945,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨Z290,Z4215,Z290,Z290⟩,⟨(R Z1047 u53 53),Z5295,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u107 Z1805 107),Z6214,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 (R u101 Z2751 101) 117),(R Z7211 u108 108),(R u117 (R u101 Z2751 101) 117),(R u117 (R u101 Z2751 101) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4527,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1215 84),Z5454,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u101 (R u71 Z2016 71) 101),(R Z6558 u28 28),(R u101 (R u71 Z2016 71) 101),(R u101 (R u71 Z2016 71) 101)⟩,⟨(R u121 Z2955 121),Z7456,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R Z4815 u12 12),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1423,Z5605,Z1423,Z1423⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6802 u108 108),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3373,(R Z7696 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z894 84),Z5029,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1675 1),Z5845,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2570,(R Z6994 u28 28),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z314 7),Z4303,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5344,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1845,(R Z6310 u28 28),Z1845,Z1845⟩,⟨(R u126 Z2816 126),(R Z7287 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u107 Z523 107),Z4651,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u57 Z1244 57),Z5488,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2048,(R Z6690 u108 108),Z2048,Z2048⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7515,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z740 71),(R Z4838 u12 12),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1440 84),Z5638,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R u107 Z2239 107) u108 108),(R (R Z6844 u28 28) u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3422,(R Z7740 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4006 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z941 u20 20),Z5206,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1724,Z5998,Z1724,Z1724⟩,⟨(R u116 Z2643 116),(R Z7033 u108 108),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4379,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5379,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 (R u101 Z1911 101) 117),(R Z6386 u108 108),(R u117 (R u101 Z1911 101) 117),(R u117 (R u101 Z1911 101) 117)⟩,⟨Z2878,(R Z7343 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R (R Z598 u74 74) u108 108),(R Z4741 u12 12),(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5519,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2072,(R Z6743 u74 74),Z2072,Z2072⟩,⟨(R u126 Z3201 126),(R Z7578 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z787,(R Z4865 u12 12),Z787,Z787⟩,⟨(R Z1499 u125 125),Z5685,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,(R Z6880 u108 108),Z2334,Z2334⟩,⟨Z3489,(R Z7772 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z185,Z4071,Z185,Z185⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5253,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1759,Z6098,Z1759,Z1759⟩,⟨(R u116 Z2700 116),(R (R Z7129 u28 28) u74 74),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4443,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1174 71),Z5424,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1962,Z6466,Z1962,Z1962⟩,⟨Z2920,Z7416,Z2920,Z2920⟩⟩,⟨⟨(R Z647 u69 69),(R Z4793 u12 12),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1373,Z5566,Z1373,Z1373⟩,⟨(R u57 Z2102 57),Z6771,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3318,Z7636,Z3318,Z3318⟩⟩,⟨⟨Z806,Z4926,Z806,Z806⟩,⟨Z1585,Z5736,Z1585,Z1585⟩,⟨Z2459,(R Z6900 u74 74),Z2459,Z2459⟩,⟨Z3551,(R Z7827 u108 108),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z4988,Z864,Z864⟩,⟨Z1649,Z5818,Z1649,Z1649⟩,⟨(R u57 Z2515 57),(R Z6967 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R Z294 u69 69),Z4235,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u117 Z1056 117),Z5310,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1819,Z6242,Z1819,Z1819⟩,⟨(R u117 Z2758 117),Z7241,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z457,Z4545,Z457,Z457⟩,⟨(R u84 Z1221 84),Z5462,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2022 71),Z6582,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z7463,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4820 u12 12),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1427,Z5612,Z1427,Z1427⟩,⟨(R (R Z2187 u74 74) u110 110),Z6813,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3380,Z7705,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3915,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),Z5036,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1695 65),Z5860,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7000 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z319 71),Z4315,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5352,Z1103,Z1103⟩,⟨Z1851,Z6330,Z1851,Z1851⟩,⟨Z2832,Z7300,Z2832,Z2832⟩⟩,⟨⟨(R u107 Z535 107),Z4666,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1268 121),Z5494,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2054,Z6716,Z2054,Z2054⟩,⟨(R u121 Z3048 121),(R Z7524 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4844 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5645,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2254,(R Z6852 u108 108),Z2254,Z2254⟩,⟨Z3428,(R Z7745 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4022 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),Z5214,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1735,Z6026,Z1735,Z1735⟩,⟨(R u116 Z2647 116),(R Z7063 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4403,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),Z5394,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,Z6406,Z1937,Z1937⟩,⟨(R (R (R Z2901 u52 52) u54 54) u184 184),(R Z7355 u28 28),(R (R (R Z2901 u52 52) u54 54) u184 184),(R (R (R Z2901 u52 52) u54 54) u184 184)⟩⟩,⟨⟨Z621,(R Z4749 u12 12),Z621,Z621⟩,⟨(R (R Z1337 u74 74) u94 94),Z5527,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2076,Z6750,Z2076,Z2076⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7590 u28 28),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z794,(R Z4880 u12 12),Z794,Z794⟩,⟨Z1558,Z5691,Z1558,Z1558⟩,⟨Z2401,(R Z6886 u74 74),Z2401,Z2401⟩,⟨Z3503,(R Z7787 u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4098,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5269,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1763,(R Z6118 u74 74),Z1763,Z1763⟩,⟨(R u116 Z2704 116),(R (R Z7136 u28 28) u74 74),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z386,Z4458,Z386,Z386⟩,⟨Z1191,Z5433,Z1191,Z1191⟩,⟨(R Z1976 u110 110),Z6490,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2928,Z7427,Z2928,Z2928⟩⟩,⟨⟨Z653,(R Z4799 u12 12),Z653,Z653⟩,⟨Z1379,Z5579,Z1379,Z1379⟩,⟨(R u121 Z2119 121),Z6776,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R (R Z7648 u28 28) u108 108),Z3323,Z3323⟩⟩,⟨⟨Z810,Z4932,Z810,Z810⟩,⟨(R Z1601 u127 127),Z5750,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6919,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4950,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1606,Z5768,Z1606,Z1606⟩,⟨Z2488,Z6925,Z2488,Z2488⟩⟩,⟨⟨Z268,Z4115,Z268,Z268⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5275,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1788,(R Z6142 u74 74),Z1788,Z1788⟩,⟨(R u116 Z2709 116),(R Z7155 u74 74),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u1 Z396 1),Z4485,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1205 u20 20),Z5441,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1995 7),Z6514,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2946 57),(R Z7444 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4806 u12 12),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1389,Z5592,Z1389,Z1389⟩,⟨Z2136,Z6785,Z2136,Z2136⟩,⟨Z3351,Z7668,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3753,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z884,Z4997,Z884,Z884⟩,⟨(R Z1655 u94 94),Z5826,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2542 121),(R Z6978 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4263,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u117 Z1067 117),Z5325,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1827,Z6266,Z1827,Z1827⟩,⟨(R u126 (R u117 Z2803 117) 126),(R (R Z7253 u28 28) u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4581,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1226 84),Z5470,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2036,Z6618,Z2036,Z2036⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7482,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4828 u12 12),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1432,Z5627,Z1432,Z1432⟩,⟨(R u107 Z2232 107),Z6832,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3388,(R Z7723 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3983 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,Z5045,Z908,Z908⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5966,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2613,(R Z7012 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z4343,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),Z5360,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u116 Z1863 116),Z6354,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u117 Z2852 117),(R Z7322 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z580,Z4687,Z580,Z580⟩,⟨(R u121 Z1277 121),Z5506,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2062,(R Z6727 u108 108),Z2062,Z2062⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7531,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z768,(R Z4853 u12 12),Z768,Z768⟩,⟨Z1485,Z5666,Z1485,Z1485⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z6859 u108 108),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3446,(R (R Z7759 u28 28) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4038 u12 12),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z969,Z5239,Z969,Z969⟩,⟨Z1749,Z6058,Z1749,Z1749⟩,⟨Z2665,(R Z7079 u74 74),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),Z4422,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),Z5401,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6430,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2909 116),Z7378,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z629,(R Z4779 u12 12),Z629,Z629⟩,⟨Z1359,Z5545,Z1359,Z1359⟩,⟨Z2081,(R Z6760 u108 108),Z2081,Z2081⟩,⟨(R u126 Z3302 126),Z7597,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z799,(R Z4887 u12 12),Z799,Z799⟩,⟨(R u63 Z1566 63),Z5700,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2429,(R (R Z6891 u28 28) u74 74),Z2429,Z2429⟩,⟨Z3521,Z7798,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3689,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z847 65),Z4958,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5774,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6931,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨Z287,Z4203,Z287,Z287⟩,⟨Z1023,Z5289,Z1023,Z1023⟩,⟨(R u107 Z1793 107),Z6182,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u116 Z2713 116),Z7176,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4502,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1210,Z5449,Z1210,Z1210⟩,⟨(R u71 Z2010 71),(R Z6542 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2951 121),(R (R Z7449 u28 28) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R Z4811 u12 12),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1393,Z5598,Z1393,Z1393⟩,⟨Z2151,Z6797,Z2151,Z2151⟩,⟨Z3357,(R Z7692 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z35,Z35⟩,⟨(R Z890 u20 20),Z5016,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u1 Z1663 1),Z5840,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6988 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4283,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1079,Z5338,Z1079,Z1079⟩,⟨Z1836,Z6294,Z1836,Z1836⟩,⟨(R u126 Z2812 126),(R Z7274 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4631,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1235,Z5483,Z1235,Z1235⟩,⟨Z2044,(R Z6674 u108 108),Z2044,Z2044⟩,⟨(R u57 Z3020 57),(R Z7502 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4833 u12 12),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1437 84),Z5633,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z6840 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3415,(R Z7736 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3997 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z935,Z5196,Z935,Z935⟩,⟨Z1718,Z5986,Z1718,Z1718⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7027 u108 108),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z332 71),Z4362,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),Z5371,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u117 (R u101 Z1903 101) 117),Z6370,(R u117 (R u101 Z1903 101) 117),(R u117 (R u101 Z1903 101) 117)⟩,⟨(R u117 Z2863 117),Z7338,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4722,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨Z1288,Z5514,Z1288,Z1288⟩,⟨Z2069,(R Z6735 u74 74),Z2069,Z2069⟩,⟨(R u116 Z3115 116),(R Z7548 u108 108),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4861 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5681,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),Z6866,(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u37 37) u46 46) u61 61) u173 173)⟩,⟨Z3471,(R (R Z7765 u28 28) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4043 u12 12),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1001 84),Z5248,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1756,Z6074,Z1756,Z1756⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z7097 u28 28) u74 74),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4437,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),Z5415,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u101 Z1956 101),(R Z6454 u28 28),(R u101 Z1956 101),(R u101 Z1956 101)⟩,⟨Z2913,Z7396,Z2913,Z2913⟩⟩,⟨⟨Z641,(R Z4787 u12 12),Z641,Z641⟩,⟨Z1368,Z5560,Z1368,Z1368⟩,⟨(R u57 Z2091 57),Z6766,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3306 126),Z7613,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z803,(R Z4896 u12 12),Z803,Z803⟩,⟨Z1581,Z5715,Z1581,Z1581⟩,⟨(R u107 Z2440 107),(R Z6896 u74 74),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3547,Z7809,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z854 65),Z4977,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1640,Z5781,Z1640,Z1640⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z6955 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨Z291,Z4223,Z291,Z291⟩,⟨(R Z1049 u53 53),Z5296,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u107 Z1808 107),(R Z6218 u108 108),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2752 117),(R Z7217 u28 28),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z436 u74 74),Z4531,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1217,Z5456,Z1217,Z1217⟩,⟨(R u101 (R u71 Z2018 71) 101),(R Z6566 u28 28),(R u101 (R u71 Z2018 71) 101),(R u101 (R u71 Z2018 71) 101)⟩,⟨(R u121 Z2956 121),(R Z7457 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z4816 u12 12),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1424,Z5606,Z1424,Z1424⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6808 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3375,Z7697,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,Z5031,Z897,Z897⟩,⟨(R u65 Z1689 65),Z5850,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6996 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z315 7),Z4305,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5345,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1847 116),Z6314,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 Z2818 126),(R Z7289 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z525,Z4654,Z525,Z525⟩,⟨(R u57 Z1245 57),Z5489,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2049,(R Z6698 u108 108),Z2049,Z2049⟩,⟨(R u57 Z3033 57),(R Z7518 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4839 u12 12),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1443,Z5640,Z1443,Z1443⟩,⟨(R (R u107 Z2240 107) u108 108),Z6848,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3424,(R Z7741 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4010 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),Z5208,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1726,Z6002,Z1726,Z1726⟩,⟨(R u116 Z2644 116),Z7035,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4383,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5380,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 (R u101 Z1914 101) 117),Z6390,(R u117 (R u101 Z1914 101) 117),(R u117 (R u101 Z1914 101) 117)⟩,⟨Z2888,Z7346,Z2888,Z2888⟩⟩,⟨⟨Z599,(R Z4745 u12 12),Z599,Z599⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5522,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2073,(R (R Z6744 u74 74) u108 108),Z2073,Z2073⟩,⟨(R u126 Z3204 126),Z7581,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z788,(R Z4866 u12 12),Z788,Z788⟩,⟨Z1553,Z5687,Z1553,Z1553⟩,⟨(R u101 Z2336 101),Z6882,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3498,Z7775,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4075,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5255,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1760,(R Z6102 u74 74),Z1760,Z1760⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7130 u28 28) u74 74),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4447,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),Z5425,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1963,Z6474,Z1963,Z1963⟩,⟨(R u116 Z2921 116),Z7418,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z649 u69 69),(R Z4794 u12 12),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1374,Z5567,Z1374,Z1374⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6772,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3319,(R Z7639 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z807,Z4927,Z807,Z807⟩,⟨Z1590,Z5738,Z1590,Z1590⟩,⟨Z2461,Z6910,Z2461,Z2461⟩,⟨Z3611,(R Z7843 u108 108),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z869,Z4989,Z869,Z869⟩,⟨Z1651,Z5820,Z1651,Z1651⟩,⟨(R u57 Z2516 57),Z6968,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R Z295 u69 69),Z4243,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u117 Z1058 117),Z5315,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1820,Z6246,Z1820,Z1820⟩,⟨(R u117 (R u101 Z2761 101) 117),(R Z7244 u108 108),(R u117 (R u101 Z2761 101) 117),(R u117 (R u101 Z2761 101) 117)⟩⟩,⟨⟨Z459,Z4547,Z459,Z459⟩,⟨Z1222,Z5465,Z1222,Z1222⟩,⟨(R u71 Z2023 71),(R Z6586 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z7464 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4821 u12 12),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1428 84),Z5614,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z6814 u108 108),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨Z3382,Z7707,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),Z5037,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5866,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 Z2589 116),Z7004,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4319,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,Z5353,Z1105,Z1105⟩,⟨(R u116 Z1854 116),(R Z6334 u108 108),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u63 Z2834 63),Z7302,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u107 Z538 107),Z4667,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1270 121),Z5496,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,Z6719,Z2055,Z2055⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7526 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4846 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5650,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2256,Z6853,Z2256,Z2256⟩,⟨Z3430,(R Z7747 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4023 u12 12),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),Z5220,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1736,(R Z6030 u74 74),Z1736,Z1736⟩,⟨(R u116 Z2649 116),(R (R Z7072 u28 28) u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4411,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),Z5395,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R Z6410 u28 28),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u37 37) u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7357 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z624,(R Z4772 u12 12),Z624,Z624⟩,⟨(R (R Z1339 u74 74) u94 94),Z5529,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2077,(R Z6754 u28 28),Z2077,Z2077⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7592 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z795,(R Z4881 u12 12),Z795,Z795⟩,⟨Z1559,Z5693,Z1559,Z1559⟩,⟨(R u63 Z2404 63),(R Z6887 u74 74),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3505,Z7788,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4099,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z5270,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1764,(R Z6126 u74 74),Z1764,Z1764⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7145 u74 74),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z387,Z4459,Z387,Z387⟩,⟨Z1197,Z5435,Z1197,Z1197⟩,⟨Z1977,(R Z6494 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2939 57),(R Z7434 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z654,(R Z4800 u12 12),Z654,Z654⟩,⟨Z1381,Z5584,Z1381,Z1381⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6779,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3325,(R Z7649 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z811,Z4935,Z811,Z811⟩,⟨(R Z1602 u127 127),Z5762,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6920,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36377 ok36377)
