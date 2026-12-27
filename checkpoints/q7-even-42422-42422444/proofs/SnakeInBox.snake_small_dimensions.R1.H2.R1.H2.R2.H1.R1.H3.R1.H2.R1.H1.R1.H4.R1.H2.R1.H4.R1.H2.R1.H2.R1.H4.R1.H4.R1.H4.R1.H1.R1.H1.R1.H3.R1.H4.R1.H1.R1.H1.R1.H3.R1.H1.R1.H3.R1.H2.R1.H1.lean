import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s33414 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774702701744422923) (lf 57349) (lf 57349)) (node (lf 8338730055520019054755) (lf 8264961094718503436332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772278987) (lf 1035937872303784008) (lf 15772278987) (lf 15772278987)) (node (lf 131407411994831) (lf 720650711867850760) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10268844169) (lf 1026920777309929483) (lf 10268844169) (lf 10268844169)) (node (lf 1351106279510458380) (lf 1116991671687921716) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311441748119) (lf 8486511197877514797142) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905708437720) (lf 91269531746326) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1812127763) (lf 136348502523988) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 8633941017687197483062) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868874) (lf 1130525561656688652) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326231) (lf 130853695766576) (lf 3326231) (lf 3326231))) (node (node (lf 119307817394313) (lf 7379517368183718068248) (lf 119307817394313) (lf 119307817394313)) (node (lf 9445602264933595480224) (lf 1035945568885194810) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 125909316706469) (lf 1130500274902138922) (lf 125909316706469) (lf 125909316706469)) (lf 3162443))) (node (node (node (lf 1335429) (lf 1116976279532273688) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 900814489111822380) (lf 15369412773) (lf 15369412773)) (node (lf 15839297676) (lf 8486511190180933402696) (lf 15839297676) (lf 15839297676)) (node (lf 974899) (lf 972852292208869384) (lf 974899) (lf 974899))) (node (node (lf 9887652990688889487364) (lf 125351036928007) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288719399) (lf 9150485879449511854132) (lf 3288719399) (lf 3288719399)) (node (lf 48934106603545) (lf 1080989269525037146) (lf 48934106603545) (lf 48934106603545)) (node (lf 25636552798) (lf 111061009776666) (lf 25636552798) (lf 25636552798))) (node (node (lf 10182981044251920580612) (lf 131956026204250) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499191) (lf 1116992771199762486) (lf 1499191) (lf 1499191)) (node (lf 123710025195735) (lf 1130500273559961622) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260711) (lf 15972810822) (lf 3260711) (lf 3260711))) (node (node (lf 10403094669) (lf 8043645190834743672856) (lf 10403094669) (lf 10403094669)) (node (lf 11953868501719538221060) (lf 131956831207482) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 130857387704486) (lf 1130522265537675312) (lf 130857387704486) (lf 130857387704486)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 900818890580885556) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 9150548925446248644652) (lf 11879637157) (lf 11879637157)) (node (lf 12396644407632502259728) (lf 1026938369496236116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056371) (lf 118756651761676) (lf 2056371) (lf 2056371))) (node (node (lf 81605370723245044590002182) (lf 1116998269764829248) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 8265123228703135580212) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426767385) (lf 8634112179761805312100) (lf 66526426767385) (lf 66526426767385)) (node (lf 3285391) (lf 104464342712352) (lf 3285391) (lf 3285391))) (node (node (lf 84023517438318590189256710) (lf 1117018061242564708) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 1080989267109118006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288929) (lf 16442933274) (lf 6510288929) (lf 6510288929)) (node (lf 3326257) (lf 1071975471321563224) (lf 3326257) (lf 3326257))) (node (node (lf 6375596055) (lf 1026904284635758616) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 1026926274868314176) (lf 1646665) (lf 1646665)) (node (lf 131407546245347) (lf 16846274670) (lf 131407546245347) (lf 131407546245347)) (lf 3342697))) (node (node (node (lf 13221798021) (lf 1116991672963498036) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1117024660526923820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933397) (lf 1035953265466703956) (lf 5704933397) (lf 5704933397)) (node (lf 7986798679) (lf 111060607123476) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731785) (lf 1117002667811340360) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 1080992565509832756) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867454570648) (lf 1130514566271811592) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3260685) (lf 118758396592166) (lf 3260685) (lf 3260685))) (node (node (lf 18143619768329) (lf 7895981166252251250712) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819284142) (lf 981894675969933370) (lf 12819284142) (lf 12819284142)) (node (lf 7181492323) (lf 137999447359520) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 15101075617) (lf 8486511163792654336024) (lf 15101075617) (lf 15101075617)) (node (lf 5973352521) (lf 8634085138372831739968) (lf 5973352521) (lf 5973352521)) (node (lf 16175177901) (lf 138004682096710) (lf 16175177901) (lf 16175177901)) (lf 3375481)))) (node (node (node (node (lf 548869) (lf 900803493189844999) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 900814488306401324) (lf 55528894341157) (lf 55528894341157)) (node (lf 129206509461699) (lf 8043744296414825070664) (lf 129206509461699) (lf 129206509461699)) (node (lf 1080995317913600174) (lf 12751798280) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1138699) (lf 131953610285110) (lf 1138699) (lf 1138699)) (node (lf 97318390292621) (lf 8265006135112823734324) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976631447) (lf 1080989269256601686) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105595) (lf 10066984982) (lf 2105595) (lf 2105595))) (node (node (lf 14161191059) (lf 1008923970718318603) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 8043681236124437119030) (lf 1482805) (lf 1482805)) (node (lf 794715) (lf 1130500273425743892) (lf 794715) (lf 794715)) (node (lf 3244315) (lf 1556560) (lf 3244315) (lf 3244315))) (node (node (lf 972861642219094152) (lf 900803493190123544) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4765294659) (lf 131956025802810) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 138000118366250) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3342667))) (node (node (node (lf 1335431) (lf 94567328596012) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 8486403088396713525292) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 8486529204579442917448) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 5903633720499123699724) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187981) (lf 16106602507) (lf 1187981) (lf 1187981)) (node (lf 7449468967) (lf 1026919677798547508) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 1080992568059969626) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249018081) (lf 91270202834976) (lf 17249018081) (lf 17249018081))) (node (node (lf 10268876933) (lf 1026943867054456843) (lf 10268876933) (lf 10268876933)) (node (lf 11437512780695877238806) (lf 9150548930943806783542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1008928926708973774) (lf 1130511268676403222) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3195179) (lf 14496235600) (lf 3195179) (lf 3195179))) (node (node (lf 12684894349) (lf 9150449835259330035736) (lf 12684894349) (lf 12684894349)) (node (lf 15369543875) (lf 136355548954682) (lf 15369543875) (lf 15369543875)) (node (lf 8121016421) (lf 16443277380) (lf 8121016421) (lf 8121016421)) (lf 3211615))) (node (node (node (lf 2483200005) (lf 963869282075574283) (lf 2483200005) (lf 2483200005)) (node (lf 96768164659336) (lf 1080983768879808556) (lf 96768164659336) (lf 96768164659336)) (node (lf 5839167571) (lf 1117010363385823316) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 7969669061156398088212) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695889) (lf 963880280480464968) (lf 1695889) (lf 1695889)) (node (lf 1369129474381430800) (lf 9150566944242804670516) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709622509769) (lf 9150639028225121796196) (lf 123709622509769) (lf 123709622509769)) (node (lf 3514795) (lf 91270471270436) (lf 3514795) (lf 3514795))) (node (node (lf 118207768879251) (lf 131956831207435) (lf 118207768879251) (lf 118207768879251)) (node (lf 1414162721943142426) (lf 1080992565644050486) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025179297) (lf 137999044624410) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473717) (lf 118753162035270) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293657) (lf 1116976278525345816) (lf 53330676293657) (lf 53330676293657)) (node (lf 40136939708425) (lf 1116998268757901376) (lf 40136939708425) (lf 40136939708425)) (node (lf 129207851638955) (lf 138003609010270) (lf 129207851638955) (lf 129207851638955)) (lf 3457387))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 188423) (lf 188423)) (node (lf 129204227498147) (lf 8043600170231632674868) (lf 129204227498147) (lf 129204227498147)) (node (lf 5704818709) (lf 131956831207508) (lf 5704818709) (lf 5704818709)) (node (lf 16712130775) (lf 130851816718356) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 117653516222475) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 900819985864540214) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 1130488178260787212) (lf 1794139) (lf 1794139)) (node (lf 3244303) (lf 999890383050244134) (lf 3244303) (lf 3244303))) (node (node (lf 48930482233365) (lf 1080958478769815576) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926222913568) (lf 131954817695802) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 16443015204) (lf 15369789635) (lf 15369789635)) (lf 3522881)) (node (node (lf 1335331) (lf 9150611964845915668504) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 8634103152771341254720) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 138003608223824) (lf 1957999) (lf 1957999)) (lf 3506553)))) (node (node (node (node (lf 548875) (lf 83568521052171) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 1035922479140782124) (lf 12148056227) (lf 12148056227)) (node (lf 15906463941) (lf 8634040106774604464200) (lf 15906463941) (lf 15906463941)) (node (lf 141303419363505) (lf 9127460872) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 614411) (lf 109960223064122) (lf 614411) (lf 614411)) (node (lf 6936768500368374268044) (lf 9150449850652492824628) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9076798002144061571222) (lf 1080992567791534166) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105581) (lf 999903580947988502) (lf 2105581) (lf 2105581))) (node (node (lf 12013756563) (lf 1035945568885194763) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 1080973873946099766) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 134700107087892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 13153910852) (lf 3211553) (lf 3211553))) (node (node (lf 50031738740763) (lf 1008889885857628184) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 1053965465221333050) (lf 13624713411) (lf 13624713411)) (node (lf 6913024039) (lf 1130525563669954602) (lf 6913024039) (lf 6913024039)) (lf 3260753))) (node (node (node (lf 1597579) (lf 131952938418183) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 981879282807242796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731147) (lf 8634112164368642523208) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 5903651734897633214476) (lf 2007251) (lf 2007251))) (node (node (lf 1417357) (lf 900825487650652224) (lf 1417357) (lf 1417357)) (node (lf 16040468655) (lf 1116991671688134708) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 8634103170363527299168) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248821441) (lf 10737991712) (lf 17248821441) (lf 17248821441))) (node (node (lf 810731505810817156) (lf 131956428857440) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 9150566945342316298294) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177982670) (lf 137998776270870) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440941) (lf 130856380121176) (lf 3440941) (lf 3440941))) (node (node (lf 103364831690892) (lf 8265042148516679974936) (lf 103364831690892) (lf 103364831690892)) (node (lf 15369543813) (lf 8265042170506912530496) (lf 15369543813) (lf 15369543813)) (node (lf 197918938923080) (lf 16845979722) (lf 197918938923080) (lf 197918938923080)) (lf 3514795))) (node (node (node (lf 10000343173) (lf 1026919677798285323) (lf 10000343173) (lf 10000343173)) (node (lf 11812520072) (lf 9150593961442522431532) (lf 11812520072) (lf 11812520072)) (node (lf 14698602707) (lf 1053962166686400596) (lf 14698602707) (lf 14698602707)) (node (lf 2023543) (lf 90169885884436) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 1026930672914726923) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 1080987067951611956) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441666201) (lf 1117024664419237990) (lf 119311441666201) (lf 119311441666201)) (node (lf 3211529) (lf 130852890460196) (lf 3211529) (lf 3211529))) (node (node (lf 963853893275631750) (lf 131957099675659) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685058221) (lf 981890277923356730) (lf 12685058221) (lf 12685058221)) (node (lf 123709958062240) (lf 1130534358689366042) (lf 123709958062240) (lf 123709958062240)) (node (lf 3408183) (lf 1071978764487606342) (lf 3408183) (lf 3408183))) (node (node (lf 10625756967207516225552) (lf 1080981568514342936) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973286983) (lf 1080981571198697536) (lf 5973286983) (lf 5973286983)) (node (lf 9224435015574619766954) (lf 138001863278660) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3309935))) (node (node (node (lf 1237127) (lf 100064886947894) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438154) (lf 1080963978207084596) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 52232775720983) (lf 136355548954708) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577650871) (lf 84672461881366) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456909) (lf 123154362794068) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 131953609621558) (lf 3691421747) (lf 3691421747)) (node (lf 6107586587) (lf 1130496974353940492) (lf 6107586587) (lf 6107586587)) (node (lf 3178773) (lf 118758665027626) (lf 3178773) (lf 3178773))) (node (node (lf 88520954929301) (lf 7896017195049270280216) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691323553) (lf 123151745450042) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 1130500274633703462) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 6644097059) (lf 9150638986443679940632) (lf 6644097059) (lf 6644097059)) (node (lf 14497161352) (lf 1080990367291850816) (lf 14497161352) (lf 14497161352)) (node (lf 7449927759) (lf 81372987424776) (lf 7449927759) (lf 7449927759)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904284635267083) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 8412580083304722071596) (lf 12148121765) (lf 12148121765)) (node (lf 15839346884) (lf 8486484168583169130568) (lf 15839346884) (lf 15839346884)) (node (lf 1153054011731837104) (lf 882780298453483528) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1663115) (lf 9328820282) (lf 1663115) (lf 1663115)) (node (lf 8707709974640019669132) (lf 8412616116499787612212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777753) (lf 8634085152666482901082) (lf 1777753) (lf 1777753)) (node (lf 1941693) (lf 7453205266386399789082) (lf 1941693) (lf 1941693))) (node (node (lf 46732801122323) (lf 1008926172627337306) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098981675319574676) (lf 1026920777310175286) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6376087631) (lf 1130491477466808342) (lf 6376087631) (lf 6376087631)) (node (lf 3178789) (lf 13556596806) (lf 3178789) (lf 3178789))) (node (node (lf 119857170497674) (lf 131951596355608) (lf 119857170497674) (lf 119857170497674)) (node (lf 15235375299) (lf 1053967664244621370) (lf 15235375299) (lf 15235375299)) (node (lf 56631493189671) (lf 134701986136112) (lf 56631493189671) (lf 56631493189671)) (lf 3473749))) (node (node (node (lf 7158066364012550996100) (lf 98959939239947) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282355879) (lf 1116987273641623596) (lf 12282355879) (lf 12282355879)) (node (lf 14966972619) (lf 9150639012831959007304) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 720652911562194956) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 1008911878976176192) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 8486466143189543338036) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865689) (lf 9150621011627589025888) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 122056528871456) (lf 3195139) (lf 3195139))) (node (node (lf 47832447000599) (lf 131956697260132) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220161190) (lf 1080987068085829686) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332690018385) (lf 1130491477735243802) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 118760007204934) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 1080973871932833816) (lf 2214846487) (lf 2214846487)) (node (lf 98530627489893313900199942) (lf 9150485886046581620800) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076604459) (lf 16846094424) (lf 61030076604459) (lf 61030076604459)) (lf 3457381))) (node (node (node (lf 11074117765) (lf 1053941278180196404) (lf 11074117765) (lf 11074117765)) (node (lf 58827026571307) (lf 1080990365949673516) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569875) (lf 1035951066443415636) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 96766955749396) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 131954817695751) (lf 1140957193) (lf 1140957193)) (node (lf 12953460909) (lf 9150611980239078457396) (lf 12953460909) (lf 12953460909)) (node (lf 136904298930329) (lf 1130496974085505032) (lf 136904298930329) (lf 136904298930329)) (node (lf 3326217) (lf 107763280150566) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 136355548954635) (lf 1253401) (lf 1253401)) (node (lf 105565935550638) (lf 131954280759354) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859683) (lf 16442982432) (lf 1859683) (lf 1859683)) (lf 3391803)) (node (node (lf 12953329817) (lf 8634058094784834912280) (lf 12953329817) (lf 12953329817)) (node (lf 5436416069) (lf 1080983770221985856) (lf 5436416069) (lf 5436416069)) (node (lf 1941739) (lf 134704670638150) (lf 1941739) (lf 1941739)) (lf 3391859))) (node (node (node (lf 79791760533807327459983364) (lf 1008906381149601846) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 98961684119604) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151174) (lf 8634058128869695373398) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 206716307161176) (lf 855771900197208086) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 792721505079361672) (lf 126450682986507) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3959873587) (lf 8043645207327418089526) (lf 3959873587) (lf 3959873587)) (node (lf 122610245066955) (lf 138001461116940) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 1071961176328224810) (lf 3211543) (lf 3211543))) (node (node (lf 119307817394327) (lf 8633886957998994522136) (lf 119307817394327) (lf 119307817394327)) (node (lf 141300197630113) (lf 16106815546) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876069) (lf 137999849930790) (lf 1876069) (lf 1876069)) (lf 3227975)) (node (node (lf 15235063971) (lf 9150395803058917769260) (lf 15235063971) (lf 15235063971)) (node (lf 12175328513094792527882) (lf 963880277192114248) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192090831) (lf 8191029983444245594120) (lf 132507192090831) (lf 132507192090831)) (lf 3441023))))) (node (node (node (node (node (lf 90117) (lf 83571943882776) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 8412535047308448284716) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 1053952271081701448) (lf 14698504387) (lf 14698504387)) (node (lf 131407411994799) (lf 7969714090555602108424) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13490069641) (lf 1035927978913873974) (lf 13490069641) (lf 13490069641)) (node (lf 1351104630041640972) (lf 7379562419573154644020) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 135804653084887) (lf 8634085150467459645526) (lf 135804653084887) (lf 135804653084887)) (node (lf 140754200461528) (lf 12751912982) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10134659219) (lf 136347495596043) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1080969475899523126) (lf 12282388643) (lf 12282388643)) (node (lf 1126021967331868826) (lf 1130485979774369812) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3490073) (lf 13154893892) (lf 3490073) (lf 3490073))) (node (node (lf 720660063086346376) (lf 8412535036313332006936) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1153027620231053472) (lf 131955757334586) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099008066820260036) (lf 16845717546) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195211))) (node (node (node (lf 1597573) (lf 1116976279800709144) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 7896107278036934131756) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 8634085142770878251080) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 999873890375745544) (lf 811091) (lf 811091))) (node (node (lf 1206988890464952330) (lf 125351036928011) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 7449485359) (lf 963869282075836468) (lf 7449485359) (lf 7449485359)) (node (lf 53332287348809) (lf 9150612001129799385178) (lf 53332287348809) (lf 53332287348809)) (node (lf 25636487262) (lf 118757591285786) (lf 25636487262) (lf 25636487262))) (node (node (lf 10268876947) (lf 1117012562409111563) (lf 10268876947) (lf 10268876947)) (node (lf 1396146124410372118) (lf 8265105215404137693238) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 123710025195727) (lf 16442900502) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309863) (lf 13556645962) (lf 3309863) (lf 3309863))) (node (node (lf 12684845197) (lf 8412580072309605793816) (lf 12684845197) (lf 12684845197)) (node (lf 11953940559313576148996) (lf 1117019159478976570) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135255434215590) (lf 1130525564072607792) (lf 135255434215590) (lf 135255434215590)) (lf 3424599))) (node (node (node (lf 1409392645) (lf 98965106884660) (lf 1409392645) (lf 1409392645)) (node (lf 11208532105) (lf 8265123224305089069100) (lf 11208532105) (lf 11208532105)) (node (lf 1513254010252492816) (lf 1035945568885194836) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1859795) (lf 972854491232124940) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 109956800512007) (lf 1187979) (lf 1187979)) (node (lf 35737416605713) (lf 8412697181293080428596) (lf 35737416605713) (lf 35737416605713)) (node (lf 103972048137830297584173128) (lf 1080990369707769956) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3318163) (lf 87966299504672) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546404981246148614) (lf 1053968763756265483) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 172627285393450) (lf 9150611981338590085174) (lf 172627285393450) (lf 172627285393450)) (node (lf 6510223393) (lf 16845586458) (lf 6510223393) (lf 6510223393)) (node (lf 3375413) (lf 107757508804676) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 1035911484024717336) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 1035933474257272896) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407546245291) (lf 16845881414) (lf 131407546245291) (lf 131407546245291)) (lf 3359083))) (node (node (node (lf 7231862348606289805445) (lf 100059450884107) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267569981440010) (lf 7084369478396991160372) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5973385285) (lf 1053967664244621396) (lf 5973385285) (lf 5973385285)) (node (lf 7986798647) (lf 9932767252) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 1117002666804314123) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 9150639001836842729524) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117012018962432152) (lf 137997836746760) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3326221) (lf 122056931524646) (lf 3326221) (lf 3326221))) (node (node (lf 48930482233367) (lf 8043555118842196099096) (lf 48930482233367) (lf 48930482233367)) (node (lf 1581121) (lf 1008916274136809530) (lf 1581121) (lf 1581121)) (node (lf 7181459523) (lf 1130525562998865952) (lf 7181459523) (lf 7181459523)) (lf 3375425)) (node (node (lf 123708011454617) (lf 1080987066072563736) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933703852041) (lf 1080987068756918336) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941733) (lf 138002265931850) (lf 1941733) (lf 1941733)) (lf 3408249)))) (node (node (node (node (lf 548871) (lf 900803497418096664) (lf 548871) (lf 548871)) (node (lf 55528894275589) (lf 94563637608492) (lf 55528894275589) (lf 55528894275589)) (node (lf 129207314800843) (lf 8265105225299742343240) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080995317645164718) (lf 107761266884616) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 106507) (lf 1116992772206690358) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 8412580087702768582708) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653068439) (lf 9150611998930776129622) (lf 135804653068439) (lf 135804653068439)) (node (lf 2056429) (lf 118757322850326) (lf 2056429) (lf 2056429))) (node (node (lf 10403111059) (lf 1008923973604081750) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 8265042165009354391606) (lf 29140480991253) (lf 29140480991253)) (node (lf 745557) (lf 16442884116) (lf 745557) (lf 745557)) (node (lf 3277083) (lf 14497071192) (lf 3277083) (lf 3277083))) (node (node (lf 972865490711134344) (lf 83568521330712) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 5033730115) (lf 1117012562409111610) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820014244) (lf 1130514568553513002) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178833))) (node (node (node (lf 1597575) (lf 981879282806915079) (lf 1597575) (lf 1597575)) (node (lf 56628540203047) (lf 1080973873275011116) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 8634103157169387765832) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 855766401967898636) (lf 2023669) (lf 2023669))) (node (node (lf 11611021453) (lf 136348502523962) (lf 11611021453) (lf 11611021453)) (node (lf 11879702699) (lf 1035926877187506228) (lf 11879702699) (lf 11879702699)) (node (lf 48934106505241) (lf 9150639022727563657306) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249018049) (lf 855777398426517536) (lf 17249018049) (lf 17249018049))) (node (node (lf 12147957909) (lf 1035951066443415559) (lf 12147957909) (lf 12147957909)) (node (lf 1396180759362191382) (lf 8265123229802647207990) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 123160269373654) (lf 134700241305622) (lf 123160269373654) (lf 123160269373654)) (node (lf 3260715) (lf 14898937936) (lf 3260715) (lf 3260715))) (node (node (lf 12684796045) (lf 900803493995544600) (lf 12684796045) (lf 12684796045)) (node (lf 15369576645) (lf 900825484228100160) (lf 15369576645) (lf 15369576645)) (node (lf 6913040457) (lf 2007110) (lf 6913040457) (lf 6913040457)) (lf 3244383))) (node (node (node (lf 4630683653) (lf 981883680853491723) (lf 4630683653) (lf 4630683653)) (node (lf 11812520100) (lf 9150566939844758159404) (lf 11812520100) (lf 11812520100)) (node (lf 5704933443) (lf 1008926169741606996) (lf 5704933443) (lf 5704933443)) (node (lf 2040053) (lf 84672327663636) (lf 2040053) (lf 2040053))) (node (node (lf 1433739) (lf 981894678989979720) (lf 1433739) (lf 1433739)) (node (lf 1369129474381414416) (lf 8412724202890844700724) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 136904298930391) (lf 1117024664285020260) (lf 136904298930391) (lf 136904298930391)) (node (lf 3547567) (lf 12752027684) (lf 3547567) (lf 3547567))) (node (node (lf 118209782161559) (lf 1117019160485757030) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559221) (lf 1117024661198012470) (lf 12953559221) (lf 12953559221)) (node (lf 141302345490593) (lf 1130514567479771162) (lf 141302345490593) (lf 141302345490593)) (node (lf 3506485) (lf 122052099571782) (lf 3506485) (lf 3506485))) (node (node (lf 10625612834976808763408) (lf 8043744270026546003992) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 48933703852103) (lf 8043744292016778559552) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444023324234498250) (lf 134706147868782) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3539307))) (node (node (node (lf 319495) (lf 900819990092513334) (lf 319495) (lf 319495)) (node (lf 129204361715875) (lf 8264961099116549947444) (lf 129204361715875) (lf 129204361715875)) (node (lf 12544182333624451366932) (lf 1117019159478976596) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16712130743) (lf 104463537324052) (lf 16712130743) (lf 16712130743))) (node (node (lf 5436219409) (lf 117657073008724) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 100061195747382) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376087635) (lf 1130491476795719692) (lf 6376087635) (lf 6376087635)) (node (lf 3260687) (lf 8191327237512327004198) (lf 3260687) (lf 3260687))) (node (node (lf 48929945329673) (lf 9150359763266782461976) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926222913568) (lf 1117002666804314170) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789603) (lf 16845668388) (lf 15369789603) (lf 15369789603)) (lf 3547567)) (node (node (lf 2617548835) (lf 1080990364607496216) (lf 2617548835) (lf 2617548835)) (node (lf 14497161412) (lf 1080989267780206656) (lf 14497161412) (lf 14497161412)) (node (lf 7449960551) (lf 138004682096720) (lf 7449960551) (lf 7449960551)) (lf 3539321)))) (node (node (node (node (lf 286739) (lf 963853892201398296) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 1116987273641410604) (lf 15369281699) (lf 15369281699)) (node (lf 13624713357) (lf 1080981571735568456) (lf 13624713357) (lf 13624713357)) (node (lf 140753663541484) (lf 118756383326216) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1155211) (lf 109955995090955) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486564) (lf 900818887158333492) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1108004270019068054) (lf 1117024663345496150) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105533) (lf 8781650060673777647638) (lf 2105533) (lf 2105533))) (node (node (lf 14161240211) (lf 131955757334535) (lf 14161240211) (lf 14161240211)) (node (lf 169328347742228) (lf 9150485880549023481910) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338139) (lf 137998642053140) (lf 6510338139) (lf 6510338139)) (node (lf 3244321) (lf 13153992772) (lf 3244321) (lf 3244321))) (node (node (lf 50031738707987) (lf 1026904284635545624) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 131956428505146) (lf 14161584323) (lf 14161584323)) (node (lf 7449927751) (lf 16443113520) (lf 7449927751) (lf 7449927751)) (lf 3342673))) (node (node (node (lf 1335443) (lf 1116987273641295883) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1008900880974118956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 1080990367828721736) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 6272613637970259607564) (lf 2007219) (lf 2007219))) (node (node (lf 139271) (lf 105562176651328) (lf 139271) (lf 139271)) (node (lf 11745452199) (lf 8043744285419708792884) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 1080989269927690336) (lf 53332287332377) (lf 53332287332377)) (node (lf 1157561459784024256) (lf 111061412429856) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1237015) (lf 1117015861950873696) (lf 1237015) (lf 1237015)) (node (lf 135802505322663) (lf 8412724203990356328502) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 1103500666028621846) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 130856782774366) (lf 3457325) (lf 3457325))) (node (node (lf 103364428988556) (lf 8412616101106624823320) (lf 103364428988556) (lf 103364428988556)) (node (lf 1026930679425286276) (lf 8412616123096857378880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 197920146899016) (lf 2007120) (lf 197920146899016) (lf 197920146899016)) (lf 3375461))) (node (node (node (lf 11074084997) (lf 1035926877187244043) (lf 11074084997) (lf 11074084997)) (node (lf 11812503688) (lf 8486529189186280128556) (lf 11812503688) (lf 11812503688)) (node (lf 14430134467) (lf 131956025802836) (lf 14430134467) (lf 14430134467)) (node (lf 991351) (lf 91269397528596) (lf 991351) (lf 991351))) (node (node (lf 1695919) (lf 1035937872303685639) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 9150593965840568942644) (lf 12953460911) (lf 12953460911)) (node (lf 136903762043033) (lf 1117024664687673450) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227913) (lf 93469628776486) (lf 3227913) (lf 3227913))) (node (node (lf 7896026202252887867526) (lf 1117021358502264843) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548469) (lf 1008911876090232890) (lf 1548469) (lf 1548469)) (node (lf 1153045214564909216) (lf 1130494776672829472) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424567) (lf 8191327257303536304202) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919787536) (lf 9150548914451132366872) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 48933166964745) (lf 8265123235300205346880) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444022773874507946) (lf 138002265882694) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3342703))) (node (node (node (lf 1368199) (lf 963870384875814966) (lf 1368199) (lf 1368199)) (node (lf 1053936882281627786) (lf 9150404814656219037748) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 48934106488855) (lf 8265123247394833252438) (lf 48934106488855) (lf 48934106488855)) (node (lf 1117028512710705334) (lf 855768601662275606) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805715081) (lf 123154631229524) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 1116992771199549494) (lf 3959857203) (lf 3959857203)) (node (lf 6107521051) (lf 1130500272888872972) (lf 6107521051) (lf 6107521051)) (node (lf 3195157) (lf 130853293113386) (lf 3195157) (lf 3195157))) (node (node (lf 84122774184073) (lf 8264952076524132401176) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197744817) (lf 125351037141050) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772442819) (lf 16443031590) (lf 15772442819) (lf 15772442819)) (lf 3342661)) (node (node (lf 11208532131) (lf 1117024659184746520) (lf 11208532131) (lf 11208532131)) (node (lf 118760746287240) (lf 9150620994035402981440) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449927727) (lf 7969660047360073564168) (lf 7449927727) (lf 7449927727)) (lf 3359103)))) (node (node (node (node (lf 1106053) (lf 1035911486239457304) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 8486367059599694495788) (lf 11611185285) (lf 11611185285)) (node (lf 13557596300) (lf 1080983770758856776) (lf 13557596300) (lf 13557596300)) (node (lf 140753663541424) (lf 882780299124572168) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1155085) (lf 117656804573242) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 8486403092794760036404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348821) (lf 1080987070501748826) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153058959936815292) (lf 91269800181786) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 46732801155093) (lf 1026940568519524359) (lf 46732801155093) (lf 46732801155093)) (node (lf 1098977826827436180) (lf 1035927976699134006) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376054863) (lf 1130494776001740822) (lf 6376054863) (lf 6376054863)) (node (lf 3162407) (lf 655430) (lf 3162407) (lf 3162407))) (node (node (lf 10805797013) (lf 1116976278525132824) (lf 10805797013) (lf 10805797013)) (node (lf 1017928978064244931) (lf 131956696973370) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61029808136231) (lf 138000521019440) (lf 61029808136231) (lf 61029808136231)) (lf 3490133))) (node (node (node (lf 872488965) (lf 98965375107124) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 8043744281021662281772) (lf 15503581351) (lf 15503581351)) (node (lf 16040714443) (lf 1117024662405972040) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 8781370831999322030092) (lf 2023603) (lf 2023603))) (node (node (lf 385035) (lf 1026926274868150283) (lf 385035) (lf 385035)) (node (lf 16040452263) (lf 8634040095779488186420) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 1080992568462622816) (lf 66526963769417) (lf 66526963769417)) (node (lf 3219847) (lf 130852622024736) (lf 3219847) (lf 3219847))) (node (node (lf 47832446984211) (lf 131956696973323) (lf 47832446984211) (lf 47832446984211)) (node (lf 1107989974220161174) (lf 9150593966940080570422) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690018337) (lf 1130494776270176282) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244337) (lf 972888582937837642) (lf 3244337) (lf 3244337))) (node (node (lf 6375612447) (lf 9150485864056349065240) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 963875879145603136) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1630363545429098570) (lf 16443490398) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3539301))) (node (node (node (lf 13221601413) (lf 131953475354635) (lf 13221601413) (lf 13221601413)) (node (lf 58826892337187) (lf 9150620983040286703660) (lf 58826892337187) (lf 58826892337187)) (node (lf 981902380672499858) (lf 1053965465221333076) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974951) (lf 12751896596) (lf 974951) (lf 974951))) (node (node (lf 2214731789) (lf 131954818211912) (lf 2214731789) (lf 2214731789)) (node (lf 11879686289) (lf 8634112153373526245428) (lf 11879686289) (lf 11879686289)) (node (lf 136903761928345) (lf 16442785800) (lf 136903761928345) (lf 136903761928345)) (node (lf 3178765) (lf 11140644902) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768341) (lf 774702702684110872) (lf 18143619768341) (lf 18143619768341)) (node (lf 12886466742) (lf 1116998268757737530) (lf 12886466742) (lf 12886466742)) (node (lf 6913040483) (lf 16845635616) (lf 6913040483) (lf 6913040483)) (lf 3440955)) (node (node (lf 15100813465) (lf 1080983767537631256) (lf 15100813465) (lf 15100813465)) (node (lf 44535120437257) (lf 9150566950839874437184) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 134705073340486) (lf 15906726061) (lf 15906726061)) (lf 3424627))) (node (node (node (lf 9740205138888510980100) (lf 1008906378532012043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 1008905279020417076) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151126) (lf 1080983771698380886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284696) (lf 7453205264187376533526) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1204243) (lf 16106815495) (lf 1204243) (lf 1204243)) (node (lf 3959840787) (lf 8265006136212335362102) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066907) (lf 137998105100300) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 8191327239711350259754) (lf 3227927) (lf 3227927))) (node (node (lf 119307280507017) (lf 1080962876816392216) (lf 119307280507017) (lf 119307280507017)) (node (lf 869299194305052832) (lf 136347495596090) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 6778806309) (lf 1130514568285077542) (lf 6778806309) (lf 6778806309)) (lf 3260743)) (node (node (lf 11476983971) (lf 7379517379178834346028) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 981894675970031688) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090799) (lf 6125039683181291503624) (lf 132507192090799) (lf 132507192090799)) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 83566776221707) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 1080963977670213676) (lf 55528894275619) (lf 55528894275619)) (node (lf 15772246211) (lf 131954817794120) (lf 15772246211) (lf 15772246211)) (node (lf 1080995317913796814) (lf 8191075019440519381000) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13490135177) (lf 131953610252342) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510409228) (lf 864790090139303988) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 122610110881943) (lf 1080987070233313366) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056427) (lf 10066903062) (lf 2056427) (lf 2056427))) (node (node (lf 10403094675) (lf 981902375571374166) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 900819986669961270) (lf 12282388627) (lf 12282388627)) (node (lf 1126021967331803290) (lf 1130491477332590612) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162395) (lf 1556550) (lf 3162395) (lf 3162395))) (node (node (lf 7969714099905612644488) (lf 1080963976328036376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1153027620096835744) (lf 1008926169741606970) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1099008066820260004) (lf 138001461362730) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3260747))) (node (node (node (lf 1138823) (lf 810742500255236140) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 8265042159511796252716) (lf 125906229436549) (lf 125906229436549)) (node (lf 5436465227) (lf 1080987069293789256) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 972852292208951304) (lf 811059) (lf 811059))) (node (node (lf 1206988890263601156) (lf 126450682773515) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 3154468903) (lf 981883680853753908) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769431) (lf 1080990369036681306) (lf 66526963769431) (lf 66526963769431)) (node (lf 210014640652382) (lf 999903581216423962) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 99516071190675) (lf 1026943867054456839) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396180759362289702) (lf 8486466144289054965814) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 123710025162959) (lf 16845553686) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326247) (lf 118760812511306) (lf 3326247) (lf 3326247))) (node (node (lf 10805747853) (lf 8486367048604578218008) (lf 10805747853) (lf 10805747853)) (node (lf 13490495683) (lf 131957099675706) (lf 13490495683) (lf 13490495683)) (node (lf 135255904018598) (lf 2007230) (lf 135255904018598) (lf 135255904018598)) (lf 3227993))) (node (node (node (lf 2483134469) (lf 98961684070411) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 8412697176895033917484) (lf 11879637129) (lf 11879637129)) (node (lf 12396644407632502259728) (lf 1053959967663112276) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 82473304375316) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 109960223162440) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 8634058110177997701172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103971162662587912732344344) (lf 9150621013826612281444) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3350935) (lf 909815091028377632) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 131956831207431) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 172627285393434) (lf 1080990366620762166) (lf 172627285393434) (lf 172627285393434)) (node (lf 53332287299617) (lf 138001461231642) (lf 53332287299617) (lf 53332287299617)) (node (lf 3391797) (lf 972885277557702724) (lf 3391797) (lf 3391797))) (node (node (lf 35736342749209) (lf 1053925882802634776) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933166964805) (lf 1053947873035190336) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 138002266832970) (lf 131407411962027) (lf 131407411962027)) (lf 3391851))) (node (node (node (lf 1105927) (lf 100064886734902) (lf 1105927) (lf 1105927)) (node (lf 96218878664867) (lf 7379517383576880857140) (lf 96218878664867) (lf 96218878664867)) (node (lf 5973385237) (lf 131956696973396) (lf 5973385237) (lf 5973385237)) (node (lf 7986667575) (lf 118757188632596) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 1117002668079775816) (lf 5435957257) (lf 5435957257)) (node (lf 12953460881) (lf 1117024661063794740) (lf 12953460881) (lf 12953460881)) (node (lf 9150593986187843141784) (lf 1130522262853320712) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3162383) (lf 130853024677926) (lf 3162383) (lf 3162383))) (node (node (lf 48929945346057) (lf 8264916047727113371672) (lf 48929945346057) (lf 48929945346057)) (node (lf 21475369008) (lf 1026930672914726970) (lf 21475369008) (lf 21475369008)) (node (lf 15504023779) (lf 1130494776941264932) (lf 15504023779) (lf 15504023779)) (lf 3408193)) (node (node (lf 123708011454609) (lf 9150593950447406153752) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436416009) (lf 9150593972437638709312) (lf 5436416009) (lf 5436416009)) (node (lf 15906676909) (lf 1130534361910591562) (lf 15906676909) (lf 15906676909)) (lf 3424633)))) (node (node (node (node (lf 155659) (lf 900803493189845003) (lf 155659) (lf 155659)) (node (lf 10773132750418740527108) (lf 1008900880973905964) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129207314768067) (lf 8412679177889687191624) (lf 129207314768067) (lf 129207314768067)) (node (lf 1076488969238724782) (lf 9127378952) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 221195) (lf 1116992772475125814) (lf 221195) (lf 221195)) (node (lf 103915728511117) (lf 8486367063997741006900) (lf 103915728511117) (lf 103915728511117)) (node (lf 1108007568621101266) (lf 1080990368768245846) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2056381) (lf 122055857782806) (lf 2056381) (lf 2056381))) (node (node (lf 12013723795) (lf 1035945568885194759) (lf 12013723795) (lf 12013723795)) (node (lf 169328347856932) (lf 8412616117599299239990) (lf 169328347856932) (lf 169328347856932)) (node (lf 794709) (lf 16845537300) (lf 794709) (lf 794709)) (node (lf 3326235) (lf 14899724382) (lf 3326235) (lf 3326235))) (node (node (lf 972865490711117960) (lf 963853888912834584) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5033746499) (lf 1026943867054456890) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 138000118448170) (lf 1892455) (lf 1892455)) (lf 3211601))) (node (node (node (lf 1204363) (lf 981879286095626284) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 9150485875051465343020) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 1080989268317077576) (lf 5302214727) (lf 5302214727)) (node (lf 2056437) (lf 675616914617319436) (lf 2056437) (lf 2056437))) (node (node (lf 11610988677) (lf 136347495383051) (lf 11610988677) (lf 11610988677)) (node (lf 11879702695) (lf 1053941275965423668) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882073) (lf 1117024663613931610) (lf 66526426882073) (lf 66526426882073)) (node (lf 17248952545) (lf 765699902952259616) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516071190661) (lf 1035951068658057312) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841255) (lf 8412697182392592056374) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269373646) (lf 137998776188950) (lf 123160269373646) (lf 123160269373646)) (node (lf 3326251) (lf 15972810832) (lf 3326251) (lf 3326251))) (node (node (lf 87971266199692) (lf 7896107267041817853976) (lf 87971266199692) (lf 87971266199692)) (node (lf 13490495621) (lf 7896107289032050409536) (lf 13490495621) (lf 13490495621)) (node (lf 8121016393) (lf 2056262) (lf 8121016393) (lf 8121016393)) (lf 3277151))) (node (node (node (lf 4630814725) (lf 1008905281637974068) (lf 4630814725) (lf 4630814725)) (node (lf 96768164659336) (lf 8412724198492798189612) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107619411) (lf 1026940568519524436) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 87970862596116) (lf 2007269) (lf 2007269))) (node (node (lf 1695883) (lf 1008916276754251848) (lf 1695883) (lf 1695883)) (node (lf 11879702701) (lf 8486511179185817124916) (lf 11879702701) (lf 11879702701)) (node (lf 123709622509721) (lf 1080992568865276006) (lf 123709622509721) (lf 123709622509721)) (node (lf 3383707) (lf 11006509092) (lf 3383707) (lf 3383707))) (node (node (lf 118209782145171) (lf 1117019159478976523) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 900825483422728250) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441441) (lf 137999044706330) (lf 141302345441441) (lf 141302345441441)) (node (lf 3522869) (lf 130849266335814) (lf 3522869) (lf 3522869))) (node (node (lf 10625756950164884619280) (lf 8265105198911463276568) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5436416071) (lf 8265105220901695832128) (lf 5436416071) (lf 5436416071)) (node (lf 9224444023324234498218) (lf 138004682752110) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3162479))) (node (node (node (lf 581639) (lf 100064618512438) (lf 581639) (lf 581639)) (node (lf 783720904639398026) (lf 8412535051706494795828) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1761367) (lf 131957099675732) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 8191327227616722354196) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 119855827861588) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 1008906378532044854) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376087627) (lf 1130493675819008012) (lf 6376087627) (lf 6376087627)) (node (lf 3293455) (lf 12752076842) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233353) (lf 6715425574329711493144) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691421873) (lf 117653516222522) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772475619) (lf 138001461313572) (lf 15772475619) (lf 15772475619)) (lf 3178821)) (node (node (lf 2885984291) (lf 9150620972045170425880) (lf 2885984291) (lf 2885984291)) (node (lf 13490487432) (lf 9150611986836148224064) (lf 13490487432) (lf 13490487432)) (node (lf 7449960527) (lf 1103503968992739416) (lf 7449960527) (lf 7449960527)) (lf 3187075)))) (node (node (node (node (lf 548883) (lf 1008889888475185176) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 864785692092792876) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906463885) (lf 9150548940839411433544) (lf 15906463885) (lf 15906463885)) (node (lf 1153054011731837104) (lf 122054918258696) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1269899) (lf 9060384826) (lf 1269899) (lf 1269899)) (node (lf 8707655931444491223180) (lf 7896107282434980642868) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1108007568621101206) (lf 8412724223781565628506) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 2007277) (lf 6125039693076896153626) (lf 2007277) (lf 2007277))) (node (node (lf 7748434236364146507923) (lf 131955757736022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 981884780365381686) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338135) (lf 1103512760522489876) (lf 6510338135) (lf 6510338135)) (node (lf 3277089) (lf 118760409858116) (lf 3277089) (lf 3277089))) (node (node (lf 10404368998033136959498) (lf 1035911484024504344) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235326147) (lf 1117015860944044090) (lf 15235326147) (lf 15235326147)) (node (lf 7449927719) (lf 16845766704) (lf 7449927719) (lf 7449927719)) (lf 3375445))) (node (node (node (lf 1597587) (lf 1116987274916986924) (lf 1597587) (lf 1597587)) (node (lf 12282290339) (lf 1026915279752036396) (lf 12282290339) (lf 12282290339)) (node (lf 7449731143) (lf 9150620998433449492552) (lf 7449731143) (lf 7449731143)) (node (lf 2056439) (lf 87970325725196) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 105562445086784) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 8265105214304626065460) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 9150612004428334268512) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 10738073632) (lf 3162371) (lf 3162371))) (node (node (lf 30238247673875) (lf 1035953265466703883) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322647) (lf 8486511180285328752694) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338137) (lf 1130522263792844822) (lf 6510338137) (lf 6510338137)) (node (lf 3522861) (lf 972885284402954308) (lf 3522861) (lf 3522861))) (node (node (lf 103364831641740) (lf 8486403077401597247512) (lf 103364831641740) (lf 103364831641740)) (node (lf 56630687899719) (lf 8486403099391829803072) (lf 56630687899719) (lf 56630687899719)) (node (lf 1925227) (lf 2056272) (lf 1925227) (lf 1925227)) (lf 3391845))) (node (node (node (lf 13221568645) (lf 1053941277911760948) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1080989266438029356) (lf 1400875) (lf 1400875)) (node (lf 14430134419) (lf 1117012562409111636) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 855775198597922836) (lf 8121147495) (lf 8121147495))) (node (node (lf 927837190414745734) (lf 1035937874518523976) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 16174686383) (lf 8634103146174271488052) (lf 16174686383) (lf 16174686383)) (node (lf 136904298930377) (lf 1130480481410842632) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260681) (lf 96768163708966) (lf 3260681) (lf 3260681))) (node (node (lf 963870386017198214) (lf 1117021359777448042) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548461) (lf 1026926274868150330) (lf 1548461) (lf 1548461)) (node (lf 140752589668512) (lf 1130496975696117792) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522871) (lf 8781650096957661364312) (lf 3522871) (lf 3522871))) (node (node (lf 10625756967207516176400) (lf 8265123213309972791320) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 4899528713) (lf 8412697187890150195264) (lf 4899528713) (lf 4899528713)) (node (lf 16175177963) (lf 16442327110) (lf 16175177963) (lf 16175177963)) (lf 3482023))) (node (node (node (lf 1122313) (lf 981884783653765174) (lf 1122313) (lf 1122313)) (node (lf 1053937981793255562) (lf 864790088797077556) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 52232641470487) (lf 8412697199984778100822) (lf 52232641470487) (lf 52232641470487)) (node (lf 2039929) (lf 6125039690877872898070) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 125351037140999) (lf 11879456905) (lf 11879456905)) (node (lf 3557187619) (lf 7379562420672666271798) (lf 3557187619) (lf 3557187619)) (node (lf 52232909905947) (lf 16442818572) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227925) (lf 104465013801002) (lf 3227925) (lf 3227925))) (node (node (lf 119307280507029) (lf 8412526029114077249560) (lf 119307280507029) (lf 119307280507029)) (node (lf 141300197744801) (lf 126450682986554) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772442787) (lf 16845684774) (lf 15772442787) (lf 15772442787)) (lf 3162439)) (node (node (lf 11476967587) (lf 7379508371979579588652) (lf 11476967587) (lf 11476967587)) (node (lf 1663051) (lf 9150639008433912496192) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 82472499068936) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 131951596986392) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 1080969475228434476) (lf 15369347237) (lf 15369347237)) (node (lf 15839346828) (lf 9150566955237920948296) (lf 15839346828) (lf 15839346828)) (node (lf 140753663525040) (lf 7969876220142187741192) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 9887652990688889487364) (lf 123154362794042) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433647) (lf 8633977045384704884788) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 9150593986731289870426) (lf 48934106603593) (lf 48934106603593)) (node (lf 210014640652382) (lf 12751945754) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 46732801122309) (lf 1035947767908483083) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002857884217955877012) (lf 1053942375477051446) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376054815) (lf 1130496975025029142) (lf 6376054815) (lf 6376054815)) (node (lf 3211559) (lf 14496235590) (lf 3211559) (lf 3211559))) (node (node (lf 10805797005) (lf 7379562404179991855128) (lf 10805797005) (lf 10805797005)) (node (lf 1613893) (lf 1117018059967332410) (lf 1613893) (lf 1613893)) (node (lf 135255904018658) (lf 1130514568956166192) (lf 135255904018658) (lf 135255904018658)) (lf 3539285))) (node (node (node (lf 1409359877) (lf 864790093561856052) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 8265105209906579554348) (lf 15503646887) (lf 15503646887)) (node (lf 16040845519) (lf 981902372551442516) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 91268860657676) (lf 2056419) (lf 2056419))) (node (node (lf 647179) (lf 131954281340992) (lf 647179) (lf 647179)) (node (lf 16040583343) (lf 1080981570393391156) (lf 16040583343) (lf 16040583343)) (node (lf 53332287234073) (lf 9150639026026098540640) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227907) (lf 104464342630432) (lf 3227907) (lf 3227907))) (node (node (lf 47832447049751) (lf 1117018059967332359) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107986125593821334) (lf 8486529194683838267446) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332689952801) (lf 1130496975293464602) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260721) (lf 118760007204944) (lf 3260721) (lf 3260721))) (node (node (lf 2080595991) (lf 963853888913047576) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768226848774) (lf 981890277923520576) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1630363545429098538) (lf 16846143582) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3178857))) (node (node (node (lf 11074183301) (lf 1116991672695062580) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 1080992564972961836) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973385299) (lf 131956428505172) (lf 5973385299) (lf 5973385299)) (node (lf 974935) (lf 107762072190996) (lf 974935) (lf 974935))) (node (node (lf 3288473613) (lf 131954817695755) (lf 3288473613) (lf 3288473613)) (node (lf 16174686381) (lf 1080990366486544436) (lf 16174686381) (lf 16174686381)) (node (lf 1117015867454570696) (lf 16845438984) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3195149) (lf 111061815083046) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 7379472332187444281368) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886466734) (lf 109956800512058) (lf 12886466734) (lf 12886466734)) (node (lf 7181475939) (lf 138001461280800) (lf 7181475939) (lf 7181475939)) (lf 3473723)) (node (node (lf 12953329809) (lf 9150566928849641881624) (lf 12953329809) (lf 12953329809)) (node (lf 48933166948361) (lf 8412724209487914467392) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 138003608223814) (lf 16175177957) (lf 16175177957)) (lf 3539315))) (node (node (node (lf 9740205143287027277830) (lf 1008906381418037302) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 24741897609229) (lf 1026919677798334516) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511405016791359471638) (lf 9150566962934502342742) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140754200477940) (lf 7969714098252183502870) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1543675923) (lf 16106815499) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 8412580088802280210486) (lf 12282405043) (lf 12282405043)) (node (lf 122610245001371) (lf 1130514566540247052) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 12752126000) (lf 3277079) (lf 3277079))) (node (node (lf 88520954912905) (lf 9150395792063801491480) (lf 88520954912905) (lf 88520954912905)) (node (lf 1153027620231151792) (lf 981902372551442490) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 6778560549) (lf 137999850012710) (lf 6778560549) (lf 6778560549)) (lf 3293511)) (node (node (lf 12013887651) (lf 819749695819005996) (lf 12013887651) (lf 12013887651)) (node (lf 13893198019) (lf 1008916274136907848) (lf 13893198019) (lf 13893198019)) (node (lf 132507192058063) (lf 87970057289736) (lf 132507192058063) (lf 132507192058063)) (lf 3539327))))) (node (node (node (node (node (lf 286725) (lf 864774700399067160) (lf 286725) (lf 286725)) (node (lf 29140078338053) (lf 9150404810258172526636) (lf 29140078338053) (lf 29140078338053)) (node (lf 15772377291) (lf 1117002666804412488) (lf 15772377291) (lf 15772377291)) (node (lf 1080995317913796782) (lf 91268592222216) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7379382255801213173892) (lf 131953609588747) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 8043645206227906461748) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804250415255) (lf 9150593984532266614870) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056411) (lf 111060741341206) (lf 2056411) (lf 2056411))) (node (node (lf 12013707411) (lf 1008923973335646294) (lf 12013707411) (lf 12013707411)) (node (lf 819754100241744018) (lf 7896107283534492270646) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1126020317460381850) (lf 1130494775867523092) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195163) (lf 13557547082) (lf 3195163) (lf 3195163))) (node (node (lf 972865490711134356) (lf 864774695634288664) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1597507) (lf 1026940568519524410) (lf 1597507) (lf 1597507)) (node (lf 1099004218327990436) (lf 1130511270018580522) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3293515))) (node (node (node (lf 1204359) (lf 94561892663307) (lf 1204359) (lf 1204359)) (node (lf 8412526040113556504708) (lf 8412616112101741101100) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436465223) (lf 9150593976835685220424) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 8191327221019652587528) (lf 679987) (lf 679987))) (node (node (lf 11611021453) (lf 16107233338) (lf 11611021453) (lf 11611021453)) (node (lf 7449468971) (lf 1008905279020630068) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348761) (lf 9150621008329054142554) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018097) (lf 972862187813519386) (lf 17249018097) (lf 17249018097))) (node (node (lf 12147925139) (lf 1026943869403299936) (lf 12147925139) (lf 12147925139)) (node (lf 1396180759362289686) (lf 1080981570527608886) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122610245099727) (lf 138001461198870) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162411) (lf 130855440597066) (lf 3162411) (lf 3162411))) (node (node (lf 12684894357) (lf 1080969473886257176) (lf 12684894357) (lf 12684894357)) (node (lf 125907571876035) (lf 1117021358502264890) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 2056382) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 963869285364187188) (lf 4630618117) (lf 4630618117)) (node (lf 11879620745) (lf 8486484153190006341676) (lf 11879620745) (lf 11879620745)) (node (lf 1728595) (lf 131955757334612) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 675621312663830548) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 109956800512011) (lf 1433745) (lf 1433745)) (node (lf 1369121227842879504) (lf 1080983769416679476) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 103972048137830297584074776) (lf 1080992568731058276) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3449251) (lf 1071944679627030560) (lf 3449251) (lf 3449251))) (node (node (lf 100615582834835) (lf 131956831477862) (lf 100615582834835) (lf 100615582834835)) (node (lf 172627285327898) (lf 9150620988537844842550) (lf 172627285327898) (lf 172627285327898)) (node (lf 141302345490649) (lf 1130511268944838682) (lf 141302345490649) (lf 141302345490649)) (node (lf 3424565) (lf 972885277557784644) (lf 3424565) (lf 3424565))) (node (node (lf 35736342700049) (lf 131951596568600) (lf 35736342700049) (lf 35736342700049)) (node (lf 4899528773) (lf 131954280923200) (lf 4899528773) (lf 4899528773)) (node (lf 131407411765419) (lf 16845881424) (lf 131407411765419) (lf 131407411765419)) (lf 3441003))) (node (node (node (lf 73735) (lf 864791193073483830) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 819754093865517108) (lf 129204361732267) (lf 129204361732267)) (node (lf 48933972254741) (lf 1117018059967332436) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 122055723565076) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 117656804573268) (lf 3288604689) (lf 3288604689)) (node (lf 16174817457) (lf 864791188308705334) (lf 16174817457) (lf 16174817457)) (node (lf 1117015867454455960) (lf 1130484879725854732) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3211535) (lf 972881984257458214) (lf 3211535) (lf 3211535))) (node (node (lf 18143619751945) (lf 8412490000317058220056) (lf 18143619751945) (lf 18143619751945)) (node (lf 21475368992) (lf 1035937872303685690) (lf 21475368992) (lf 21475368992)) (node (lf 15772459235) (lf 1130500274499485732) (lf 15772459235) (lf 15772459235)) (lf 3440961)) (node (node (lf 1008911880453030032) (lf 1080989265095852056) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 5973286921) (lf 8486529200181396406336) (lf 5973286921) (lf 5973286921)) (node (lf 1941677) (lf 138003205521488) (lf 1941677) (lf 1941677)) (lf 3449251)))) (node (node (node (node (lf 286731) (lf 83571944095768) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 1026915279751823404) (lf 11611185315) (lf 11611185315)) (node (lf 8634058124478159274122) (lf 8486466154184659615816) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107185) (lf 111059801817096) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 352267) (lf 105557411708939) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 8633941016587685855284) (lf 130304007577741) (lf 130304007577741)) (node (lf 999917878962176150) (lf 9150621006130030886998) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2105589) (lf 972881983183716374) (lf 2105589) (lf 2105589))) (node (node (lf 14161207443) (lf 1035945571099918422) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856916) (lf 8486403093894271664182) (lf 169328347856916) (lf 169328347856916)) (node (lf 1826911) (lf 138001461182484) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 15973466222) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 981868287690752024) (lf 1269787) (lf 1269787)) (node (lf 6644359235) (lf 1035951066443415610) (lf 6644359235) (lf 6644359235)) (node (lf 7449927779) (lf 1130522265135022122) (lf 7449927779) (lf 7449927779)) (lf 3244369))) (node (node (node (lf 1335435) (lf 1035922479140667403) (lf 1335435) (lf 1335435)) (node (lf 10847144907794593103878) (lf 963864884029325356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 9150611991234194735176) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 8781325796003048243212) (lf 2007267) (lf 2007267))) (node (node (lf 1155205) (lf 136348770959418) (lf 1155205) (lf 1155205)) (node (lf 12819243183) (lf 131953475616820) (lf 12819243183) (lf 12819243183)) (node (lf 53332287332425) (lf 8486529217773582450784) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248952513) (lf 12751994912) (lf 17248952513) (lf 17248952513))) (node (node (lf 12147925125) (lf 1035951066443415563) (lf 12147925125) (lf 12147925125)) (node (lf 105015642841239) (lf 1080983769550897206) (lf 105015642841239) (lf 105015642841239)) (node (lf 123160269340878) (lf 1130514567211335702) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375405) (lf 122060286967896) (lf 3375405) (lf 3375405))) (node (node (lf 103364831690900) (lf 8043681219631762702360) (lf 103364831690900) (lf 103364831690900)) (node (lf 125907571875973) (lf 8043681241621995257920) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121000009) (lf 16443326538) (lf 8121000009) (lf 8121000009)) (lf 3318163))) (node (node (node (lf 9463472261) (lf 1026919677798285319) (lf 9463472261) (lf 9463472261)) (node (lf 11141415048) (lf 1080987067414741036) (lf 11141415048) (lf 11141415048)) (node (lf 5839151123) (lf 1035947767908483156) (lf 5839151123) (lf 5839151123)) (node (lf 2007221) (lf 7969714097152671875092) (lf 2007221) (lf 2007221))) (node (node (lf 1433735) (lf 1026930672914726919) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 8634085131775761973300) (lf 106114751783085) (lf 106114751783085)) (node (lf 136903762043081) (lf 9150639029324633423974) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178761) (lf 118758262374436) (lf 3178761) (lf 3178761))) (node (node (lf 819738705199775878) (lf 1117019160754192486) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1581245) (lf 105558753935418) (lf 1581245) (lf 1581245)) (node (lf 140752589668568) (lf 1130525562596212762) (lf 140752589668568) (lf 140752589668568)) (node (lf 3359031) (lf 999917870841004102) (lf 3359031) (lf 3359031))) (node (node (lf 10625756967207516225560) (lf 8486466127796380549144) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 44535120453641) (lf 8486466149786613104704) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234301610) (lf 134703328313412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3285391))) (node (node (node (lf 1122439) (lf 100061195714571) (lf 1122439) (lf 1122439)) (node (lf 8633859947400709554314) (lf 8633895980591412068404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232775721031) (lf 1117021358502264916) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577781943) (lf 6125012669280108625942) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 119856096297044) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 1026920777309962294) (lf 1466419) (lf 1466419)) (node (lf 6376087579) (lf 1130494775330652172) (lf 6376087579) (lf 6376087579)) (node (lf 3326223) (lf 11409080362) (lf 3326223) (lf 3326223))) (node (node (lf 10330573015638421454868) (lf 7084360455804573614104) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691421857) (lf 119852807913530) (lf 106115691421857) (lf 106115691421857)) (node (lf 15504007363) (lf 1130496976098770982) (lf 15504007363) (lf 15504007363)) (lf 3195205)) (node (node (lf 2886000675) (lf 1080992563630784536) (lf 2886000675) (lf 2886000675)) (node (lf 118760746287240) (lf 8634112159970596012096) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449960495) (lf 1103512765085892696) (lf 7449960495) (lf 7449960495)) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 1026904284635267079) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 8265006130714777223212) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906414733) (lf 8265123239698251857992) (lf 15906414733) (lf 15906414733)) (node (lf 132507124990128) (lf 130851011411976) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1400971) (lf 5637619723) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486540) (lf 8265042163909842763828) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1108007568553951382) (lf 8486511200076538052698) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007229) (lf 855771900465643546) (lf 2007229) (lf 2007229))) (node (node (lf 1220629) (lf 1117010364392734806) (lf 1220629) (lf 1220629)) (node (lf 1098981675319574692) (lf 1008906378532257846) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376087639) (lf 1130488178931875862) (lf 6376087639) (lf 6376087639)) (node (lf 3326241) (lf 130855037943876) (lf 3326241) (lf 3326241))) (node (node (lf 14698111123) (lf 1053925882802421784) (lf 14698111123) (lf 14698111123)) (node (lf 14161633475) (lf 1035953265466703930) (lf 14161633475) (lf 14161633475)) (node (lf 6912794663) (lf 138001461411888) (lf 6912794663) (lf 6912794663)) (lf 3391829))) (node (node (node (lf 1597603) (lf 819754091852234763) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 131952938745900) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 1080992566852010056) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 720652910891106316) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 963875882433953856) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 8412679166894570913844) (lf 16040452267) (lf 16040452267)) (node (lf 48933972287513) (lf 1080990369439334496) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 118757993938976) (lf 3187075) (lf 3187075))) (node (node (lf 30238650343447) (lf 131956696973319) (lf 30238650343447) (lf 30238650343447)) (node (lf 855784546461073558) (lf 8634085132875273601078) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338081) (lf 1130525562327777302) (lf 6510338081) (lf 6510338081)) (node (lf 3178801) (lf 1071964476205285444) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 8633977029991542095896) (lf 2214846491) (lf 2214846491)) (node (lf 56630687883331) (lf 1080973874617188416) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076801067) (lf 16443441240) (lf 61030076801067) (lf 61030076801067)) (lf 3424613))) (node (node (node (lf 10000375941) (lf 1053941275965161483) (lf 10000375941) (lf 10000375941)) (node (lf 32438747504683) (lf 9150611975841031946284) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569923) (lf 1026943867054456916) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 93468420816916) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187857) (lf 1035937872303685643) (lf 1187857) (lf 1187857)) (node (lf 132504104607919) (lf 1080989266974900276) (lf 132504104607919) (lf 132504104607919)) (node (lf 123709622395033) (lf 1130485978969063432) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293449) (lf 12752044070) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 136355549077624) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 106115691372719) (lf 1035933474257109050) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589619360) (lf 1130500274231050272) (lf 140752589619360) (lf 140752589619360)) (lf 3359035)) (node (node (lf 10805780625) (lf 8412697165899917639704) (lf 10805780625) (lf 10805780625)) (node (lf 48933703852101) (lf 8486484164185122619456) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 16844980294) (lf 15906726117) (lf 15906726117)) (lf 3359091))) (node (node (node (lf 9739988966106397196292) (lf 1008906378532012039) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 900818886352912436) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 8486484176279750525014) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147481) (lf 87970996813846) (lf 8121147481) (lf 8121147481))) (node (node (lf 11879587985) (lf 126452897726548) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 864791189650931766) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 16845471756) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 972881984525893674) (lf 3162391) (lf 3162391))) (node (node (lf 88520954929289) (lf 8486313005409049673752) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115557105825) (lf 128649974677562) (lf 106115557105825) (lf 106115557105825)) (node (lf 8634112179769926238370) (lf 138001461329958) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211591)) (node (node (lf 12013838499) (lf 8412526040109193527340) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 1117024661869101120) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192090855) (lf 7969669054559328321544) (lf 132507192090855) (lf 132507192090855)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 131951596077067) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 9150449846254446313516) (lf 12148056197) (lf 12148056197)) (node (lf 129755929673868) (lf 8412724213885960978504) (lf 129755929673868) (lf 129755929673868)) (node (lf 974947) (lf 74772159971336) (lf 974947) (lf 974947))) (node (node (lf 1206973497100812292) (lf 123154631229498) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719403) (lf 1080973873811882036) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882133) (lf 8486529214475047567450) (lf 66526426882133) (lf 66526426882133)) (node (lf 25636552814) (lf 10335338522) (lf 25636552814) (lf 25636552814))) (node (node (lf 10182836929063844724740) (lf 1053962168901124186) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1098981675319459988) (lf 131953609834550) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 105784551419033653416149022) (lf 1103478675795738646) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227943) (lf 14898937926) (lf 3227943) (lf 3227943))) (node (node (lf 12684894363) (lf 864774696976515096) (lf 12684894363) (lf 12684894363)) (node (lf 55531042054213) (lf 1053968763756265530) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108016365720846502) (lf 138000521101360) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359063))) (node (node (node (lf 2483101701) (lf 864790088797028363) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1080981569856520236) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 130856783569098) (lf 1008923970718318676) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056403) (lf 12751831052) (lf 2056403) (lf 2056403))) (node (node (lf 385055) (lf 131954281373760) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 9150548929844295155764) (lf 1450033) (lf 1450033)) (node (lf 66526963769369) (lf 1117024664016584800) (lf 66526963769369) (lf 66526963769369)) (node (lf 3252619) (lf 909831589071503392) (lf 3252619) (lf 3252619))) (node (node (lf 84022336846697872777953286) (lf 1117018059967332363) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220062870) (lf 8634103147273783115830) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510288977) (lf 1130500273828397082) (lf 6510288977) (lf 6510288977)) (node (lf 3309873) (lf 999917877283504216) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 1008889885857841176) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821735768159698950) (lf 1008911876090396736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1630361895557480490) (lf 16443621486) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 1116991671687872523) (lf 13221666949) (lf 13221666949)) (node (lf 58827831894059) (lf 9150638997438796218412) (lf 58827831894059) (lf 58827831894059)) (node (lf 5704933445) (lf 1117015860944044116) (lf 5704933445) (lf 5704933445)) (node (lf 974903) (lf 9932685332) (lf 974903) (lf 974903))) (node (node (lf 5435957261) (lf 1117002666804314119) (lf 5435957261) (lf 5435957261)) (node (lf 106114751766673) (lf 9150620987438333214772) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008925627905540248) (lf 138001461084168) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244301) (lf 11140726822) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346069) (lf 774702704428941336) (lf 48929945346069) (lf 48929945346069)) (node (lf 105565935550638) (lf 963880277192015930) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778806307) (lf 1130514567882424352) (lf 6778806307) (lf 6778806307)) (lf 3522875)) (node (node (lf 15100813457) (lf 8412724187497681911832) (lf 15100813457) (lf 15100813457)) (node (lf 4899512329) (lf 8486511185782886891584) (lf 4899512329) (lf 4899512329)) (node (lf 1974509) (lf 134706147213382) (lf 1974509) (lf 1974509)) (lf 3252619))) (node (node (node (lf 13490004101) (lf 1026920777309929479) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 131953475403828) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110882003) (lf 8412724221582542372950) (lf 122610110882003) (lf 122610110882003)) (node (lf 1153058410315284696) (lf 8191075027137100775446) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1812111379) (lf 16107266132) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 8486367065097252634678) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 137998105182220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 118759067680816) (lf 3293463) (lf 3293463))) (node (node (lf 119307280490633) (lf 819738698957897752) (lf 119307280490633) (lf 119307280490633)) (node (lf 1153027620231151776) (lf 1008923970718318650) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1603336999258325028) (lf 1130525563401519142) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342663)) (node (node (lf 15235113123) (lf 8043600165833586163756) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 1026930672914825288) (lf 14698537163) (lf 14698537163)) (node (lf 132507192058031) (lf 855771899257683976) (lf 132507192058031) (lf 132507192058031)) (lf 83571943604235))))))
set_option maxRecDepth 524288 in
private def p33414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd8c19082c90e6e1adc372871b018208c4836507b81261a141258d83056a0a2c138507981a614b424650778782374283ac7230f5e1df26e8d0730c6a18f42d382a30d161a2430c8dd120ea379c38d86b70e6e1a146668ba104ba0b1a83ac08f05461a146be8d3b1afe10ac0df8ccd1742030412e86ed0e7e0b1a839c06b00da35e26e8c08f05461a1c3428dd1085633346528ba104ba0b1c39b86b70dca1c6c0608de720db064469d4dd18d0e35f46eb8de7086a41ca059c0ed01260f043e68dc11b2a0a8c34380b3017203ac6e8906d1afa375c6f390738e461b0c3be83bb077a0e342368de3087214c2836c0711b1a35f46eb82b506c2035419084390462378c391838d0d861df41dd4dd181d602cc027809305461a14839906d1ba236346be82b5045e07a413a506d81261a148368d90a0e736f405982a31ba235d46f3c1ef045d374607580e7017202cc39186c30efa36b41e083bb077a0e242378d611ba23e146f3507184ba2e82837c68d0d12190431a833d070a0d6a836c2b504e20a2c125506b806609d2834c06b0d0a08b480081e91b020ad413a4d57833a355a833c1e10a59418602a80869fff02547ff47cd9b820ae43e6903120c20d8411e8d9519ee09ec832c68b0d121864831c68514b217ac52e5051811e09ec06e9050a0c31f3481890111b05417e07d81011fd634f282ec077000a04fa82dc5b91b61414e04e82c50dba41363f78738a0971f7c37d504988ee349281fc6fb1ad71f7c37447cd85723fbc6b58093207e01cc6e0868d0d120d741b080d506c60e14198819d209a09dc3e6473f8d861cfa3e6c4230d161a24343868520a602d405f904920960b1439b86b70f9a416421c861920b606f469785b9174a0644654505b9a9635242dc85930be9416682b8d4f0382345a82bc1bd037e34da829d0531b29415600483baa0a7413c21190510486338a828c2a31ffa01a40368d2ca09f02340478d3c99c703ac0718ce2a09b07cc02c868d0d16190431f863d0c5a069418c8115044e3e4c1d485829ad70ae4049903f00e63704346868906ba0d841b183311fde0e1406a819d1ad6360c6928d951a860a9c0de808d084601a47fe80eb1b69412e69f81bd1a41412669e81bd1a3935ae6ca8d6b04f2360a823c7ed0ded14460348510a08b01dc0608ff99ff21b3a821c477028941063e7870a9fdf1a3434480ef1fdd40fe34281fb04e940f619083631f3940ee2468150a0730a8403580c11ffa1ba41b186bf06b61c7c190822ca06f40041b1832106b540d615c833c9f3b0b147ce822ca0671fb438d47078fde1c1a818c68d0d161a14817c2970536025c15a902aa05b0a6c815c1f504e91e163f687748d831fbc373400b832a1c1c38586bb0d821b9c3c280c100160fda814c2af06e20d72813c70f0399409638d87ed0e1d408e1ae80d506c6108c0e580c11ff21c3a810c361055e0e127fbc6410c6a01c4039833d1fed407e35b86cf00ed144608080c10dca1b9c37486b70d761afc38787070df607340ca851102814076081814ea0371bf43e78720a03304fc03b90178dee1fb436750158e22404e3f786f2a0231a14802c09720093e4604c8f90a01f1b0c391500d83c21552805c7f70f8b1fc43e2500981d2072a803c72301821b0c3764fff8d0e3ffa802c2b504e1400e04a8ffea00307bc1164fff821606627fec2c51ff7030439b8ff98fda1b927fbc0cf06c13fd606383609fe71a2431a862d0cf93fc628785549fdf0e141ae4fed84423e827f5c6871fd302540cc4fe7857a0d727dfc68b0d121d56173861c8d971b2c3aa4a4d9f7e1d5a3edc7db14993f9611483249fc73f1c366c6cd0fe53f860a5833c9fbf02a42104fdd8ca61a827dbcfb70ead3f6e1798fd98cf20c3c7ebc7e30e8b1fc43a24fd38c9e3f4a366c6cd0fc219e27eac3530d353f4e17e83188cff192c355867e9fa3192c353867c9f9f192c353867a9f9b194c33c4fcb83f200e27e4c6cd0ec53f1e32f86a09f8b07241b34fc386ce0c9c3a7c7630e8f1fd43a746c78e8e0d9c36387669f831fcc7dfc7f50e853ef6178830e9f7702141f84fb982720c9a3edc50d14691c0e3ed86288d931b243814fb78fea1f827dac64b0cf53ece3638753064d1e7e3fa879e85d71f9c3a342d785d60b5c06a4fb1806600d42bb4faf8152077c0d84fad83fe0adc1374fab827211ea7d4c63d0c5e3da27d3c2b504d93e962ec840708313e8e32f83249eef109c7bb4fa18c9e0d2c18b4f9f9f3e38941e68e208d071aa43414f9f87c20f4470f4f9d8e361fb439b4f9b80de03cc0be80869f3300240028001084e0f2c23983b902823e5e3bd8f958f9e1bf27c9c0cd01a200e20fcc1f703f219227c8c439081d3df61e58f7c9f1f184c30e82b11f1b10f406a445b8212116a7c5c6370c8612427bbc00900020f341dc8f7708853e2635586829f0f199c3404f8581e601bc0c083e9010d3e0e26a86829f03192c3414f7f81ee0bb27bec4270012000423785391ef70ee47bcc4411eef1dd47bac7ed0f153dce158860a892b125431c848e9ee3193c110858a9edf089410b80389edb0d5434d4f6b8c7e18c47b4c34f0d353d9e0fd826c8f6b1fc43da4f658d3e3d8e3f08f618fea1fca7afc657095a19e27aecf5d18ba127c6424f5d894a12c46234f5b8cb219e27acc2f906853d5e0fd82b3047d) (ReplayFast.packedGroup 6 0x3fbc1b080d5064210ec6a58d4d012203ac35d82c51a7a1cec13a87df03d21c7c1164a5d823e1a146d3908706ba0b641738a5c9f93421c1ae475786ca3f243ab411f8d0a047c8428da7210e0d741738ba4a10b42146d34fd79fae0c32842cd431f7f417c6ca411f8c8218d4342811f0eae1fd43a18da7210e350c7ff86f3067a0d7411e90851f7e02ca842d08706ba18b431e868b0d0a09041738585210a1bf41048cc6a113197428a86a08dfb0bcc18646f1812a1a1437846f3a10e0d82378c27300663faa08fc345068e0bec17c82f304ae1bcc8448d4519be3ffc693908d19f206840ce8d0f1aba056c7ff8d27033a35740dc81a11a1e01a409f86f70dfa1fb43e786f10e42047c80080491aee090c6b6508d84fa09ec6b682471b2d1bce34390891a8a02547ff8d27211a35740cc819d020a33e468780d902ba1bca846cfff1a4e03840b086f3a116019c03b86cf0da21fb43f7871b0de640046bb811f19f209f413d8d6d0482365a08fc1a1023e343a845c03b007a33e40d08d0ea113350c842d08720be42141ae5087857a0abc0595085a0ce1a3431686410d0a3654173831915c1417e7ff86410c6a1a1415f80b3057a0d841ae905f0679420617c834499cf05840ae8d05033a339a3f9c7f50fe63f72839cd3d0b72352a827c61d0c11098e08082629b130afc05982bd06c2404483682bf01660af4320863506420cf41ae83631ffe413c83890731b1202e40758d8d20fa10ec21e8d7d1a9a37a46f18dd720020e3427b87230f5e1e1c1fb507d8c7a18d4342907b8b461832838c29f054235ba6c4d073058a1cec3ef871f1b1240046ba4d89a0e635bc6c48597046141be21e852ca0db0afc05982bd0d0a3f9c1b0905f847a3efe7df8606a08701a46c88d8920be07048215067820a3faa832c6850c1a108c7fe504d9abe06e4697503985e6419a6bcd04d1a2e06dc68c47299aaa06dc0dc8d3d1ffe3472360c26101821b043944d6b812e0ad4342827104ea09dc0f490389a6b338c8004d2d8fbe1c7a694c7131a371f7c3694cd780d641b2361c1610395098e03480c1207e0512059c7cd1b82365405982631af210d468d80691ad60a8c3208635067a41bc1ad8dd106c6034c15a90651ade023c35fc0c10dca1ade35b87370591098e0598dc11b2a0a8c3e686870d0a190431a806b1fee0cf48378ff51ba2032c06982b504c6103c0118035070e0e447f586bf1a5a34a468e84350b36379c39186c30efa0eec1e083c9078a335c69a8181010d1afe827806b0546360c6d68d4303de10d42cd81bd045e1c7c35f86e91b6a03ac060426384c636c2833c30d149a0d12828c7f50ead40de1c884208e4f022c13f80a08d7707bc03582610e4e1ca435b86bb0e6e1c7481b82c4a09b06e40de8d3899ef1ca482682c684c702cc69287cd016641bc6e880d30c6a190419e835b04c6070434390671b79098e3e680b320de374415a86350c820cf41ad83631b8210c46ca8d8320a233dc0ce8d431b821f340598dd1056a360c2dc9071086202446ca82a30d161a2430c8db501d6098a7cdc0511f3541c63e68d74a0db00f403b50658d0e07048338d7e9ba3190431a833d06c134066bd859b1ba502ce0598d011ba1418e3f786dc9ff73fec1634dd18f9a37042c98d789ad703ac6be4d019b821654059426383de01ac343868519522e9413181910d6e030439b86e905921afc1b1871f06b633fe190900084c71b9439380c10322098a674c08f00d607bc6f382610e3a1fbc3944ce39ad61c7a66ac1e1070928460358de681671f3434586890c7a18d42d38ce3016618543429071199902ce50880b1016528463e686350c7a169c8328dc081673ffc34681b1016636546e08cd5142210ac21a8dd699ab3ffc06b80e301ba3352508d03119c6023c3e690730c6a18f42d38fff1b823654151868719fe031c064835d1422079413d852d19d133fe8188ce301661f3431a863d0b4e3ffc6ca8dc10d161a2430c8dd120c609ec67d8cff079e33566c78cd499d3023c6778ce91a0242146f34a1185461a1c523906d1421338e3e690731b8236541518ce320f635bc6c48cd9086a038c8408cf120fa421a840cce30f9a41ec66c8d89210241f61e78d8ca0f71a1404b82b504e241ec8184ce3816601c434686890d0a338c04b82b504e209d41ae9031004203b404381770709363e038868d1b1e021c0bb906182e606ba6c7c68d1b0f013c02881b299c737046c484351ffe413c05987cd20e618d431e85a700e23654151868b0d121a1c30c8d8d01d632945d08c3320da0f2c1e180c71b1e361c0bd906081671f3483986350c7a169c7ff8dc11b2a0a8c34586890d0e02cc8189011209e338c6788d8901ba10d430c8ca5174241f483650878076415403d822f0d9e005c35b87750775338e7ff80b307821f346e08d951ba203ac06e8cfe81670f043e68fff1b2a3704059908119c63742362c77f01821b1437750558e361c8c35b86c30d9e1df482a50818f9a41ec83986350c7a169c7ff8dc121023652842c71f037e1afc841c6e90181420634586890c3241da83dc0930d0a0ad4138828b049141de67182a30d0e413c69e8d8919b210d46528ba10322030437286e90d6e1afc367877920ab415403d40b38f9a3ffc6e08d95016641dc83d507f8fbe1de283ec2b51b0541b67ff835d06c2)) (q (ReplayFast.packedGroup 6 0x6442798ba50f9a371a5d2c6890d161a1467d44f3832208cc27980b31b8d13ce0c8802120fa0af46e3419184661a1c87780210a5a14cc298846d011a019c21383cf09e641b45cf8dc10f9a36141538190973f0aec5d244f3879e109c119868721de008429685330a6211b4046806719da37046758191973e064427980c0973f43ac5cf4ced879e109c0338ba5057a3de41dc8387071a35f46e24233846636d2144c18f036e35e46ae826386620d82119c289055a1a1c87780210a5a379c83685330a6211b40468067084e0f3c5d28dc1046637146c5902906c20a9c6af8321066206dc1318d2e8467019c01090ef0d0e14c4236852d0a660f3c2138232974b109c342860d0dbf163436f4289804243bc046806720f6370421a828919da2e943bc87df0dd203040db8d071ac23572683d0291b8d2e9621a86870a6211b40338ba5070e0e346be8d011a0e0ef26bec6870d0a33be04c840e99db0aa46be4ba5886a1a1c298846d00ce0efc2cd8d7c8513008483d8dc1086a1a1c877852d0a66023403383cf051213cc676859b174a35dc1539029018206dc6a94ced80ce008487786870a6211b4296853320f637041e78b9e974b1a1c3428d010b3602642078d6f006e426a5cfc4350dbf3de41de44f3886a3dd2144c3cf004241ec6e084350d0e43bc29685330a6211b40338233871a3dea0c9c78b088100866d68db521de10f421c802104661f342798dc4804343bc21c8db1032643bc21e8dc100421a2434586850b72184c5d24193846643bc21c80d3032613cc6e2836106ba40a4190833106c6357c8498d2e846743bc0108439046636c4877843d0c6a18f42d38dc10d0a16e45cf859b1ae908ce877843d1b82008415384390846034c04680670322030437487df0ef21c7c6ba81ef0b36438411990e91b890086877843d0512008483687cd1b090086877843d0d121a2c1448619079e370421c842301a603340c7863d0c6a1a142d386df04e209dc010819121d62e82010cceb011a019c0108ffb1b3933ae15182a91ae11b7e03380751b0235bc2cd907685134364877843d1b8210e421180d3019a0234033863d0c6a169c6768cef21da1b7c1448d851ade40a41548d8d0e521b1236fccf90dbe40a40db8ceaa1db1a2c04d841c99df1a146c58d011b8a09c41ae82e1174133b68778423011a0644676820d0dbe0a246c146dfa1de10f46e0842319e21b7c6774ceda1de10f46e084390846362c6bd86df855233b2106c03b071a027c36f86dd0fbe1fbc3bc878d0419439e03982ad01a942f6344868b0d0a10ac67d8de0a15b0f6c2204de781321a1c342840f072200ac34582ad21ce0352683c3cf1bc533ee15d904e8e33165c6f3420d80ce1a1c1e783b9217a1102010c08d00ce030437487df0ef21a1c1c68cfb0042034c298846d07720f3c6be4021812e1b9c3f786b90dca1fb438c86cf011a019c342827104ea09dc010803303d207d46b2803f003201dc10680ff02b20c240988d0699f70e3404b806701821ba43ef87790d0e1a142cd83bf08da14c4069827503d21fc2676c097011a019c0608685055642b4144827104ea09dc0f48ced0dca1fb436d808d014233ea676c08d00ce030437287ed0db633b401f90ed013a33ba876c06721d933b637287ed0db602340508cec9b1b166c8708d8ca1e310f483dc63d0c6a1a14158907aa1df13bc6de50ed8b361fc2875c6890d161a1430c85eb17490a2615582889ac340a46b050e986420d82873c0f10841028601d80a0a1cb019c80050e1884a019c1c690e0a1c7019c870c3cf07751ade80086b70e35437e07180d919e543767fb82d6a1b7025c34282b704ea00dc343843b081d4356060803f21a943668368d828ddf1bbc0604dcd9b0a0a9c6e650d78182435637287ed0d9e01ea869c15d0281434603381610281433e23b8d2ea0e7047c8398d50a19b16e41fd50b38a7a42ca865c7ed0f16110a864cd1b0f1d424e0b09092a18f1b9406050c5a03e3612803cdcd055235da3f8d007045d1f663f887d90c5142ee03390baa187346c39d50c181c242fe033807ca17b11b4299852aa17700fc03b422d82c20384150822ca0bb1634306504580ce411280fc29f1b2d406629e847716fd1c8e033901e8dff14f4222422d80ce1bfc3d78723045a004c00390188dff019c36b86ff20b9338e6718230a03f407c37250b9855e0d82815d04b0e11359e3428d671b02025c81550b785621832856c1f5215942d6038848502a11dc63ef87708eff1d843bf428981261a141448270a16703047bac4451eea1b92858c2b10c2541b604b906ca15f42141b550ad8d0a025c1438272a15734a40e550a98c7a18d42d150a580ce036485250a782ba3432852c09d00f2428e68d86dea143040409f509f855e0d7284ec365151d426e1558274a0db1a1483650999ffe419c0c1509783823f741a290958fee1d663f88758a127019c07081b9039604fc848d04b0e25340e3e7872a99cf1a347f58105036a026c7ff8ce71a06059c68c508f8f261d84371508da05234fa842c7e50ecd41b60fd82b304e93fe60608ff900f11f963f387e48ddb1bb40604fef9a8a3ffc6934fbf9a4a36267ff8d428f2f1fc43cb4a5d82b60c3a35dc2f3061d047e6d3908706ba297408f8fbf1a7e41b469d82a100d6362481880930166421c34283631fee) (ReplayFast.packedGroup 6 0x1a2c342819103a605145d2868700fa354c298852d08da14cc676407d828a0f3c0e9808d00ce1a14165901f01821b9437487ed0fbe1b3c3bc871f1aee3634800807b00fa1634190800902b218341dc80cf08da04e40aa8d2685970b2c27982a11aed13ce0a2808d00ce1a140608d8521b60adc82e8ce28597074c6cb414583a6008434386890d161a14165906d028a1f3430c84f31aa637046c284391b8a16e465444f383a60b2c83681450f9a0fee6e683cf011a019c14441458596034c21e81451aa6098c82b4145887610f4165906d01a60f3c0e9802100ce1a1c31a86850c7e13cc1ae836106c60c8419884970dce051414f877518f2097c5be4145879e074c046806701821ba43ef87790df605143ba8dbd07f6433a3bacda308ee3482373cd911b1634741c6904308ee1c043bf83b889e70f3c0e9808d00ce13cc165906d1b090b2e0e980210c7a18d4344868b05961864369c5a71b821afe3438685195217ac65242cb81a6074c033843d059602fc0df8d531afe368c1ae836106c60c8435f86b71b211afe06980cd0d0a09d413881e904ee3e72165c43d01a6074c0468067105a0d8419082cb1afe368c15080c11a6a247a165c1d30596095435f9071054a35c235fc2cb01a620b41b0832106ba0d8c21d81d3011a019c06086e90fbe1c7c6ca83fb21ca35ea1fdc08d00ce030437487df0ef21b9c3f787830dca1fb43c583cf00420e3487083fb07721634236906504ba111429990068597034c416835d06c610ec06683cf03a6023403386850d7e09d4138803303d207d413b891f0eea0a846b2803f00f61b4c3ef873b05951dd606980d103a602340338d9d1ace0e3401f807b0d9e1fb43ba86b507720064236847708de03fc6908da11a1205d40a8491f8d0a034c066835d06c61afc138827700ce030437487df0e3e3ff40698361064203348348d708d7f019c6c08d6f05421afa416c0d3019a0f3c0e9808d00ce1a144168d8504ea07d46bb8d971ada0a8486a482d879e074c046806709e7407c144c0c121961b920e9c4f303a60a246eb8289084610b46f38de28513108c21384251bce374a0e9c1d31b6908360608cfb0dcd074e27982ad00e602340e9882d051240a407b8d5301aa024c04c8dc319f208346e2482d9b5a13cc0e9808d00ce1a1c1e78d07105a247c6e08dbd054e14b406085331ee9247e5cf8dbc905b340468384f3055a0d84198832106ba40a40e9906d00421a1c31a86890d0a18fc2878d250aaa125c6e090070c124374170891f04ba20b2680cdc303a613cc8368021011a019c6808d5f1b9a030437387ef0f0636146e08deb1bce37126afc4f31b922e7e1e780670d0e14c4296846d0a662e7a680c3cf03a613cc156906d00e6008404680670d1634046ae80f701aa356e0498099083934062878d01216534be1d283ec83a7074c6d64d25811a019c6c182a701821ba43ef86fb1a4a42840b08d5a83a7369c27982ad06c20cc4190835d06c640a4144906d004202340338687079e37746e08d611b7a10e468382a701821b9437386e90fda1fbc3ef870f0f061de437d814508da14ac2998deb1abe34bc0b081d29bd70e348664145877200541c681451a5d35861e78021011a019c31a863f0a1e37ac24b82a701821ba43ef877920921a1c3428d609bbb10f46de863f1b4e13cc1568361066218d421e849720521a242aa828920da008404680670d0e1a146f58ddd0182401c12f8c990a2a31e2803c687170a14545be4ddd8876369c27982ad06c20cc4814828900ce1ba43ef86fb1bba357c6978161020211dc0a04ddd8dce1fbc3c18021011a37726f5c63f0c6a125c34485550d0e355468e853d08ee31ca6eec38d07ed358663c85eb0779354e0df8dc89a0f43642794d018d12070c29e85550d0e1a145c28c9904be3612671c6e90fbe1de48708dc489e7340467184231ac2108c21384f31bb9338e6da8d071a020abc1ae902900421a1c34484f30aaa338c6a98d7f0a7a246486e8c9a99c740a46f582af06ba1a146718dc105ce1822683cd071b59338e80382af06c20c8481486890aaa338c6de5007a052356a671c08d00ce0aa401086870d0a14f464c85eb19c5341e68090291a0e06dc6ad4d079a0e37046ba8d01055e0d84190808d00ce0aa42cd8ce29a0f341c6da4ce399c60302683cd071b5937ae0df81b71ac5341e6838d749b630a948004d078876165c6d8838d21c200840468d069a0334046e34d61a0f6375c21a8dea9a03401c6bb8d610d0e413c298852d20f611b42998dc3079e3de4680504f8042023421e84391b8637046e2859b071a341c870503f8fde1e0a803c423084e10ac83d8de09ef7025c15580d49a03019c1e78d009ac335846e14ddd885237726f2c0f701a9363603380c10dca1fb4367807b000e1fc2171c2e301a935860468067084e0f3c6b0907b200e37240df80c10dca1ba43f687df0f161de422285151a030ee41de8387071a35f46808de49ac30f3c213808d00ce37246bb81bf1ac23704803859b01821b9437487ed0fbe1e2c3bc84450a2a0ef26b0c4270042023421d8dc5071a341c2cb90e09a0f1ddc67dc7ef0f060fda010c02119d7038407180e51b8e35846cf4021804236b2279c6870a5a14c432086350d120abc81483610aae121419e4233818240fc0a04191857a413a010c0210466))) (q (q (ReplayFast.packedGroup 6 0x162632685888b9f1a142e745d38d0a174a2e5c6850b950c663278318863f193c18f43178c9e0c5a33ec64b0cf91a0632586808e530fd412c47238cce3f3a38fc0551f091c6e0398f5680430084672471980423382385c02119b11c160108cde8df7178c34d46f7820604c2375d0ab00ed1ba6038817120391b9e2b980388dcb040c0a7c071029d1b763ea87328cf71ab430e462d899e19a433d43838a5a14bc228850686f7340c385425f87061a4c1bd42599b4e190431a82591ffe1c7a12ccda7055e0d842798da720521a340d88da70c6a190419e8ff720521a34316804f04be091c18b82588da71d843c446bf8fda1c1235bc0fd02b604fa279c02119b90966076868d0d0e18d4344868b0c7e10640d78259010a0fa40988557020613ca12cc68d035e1a1c31a86890c7e021c6c7817f09260962279c4930a55103e15b860c845f01ac11743fb812e1a343458685205a09c2165c06f0595030637580c085971334264808684bf03b4037868d0c6a1a2c31f81af1b1e1064081817307d240ea12cc5570a55066626b855683230b4c06a414585aa0352010c1450322066415c835d06c20d8c1908331004209648148d7907f610e435b42598042066427981448043051412c905f0332051401087cd04b2025415c807306ba1a243468361070a077406a843d0662064469081c11b45008612c814503320ae41b0833106420d741b1906d20521adc01083fb087a370212cc14503320ae41b0833120da06446bc90590d7e40a437b4199828a1a1c342825f013209647ff8199006a103c0698dd084b3096412fc25f0596051436980b280430644010811f0e5216e482646d3828a3ffc15e8dd087f71a1c04a819901f63ffc0c883fb212607046b143fb9a3206ec69b425f8596064405a80bf028a008403386851a7634fc12f809720220ad413a827706ba0d840f4903c84bf00840c880b5017e051435f8d3d057a0d741b08363064201f20c8c1450322097c1fd84f38e321f321fdc145032233ac12f82b906c20cc4190835d06c641b404c868720521b940cc86d30d6e03ec21d83fb054e370212fc19101321a1c342825f033200d420780d30db9097e0c88259859605140108d3b1a7e0a8437380b2832333ac0a284f305720d84198835d20da1a3434481910dd2419c12f8385033a1bec82f80bb0042047c6848d8119e6366c6cf803d02ba09641e790a48df7348414f8d1c84bf1a1c3748095033203ec0a2906706c20c841ae83630042047c03a868d2052339c84c83fb036a097c12c80b112b51ba60a2835d0042047c34286bf1a7a0a7c12f82591a7e40a4374860921ba0b8441446e99a9a34e468b86350d1218fc21e8d4f092e155480c8d488323051427982b906ba01cc033868d0d0e1a2437280950332419c07d86d3070a077406a84230dd20304047809103211ba60a282b906c20c8403386e90fbe1bec38d90a7027d1c6e0108fbe8da71a1c04a819901f6051483382b906c20cc4190835d06c641b4039806720521adc67383fb0192108c04790230182341401e872289e70514320863509e61c6c7ff86d30e3f0cf485c471b81c603840a28021211a34e2279c1450c8218d4279829d06c21b947ff833c8dcb00846a144f3828a13cc84386dd9ffe37440a244f38596008469f8d4b1a7613cc2128d4c89e700846a58091028a019c0608d6b0dd21afc69e87df057a1c7c67f83608597051401086410c6a0abc1b08d890679051601080670d0e1a141658d451fde02547ff81990da600cc01a80fb020a1b746e2840f1b86034c211843b0872051413a8dcd1b92023c0e084f301811b760108fef1a8a1a1c04a8199020a343c0ae82cb0da6422c08f80910dba35dc8368d85218a16e46e086e5208a07046e486f7887a2e92372c42d1b851b7604880211fde3514343809503320414687815d05961b4c8458cd70da21fbc36e86e5037235740ce809f19f11b961658d9700423fbc6a28687012a06640828d0f02ba1b4c66b86cf0fda1bdc37282a1012203ec03380c10282108c217846d0a623722279c0670dca1ba43f687df0f161bec38d8d3109e637a238dc3cf08851c6621d8ba48dcf0084033843b21b635f401a83911fd6351c69f8d491a7634f402083c901c601ec36787ed0e361c6236fc54909251b4e07080e31aae437a165c021023e019c3438685059635147f78dc1012a06648458035020a343c0ae86d3011e0a9c2dc8dc5081e370c211843919d6371c6e483cf03823fe2369c1450556361235bc68d0d0e1ada35fc02120e50fee68e90931aa90b2e010868d0d0e0ac46758d451b8e02540cc8027020a0fec0108fef1a8a1a1c04a8199020a343c0ae908b00ce108c21d843d1b8a37246e1838d05951ade04a8199004e04141fdc3fb01a913ce23b90d31a250fee07880f703690b2e1e7847700f20ee40e9c7850d9d051601086870d0a35146c280950289064601086870d0a352c6c58145a0d60662010cceb004101f603386b6804336d40e986890d1600842118427217a1874213842b1bc21a1421190a90c0900866d681d3004218f431a86890d1601f430c81450f9a1b4a0a2c1d30d121a2c03e8619028a0f3c01080670d0e06446a98dc10a6214b435f846d0a661b7a0c8c07d032241b41fd419183a61a24345807d0c32008431e86350da501f60a281d30d12) (ReplayFast.packedGroup 6 0x13dc1fb472d8ec21cb2850d04121371b8404f507d899641f284cc5e30b0534160258d04a12f17642e6509181c601da846c6b90da1422e0638358846701a4119508780c200e283ec6a91f6941ee2b7866f0c9141de06480c70c1141d621a8593077541ce0858156a0e30bf41a98318a0d70bac3b34f67816206d27abc43d1ee5253626c8682929313642a9494382560c6249ac219062d2296355869a905f114428142819ece2524417868705022534429c64b0d4e3592417c08d0122022c047869906aa0d4c4178853114a0bcc1a4875d0dba1f241418203041224d47ab8585128615642df50198baa1a6a497c6a70d35247618889118c4a15fa47ccfb50c6e161246bc74d0619162632285888e6b070c2a9428191f20a044a1850d0a1624bc48e87350f96127c48847cb880e367239ad0190fc63f32140c8d7126a25242ef88f91bd61f2c39a808b011e143449786ad0c3a0afc16e828091af235c3f190198eb24062834c4bb0cf141960a5905f8ce2125a82ec6710675416635782e70c29415e07b90559f1e153a829c6ad0d35413e042818ca09b1ab42ab504985e20c9a46bcfcd2092235c25a88f8a0933f3424c904587560faa821c34b0d3540f617e831aa0770d2c18c5019a032229281bc4070a0d40b62878fdca057076c2a850278eb60bac35d50238a1e140a80fc0ab083940762b385caa03302340478346a00f07841bf5001880e14027ffc56b00713ff634c86930c253fe604283f29fef1abc17383849fdf0eac2104fbf856a0d727d6c76f0f193e9e3f186789f3b193437d4f8d8d5e1a6a171c56b0ad200e2140c281105d0b4616882e29f133ddc2aa4f878cae3e1633c8f83a10a0d9a7bbc1df01a93dd614086dd0eb93d9e48e850b11f13d5e2b385849d4b0bcc1a44e9183ea09ba6f5c091011e378a6f4c2d906f9379e3f286789bc715742df4de1856a0d826eec09108621e026ebc09301de03526e9d03719dd37366e981bd1b99374e73981c11d4937360df8e909b93418c3bb4dc7871a0f546e2c3bb03a7074c03d4dc38ada172a6dec1d300f136d62938db188a214026d6c5e7083d368e06480c719d636862b686089b3f135c2a84d9d88a214842804d398bae34e26cdc27903da339a6cbc37103cd365605881b09a6f182c69b86088dcf15d43734d918bb2358a6c7c05d049d363615782ec9b170d4c18b4d8986f20ddc34d4d858c6e19f26c0c2fd062d35fe21487809afb00ec04f4d7b80760f6c3fa80789af30ac41768d778bbe184434d4d718bb217426b7c74f06c935b62b385829ad701c406a4d678ab615fa6b2c5df0d35358e30586091ac315b42e84d5f8a8a11026aec3890771355e2fc80d49aab1d843924d538206055a6a7ccd70765353611780170775351e21e8cea9a8b0cd419786489a870a842ca85f49a7f0af47c64d398ace174269bc56d0b4534d62ea85d09a6334a40e64d2785e60d0a692c6fd149a0d0a690c30d1a3b1d143b283649a3315140e64d178a0e14c2689c0c706b933ee0808cfa9a1f14ec23881cd21220502684c781204d341e09382110071341623381209a07050481581949a0312140aa4cff8ba2159c2ba822699f714240ca4cf983f2089a67bcd1b00f533ce07183e3195133b635e874299d70af43054ce987120eea14ac5d90cf50a4614a86990521339e14f8cf704c133962ec869a99c7165c1de4ce18756178c7d4858299bf0af406a4cdd9a3642fa66cc76906cd335e1ca83930c9132a6215844298f30af41af4ba58e8e1d0a5cfc6a71f012df62f1891f87561062416c2a10fdf0374022827f0fdd20a602e81308feb1b44831809e867f05443388338866f0cdc31d833e8fe308c483a83ba8a2306fc288400b8122002a3f7c08b20a51fb603587f080fb0a8403e47e7837a425a3efc06d20a91f7607290ac8dff10a437f47d7811642923eac0eb1eed1ade0dc86b68fa706e4868422d837208b23e8c42721c5028604580a08f9f0a9467447b78c963e0a03dc06700f501de033807680f3019c03c40a581160292130c08f04c106560468194877701b41dd409d811602721fcc09107f10ee603683b8877f01b41df43bd80da0ef2118c06b046105060348140828701a40a1413f80d204fa1fbc09107ed027e045809e8147022c051462d8c9618b2381c7e70e051e8e3f387a28ea71f9c3a947b18fce1eda00cc7df00311e963ef87a48deb1f7c37a47818fda431a35ac7ed0d691dae3f687808ed31dac3b4475f8ed61d7a3a6c76b0e991cd63b587348f371ec43cd47c98faa1f223dcc7d50f711af63fa86bc8f871fd43e147618ec21f4a3e0c7610f811e4e3b087928ee71d843b947af8f5e1f423dfc7af0f7d1eb63e787ac8f4f1f3c3d347158f9e1c5235cc7ef0d711dbe3f7876e8c531f7431446bd8fae18a200cc6bd00311ae635c80188d6b1ad400c46eb81c2019c37547cd80d636c23c4c0971f591e0e04b8fa68d07192c34147798c963e1a3bac64b1f11161632685848637193c18d431d8c9e0c722e6c6850b9908fe039823e84eb025c13a426d812e09b2137c09704dd09c604b82708e67025c7b34273812e09ca281c6870a05174634285d08a0b1a1c28245078d0e141a280c6870a010556038815482af01c40ab408780de021a0a9c07102a5054603881508b0719342c1458b8c9a162a2c3c64d0b0d)) (q (ReplayFast.packedGroup 6 0xfb48a6839d229e1994224879508d5371606880711bf1001e00b80071b89219e8b180c5222605640f380d100e2219c6fcc52f1cfd219e062886698f30344038806f18f214bc6fc4c79a2c60314889815903ce01cc0378e05064204e445b8907229e45bc6fd8e0122e2165c8b28c791bfd38168b180c5222605640f380d100de45d42978e04a2eb458c062911310cf05640f380270036219c8b9d17302624512711c88301a214bc71151139106444c711916d01a245d4353852f09a62072889d16322da0344067915f06be45fc40584d3222545fe8b180cf06be45b406884cf222545f62ee8582a28b01c40379144a2f7143446251798d9e1e141dc4dc99b92027a8b1c6ab0cfa199c8b88f1f22c6165c8b251778cd64432711c06f079a0f947115175910619f48b883cd1e3d45ce33591489a430bc4690516b81a201c4297916b0a5931e663c85a4a2e30344334852ea2df031403781590392079c7024883910645b68b68071092a01cc7978f1f1d1a3b8c23986810cce165c487516d81a201c4297852d0cd245ae2288492a2d3384c0b18df4a28b42848a28df100e201bc8b3c15b1be9451603890a100de37f2887c02700360d4c09850a1a14205840b38e44a14339340ae8e769dd342840ca4e8982c23ae26d0c0c5069e079a441c883228a056426f866902b2031488681e71d11220e8a280d1099e14bc8af8da11dd2034429780711106443c487516380e63b8a774c0731e96165c7745145a28a457c06884d30a5e033c8b1835f1e19368606880cf00e6199c33e85a30b4a1a9c6d0516381a2134c2978f1f221a199c8b09163076a4596496850d11ed458e26d9146a2c3241c28688e6a2bf033c0398071066e19ac886835ca2bb3f1c8adc36522b31da43fe5157803600a42f185e7044d3d9e1aa8f6690cf21e40e48866a2ab1d14187515384060afc1265151919a202c0e488b0a29f241c0e488b6a29b203c47881c91165452e038806f1d0a38340b08eb08b13162418b514980e601c417e833ca28f231428688cc9d1301c40378e891c22058475a5145902a450e286880ea2831434436513f80e615942d1513d8daa1dec1e783b9001201e22e4c5c70b92167289dc2a10fd91f7e3ef822e9f8706f47e1513987120f141dc513783d644d6154822e99ef110467b878ea267013c0768086a26318042b6859c84c70ae413144fb89f63fa23c3c3f90bea1ebc3c3512f80d20704376512d88a6186e1cc864882e305c40a846178c2e1a4430d512b87fe36d2894c1bd0202056c68151278b3616e40f7822f0e4a1d842fa51258992153a48ec0a908391f0e3e187428f3b0fd42dd47998ce219222bfc39f0f3211ac31186270afe43cc18747998f321e743dc874d1239448e3428dc1057a181a890c407083d447e2b28582a23b19c4246511b8d22100420e43af86aa179c0588296874f0e9c1d78038a233026404b8d60a22b3c5c70b83c91e4144167038ed907923b6a48cced31dba16e4772490b8cce443246bc8d70f7523ce10c831e8f2b1e543cf847a91d743a447548ef819a032c04c80970c6e199c88048eb91d620d4477910511e523be47588350a1a142447748eb9232242c28688ea923344542878919222f026404a8504a22b11b406680cb06c2444e2978f0ca223199c33e49198a2e145448c510f82723a32886c6ab0cf9442e0f18384a21302140c551078132024c2ec841ca20b142c48c51038bba1a6a45ac093012a22d2880c5d10ba6175430550ff8bd21a7a87ec5f70c2943ee1108584a1f312e487bc11b1fb143d62ef8d5aa1e71ee43a45043869a024c04b82e1208543be0498095036543a61a78093012a43a2876c0cd0132025441a852f0a0943ae3f187450df943a60f081b09f7319947dc50438bc20a5a7eac7c90eb9371e2168dc69173196445c4fb39f661fe245cc327115f19e436587ea9133091c1c2483b8c9e410a41ac099012a2096228850682eb20ec016814f0266024c04a8175106a22bc45c88250d26226245cc02d029e032c049809506b222d61a781d903612096412834f03b20dfa457c093012a1a6444cc899036120966d3882510fb193c7ea48259b4e20941aa8da50d3521c6049809503b606c2412cf0b10e2209445a84b112aa22e2412c65905f2024c04b8095115e3bb471f832703861d443a981ad0e8a1d9c08b8365061e09ec412487190e212c443e895583b6155a457c65905f23f0a41ac02d029e05d441d8157019622bc34c869306aa0d3c1a983590132024c00e809721ca20d47768e3f04ba09f44aa8cff1d9522be049809510ca226637481b290cb024c04a81b0907700b40a78157012602540ba88990dd220ec45790e50d2606c241dc02d029e2264095883b10ca1964178811702660c3c3a1889f8e8e0c9a44cc02d029e22640498095035a076c286889ea1cb19a47da4175812602540ba81790359405e38187f88cff19a4269867e827f405c09f50e383fa07fc32446b580d607ac35a50e1825a0c7a86fc65b0d3d4376155828721b307d413650d5855e0dc41ac50d380a6021a868c6ad219f177c30a50cd8b5e30ca865c5ad0b5230b2863cca7218b142c63550bd8a1632b23f9c7f30fc142b62858c1ca15701c424a50a98aba15fa853cf831eb541f6334907c9b7b36f41dc432b884e0f3c0e983bc86470c8c310832aa14b) (q (ReplayFast.packedGroup 6 0x487c5de4c5598aa142462f5297989a142462b52958b76402c94752938a162f6a948c50b0a1a3262947c5eb0cb61a727d3c2f10fb23e9a946c50d0a163272945c50b0a1a2b02944c49907e14a1e315862f0b3915fe25b857ea50b1efc3be528388921af2940c2e70c2d49fe174861c9fff162c2c283b11ffd49f6173837ca1e743cc18950b1a162187293dd15b242142de85b861ca4f319bc19e50e589a6439293bc56524eb19bc92252738a1a2f92938c50d197949be2ae82f10cbe186c3a487430f721af422f90a8a4db08247ebcfd71eb549ae2868bdca4d319e43f187b50e8a42a42348312a4cf1a9c930526583860daa931c4b51eb505161748144a4c319ac33e4fcf89aa3f3a92fc2090c370bc41864397872e186a92ec6a70c25496e89d92598b42090430b5257840644ea92ac49f096231fa929c209062516ee2b085eb0b75494687f8612a49f17a482c524d88760352925c2e10c3949061789240a4930b741495247857e0a4a922c23d0b45490e2f58a8c87330e642bb524184060c3291fc18f105d48f621d8618a47719b42ce523987d601541f852378876183291accd90ff948ce6ff88cc9faf0bc47eb52318d760c3c1788aeea3b30d348ec45a58b4a19e2917c5af153d48b63ad922b8ca6379a914c34d114923866ff88e0a44f37fc4585225806600d413a80d319dd488e01a8023026148860198fe8a43f14245df521d8756371290dc64b0d521a6a90cc6430b39485e2298038a15f42bc33c52158d5a153a909c2dd053547ee8fd8ad2a423197c34f520f822e063c0d9520d873233ba905ca4d1a4d48261cc83910b05481e22a8038a40b13342464c23896212d46115203896212d461252018c8618dc24651ff9f821a7a88fc3ab223d47f621d8608a3f7142456451f98cce16728fbc2eb062547d62f58c32a3e717ac65b51f18bd631a261ec5130a2a30f28e0c4b3238147be25284bb17f116962d287e2a3db115432451eb892e12340a484e6a3d3145c64051e788aa053482f51e5997a144c655428981d60a228f1c50b192924be325892ea3c31ab42aa51df8c561a6a452c64b11494776286884c9d4b3a9452686fc8fe71fcc33c51db8f4611e28ecc2d90535475e26a854ea3ab0eb42105147a28e3d6a3fdc7c90ff61a7a8e9c3ab07d947461d88420a39f16b465748419bfe21028e6c4af096230ba8e5c21d0b0947267318e4d0a7a399a8e3c18707d2060a462cdff118947160428184856707ec1598274a38712bc258849b18294706257849b135946fe25289bca37b0b6c14d51a5a102468684a869ea30f12bc2588aa099ef039467b478788621e1a893c29f224d3f8e32f8fe29a0f087c6834d0f8376343a89ec0e522790cae072832a80fb038c03e4f9f8cae3e7a8c2c0932349365e07b8d968e4f011439350db80d6461a705c3d51c150f9e1ea83e69293076c4a450cd8b524332836c0df013d35ee1578de49aa3177c30e4d4b81be35ea37fc0e90dfd1f5e01d87d69a9310948d0494386a6250a69ec04323091ade03486b69a77036405047b78d521eda2d3c08d0122352c6a4808f1a7a41b469d90db1aa218f431a85a69ba3033c03880731ba2369a80ec5d7203946ee09590708f1317143c4473385661cca8dcc059044d46de8d988a2a36b166c00351b3811a023c75251b1887a0adc06a45a78b36169c14051af84120a0a8d6c5df10b5215e6f58856a357134424a51a9803e00d41d951a78c8a168a3efc5670bae1612003c0070fbd3e7e24f844908f939fe73f8f9e89f730bc8658c288227044c27d51a580de03b469f51a38ae200e28d0c38b07ed467e02683d90afa0e8a8cec43909fa14b28cdc5d90ae610142e5514f86aa1ab48a75091807a42428ccc023225a0bf4098460783e608fa302c60501a6181a89cce591be2091c7284fad87ae011c06f842707123eb489c877720fe1dbc3c783a1096611027d6c3d7008e037c25084a707423eb422051978942129c2568c5ea32b465447884a511cd4656258849f120d44d62cd9134a32718c431584968d9b1b3434e51918e3a08ba8c7c1b901ce08ca8c6c1c108ee05028bac4ef03290f7e1ef9174a31706a434d46eb83721baa8c4c4fd083901de0dc80e100ed461e04781ef0d71461606d809ea307177c2c2518180de45fe7058e0c9a6301cc33685a280ef05846988076a2eb0f947a151738bba447a8b7c79708d545b612e8f58a2cb01c43218637092d458e32b8678a2a3033c358835e87cf0f7c1f38f448fdb07bc3f64a11854a28428a7c5e10d3545368a68e209bff453c8a88dfe8e53009c00d864f02611c663948718a2a301bc1e68e10a29f0f94702402b8056006c2f183b29c170f1c705514d878e38726ffcf1b00de37fa8a3c7e30e8a3ef2006c77b20fe3e54841800d028144ee2b28584a22701cc037824e9e23190c31b84928b4b1d1418945a18b4a18dc2d04e9583723a5273fc3e707aa3c72711c3df07aa3c42702c3d51e3538061e68dff87ca38326fdc6530d3937e620385ca9b8b179c058842098f307ac89d4883871a0fda433c0c502b2079c8a24795a2da220c3ca84cf228e0f9403783cd1c191e563ca911322c204e48b180c502b2079c013801b10ce14348b9886c90cf0564013801b22e621e23cacc791c46458c062911302b2079c8b6849900de219c6e2915102ce) (ReplayFast.packedGroup 6 0x4ca625c84b113613d963298f64a5ef2acc54b4c7d887a0e0a366c6530d9930f628a8c7c93ab30f44ea52e5a5ee4b949948c5e887f00e406a93df087d4f861ae8338a7bf14ac9eec1970a0d4f6e3509095068d2c0658085eb15fd490e9218a8e913b051c19b489b912a227424d889aa7b319c422a83050c914f5e7f481b2a7ab1a8c86f8ca70a2632e29e9cb950a122e2a9e8c0b108394f3e095831ea5eb191c19c506589ce419426e52efa3420d1a5b0cb610a2e2d7a5f2d2f5164112be9778bb9179212bc5f252efa5de12d42588bb0a383196c5a349d5987e145c62549cb9396275428b89cc894f470425353cd8686425435153cb8ea61fe29e4c50b17154f1e33593bea78b041c0848648a78706c49e0c0c903cd4efe1828338a77b075c06a53bba4161bf29dcc1e70359472e2b385db23954ede44e851511354ed603893b386ba0cda9d8c0a703614ea622c850295a72ac42868ad2a213076c0a591089b3f076c6cf44b7895a271a24ed3a9093a12dc2508c14992731c44f984a119254e1e9c3841ca75f142c60d53ada75a12d425c895ca75b2884260895e938b271425a84b9136d271660184c1138926f625a84c1137925869d6849f097225829d6ca2f095a257a9d5c66d0b3d4ea662489c90956301a24ec9bb093a274a9d3ca39148212844b553a5829e124a9d1d073035d4e862d48adca73f196c647539d94b6082456f539b84a2434c12553998b5633427d5c5171f554e5e09c8e8aa4a3194c3fb92509fe3070c7f8539589920faa524c50b14914e4e2858ac688c7195c2315391a6ce0c5a7d5c44d1f554e3e26b904ca71b13242ab538b94c2082457244eb8412197c92f933b05e21d342758628a71313548264fcf8cd63f3a1f9c08509ae0fca9c3c4391ba54e1608b846aa707456434f5381a46a48427dac6670d5213547da537f8d5213542ab537d819214c29bdc6a909b23ed29bcc4bf13812cae5958b16a6ef1abc16b8384a6eb144c3f953738b5e2a0a9b8c41303654dbe3368649234715bc8d153118ae24c4295dd2bb00714db628589d48fe7194c3f9536b8bbe1d5293ec6af24f948ae844922b0ff14da625284b1145d235e46b90a899db08241788ceca6cf084410f8038a6cb19bc11e93638ade168a9b0c6711fc14d7e2ef8420a6bb114c83d4cb5996a1434633535ba11e1102956c1a1083549a62858c729657142c5954fa78cb23e9a231d26908c61194956535985d2185a9abc4b9093e27329aacc950a16315a3d0c30f0f4211ea9a9c2c10f5b03043d6851ea6a34d4464d457f823615fa9a8c50b18b94d3e521850b146533b63328ced0c354d361048ab4a69702bc0da4c638a1a318a9a4d25f146d4d1e178811b061d4d1617886650e054d0e0c781aea683133c340533f8a26145463d533d8a121434518533b9f8e3f0430d49cb8a2614544e547fb8ff647de2ae85bc850708248fb8282a67332842858c64a5f3143497c53338a1a4cca94dc50d25354ba628692e8a66f03cc0da4fc59f8a41ae835830ea66b143455653338a123132998c61d265f091c1f6532d835e06c498fc0570261129e98f8bf9094e26aa990d321181612844d8532b819214ba7b2cf650cf14ca625e8c06a64f10f429453258442161a991c4530c914c8624e84b713994c7e25184bd13794c76097822506394c6e33e8f810cd2137a98cc4db0ee94c5e02d81b2a62b0e9c2c153138cb6303a189c11b06254c4611b85a2a61f168c12183eea61b07d4968530b8cde168a984c5dd22754c1e2ee858aa60b177492b53038a1e4a3a893c2230b1510c67928f310862449a97bd2f725c94c0625884b5097226c2946c50b0a1a2caa62ad28d18a94bfe1d58582a5fb178c8e8c0af23a14bee2b085eb0b794be62848bfaa5ef12cc25b8c26a5eb2cec2578b12a5e708a4978c2f10cb20c92977d2ef177d461e8c38aa115a612bc5585187a5e2461c25d8a92a5e32a5c25a8aa6a5df12ec5d552ed962e12d458552eb8a1a142c5e952e593ca26ec25789c8a5c70ffc20c52e1887214ba552d2e52516142455251ef9bfe202a8eed1dd1085470e97191c323de4b82974c50918a54b5697191c325aa27248cb8c48a5c74bac97492e2a5d730fc62f84a917f94ba624f84b518154b9e5fe850b182d4b969458aa691db143428488eca5c7309c24e8c86a24f3cc478e8ee11dfe3bc48938f24a5c331242518c06a5bf277428589c8a5bb054419b52dba466143446252d98b46167411d8608956714542898ab2a5af14b48b252d5897e129425d89ac90cb030c0f38864a5a706bc0d980ef03cd4b46155826ea59f088c2c352cd824240540e652cb8cde08f42b2859ea5931774497515ba2b61a7a88fc5e3223d47de8fb8730a58f134c3bc52c5a58a14342848c50a58b4a4462d47a18e8a1e82961ccc70b5e30da960c14f092d4afe2f48614a57b09142d052bb8cde15c432452b98a2e144c64352b7810e094a95ac2f11fb14ace28b8c7ea56315ac1098584a55f069421052ada1e642a2100c2370ae20802955c43b0c2d4aa60738c78a54f4a84952c5410a6a4a8e1b391591f8d4a867ad90a70fc214dc7b08fc6a4131774904500b8bd616ec80590dea53f177492e47558d5e1d5294ecb150a122c5a94dca310a1228ca94cc2091a41499630b85a1048a0fc290cd2190919487e15f9264977b))))) (q (q (q (ReplayFast.packedGroup 6 0xea42ee8fff1ea60daa8f2cf91092d3d4e31b86430932470c0a48492887f051c19e436b8bba03e42c083a91ffe048c322863d0c862f943aa836b022a051c0a4835b23ca10fc7fe85e90a5613741ad8f651ea510fe2ee8fff02924744958864d0d3610fc9f651e5882610c40d9436b8bba03e42c083a91ffe159431b86450c7a190c5f28755031e042c8f2841d033a0dac19e8c7d867608e41ae436b82460dac5a8c4dd030d0dae1b582bf0c2e31f424b436b96a249cc94d836b06c92d4632986790fc61fac3ac876906ca2d448f586cc96a350348408b50a3cb042c1d48be50eaa2b9c7c882d5092e0d749f440f98bba356c07c51c189de3f727a9cc3d1e7d2f5e16a85ff0c2d1e1e77d8f4f1eaa3bac7a98597071a1e1a531cbd70a122f7a1b5c7650ec61d647b093c923820d1c12e91e481f347442ee92b1075200e42c28be506d61a4c5318459032e141c20983ff216203e2531c0fb0862298c26e91c30a564dc49d9cf2f1e4a3a8c21781bf09ee065438686d307ee0e3478e53718246042c0cf818694c710c43498123083a06a430e8247276522760d1841c886333bc21d8ffc86d747442ee92b1075200e4091836b08b2065c9b8850686d747442ee92b1075200e4091858517ca09cc3aa836b09ba470c53193d3028e49d40c48243048e227421853d386b63c2a5b0cb611879298e091841315ce06cc123810b03110dae8e885dd25620ea401c858517ca1d54326814914c60dac9f1905d1f924fe21b5c36b007147ae580908128350dae1ad8da7083a4f4c054814908aa048c0e1819d022a18ec24984990e3e0dac6bc825105764ef421e91ea86d70d6c1018617057e09042cf8f0f06d6501c285942886d7194c33c87eb0ed20dac5808fd724854f4e0a48123040606bc9d98187031e091c24c86170bd23d949e9903915a5298e0a484550246080c1d48be50eaa104c5738f91036606d415f82d5048e47aca0b91e706ba063c0e1865128de298c856940694c719e48578a630fc551be7008f08a3a317748e84be58eaa17742b385830b0a080ca088413080251b407c93b517c903e604c80d5277a0ba407c546d85aa17ec30b47558bba1d52a35c41325723e6c73f443f85d20b5421f5469869e07847fb53df84ba349a38cd3df20a6091c1208718a66f39fc0439133266d4f862c5858304824f82a33c33704821614a32c6450c6e0cea21fc611087d518e043824ea8c31334788545f8e0e1b429cfc653273d51761a781e103694bde2878552a5db461c2b5933b2816143c09994169b6b36d406a4be59082489c4708dff10d648cc99d82f11fae14ec36343139f9a1b343f189cb25ee27543a2831281f3020407c456ba5da2f9210ac56b042a16129f0c6450c6e4f82a2dc5f70bfe09d295cc1b5036204144144c9d80be04c261ed2b9187a3272991c45307353dbe3389322844b08947b75459a33a1252a25c353036a06c4093944aa8af0bf483d51ffa3fe1bf2a2ac25d068d514e290882ea2cf143c35050a1a14237f48b38df08f871f0c2de5451899a14842a9544f8bee1732a26c2791a4d1a8e2f4850f0d4547b633691eca897025401c54498ace17742fb85cd288f1ccc2d054459a26079aa21c50d14a1510634981b480c704a40315293a5262f22910d22104d94b5e7788eff04f63902727c0991c9d419632186370ad6419424b817525ad4826349861495cf48249558cee94eb1a1c9f18798942f28542868a1694c71d643a28a7521021bf45314a7594ea3f5c573543f8256079aa1ec353024e065c0d9543b8c72168a9d4c197275150e615582708f3311443cc511da41233ba832d065223950de15582b10b9950d6155826ca7ab09741a15235a46a4f52a19c0610b0550c6023906ca85f042c0a753ff9be6202a727c391007139267248b63096a2dc2724c4b127fd37de15e83609be737dc7278df302c2392273ec0fd0281380e170829a9bef380c6fb81671cf9380e0ad815d1c054f269e48b7aa85b0ad413a542b82a20cf2a14cac914962e2ca018caaa5db4bb425d94088d8f1b1c18651c18d423f1c8e054278eb21f6427a8344a73f19749cf5425825606227b7c3531edd508e1a986451e22250c18c8127029d50869708506a83f06740d0818ca83b0af4306541b96ae16b45a65407a80e28e2a0cc65f20912d465a9851316a1505e24c849523854b5e31b864323d64b5aa0ac52d01a60d72a09cfe9035d50462b385dd203a17440fa93f4a81f100c20c433f867e0cdaa06caf90a262bea96bcf9325ae00e2a05c61b174a4122116ce8b1c263bfc770822d1d6d50265828b0b09622c4aa03cb7b18de2ac4a01c25d27753dbe7b793e728052d863668fcd25ee43ac5b054058cde4f8c3245403824e0c62939d2731791500601e80788f0f16e43c353ff89762d729fec33d27f7043c32453f98ce247b29fbc5850c8a0c5a9fac5d10bf609b29f9c5850c8a15a42b5831d27e3049c01c53ef944a12c451053ed8c2e177430e86ad0d1216147ff86430c6e31f48f593eba3864fa626e8f0a98fb31f421e81970a594f9e17f830100714f8e18193e2a76b01cc06793b4a7cb4ecc7f44487890e1204324529ba53629429d9c14903054eb69d692e4913b22743068f93028e4eca44ec0cf057a227401c53e3860a00e29efc6ad20a618547f38da6a6534ca44d584bf17f9) (ReplayFast.packedGroup 6 0x45ce2b385d725fd453630888791265249e039807111e3191431b833c919b0bcc35e48799bfe233403785a923a6249a426c84d10f2126430889330cae19e43f0879f11e23e7c2cb892d00e61684846c5e91ec93a3e01f8cf69d0b038c07083689c8f109c67b48798c2224cc2368071232a3a2a426c07300e23a0240ad08d00f5184640a807300e218447404815a466457c43c87950a1e2052308c61122be21e2308c6110f2a143c6ff88cd102b2134483847708e204e440a84db1e39213626790aa8c231e5428780cf00e2184440a915f109a48cc26d91ab2632241c1af846f1d1d21360388e848c2301cc0378e47109a093c10c807300de094406780c500e23a142cb892d0cce4474485867d0c220bb2723c309109a0564013801b11e204c408d80711c8e165c496890b10cd44fe17c8324a27b178435782e10c2944863379148a23b01cc2d050fb80e616842f486cca16f11b48ca8901093624ca83cd0e304e93c560ad8f14a0d71754a274dad816236b2832c353279d41561a58ff6a01b0d4c98e4fc38d624032393c0dd0e4d3e462ec912092931aa44a442158bca08520b8c10302e13d4e335937a9e9f06dc7e14511811a1442006c06900193c560dc8e7c9b7b0f6c02080788fa7058489e83cf1f2a1f4c00a80051b793bee0298fca9dd713441f842df85be0b3c06a4e2780a2021a49ac351126937ce2c192b1074d308e1588de495cf41ac1b349c5a16e184a416c56521f51e1e18283030cde44fc2b29365074e4b3c9f147199846300c25d8c5a88633994709815d1d150dae77f8ecf1c8220b477040f98bba03e41a9822127ed03e62ee80f906aa02c410e921281f3177407c86ad0eaa187430982bf0bd210c41b5922711c2194c8ad44318bba1ab4858861322e6160c20c8567246d0dae2ee80f921ea1ab430e82e9086242c4309864d0eaa474495883a900721c6427180d50a4a17f48f3836b13891c662ee86ad0c3a0ba40ed8f8f23c110c6356905486d71ab430e82e92162184c87a80d50a4a10ec2aa841d03521c62189c0930132107a07cc0f90eaa47442738313004e01bc03880c50262079c46288e11bfe4c049ff431381f21d548e885dd25620c4c2c585830406190c2b4836b08621a3401c93a925c614ba346c0950132141a218c6370c86139c41a848d1e2200e4287814d0d190dae2ee83130b0615a495880f909ce1d548e885790842024c01c836b23864f4c218878709ce44cc8e183e70a5603ec78a8e131e3a3cbc7928ea300820e2427b81bf032a0e8c3b9870c87cf0f9c8a647878bba160c2b3920d15ce034c9f044318eaa03e427385dd0b06159c210913323864f4c29592b104e618dc322810b020a067419d8df306ba3f9c0698239223a272c3c3436b8b0615a42b390651f221062189c0f909ce1d548e885dd25620ea41b583130c86159c2b28581138a10c49d481970a0e0ffc2978c7d829a3c42218c9c50c6e190c1b584e71c4e31f4218852b238603ec27393b28f0f3bec77582a50f0d3cfe97c92e68863104c9068431278531f631b8645021631f41a08d1306ba021c16a824c938b271406382d5256d389e83c89c5029a124a4e2c23f28c60ba4125431381f20c4c2ee92b123a21d541d4836b08b2065c28383ff2752143c2ee8585040600b432689c514ea14ba4e2c4e70d1b0d6c7859187267615aa247c14d067911567a783d51c4d0c4e2ee8585040603e424789c50eaa03e427391eb0bba4ac418991d10eaa03e41d4836b09ce193422a91e5021e040c0868f5325a61a3479f8648a3cb0ea422a85dd25620c4c2c291d10eaa03e41b5802d09ce19349e993e323ca18e431f845b067648d412093fca46b0d7415e920925a5479629585dd0b0a139c32691e51a26434c010864906663b847458f2f1e3a384c2cb847707aa303a8f2c4e71e1511562ee92b123a21d5407c83a906d6139c22a814d27a52f9621784f71105115622a8be4891f0c4c2ee858504064ac48e8875501f20ea41b5802d0c9a1a14a249411080251b413685cd0bd2123c8e192e50ca64bb45b0d3e327f1123e2ee92b123a21d541d4836b09ce19342478b61021e04343248f531e7f0cd47854b618bba4ac43aa84e7075247441b5848f0826161401693d327c62d8422d81b3035a1a4c30e8d7b28cd2d8601681150a56080c27380d506ba0ba430e8f3f0d2651ac5b0448f805a1154247810325a60354349927e891f123ca0a8f0a862717742c2820301f20c4c8f289c5a30e4b949d689c5280639228f2c75501f2139c8f251eba4ea4f4a8f2cf0b1a260d7415c82d527353d4e3398db90c912f96249867127a50c4e2ee92b123a21d5407c83a906d604140858585040600b427394492822104c200919d28b251b4a0b826d01aa173417485e90c3a1a4c99b81b503860c4c91a929286d700e464e80950126030c9dc40f9a5b647442ee92b101f2160c321863d0c8a15a41b591eb00723e4c04a80990706445a1b5c5dd01f2160c2b486450c864ac45f2875523a21084049803902463d4c1b58115028e05245a8c4dd27a50dae09185dd0b061084085819d16a215a431b86430bba479420c40f9a3a2177495883a901f2190c322836b23d6393c01c80950a0d47ae09193a9032e0454283814907fe14ba1b5c0f907521d548e8836b019603341ae852d20ca4faa1b5c0f90b02)) (q (ReplayFast.packedGroup 6 0x12c425c89e2a3f7192c32791fb18e2520e325811b13e5520625c89ea82eb2a8c317862b0c6216742d18493091a08f415d843d02ea035404183f0a8ff1a3c34a90b0a8fb07640c6547b8c9a51e663285a918d1311624c8fba954718ac3188071092528be3258a2f08ca312216ac2d504720942517c4650c9a1a3c34a864f18822a8c2d48c471886184c30e85f705ba3114517820928062db282bc68f0d2a415aa3bcbef0c25415e33d9057209951d6315868f0d2a18c406494739f1e1232a38c9ed02362b7a6d0c04b1b410d26179825d069151be2ed856d0b99491e7ac836504aa491aa35d3c50071308e10e85e50b092d865b0803897df10f46114b57887a10e46e14a1b94362fbc12e8b56a8cf105c8c541d18a7a0742a31c6990361517e343869aa59b03f40dc92cca8b310f4a03506b8ada41aaa2bc42b1f89513e2f1858aa89317dc6e154299e0a165c76b44a1991e27b42508c6aa837100c1cd52f58c724bd2a0bc66d26224d8c01c51b5886a46d2a0ac0d900f5504615b82748eaf1d5c7ac47a38ea61e8c193862708f9502e1a58384a80f0af4304473d8e2a1cf28b4d16902da058474553ff820205029fcc10103294fde1a781b0a7db438c13653eba1c61e0a003c597000d4fa61c6842d07754f8601d8078a1b70a9486d53cf853e0b229e4c055010e0fa42ab47738ee61b8a9e1c66b0d014ee61aa85db243534660748d18a76f042c0a853b380a204c28c8c0f303cd1c962ca91370e4a1f042d84d5f8796357a487c5d7121d0ca6034806b0651436e86d9190a75b0d3416c837d0d220a4a9d3c6990c394dc60818152a2ab046c8aa53418576181a99bc4491f4e15ec7eb531d83b20d3c7fb5319884a110a97fc061044d4bb62fe859ea5cf19a49a04d8584424b9c18b86990d2636142c252e78c76191433e86910b0948ae252922aa5c74f9c01c812506313bae0428eeaa59f143c8ae529b8442159418b86990b09405e80b86a092cb1a1c497495fa5362594258895ea56f28e452884b312d54a6e25f84b9146525864b093a6a527193ca2b47a98a3e065438387a8a4ff1a142ec88a4a46f08f433792358ada167a919c34b1b01484e1a5920d84423602206c40d0a0147ae11e824aa3bb1c6c1254207840e1bf28c0c5df05a20ebc6e280b106aa0eb414d81f5007145c60308e4ea2c3197ca0550d797ba42de2868bc09f67197c7d98fc69f8b03ac2214f1d80ce435a773c19528be01e2736c42d071a0ee272ac0ff036e06520ffc27104da07fc2e5436f86ea0dbc34d4da187120f1423383a0921f159c2e648aba3021d9244dc0e300f5222e32b8fda90e74584439889b093248ac30848739156245c3ca8611113621cc487881290e722ac4238e551156245c3ca8905108e034429783df0c22222c886887305e23f1445b488b8f2a01cc038833d1116191c9db8503031e409c1a248ab8c2222ac4a5885c915718444a588ab02b236824a5c5150f2923b632e8fb3211122ae455861111da226c3088795121f136c8a048ab8c22208487d879491370344297861122c214543ca90b71e5d222e17993b687bf222c3348795120a18e48b88503031e1844335894b121e14ec1ef867523d6226c453d0810eb21d941b3488b8c22243c44584b107be46544598611121e222c25884990ce242ac287886d108601cc037915d22a64cea445c90f09320f7c308807100de47ac42e88a7038614ec0e48821216e061448b81170ce2222c4558fc7125b3f0435d48a787be47ac48790b7114e245c28786712546222a487d1dd121e1e54496490f87be477430880cf00e6143c73688a70cd6199c334835f121e37fc7358f1d1e72165c7734f1d8cd20f7c30880c5004e006c26d813103ce451487d48a7922e19c433688a721553a267448f1ca3d7184446087950cd2145445b51dd87be47748a1d1430c21477630887f30a6e19447c251438a1a22ca744c5971dc138567468e891c2921e66ff88c887bf0f7c43c9195228546063ac914ca287450c3f983dea2cb165c40d514d85e60d128a1d1dd0c220f7c43c86511cda4edc179914321f612fc72a8fd8a2870bcc328807100de46547ec811703b2060a736c5150c21395608d88e69c1703840e58d299a5201e21efc3df125936863088e5501a214bc48b90b71202009c00d88210262138408d8e6c8823063c84043df90f218e43088dd1004e006c3ca91710d561dd448283df09b604c487d91451b42140445284111acb01bc1f643df8c5618440378e6b1aca00ac8c08e0b07bd241630885150a2624128a0cdff1cd543ee28a88129cd71454464490780e601bc4834e558a2a245a6b2cdd11ed1252e28a887292671d641a1487990f21844499807100de252c0c59142929707648a149338c2224cc43c807100de009c00d8159097e04c421849338cd224b630888ed8a1a240243cc66d0ce219a443c88a79296217448080270036238426888210262046c067807311560d8435d87431caa39ac7b0859b21bd21e630886712282194424c86110cf21f8c3ac88ed069e120c3158dd1105e063c84088a70d5e3592426c50d0c231844499884d10f224b278fc6712291241e1738250909b21344838611126601c469891651e22143c24c90fa909b01cc8a6892d0b4217a4426846d0c2224cc068852f1eca11c42398f1ea3cb01cc76d84771dc5) (q (ReplayFast.packedGroup 6 0x43b433693571f9a1f843cf87b50c22194431c8991016204e4a79847b14f616bc287943d16c614041ff840323022e4a7d5c66d24d219b49ab8fcd0f6a3eac28b8b849f5711243f0879f0ca211ec09c936c98971d1461f8fab189627542268b710ca218ec17c8b17202e26fc2bd86fd12862a9a7d5cc3f0eb218e45b88b17137e2c8c553914d031e2caea108502964718ec4a14b1785f204e425688b895f71d643a287b50cda497c57d8aa7162e53e462d916d16e12c5e61f863b18962c8c2568b169647194431d8fcd0fc21e7c7d58b17928626fa57dc7b50e8a497c3ac866d15f62ad424f928b0f6a18e45918a7a95f72bec24f8fcd0fc21e7c22487590f6a19b433786670ca218dc31d8639162e2c8c4a184e1132204e423d850f2752054c7454b23a102063c81187f2962f142c5c28f5904aa09747b292910bd2425a57dc7b50eb219b42858c7329f2320c8b68b7e90ef071c0e2843726a51ed6337866d16462c5c24f94fb166616bc59c85df17ae1ed4a7a8b2a8f6b4dac2ef8fcd0fc61ed459b887706aa02c46e282dd05360e7410190a890ef2cdc57d8fcd0fd61da43f1875910ee21ec5008aed06b609c4a2a836704ba0d947b28ef5036e0b042f68288a9f719bc333911f01f22ce2a7cc5d929eb19b431c94f520014e8e9d18182a9ef15747d354f596ae14baa79c2f122aa1f8c7af54f1880e35c29e8c5e727a15386322863706713e362f2821d22751c361a78f8c8dc3039ca704381869e0e02369c42901be13dc0ca870d20821b4c37083f70012027a6bfc0e91afd43361a58fd289f713ec8668c3aa9df016c72754ed8c0a182c21d85d0814f029c3c154eb8db21e4c22154e9894a12c45dd54e78f1e1102a72c17902a1538e1e79328a9c30a8c8414d4d8542109c1e6859726021e3c83f8d2d1a99537e21d82b1120933a621383c319d153761ea9074a91310e4a4454db8b8e5042a6cc38d07f113e629884f909fa40daa6bc5d91b8542ce0dd90b2a9ab03840b68078801b00341dc54d387863572a68c2a305911c06380877f0779533e23b83bca99b03dc6b554cb884a0e2c1fc5285a50a16ca9fdc10d27f542ce21490b29a2f171c68b490580de2412843ccd7210d53260bd94c7890a4edaa62c59707754ca6072807a9e8f3d1c1dd530181d6111289ac597045d3d1e94285b08e5b0a9c130872d0be91fb604787ec802f166c21a907f1a5a0eec00b91348f9f09e43e74d559aaa08ba712d02722991b7e36f8496814f0d5405381b49c3b389470e83cf1e8d38961e183c91c494b9697293292602130425d89bea93712e425f8c56a56f178416e949a9cef3adc6fe81651ced1b0e07086c292bf257c95b505da7c64172a61c4512001512e1c490749abf109c6af508fa11e110a91ac5f7246908ce119800d271f00541dc531394d628041048b32a22f14b487680d49f1f1754a1b85fb0c2939ae32e93129ab730042858c18920b03d406a48b189b2134c2954377803a1754353861d06ee0ba47c7480b80be1bda1bbcdff0baa2414342921b0baa1a9c30e82bf1ab62414038806f1f021364405910f22be4284435837722ba22c26adc6a70cfa143c482907d0c7240046ff88c90a2e232a482c9050f2a143c30880711bfe39ac289849708a2232a482c7950a1e18e43349001120924c617382529243076c9c748ff8412500a45fc23d04a120b609590ee803b43d400e8d5b0d3223fc2868871126100962f1882c803b009400e48899eb63edc7ac401d8126025400e81ac804b43d401289210a1623fa012d0ed03c2445c28781c3004a43d445f92a3111100be3f28f5e804b032c87681e106ba025404c85070c8e18e4016883502a20cea00ec025012600c4016801d005e512c09854c18bbe184aa5fc69310c952f616e86149edb179c7b654bb85fa08846c554b98c7619142ce4eaf9d5e058474154b782ba396a573c2f315cd52d62f18d5a8b0f19142c354b38d4e4442a58c5e32275469e31d91a6a95f1abc41d54ad81960d72880c0cd0196026404b9100a95719bc1b054a98cde529a6f4c34d1bd1529e11e85a30c8a0ce26b1d0f51ac51c8e06680cb0c121c8c3064fff8bc63ffaa52c037006a0c1aa51c21920c952862f0892ea93f0ffc2918500a93b025c04c8d38a9370d4410c8292a7074e0c1b354998d1e13342ab504f89a2413aa4bc43b19d5525607990d2a92718bc3159244a9231a3c34a861ca91f16a44f5548d8c9a193ca45d3a115ad522627e8528a1cf439c2cf414381fa050aa41c439087a172a8fdd1fb03be4496347912501a951ce150822e9b93109c220476d8f0a1db26dec0df1b9239b2517c0e51b79131623284c48a4f307c8e68bfe82eb1264517817528e6149aa3fc759210151ce08b86970d1e1a5430e82e921de1a3c34a8aa30c5618c4a3945278a4e11949bc45278c9a119460285af18c9123625c89b882eb12645178aa30c96193c62281750a4e415c246948326f3192c638448da8fe1232892c525224947ee3478556a0af126432693790972522482b91fb13cd522625c84b128ea16a44ef537989321934a3d9057290e16a49bc8c56a90f316425f89c2a907520c572548192fa08244f45475896212e44f051fba8f616a4a40448d891a149e08b869721dd1236318862b093212340ba8aa32512020c06a85250a4e51d48fd947b290b) (ReplayFast.packedGroup 6 0x343a1edc2a90fe10f161ed8e1d07a60f2c1e28e1a87b70f6c1f183dd07ae387a1f1cf4307c638621edc3db1e892b561b3908526ed2b3e3a98324958b0d3c17281dd07092aee326910291db0be44764aad86aa52821dac3b5266a2b3a54ec2f91f712a3e32e836522b21a82537c6b10aad25e621e860890b3045c9a143b5876a2b8242acf831ebd1e8e2569396876b2b141da885915c50ed655686ad10aa2a742a7849923c2070c56d84cb157613644bc83b51f862a3a1dac3b50cc2499c53781390f461d9c1b34ac58d5a21648888ae290b3215454e867501f216bc56a48559e922b8c2ef8aad0d5a215442c909d0cf6184c8588499099217a455d91d7158a145c36651d78d0e155407b80d5087614142808631033e1a6a84ecaad24293d2655686ad23ad2ab635685df0c262ab4571850f0bd23d2424c86cc955b41f455d85df0cba1ab430e82bf0c2617a4556850f0a161a7456287fd0d0e486c1a7876921393d262ef86ad10aa21644df855687b70f6c7a454ff99a217ac6694eaf9d5e3822a7ec33f029d1fc621a859b0fe1102e6da840b01a951de2b380f922fb0eac8be53218ba2172c15b860a987f1ac441d49bd987e12a44de4c3f987e12b425c8bf8987f26ac24f89ac937f51dc30e44a7894e4c845fe89bf095630fa360c08f0d8153ee02f83b2a9eb03dc0f354bd8926040c9d254ab84523e8a188c2f3062152667548e8102c2381aa30c2b9047d436e0f790da8e9f1d3c192544b85f21f623b9c42708850e8602383a10ee6027a872d0e50c5a262287fc5590c3e43fc2e653f5a9e2190c81b4cd99f9a1fcc3f5853719b14dde25f8fcca2533ecc3fb87fd0e8a1d643b486bb06ce44a41a250eba1d63f32362c06d0d8946762529162a0cf0b5c35783809a8f1b9c69a460f9a8e1a5430794f5057a52f47f3834f036a419c9bb919d08394dde326868f0d2a193c9c6949928961082833d18926f9351e15e8d4706c1368e5ff84b91365351e30794f51fce0d3c21e8d470a5e1ac46c7c2e50709351e15e94bd1fce0d3c0da81051fd2183ca7a9067012a10f433893771a8e368c3cc832d26c629d40288d8e9aef2dec2868b94997f31c4551c50d197d183e15e94bd1fce0d3c0da8073057a10f4551906f0a5e0d843388d370d5e183a551c071069e10f43588d770c1e14c455194611a6253ea307c07300520d3c15e843d09fa0d841c289272616351ca0e82e10c1e4fd26bbc6b100e6419c1a782bd087a1ca4a7d83851aee52ac69b54fb887a351ca10941c95472a8c26687288fa7109c3e954f983720732a7ac2bd1a7e0254a5ed3f706b91bae0b086eaa90f19141828303074e45f2a3fc6a7297951d61d5944ea897017c91183b2a87b017c6a7405b80b6353a80acb6303922d32682c1691a32405468243c98792485a852c42f214945e6a71842722f14aee0d88057035d485e0e98e6c9fab042490b45bd8b7a3f541a1529385fa4a4c95d54218d5a40629ccc64f27ce369c3244fe18cda08f47f0814b0c8e124a9b6c4d109254d5e2e88413053113ee27d93550b5e16b46615355a732332a6fcc5d91bf13ba601b826d04e60adc8cd46c5a89610d436240db808e036c7744ff989a23fe2893c5df20a5406634290189be737cc95882e3074e449a9a9c4db27853f0630d8fc12421492e35785e12495355e2fd8d569fdb0d449f3831c8b0f161c7f65291869648cc02e8fd286370bf4096831aa5170d540d75269847a1682926c56f0b3946fe2c286991b01465e17e9360a2d30d4410c8d808967465c25984b9097e30fa803c09900e60aec9264faba8ea521a73bc09908720352710c6910d320df2259d197190e465c2598c489b8331dc28a8c969a074cfc64d4c998a2632da639cc7313ca272424d89d2886310c464c8e4502d637d264cc16502be37c2639cc7326ae26fa639c4b1237d312e31c864706752bee358834f200d0f6e70e83db1c41242634294591b811fb615287ec8f6b45a473b455f831e141c1fa900a82771ed433686670c7204ec4848c730abe2dc457d8c4a8abf1ed42af849f1f9a1f847b08fc70a1e242431c8503031e157c24f8fcd0fc21d1c31d87b51eca17a464c85a104524bc41918a7b0272250c4c84c99893e3f34a3f87e298e7315c5c6925518973f343f987e30a1e1d642088502921304ec9aa866d0cce242457dd11f238524267e687e11ec2157c3da86511f1a2424521c5171fb924265218b850fc23d843f187590d3e3d642f4825504ba243c64c455f8cda04ec63f8667223e03e4642413b8f6a19b4328863b0b1a04ec3a887650fc61fdc33c8f5d0abe242461f935712862ad41788b7f064e0c9434f8fc70fce0aa421b8afb263a2f3257dc36506ce039c63c87ed277527360738ffa8abf194433c863b093e3d7c4df8943154e0bc4238c32708e23f1a09dc7b50cda19443ac8afb18963eac17c89cd093e11247e688b90fe63d943ec87e1027a04ec28b855d0abe1d1c19282a906f73d64840826106f606524e6c7b51f560be43368c4b0eb218e42858c73139a0564840818f0a06340c2878fb29a071f9c0808d02939b19b43da82f926ae273445c87f31eca04dc09a843723031ea48404fab8cda1ed46258fab2302142c5c251818f6a19b431d8b7f093e1124a7c8b910aba3e9c4a18a7a9f5719b43da8afb18963eac5bf8a0d0892)))) (q (q (ReplayFast.packedGroup 6 0x1bc038801b02b2009c09890a103861942423c0c502b22104403807100de009c00d859b026210c485088670386132442a88e68ca32154423459b916e2402062c0cf00e601c403780c50f6a52648a584990ca222147c591210b3623da442c0c500de01c444286510f6a12643f9488580e201bc06287b5110a056445b84e10a1e4ed42aa91511d5d2216062807100de1ed4420886d89922132328c8b7120221340629145116e0564887886c818b22dc32880c502b2079c1a9886d8c9e374489389568ca3070c403865110da2244853486d818a05640f3884100de13241f84651818a05640f38841019e1944264835d276a3c2c25c886c8ca303140ac81e706a6070c3278807110a45243288f85112312e425688e6910b37448938884908322dc45e8841118a213446288e11bfe01c403788c123de1ed425c84e31f9a1f8c3ac850b1196514c2908451031e224482f908110d5230609588c0908322f44608117116e23846ff807100de009c00d8841118a04c40c584990a1a184426688c9111622422cdc59b1ec922f645b88e1100e031485691ef03ce070c6ff8dd1118a12e446a886b117a21043278353224e236a46ac9271bfe01cc1b387670fca4c2c33c865511a942b64628fc583b621327c5c35f1d5d2306038806f030642848f748bd8cb219e43f1874500e601bc178830d22a642ba45bd15f019e0314038806f06be22f43db92e70c221e5445b90fb03ce3aba45bc8b700e201bc26d9424917b033c1af80731bfe236c353867d0cce50a446a48b78f6e4b9c43948b380de4a2241ecdf90c864002403c8bd22863f144608653215a22dc41e8499095a41340ed8806907b42b445b8fc5118219e43f187971f16489c03784d7100e22cc22490bb107a046c1f6839d08d542ee6e8864f06a6449a856d22700de1324a0a4fc5a44e01bc26a94149f1701bca0a4f7d83ba4ec27b7c05f262d0626037807103113a5e2e585d1056e4fb215ac2b526d93a561019474947b17a47e044d389a619a43404a33a6d228f424f8a329cf300d401390711a0e360273ac1b50d321082739ccb104ba2e32737c6950d1e184a731d2c319a52b0604a80d495672acca828ac0992f325c2858c588467306c2858c04802342b4603400d8466004400647018e02050221ad25518810ef621a83bc8c7f19c42498f110c7e191c5b04e618bc219ea5b0cf6f16c131ce2598c729cbb1a1c3248e5788b2395a72cd34308a6481a72bc4570071394621584449c9b159c725d43b264124264848da684c307bc15282609be337c40db81bd1ce937c674a8e6e99c7338c0de81b91d2d338e73981b71cf12f964f3948f13e523ce38d85cc8fe352dc704435186a223ca25bd1f3197509be3999005067107ae24f84b6816f116408a407b9f164eaa003c0972361000e7268e671cc610a41e08e5f016e37c407281eb00063964150800680070394214806b078203dc5f284410a66392c3f887770efe40fc36c8ce31c8a070400186ef053a0a941548e5b1cae39a41b8826f03ce39440ac90ba8007000c03d4e4b8a6611dc7228ce382f2365c72d4be580d61e3c3c6878b20fe40fc3f8846d08ee3914a72802d0216392c04681bf0f020a7415494cd1cd210ec5f28e608fe30f0467141eb9be203942148e650a723df467b40b79cbe398c21483c10fe21ddc3be907f0ede403c3c78e5d1cca14e422080b701d6396472f82471ca207ac89a4e5d80ea0f041f48e5d0712467c7e291388fe310a43f84e4d9cce398c21483c11c9a472407484410f1e1e3483f903f298a0a7415282a10552395c72c8e691cbe09bc7288e8f1be21fc63f88e5d0b2e33a23f8c3c107d239942378ce284df07d4143826f0fe216d4a6c8e60a98b398c8e48e6708520f0472680e908821e2c3c7907f037601ac3c080111cce398c21483c1298a397aa82c51715693d8e7ad8f63242151ae037805128d512462288490aa0710ac144550186b63c22a6fc3a5281d534e047829f2105533e31d86450b3d528620394d69157063c455474f8e9e0d9a455c8ab06cd51be349854f0aae143ca37547b8d261d943fb836727fe3f72a37c1c325454e9e34993a6a8930954a37543b8c06370aa0ac3f1244d40d606593e320694176107821b007140d6338903520b94ffe0e192f6a45f48bc57253158c8a0c1498a53fd978617ac5e253f3a45a45327c1cf831f994f860a48f10a2530be48948fc6a773070c57353978a424852496c92d1fb94de61019038a6ef0f7c8b55023831e408a9b6c63b0c6619043239078a03742041a18d0f20362842086c10d02ad438e322863b0c82191c87182b32822167a9b1c44d0a2e11e256ac1c915a94d0e336936c8b0f08842c353358866533a6afc0e91abd1b0e0dc86c2a2eb06fc8ba525d8c8650ea7f7c5e31fdd220e2168882a4b7109ca69524d8cda49328ebc09929bd46662ef8418a3231a149dc5159a8f64de2881c0d927c1427601d9414a10b05dc8c84fcb8cda4d8a4dec5e113793d262ef925c9adb175c6b64f458baa51227a1c6850c6a18f42d186049df719c48cc4e1f80de3bea70ec35327e5380e18293fc8f331a1c3cc49bd869a380a24ec9bd0939386e2ee925a982f302428a8c169c3301747e54d0f837a4ffa050c27b01412b8e1aa943495c307d43c14adb86da0dcc34d47f1856e171c74843e382c6) (ReplayFast.packedGroup 6 0x92c07a80869c8b50bc9694e1d849624141274e19841228b20c8c2e5032138562ef8007a42a26fc2ab40038006001a560c003158118fe001863e9bff000c72e4df38006395a5b0c00316c1379e0018e589bcb000c70c4dd7800641726e8c003206936d600193148817000c20549bf800626fa0a2c0030289351e0018d469af7000ca434d6580063fb26abc0031ced34fe0018fd49a63000c7c44d298006468a683c00326dd337e001939899ab000c9494c3f8006419a614c0031aad2fbe00194ee94eb000c8434957800645c24a5c00319bd251e00191249273000ca0242e380060b8a493c003222d245e00191fa8323000c0c849158006505a483c00320ad0b7e00182de9203000c97148f780062fba473c0031be5238600193bc91b7000c6da48d580063872465c0031c9d23260018a74844b000c11248c580064f9a460c00327c522f60019366916f000c7ff43a780060e9a459c0031ef522560018de49123000c6bd42d180060b42445c0031bad22160018f7690f3000c6834873800634fa16bc00305ad035600180d48073000c01c486d8cae127c6f3486b880a53ea433ca4d24bd21763278353203121564858c28909b1574421c25d0b7921062868c2490430d9412a82bf075d20762868c1e903714345b14813869e214a403d26713f51ffe9338ae88fd31d447dc47aba63a4b923cace4916d51ca68e68c1e8dcf0d3c93f46c98bce48a2308c2d9018910362ae8c3682330d2c16c821902310f7e2f380b105310f1605881b282df1784a3f411986a2094c7cd838481a350dc07882ec819f19b427240738006395c206803880e3000c373406f80064e42032c00304224d9c2b98e5c8057000c09793f080531ab430940278206054200dd3fb02a1000e0018027003601c443c907d0cd218443ca850f092e11446ff92f88007009c001801b0d5618b44838914804f00a4013801b12961842013c01b09aa009a014c003005237fca3488da805311b400d879522821842013c6830037006c3ff80290056019488e9113004e04640984065878a05bc3ff800300520b9c06880cf00e601c403780650f6a3dcc69b866d09c10f1600d80030052009c01581310ffe0b9c57d87ab28b23f0a0b7c7ff222600a401587290036000c6e88d890bb2009c09882e701a2033c304911d023100ae001834f0ffe01cc015831f2076469c08c402b82de00ac1d5881282df35940154119900e0462015c7ff000600a46e8807100de05bc30884e700ca1ed421883790e523da401583c522f505be01491ef11c2000c0f0802900e201bc013801b228a1ed408b81310932138c78f846d1bfe452c462886b1eb6142c3f187e911961e5c364852102de0f7a08cc7ff00060b9c4ab406580521ffc00182e7103900a6032800300e601bc1278029044219346e889010a1a184435891571ed100a63ff800305b201cc037824f003600a408c822690271ffc001807300de006c01482d9044e093a032c065000601c403781d90315019608c8064900f000c17388070b52251a407c34b0d62078c1bf480780060b9c110893880cb126400180650d62078c423855480cb4b6c26b80648fff01cc03782508f57000c6e887a18bb230fa35ac20301891946358834f19a9166e08d8fda826f04dc45c41d58bbe52ba0e7c1d5016a073a0b7c1371d1a06ec0b743df8a66000c038806f07be078470a43df88660f7a08cc00300e201bc0ec81188a3f04e417887a088f3080c3ef444b884e0ee21efc50b0a3e1eac83f8d5d0772112c235438f8a1e1b320c4c3550525047615f80c586aa02c42f3829a80cb0f7c038887309a245ac8d54003800601944078065100e03141c7811d11ce195c8ca807100de06240c181170256210c7ed889483131844473919d0fd61da40e18366823b0e3c420807109a246ac0c4812b26ed03162cd80658006210445b80c500ca2174410884d09ae04ac0c4406580062104403850d0ca2184435a8813093e458c3f587690fc23d8408e87ff00e601c403288471fba3d9423c851d0a363a1468482a91035211e28787f28d6b1324855850f11661fca328c50d0c220e3e42084d7108201bc1f8411d893e3e1a08cc12b030503160018841116e201c062884d0232047408b83c10a66194424c84d709922084409865722c611243f58769071e11e435b86b49037479474046b781c2038c85746b580f21b5438a83670376073223cc07100de37d423b8e0c871f12648b187eb0ed21f843cf86570ffe14cc039806f08f211ec1b383650372039c0e687130e1e346c82580790d6e381c7eb8fa7071e1ad2328c533078201c40c488210ca2204c7888d31103622cc0398e888ca301c4037849f22c63a2c70987eb0ed20d9c0dc80e11a520732062c3090006210445b80270036031432888470a1a184442a88130262127c732485580e201bc4014847916e210400180c500e201bc4234651916e210400180c50ca1211e4108fc5031519460388f11061201bc28686110ca2200e0ed818a8ca301cc013801b0262397c7298d3122c903164368499018a143430884d71026222c40140c59042135c4264003908222dc403807100de009c00d8159018a211c09884312142219c2a484c90006217448b811b1c8a397c23b8e66800701c4037801b02b2009c0988431099242842a480730ca2046c0018e528ca3)) (q (ReplayFast.packedGroup 6 0xbde182843e85eb347437e418b889a19d427d8bb10ca63224661818b18ca3f0c2878fdd10da1fe20c5cbb1003a4ce45f5818b13ce12b47af87e30f2e307456b82fd06a641c473c806f022e115c632844908d606361ce8403255a141a0c5c93712760f048dd81db09ae021456b818d0316319408b8133093e3f342d28fd91c261f8417b82f50d6e00fc40a879f076e3e7a226cc890cae2ec400e823d175e2b5c521834f0d6207841bf838517360d5c17282f301aa2ff4650844d0a2e405c2ac92749487322452189e7175e2b5c32b8c1d98ca2fee2cd8b9a948732245d88bfb185a12a48b187e11ec2290c60e8ca094873d845214c1d975e2b5c11e925d17363f7481193f2982f135c5374c0795f619441728fc310e649a25fed25d293d2fee0ed823d0cde00749b284d7010a063409488c113660ce25d8cbb11965114e4ef859b1719019622986550c9e19e428587e119423d843438065225a331c9818500816f065c05b4baf8cde46ec1a982fd003a41c473c8d81047a2ebc43c4bb18a1a31925d7cfcb28552d8e11e8fcb0cde0074a49927524d218f4322856d0ae25384a2c940723ce3e4c03f824f14ea0fb2589c23d0cde0d3c0ec8085117e093c16c92750c8618f4317857119f246e409481b4961714346304b098a1a2aa254cc50d138128965aa8a8b1346166c5e049b3810a427c45f49b19a5237fa15ec35d057a49a24d7c2fd219a26ac081833c935b380ca15431b843e0c6a366c515094a1b324d5c8bd246524b661288e38a1a301246fc4531a0d07960f28d8e91a3056c96648cf826a231c09b848d826a1234463cc270a1a301a246c135118e2a845dc8b6b06b62c4c17c8c2f11be238c2468f7b183a1a1c6d28f09229e28b470c8e5f1a423f0436381b70582540a463c64f091a04d41a98f7b1f8a30723d5c6ad0bbe4942394c34b24f91246290849084171ab42a941378ca242e457d41358416123409a87ab091a04d410588c7119e4c747f1850f1f9a1f847b081370e523cfa09bc659026e1a1c0ea88d1211226b454a859b17f123464d88b17181520ee2ef883a919f082c5b1850d16b9231e105881b960a143458547299faa20ba105c13528d2123209bcc170a26145c6054135961219641ad848d103604dc1058135095e2ec47f186792456143c28987e3175a2ebc3ac8411105d04d609a8bfd15aa48ac4638bf90e52150495147298a1e14ec28988a7247e2fea09ac135093212c497291c3119e2a5c46887f7205a1ca2468c7450eb2497c37e8f59144a080c12a85e106aa4922467c1350256396a394c2f90cb21d443fb913f064e16a434f822902663a24610413585f23d6c7f18f631f0622e446387e3086e06ec56a8b17026a1d6428587a90689082e5ff8bb3183e1ca456a88c6826f206c246835b1612196435688cf026e082c5d58a830b3626740ed88d10932155a105c1370d5a14cc17c89af152626ac0ac81db118e12642a9850f1f664574951892d2676039c10592cc93572a4c4d58da51b4e453c510820924da45840b186c6935f1ab417c8659135e05640ed88c70932127c2a9850f0d423ecc2d487f70ff21d643a9901b227d231e17c8f5b1fc63d8c7c188b90fc61fac21b87590ed23d641a28365053e3e12461c74524bd04de356853305f221744d988c3133a2eac25c8b171eb63f8c7b288b9026e1f8c21b81350a161d648c048c38a660be44d788c71186300c4d5855d1532126478f8fb302c64a8a78fc50f24292a6658b82f90cb23d6c7f18f631f0604dc3f184370bde071ca1387ac93670d4c82e49af9e3e126425c849d0a164e5c4d748cf8cb22ffc5d988cf1532166c4d981db0d5a142c4688499093e154c287912891a33ffc7f148cf91a2233c356853306a621746159057136641760ed812b035e063c840875b0ebe1f943fe8fcd1fba126497b505789722c5c81acfe31ec63e0c7f6c1bb086e17bc0e389558a161eb240dc48d16122d744aa881a9fab139ca17849492ab2d343568f1f093212e44aa89889e3f429c3f981c31ffd166e25c859a96131234574865315ea3fb47ea8a651e3e076c3298f1f0d5a2c14584903528a22c1a81ac49f0fe63ffe28791e09e3f2c1478f859b13013fb6a048cd916153f561a9864f16123f1634391269f1709743fd4f898272145c7d94f87a892349a7c2c0e70a210e0635881e1070112362468c3a9ef7142c603471d8d62442a246cc0516d21c746168b11275e48bc8658f850932123424f92031ef6304a7c2c2f90ca619e47ec88b90fc61f8408d87590e8e4cdc80d92f09ef7076c29085508e3b30ec5b48c050e3a12340958e5b06b63dcc9014e5b88ca396a38ecb110e3a13ea7bbc2f90ca63d8c7ad90a70fc61f843f58fe303761d643a38769086e3d64192836501ce1fb27b9c49914dd1c7632f82f90b1a19e445c8fe30fc61f843ac874721020d0c192810114221c7438391749e3f2c1425c89809d5f400c0d74e8d893215ac537c1e114dd12362468c049d1317a403d4e8583b606bc801818696132c142858b088c03180430180d480ef00fc03b4e7784ba0ed26f1c25d1bc5399e16682db01a9371e0728dc69cbf2dac70c90389cbb3fa49fb4e599bae0f7a08ecfd70cb2080c08e90ae9caf186c7de8203022e393a28fc6650a3d393e7b3921f0189386670c8aa087bf0d541ef4e49849e) (q (ReplayFast.packedGroup 6 0x15a431b863d0c8619340a68e1f23a5162e33a80f88af7384c73281671d6d10d600e858b075222da1dbc671067637441ae42d58cea03e40294073a4ee014a032cfcd0fd61da43f1875921d651341b2405380ca01cc16a83b70ca6248402986ad1cbe007467c8d510af610d4512457b8562177c356857a8b1f23dc2a745278a4e310c25689c280a70194039843500a515ee17e83531cf2362c43e824121e222fa029c06500e6347424c85df0d5a354402982d5076e24842d48b631cbe2f0c4d28bcf17062a3417e8d8b10ba21f412390dd14361c2a293c4b9093e273a1dbc4c91a390b5616a807300a6397c1db8065086b10d4229c4991a3910d67e687e11ec2194c3568cf91aa217a415f869d1fe242ba1dbcbe70b5a2eca16ac06500e6014c33a85a90b5e300432982d5181e0edc54d91bb09c634721dbc5af0b5215ec5b342d58b5e014c2d48653180201cc00e82d515360bf41a98e7900de142c60c84031b390b56029807300ca34742d785a9093213345f189b4838b16bc8e74073955624ac00e81c505aa315c63f9255086a277c7af87e11ec20edc64a865508a61fcc565869f0a1e0bf48388d8b0bd64ea4097821100e632c221ac92b05aa315c0e28c7f089249545558655171a46ec565916305e63d943f0858f0d790b5649581c505aa3364915843485ab24ac56641c5955616b44958e5f00ca19d40e2949b0a4e0b540e3c9df096227020e2c46d155616b44958e5f00ca2074492892917ba307c62b82d513be3e0c3f98f65038a071c2f985f112a92076495881d159a2b5454c4acd9cbe42da40ecaab0b5a24ac72f806505aa20745ff42d5810a0b547304aab9256014c585492b925616a472f805300ca2aac5ef8fab10db194c7b286790bd21fac3b4886d06c92aae49585a900a62aac2868ad513852aae2d48e5f00a63a22495ce5f1842019404282d51cc216a4029892b1556320424f8c58955716a402984a50962310a495ce5f1842019404282d51cc2014c2d482811df62aac7e687e30fd61d643b48cd9171e24ac6408f830fe643ac69383651eca06ec28d8209054e2732555c5a900a646ec566850d15553c7e2868c429df7397c2d4805317be3a262868bc29cc319c40a584d106ba312c2494c2180a616bc2d48c210b5e16a40298e5f176a33642588c009cbf4dac0324caf869e49f2585cb0b195d396e9598c949c3305c419b4e158d5e388430a4dfb83fe173a6dcc2f70679363e782832b1c112e162ea85f70c2526be34c9208917f15542a7835d29ca0cda17bc2fd02a2040c18c405b8832016c20e42bd8a1614345c240538cde019400e823d05ee3f2c15e82e7135e492c12588bf00a64c441134d1d803a1ab470a47358e6a0d9a67cc6ad29812eae5d585af1781331e4d185af133931f63568d50984f26242d78992983b4dcc5454c0794ee16bc53e4bfd8bfe03525b1c2dd1cc12056442904c85ef019415e823d0cde0074173924b23d622fc0298b6305ee2054a4a9055044d0bde17388bf23d6014c11e866f003a0bdca5480811a520d5c97680d496c7014c11e866f26ca02144d78815044d2c4e54b85af15952c2654985af155121b615f8616902b00cc181942a8d6f08f433793bf25b910fe5848aca831714344ef40658cea01940c5843f09f61adc2d48c69099216a400e886d13d612e43298be32742523417e835320e2362c73c8db910f23bec2858d9d19491ade032843f0b522c4a226c50d196d10fe0c580650b5e113421f86b713723014329867509722f8c5d7922e889b11340c5867100ca16bc33a801d047a3f2c4d78b6316d248bc32988151372166c6024815847a469c9b0444d80ca16bc2268c25102a0192226c18b175e113424c8463047a062c8d3936117fa271c62e8ad5178d2ff6032865317c62fee28689e2831b142c652418b831601945fe93a105fa16a46468bfb13d63d7c3f18797095a00741a990711b1639e40378117025e31a4108850b089232942358df303192ff6032818b0b5232345fd89eb095a2e0c6344bfb80ca062c2d48c69031601942d48ba100ca16a40c58c8d0ca615ec8dd93a08af7112424f91630af61f8a0c5c2bd031600746034be3823619e42d28fd90fc615f4313916e8af71d1417986fd0af61f625c1c4490236195c8b187e30f2e2fec2d249b3936632da0c5c0650b52062c589ccb70b5226ce2868c6891c71424652418b80ca16bc0c58c25102b16bc471418b902a062c00e866f047a4d944d78653136648ac5688c5d13c6166c5c949b3988e2af44e8859b1705062e40a8baf047a062c231ca43155d062e0c5806516263f343f187970cde2f8c2f4859f0ada26cc6428c5d13c6112408d846317f715f423549b393662b544e34be39eca2c4e5898c85095a278a589c4bf094a27424d9c9b31487143456849b38a1a32145c989e30cae166a231c50d190a118c65d4815902a19bc4d994a6902b19bc11e82f7003a4d94042824f117a2c4a0c5cbc70a1a2f8a032c18b176219d440a84fb1986007443689e718ca12e432a867117f62b5c17e835320e2049c6c0812f00ca01ba436c4c9221120560c58bb1175e2b5c632843f13ce194c5fd46b789921136338801d047a4d9493a9269262215b463e9201007225e403f82b107de0184126443f899a3f821dbc5170cae3d843cf8dfb0b264d8a15ec2bd2951) (ReplayFast.packedGroup 6 0x3fb47b24add805e19d47318b4114aa2e6c4f0cf5b1f6e45b2407c02f0cea04d42d7880f0976126425a89e0901f00bc33a8721026a16bc2c6880f06b62aac632850d196613345374aab86b60d842ff9280901f00bc33a81350b5e203c5558beb16823ddc5cd4aab901e2b745554a0f94323ddc5074add95ba2c260178675026a16bc5b98f7717552b760178675026a16bc56584cd1e152b365f48f7717312b2e9358f7725422e32555c02f0cea04d42d78b191533143431f8b32901f00bc33a81350b5e1ca44078bb08e432a6439087c7934e2ad46d147218e4200bc33a8aab026a3d942f48fcd0fc61d6494087c6953300bc33a89eb0e4200bc33a8aab1532233a555c02f06b52a6698e922d0f8d269e01788b98cea16bc4674721805e19d446789a708da163401785af156a3f3455587e11ec21c845848975076a29b4428884f15163d8c8538fc725423fb2390c02f08da2a6432982f11fb23f343f087470fc61d140178f650fe622e43908a5d0236429c5d54ab5898212d44e04aab805e16bc3298aab0d9b2b5c5a08c650d9a279a4fbc9f722da301a555d08d25012a667e687e30e8a260c58c811b2461269e0178675134e27ae4f588ce951b19d409a407b85e2082492f8fc1267645843a185e90a1e04cc3a394ab00f527ae24c85af096a12ec4f0cc651a3a315a4d3c02f0cea233c236879d8b5e05642c6802f1f9a1f8c3f087450eb21d1c3e38caf1eca1fcc40187210f3a301a390cfd725e20bc4918913711721c840e08f951cf9200e5778afd14da019450147c78b5e00bc33a8e63168229548b68b9a8f3b3ddc54546cd85e243da31fc4cd1a3916ee5d085ad16d113b62b482d4886b16b4515431ba67a4d3a16ac3a92131084e02c805d036904962f1843480e72a7c2d68adc80a70fd42dd402f80a600bc6b687df04420b54109807315ba16b41d58a9e81031ac4670402f80a652ec02982d50102084c092927715ba2af42d68a9f07562b741da85eb09da00bc3e3412580a60c6c6b687df04420b54109807315ba16b41d581248637084c16a807300a60c6c2d689e1024b007454f812513710c6e00e8add13d60496110831b207a46fc09282e289db42645be85590f39051e04283ec816f230401c8147024602da109c08105aa014c32982130fbe080c27685a5188e12b48758b788b4b046c25c85a489db014c1098d6d05aa01cc2768c690b5a0eac60244ed80a6084c2eb808105aa0074276863f0932127c25a8c1313a2239c0428147100518fe109863f0b5a014c6b683ab00a61f7c10182d521d62da231fc4ed042601cc0298d6d0fbe080c2eb82d50ca60c2400e89eb0b4a045c0ed863f238e051c473463f85aa2aac61944ed80a6084c6b680730c7e16b416a83ab1081084e27682d500e6084c0408c6d23e2311c2568f6489db01cc109808105aa194c029811b097213b44d38e950b4913b625c811b0ca632347af84490b4a13b43f1421385aa01cc040805304261b3463485ad13c23012366c2d500a61b342d68a8d093e27846094a8d8d9a0b5402989a713c32df41d583f507da021480589ee934f16b416a8c3705aa47d47b246cd85aa27ac646849f00a6178c16a864d0a16329434381db0caa2fc4366821d1ece048c21a46cd94b201945d046558d623da2109c07305aa020432a8c5d18da47c4109465585aa2fec04080730c7e195404291d300a519562d682d5184a304c61b85eb0d9918fe16a89b284271b34623408180a60b541098081151a18fc2d6814b29762a7a31fd4bb15b9189e16c865089db080c3cb8ab48297132482240818426014c04082d5151a00744f085ad0296126427684b9208a3012276c9c71372142c4ed85e30a424ea4473414b85aa014c54680810426278432a85ad0296087410184ed0cf216943f1811b0e8a1bf45bc44ed8c7e25a403289988297084c029814b01020b5454689e10b5a2a6427684b928ea3012276c6550cf21f8c3f087c51ec2189c63685bb251e0fd427689a68c4f19e43f1879702363f643138ab588d60e74a274a99a8ea26e24f0cc6913d6046c32984b91fb62e824d3cd9d18a518fe4dc89a7099229ba109c05305aa18fc110821308c5270e4e1850d13c1084e16a80530102088c31f821304062a64546801d0bc636d4473814d1366195442e85a5022e046c62e80b725d121764f1850d138d18fe54c947500a5088ea428c5d097e271a0c6c18d18d1052e338864d003a1a142b385d70fbe35b442e8c23256228944ab83931d2d02060a580530c9a0074040822304262ad4268863e956b014c04082130446052c326801d1532133431f4aab8b5a2b746348ba1096a43aa54cc2d500a62a344d985ad1259020677580530bc6052c029858505aa2a3478884cd0932020454c85ad184a4dd460d4a99994a32643f9408180a6161432293610472052ca32863d0c9a007489580d50102094c56d909e951b19c44954a258446084c01c43b7a2764ac4111803885ab014c2ee83b705aa19ec1d589dfa65e4c1a4d2c35320a525566c485549257159492243b785aa014c33a83b6917f00ac838485d8c9a1a142b393d88b0700741d382e30b0520765b684a516e11c2e258849f16fe2ad4a018c828d3b53a45e6849f177d0ede1d583eb28ea47448be8569003a1c2c9b58d7b09c21a741db470b810a474a34ec4e122fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34bc01c41c58bfa0512039cb7f095a2642012c025038a01cc33a84fb044200742f1944f076223520e2c02f11fa01cc01282810b5a16bc017867501f22cf42578499097634740e24281805e04d695b821905ba4772039c025005e19d403981350502233c2b5821d018a0afc16c8c37176e47d493d4281925204d60398277004a00bc2d785ad050204d46618b4518d233344a2864d0bca308c25a863d136619542f78bf0826b01cc5b18073004a04d42d685af18c20b7421ac21d018904d633a80f9004a23ea039c025026a11942a08499086a347403944358cee126401284530ad616ec60284b914de162c21a8c37040e2eda2c5cc311452081c5da454188ca00bc2a083b513ea29944f08a768a8311942c58c05004a15ac32c8541256a11847d38561186d162e23289288ad700bc5884541986228a44f08b6688cb04d401285ad08ca126425a8d1d18d111962d6802508ca15042dd8a5913c233322a0c4650cea03e4257c5ad0b5e00945298cc113c22e5a232c5ad0b5e00940178675167a03e45a24135805e19d42c581350cee4fbc8c3856b0f2a4b9438c8159040e12bc98e92031809081e12e82f11eb21d5c3ad875905860bac3a987650d76081c193836708ca150496641358b1604d4549850d152d04d62c5881b005e19d409a91471fae080c49485e30b0a15647d38461180924a601788fd8cea03e409a481b805e206a2c5c02511fa16b4012858b1365249658d850d166923f62d685af18c223ee28681c4915f22bc9784803844241923cece2322fd17b67008e051c21130650c8be922da2d52248cafd16662b544c142d592661fda08cc6530d3d009608c8f8d0232009424882d514422a4c0178b05124a080c30d879d1805124608c802505aa200c6368a37005e2c7c47e88fb02322abc2488bc7125214cc49282030c363f5c3a284c10eca348499d8fc106ce0b0c16081bb0bda3422494cc5d0976269a248c80305aa2abc0178b1f0cb20464a5882030c361d343f584911ee63f5a248d06918b90b5616a81190442249216ac9290232200c16a850b0972127c24c85650c9a480c60989b9183619b42f1909907621a1c24884511b3a44ec0a481f9119524a640182d5153e04644018929141d0b564948acb005e04644018565003a29c493187e10a163d8456385e305aa44ec51293a90a1e3f1a565c4b51006283c08c4a9999762ce452789e11725283e50789a7934e3f5a507c02f140a2c0c4fbc06515e127360c7809b27ed26be2868b38934f080ca5849299252126408c8675134e26bc4e68a6f230d273692094b0935f12d424c874320a229bc33a871927de45b43ca49a7805e19d47464929900600bc4928203023219344d3850b158e1a1c286892915a1269e3268fd70a162cbc343850d167224a62f18654924b52c408c480f8e861d1c7d148038b1604623d5c2410b411e763a1905122da2d7235ac2bf041717a44d741198d6a00bc33a820b119e398c2d7879d191231945a0893b126e1eac13b811917d617be7b185ef0fe504665a0834d05b2143465986b102322b5ca79871d13cd1eae01786750416233c2d786b50f3a2b72105c6b50cea082c24c8d1d23851e762d784a9096a3102105c9a70416178435a802f0f3a2c6462082dd1ec648ac2f489eb18ad1e7610589a724961e742f082770ca60b7433c87e11ec214343d58f631f8e17a430a86ad196224a449285ee8f5731f45ee479d805e0b742868c7d16651c8622494f6841700bc33a8135134e1ad42c6879d0e4219d427188030f56203c91587f30a1e3ddc85381c304162e32407ccc7162e2d52401c02f1632143468e8b328e431ad4390879d005e19d45a8864f12860d4c3e3c641224d1e76390802f101d1c8601786b50cea4dac39084e327a51c86017865326d60d6c33c87e10e8e1f8c3ac89a7100616343ce8f6524562c2422485e90e4227dc1da4721a5e23e9c11485590b3e33e409d46b58e420d5435a89cd005e19d44d388cf096a1f1c63249cd934e1ad4390802f139a2d0410c8f5b0fc21d1c50745ef8bde21fa507c02f1682194c2c68b9b05f23d9419285e90452533c7d08f7717d527364e686b50e420d542f0821905ba4adc14d9133056609324f5c6ad0c29273639083550d6a269c327858d005e00744e68b4104320c7c5cd8317025a438c4628f771f962fac11d83612759273639083550f8e1ad243fcf5b0fd61da47b18437214e0d940dd89cc8f8f193c10c92b721c60c5a366c65905e243e235ac87f0f8e194c43f8721005e269c36689eb05ba178492586b515163d8c2f486150d5a4a8458949eb805e194c53689831632166c57748819f7a50640ad90a690ff00bc33a89eb02b21c8413b846d134e21fc4408fcd0fc61f843f587451ec21d1c3b48a0f15322faa507c9a70e4222047e687eb0ed21f843a38f610fc61d140ac827708da283c54ccfc71ec610dc85383650376039c15182c70e76412c54c8851109e3fea54ccfbd1cfa5062507c72105ba269c43f8881183a1ad635a8fd6910300bc58c8b41005e2a6243fc35505b2492c38e8bb0901f2aac3944721901e1f1c407872108da269c2c6802f15ba1eac39482e706c2031c11d939a8f572b74017887f1612283c5668acb0a6622048b687590f5522065aa8c271146228481a487f95fa260c440887f16322cfc3f98ad51f06) (ReplayFast.packedGroup 6 0x2c00b8147003a01ec24c8f5d0756178c84c88e70c8619140918149238a04540ce842080f71c740128659002e051c33c87e328ea48743ac820300f63f5c521406f920200cc037407b8d3a31b200bc6770017051c0a5800b0446005c1b48c6518ba16a463492e900f62abc8a38fd724da045c1018a37018a0d5405883df1ece0b6415582db03664f04560407b844600bc03d866d03920ec203dc675138e1384623802f003a11943d1803502a5005e0058147005e01ec0a5800b002e051c00e84650a1a142c32b813b193615bc89592d8802f002c0a3802f002e01ee4d7885d0d9a290a00bc00b005e051c42e89af028e002c33a84e1005e0074232803502a614343d18c848017052c0a38025005e194c005836918ca16a4634818b099219b40c68aaf00f628dc00b85e701624f449c38dd3087648620c6c66d262231b400e83b1063a17a410c87fb146e09745bc418b828e002c62389c706d22c5c5bc400b8296051c017800b03161c2c336850b002e276a0c5c18b028e00bc329814b097206345388be3168106360c5801d004a051c00584c902961b34a45866d272a48e42859311074a2b1c0d5803883170074012800b272a0e9423240178a4216ea005c14b028e00bc0f5800b002e26144f789e713a21c844bd40178016051c0f5814b002e3d6c36687e1157a1d1c54e8a7e802f07ac0178a7116822e0c593400b828e07ac01786530296002c4c289ef13ce27442ae84491eb61f8ca2589988017051c0a581eb005e194c00b8b4916822c9c2ae8449026e2c0c7af87e30fc21fac28587590f2e1f143ec8f610ed2002c10c8dc51c9e0e749c2400b805e051c5a4855d140a2bc47ee836528aa0bec12e8f65086e147416082c3001616fa00bc025028e07ac00e8f5b0fc61e5c3e28017043237149e883df073a0eb41d283f504aa359408b846b0c4611242df8c90802f051c0a581eb1eb61f847b0818b0ca61fac3b4850b0fc61f140c68533002e28fc5e8891306ce0d947ee88770d3d005e0a38f5b0fc61f140c687eb0ed21f843cf87471ec200941e08449027211f423d8b17086601b45ac83650d3e429c28e8323002e1b820c6c9511bd624ea0c5d02d1f85052e0c681470296088c012802f031651d410182e3130a3f5c4bd42e3828e00bc2868b390d9a2b420c6c1470296088c012802f163e1c745578e951fad062e0a38025005e00741d3900d031617942868a988297009488f8025029606320d5c19728a5063601781470c9a009400e881b07564264a3a8b7d0bc64bf47f786430c7a19142b482e307da0fac12181ab0a8e4ea40c68cef01a60d7ca1441ab8d36068c0d581550229206e0408024874f191417f8301074e4c9240ac10502611c76012822128e91c3664485a919191c2ea4789e68d3b28dc8b68b788cef009426b8fba83d707ac62384b913a1195e65985a9196d181e0178b410b522d122d6c34d05b21c722c5c66d003a3fe498883a5075a00e40a48de68a7f195c32c8b26898318e432192d889670bc4578440f9d0605947044369805e2c7a0a3c14706d24f4416e83af0c2e4aac2074369828e02c41aa82dd06d2185a248cf091e0e3c3474e86d31c7d114e37e861b15dd0da616e85e105360a5c107945a838b05248e2418b803a0da20a3c18b0bba071401281470d5a00a44e2843b16f90da611088d48503370428991e8828f062c012802f0756051c1f5917d0ad218dc2ee891f075619d424c84e113be4aac30b8cef039317a41c785ba8317062c229818b211a33e20c5c281005e07140e3936b06b612440c58fcd0fd61da43f187591eca17a430b82bf03920d9426041c99eca17a430b82bf1f9a1fac3b487f3038a16a429f81c903860da474441c9a8720724259453f90da2f7a0e4c53d039112cea1c82bf1d560da450d41c99dea3b040e48a1a892300bc24884b30b52336457f418b938616a40c589c0896700bc25941c79f5616a40e34281804a0074140802512424c740429289038a00bc3298fcd1eca1fac2f487690c2e0afc1b293fd24862c0428688af0b2a2f7a259cb350b522cca0e3d49b038d12b6173825304a2181c15d82b91c290716012911f0389081e2ee864d0e190716012801d038a12642c581c5004a19d4103801d050212b2103c025038a19dc017936b17ae0d6c13886750a7e1a742598a330b5a4a94385881d18b6081c553470b893e49549a6870a8b5b28cc38c85ad1632207447f8a668f2b08249dd45ad8a1a4c4c385453f893219b477583eb2622257c97f8f091dda3b2c29f8e73041239dc53d41c58b5a1ab400e8cf9038a35422d6c5ad004a19d400e82811eca17a41d884e124c911962a0821f0422119238ccb370a1a2c722d6d08d005e00949b585ad0ca619e43f587690c2e0afc3f983650a1e1c6418d89d515665034936926a8e3300749d485a1257a08dc1f683a5075a00e22f7c0af23a916b6017908d0b5916ee22893a9258116b6236835b0b1a185c92c92bd1e123b2c704803f1b1d162e5eb88150bfa499218ec35320ca15ac18e812f1a7e52f22b5c64706024e922a0c3531b160c7c09788c4876319b498883b088cb0d4c23243b186a6007492694b9076112ee555927c895f031c06481dd06c230fa256c353003a126463983eb07e219b402a83a52622119646283b180560c62140c0851286419417f8301043e)) (q (ReplayFast.packedGroup 6 0x21c028831e80b31904344805906963e8418c82471f36502a030c05900c20d2c0be81d524664334948824704863e6c4f39197010e483406183a709f507560be805900c223ac23281d513be419440182430b0d07564758465004601641a58217010e031c172836104bd05f682a805906963e6c10b817d063d0166030805903aa2bec1ab81e483ab01648dd81d522ee08920eac1d500b2484c02c80610ce20bf4948864f1a9e11542c446df8bb228022c4c05900c248cc1d3917709f50f265298f011e42385c78b8f2701c60f2202cc0590ca22bec157806103cb43a41a581e501aa129e2928fc280b3018402c86411286129c112c4e7004101664758059044a0d2c1108588897b00d4336890680b301644a18061094e139c25e40598dbe23ac030834b0f2e0764095906514fe060c1c29441090a01640d788c527ca100c6d84797860218ec3238061094e241a24bc6450c76191c9918497080614b22e9c73314e20aec2e946df85ce23ac36f834b063204bc09380610c9e119446f84a709f51b7e47586df0f2d1ed63f88e828dbf0c54180863b00c20d2c16982e5221a1b7c0ec80d52256504a3cbcd8b0c760d2c0309065063e049c88686df8c76191c48345879f9613ea255c6e90dbd129e334910c88ab024c04c841a85730ae41b043e784be388495743a99f42093c17f823e80434b9401041578d0a15b48f688df007101861a5806102ae277c4f04217a92a27920abc06102ae29bc328824720ca138a0abc061069613740ab812b024e04bc7cd9133010e031c172838504be1a44210841d042e0ea20abc0610696433418f8319048e0c041f383852882055c0c3913287cf0764a4a43a9a4660d82030c3a922ee01841d486ab095604dc26f43a980c2137435884ab09c501863ba83e700c20ea4a5a822480c30f9c53f8a6f25aa00842c38061094e0ecc0188035072611543cb84fa88ab29fc28487b508aa10c23daca7f1cfe286a22ac58707ce29fc53792d50a1201841d983910726129c3da819b0a0e233c295851708a9161e1a5831f024e049491984bd9cfe233a1f3c587097a1ac48e184a707ce231c5d784fa918f2a344634a7f825651f253dcb211077143459d44bd8956127425383e7119e12f427d44a7894e1abc255946909bd129e35784ab14de129c010883a8957076409584aa94f337dc2e94a71a1b217441b08e20879f0f3c70344bd847a12f2529d1f5186d290e12291a6947f176474b4a338132101403741659dc205947404a258bb2466c2b982b70ba1286e54689ba943328642ca85971e41286676d85931dc9283e11d840901aa239c7104a038d5e4062204c6010476370c20480d4879f3b6c1e78ede940353b42e649fd8812172a15bc2b704d927be2e685cf013201c24f3c34b0d560e124f2cf9b063d05f6357834b048e05f41be8fd31bee185a255c34b09560dfa13ecec91c7a09f476949e18d56443498d863b03ca434c18b49df86961dd4886817f0c760c622c4c5e3075216224e9c3fd01a90a1e143930c897b0d2c17e866f1b71085e4ab8391042e0eca255c319021a060a0f2c6b103c9128e25584bd0946274a255c9e50956321a28bd33f0a2d2746322839a938f097451c49c3887a14ba28bcc850a2e340a4dfc52f11cf034c1b04899a9fe239a0bec17d1131269e65d850d18d924e683d8d2912710aae06283df055641e24d2c0c5075e37149e881f512ae4ea4912499194060194577495f93fa14345004951a5d62ef24a2d2972666478a499c0e500f124a653c850d14f504f609e8326923f051430c49178a1a2a12489c8150361241e27393a49203371446593d091fb2ddc2868b9091f70e2436948e78c0a3cc22b5c63b0ad52356156823e91a303a446848b78bba3dc2457c64f134921de3438ce4906b0d347be481d86a639e240dc0eb1ca11f4e31990e28143036405041d181d207423d4c0e10fa51e8e27688b68f431a143d0479f8d5637a2086c32f021911c632e84708f2f193c66a4721887a345a38ec1bf0f511b4e1e79178879301041e446cd837635fa34ec1bf0da5149e26489168943149c2504677a0224faa311c2a9236916fe00e890683a306ec0e84225844a15022b4d3711c8914269b88153060240ea14dcbe10a1a2f1214cc5e7015646f213ac29b04ea0a62258c3df018a09d6166827488fb50442d0447b937e485222bc3a5075a337a1f6c08502390ec6343883508a2341a1d3c2fd0cde08f419e864f029a4d7445e431d843e017c18f42fb8932155c63942e3810a04ac08e41c996de14245b841aba51a4a720c6c3a507dd01be462806e83170ff496c414b83c2517408293f6829308ec0a3c979258104ee599850d163104761a781d92745005e2b783a508ae506a005c147005e002c00b807b9672143458f40259eba162c32b84b128f1002e01281470016005c03d813b031a051c0a481ab004a002c00b807b0276196433c818b0fc61f840e1858b0e8a052c2868aaf178e319408e93488357002c0ec8025028e005c03d813b031606362c58f5c831700940a3800b002e01ec0a4813b0cb219e43f187e10b161d140a5850d155e319495a925f022e3d9c51b414b997632cc62e8ad1190a157417892828293002c0128c45002e051c01780250016007423289430c8a191ca518a9925d20e94a0d413b8cae1434a3c407b804a) (ReplayFast.packedGroup 6 0x191c4e842ef88da1b4a15bc465031720b4432412d8bd2005c1ad818b1b4e04b42ef8853083a4f4420c8093015e02a423283a5056e13b4246800b0626250c177831d072632d21cdcf39079a3cf21c9c3930a1a32e45ca8a51197a156c421439398de2dec4268a38863b024c2fe8bfc862744cc2738e7e825b062c00b839b1b0a0c4c30291110cce1a4420c831d072611941d9812d297d0e4e0c5839b0626181433391110d2210643bc801706b600d41c98395074a4b64069843d0a02137c96385171e19137e0a384de8627361400b864f08120c4c18e82b708ca0ecca5f88ef02590ade01b8035072a240415b43138bb20c4c6d685c188ca12f62b982259dd208921cdc01706b6062c6d3864f0d66102443e860520ee0e6c20b84bd128604ac323863b0c8a0c049eb8501087a4b6225ec18b002e21940f38465036200d41c983a51fd212f42e0439b8b8a250c09586470c8a43bc1cd84648b8b005c43284650ade4c8c243c4e1090d062e0c5849701321194202800b080631520c5c017013211942028403006a10ec304860520ee0aec2e285d30cce062a2e9c0170d663d0c43e45c59fd21054a31943f27ad17064e185008b1300fc6e3456b818e032430543e78c0a01c42e285c101960f9a176c2b105d9136e32f869f159e1fe2096c4db0d0100a62fb802880df15ac5199107025a01bc1088a248b0f51e4638456b843e43820c5c56f0315150612988d5049d04b6342831f062e04b4323863b0c8a150215bc5d91ae20adc2e545418c9e28cc51f45099dfa3b5c7848d4d1e090d2e302834a881f103c78544bb8bb2108224bcfd10c6a214a243cc731e15115e204800a88ab3cec77b85b91e8110263428ce4869753fc78740cf8cce033a11fc0c7047d0b8e26f84e70cd23f4202cc8c51dd2016215cd06b0bee511a10bcf05079a3c2202cc645044a231200bc0172376005c02c808514fe005c02c84d105c601620f2c6010b41052686e8224826f09b45004017802e052486681368293005c02c81490422194487481e50055052600b834b1b0204da00bd36b042e43340a4805906960c6431d910d002e23ac10f88c509c210220a4c34b042e0c641808017219a23ac10f88c500b215ac0a488e7057242e40a78455092d052602c834b002e084410c821f042e433418c88eb118a0c042b5863b0c8a191c0a480d3029e115c24b4149829208fc0f2825f08aa07744e99322883f09b411241498b46107c0a4923a883f168c1cbc7330449085e9b5812700b2085c8bb839709c2007420489aa875314ac1d44409874a0faa1fece1904bd0fbe8808b60872f016400b8211043e085c093839706ae0fbc3389177062a193c00e802f13560ff48968c5511b6020c69743fd8d0a53fc89143efa4ea08f42d0856f0ada3e4c3044397842e19c40938017062a0d2c19c824104860df434483ef003a0e5a1f7c34b002e085c3388315067209041be86891c42086411e82390e660cec093821f04420844327848707ce15dc66b841e87cf15cc4f78f930c150e5e10880590c9e29d41f74225880a35c210bd36b07fa005c475821100560f9c10b8315043e193c11286871be62cac0cd825f13ce26fc33983970a0108961fe84090449107e1be841f0d120e5a112c77518e614ac112441f9c42097c0d2841e88130ff4284801711d6084401583e7042e0d2c27086ab06fa239c675919b0a56145c9748b3913c612dc64281391d250ff61fe801711d608440158059042e12eca118403081112ee343821f11d6084469f802b062a0d2c3278403104a14040d0819b09060e1466b8691083d0ff625d877507fa315225dc05907fa12ea296c50d197112ee2678c54892b328c2858c6687fb0ff4005445587d20942204c3a526450ff600b821f11d6084469f812700e221e402c83e7042e08641fe88e70f0633ac84b43fd84be388437483fd092a14b483789fc87fb10241f489570ba609421f3c0591216193c00b821f04220c54475812710f2055c2708d29042e08641f3800b197d0f9e34283e707fa1e0c22a895714f1115631c8409880a0e6a1fec25f1c42077430084090b410f9e66b930e82af34fc48a866d02ae052492643a9987a3cba112c5171e5d085e00b805911d621e40f2c2471a5d07561bc93f6831b42f46384017869648cc7d082ff002e0b9c394824b0976518200bc017044a031200bc2250c9e0d2c18f8fa10c8218ec32282ff246623ac0c6946b00b2191c0ea824b03ca005c11f946101a6097c297819b0a050796112824b0e6601647d0863b221a0754919818d00fe0bfc18081e5047e518410b82bb1c4227ba0f2c24b0c9e0d2c18f8fa10c8218ec32282ff246623aca3580590106191c11d94b9141e47f40f241d580b23e8491988eb044a0d2c18f82ff031a020c180856b07d2092c0ea946107cd075631d864704760754a5c436180163152112cfa1031a18ec521910d044a0d842708c730016226210bcc7309c21814295821686c301647d0818d0c9e0d2c18f86410c76191417f923311d651ac16982450c8e15ac1f4839b07fa3872112cfa1031a191417f8a4305a60b6413686de842f002ca7f8c3d1ea90636498825300b23e8491988eb06020b4c2a0818d075107961d2839a831b0b94169863b221a191ca5c81d509c206320eac601028d01865248a3680b30164030417da1a6))) (q (q (ReplayFast.packedGroup 6 0x99c06a840127a115ce2ef86af1f5115ae31a91de825304a49a54509880e176448e45019f223fa2273c1032659133e506850d141513060f080b127ee179c8c444bf8d7621648a6405b841e016a259c6af069a12ca25bc2bf18f911961cb8df90ebe17a423242e3a4220b8c7e3428da1ea1ab42ec840709661074055828d18521862259c5e7080e21dc3178df9203e30a21e4c6ad079217dc3d544ab85e612ca252cf610e8e11c2232c7fd24210fbe2b6927487cf09541a143c98baa43f21d3c5a92916181c9368a58843f175c10f43a585f2406a1cdc6b112a90cfe37893ec862f0f1c36242f781d242ca134c2f702a9087e0698e4c84230c0c6da40db836e036a0c6c7591a4d062e874949f01a9053621b831680c702b4031414b869e07641c2403785ce00da0a4c64d0b0a18f434d412f83c2052c72e40b385b202ca093d393155d01ce358945e80531754014405b84d24d5a01bc5dd0cf500c66238139163d008e03984bf094a2632010c021165219845a340218cc6199464740178042008c336801700620bf411e8339295a008417e80170cda08f419c8fc9074e1012011c03123760084018866f05fa08f4a15802d1039008601080312786008401b86691fa241f401891690736005c6c283531b0241c40c5846523760bf4011803508da193c26783ef00b6498419f8689048244b430283c90c0a12c488a405ba87a1a2433e40378042005c1a9803122d2499c8388d81025e0844251818b0736119493086050d22140425885c48043005c3278353024e00c417e91bb20e248346c08671025e084401b85df0292062c45f83a509ce0fbc010805a8293177c1a98d8105fa005c35684ab0c263f9c19c403787ce31c455183e7006e0d4c0188d81241a084417e81270c9e087c0c64037806245a4093814d006d049e1a983e7002e00c48b491bb20e248346c0812f024e08440a484b70bbe13040c5846518aa14066f984030a0e068420e44c18bbe41c409383531b0246ec17e88af095618d4a1544b7a9fe2ea45308ccb19a64e7c7c5414d829a1012255c24118f90fbe12183ef010d128e33586a90cf90cfe128909f067d124611a8239026d016602c8cc8891b13242a8447d8fbe002a22ac03f29c5107e337823d24690fbe6898338874b177c1d2841926621a24896405ba25a016a112cf1f1901087e3cc83991b3905360a6824118fa0e6a0a4c2250291053610f82110d0a0bf400b864f0ce20fbc19e83390ae60534a5688bc881f30a42e6440585fa362a0a4c07102910896a56910102a2519201bc2fd1b160844838812f024e17648838037044a22fa1f3c02f00610ec621e932087370d4c00b818b0b810e5e84083131eb10e5612a93f4872714345c64351972614345bc434b96a614345a7431fa5d24d4218ec5f7063315b491d431782021c7218ac407123a102a189c255031e4fd2180d12b080e4c8217fc5f11ff50bb6063856b1bf50b8e28785e910790ade159847c84e7293c2868a36847f511c84b42218bb202a47d7841d080e488210cc1eb1925085e614891e82fb0154043403186a600c20abc7330495054e2ba80368293089401c41358ada50ec86c85d080b32e7412e8a56806f01c41f3809713dd00c600b80370c9e00c4356835b00b2449c38282471aa1016601b864f00621f1c18b4031802e01640058037026a1edc1ad8031069504d60188059002e0d6c3028f0f042e294a037cdcd1d063a74080849080b300dc34280590bb2486a02cc059220e119202cc12b00b2362c110803109f5016602c94a300dd0166018864522021194011805900621914880846505fe008c095813480b3086402c41358a82392411f817c825b020c300412b874a1764202841880630adc00b8031126a362c0958149025a00dc0a38943253604d41ad85331a5e090c28441498482168483b82ec826b0d6c246849d09c60e6a095c56f006224d46c582110256090c2d08603083d04ae018856f126a362c1cb856f02920942018c037025a00c4095906503b606bc83981830486469a018c2b702a60c7c1a88647006e051c09694b9234e0aec121803112f247f4280813482a752e48d382bb04e647f4189907705fe0c540a983a502f9054e00b907704a60e4c17641478d52444209ac01700160c040a9835b0f6a4b7a018c02300620162096c0370c9e04b46c589430632084410f8127076204d42328f931fd2024c0d8866d0956441c26041358062055a096c66d006e191c09a812d028e0ade00e8464828f19b43238301249a3f2c15d814704e7008c0188059080a4f4209ac521240a16ea096c12b099a3a12067c0d306bd00de00b82b7063a04b47a48037074a04b418e919b0016177c3044037863a04b48cd8037126a4adc3e98134806f005c18e82e301f21234096919b001600dc1ad8273096e0e441ca80cf196a17f477c85ab0a5a137a067c035249a1684a5c859d1b16250c06782430946054c207845513e112de01b8273002e002c1ad88b705c6123465a85d3096e49342fec5fd0b5614b225bd1c309ba3cd425b8ef685c72e7c7e88b2305c51826a078c548bfb31bc2f58c6a8ba73cdc77c84b7873e137a18ec12d002e466c18e84b68b8b145c2958f32896f0d6c78784b18962143425b44df98de271c5bd44b1a3e231b21c9c21909610c76096919b001632fc2b791f88627) (ReplayFast.packedGroup 6 0x3adc1b58ee11c260c7407082d9286a064477884230fd90dae0dc81b71d164edc751431d869e0c8425f822c858b3b841ab836306420dc477f82a1046234b439d80a1226652541b540a19dc23bfc1508e130492038c162827721b246e496b407d86ae0d3c1b186af05ce3fdc5628eff01aa01f47099133292a390476789bd0fde028414f8ef080fb108c77f86af1b6e0d8c03e8ef11eda0286357831d200901f607180670642023c03e829f279e3b8439c873704c6418c3c08e8b014206f4720819d1d450a9635b927d09f50a5e7df909f052d07be0f782a50d8112fe9db84be8b17424c00286ea84bf293418840ab869a097c817835701550eb633883ac894f194425381908aeb45dc27142d585aa1a7a2b4c64d0cde1e1c11e856525963d0c4d645418bba4ac48e884ed007114fe2b38a00816f177495891d109da02da298c5671bf11406335892a89a3400c25fc027035d123e2ea8c290c2511369388c6e88430d544b240ab8156035218ac5d906290c761a7838506fa07741ab831c87df009c0da43b18e921d0c36e9051050a27348a643ad860a123a1d3ce0300710e3e1a783371c42097c159819d052d0c762ea80d5185248f46fd43198d221a641c242818c8623c4127d3b71655088e2ec86b10ca23ea40c8840104463f0a0e3c651038e0642126c01718aa1674140936b06020fbc126863908a204ac6f9424d8bb2093c126821686030eb40578f90850312f413383b31f49099e2ec8407015e1072127c5d90602093681b819702a508de32186471359071618281030389085e8008df929e24cac00141eb9bf240042fc85fb2656249a0efc5d92002101c01841c78a463f0a0e2c23d24f1017602e8226830b08f4300859e82af19043198f6c825b50b41598338825700cc18182352855016e0ed8198804b016c012800b05ba0ebc9e885c70c2d016e012800b00b61ab487a8d1d19f251b424c85e90bf20e3c69840d183be0342093c0711bf1016e02d8025001619d42bc812718e60c740e341278ba619d4005802528da016c09384e127a504a683585f71e8a4d6430b84011165049e00585d9004a007418e831510da16a42e98a6280c31d143ac84be80b7009400585d900c2075c00e946d00b503462ec86930352107404c8401042d016e470840100b501862bc88b91f760094005801d0b52134404280610bee3d1430b8401028901862ec85ef0af20184203852b0502325c75c85431e55018600b823f049e150438d85751a69016e6148dfa804b0184012800b00b6441c00b8dc527a2100413380b106aa3d9c2dd81b080b70094005910700c20d540ed81291ece048c02d4061824e002c88380d100c212640f5812b0cea15e438584b90b0d04ae2b6923b025a0fc2068c5791172002c01280610932076c2ab869310e240ac09481c5002e17642bc808502ae034411f83f308260612068c061093200942e9800b03b6155c3498129025621c481581c5010a055c01c807107e603440c2cfe9036103462ec80d10826093411b803082af048c757818480c3055c03080b1002e0094299800b0d0a441c18c8db71eda0e9c88d8266874f02c41aa8f6703624ae475b8105276650bc7678e1300ee3a2a18cc06101620d54012800b03b604a47b381b1020a016e03883550bb2371402d890082af01840588355002e00940058579220e0c647b381b1020a055c64e850082af02c41aa84d702ad0c669e8840104cf22147338267075d055e2ec841d084221ac0da4061824e174c00b800b0bb215e403084071f4a10741d6823f063215b4a7880d102ad08fe11381f519fd018603085d327a501860058319004a441c03081df047d018601284c90632002c2ec80610d260e9a030c3190ba6002c03085790762005c2ec83ad07d2113448981b4889b15b400b80d10c12094a1d8c00b0632441c2ec8fdf047f15b4300823e874f15545ab85308633005c2e242238bb210742e58d710152000a093c579117101862bc88b9004a076c00b800b0332367c34991070252071432986790fc61d1403081270412180a0e2c5d9080e148c20e80a901aa392c3218071032e40da09ac123038900c61d885ca804b15e42d78a8d006200941114031826a002c28b800b074e113401882030a7e423418c453f802e14fc33c87e308c61d14301403180160e9c09a83df006219b42e493d0806319d42e98017026a0d54270853f0ad23a2c231835110ba166c018444d826a002c2268517880e4f42226c5790016005c2d78a8d026a00741d3858b0a7e19e43f1874508c611341018602889b03149e884011ccd0e9e2d4857911c6195a09ac1350446005c22681358af216bc54680250af2174c00585d9002e0e9c2b68517080e53c409a87330496034420e4517802e15e42d78a8d074e162c28b8fe3035518262b680d1237208dc128460389560c322fed0a32139174e00b83ec8b8b15e41d343ed8b8a51a42e285af0af22a347e1850f07da1ac40f0938d03d61fca2e2c3ed001600742e2859d816217648ec834f0b3a4ae22e2d36b07da088c1f6844d88c611344d78368889b49b48a38a37023625a21f6c5af0af20fb460b8a8c87db4c742d485af0af22a341f68f5d0b161134a3c43ed8af216bc54681d907da045c03d914708c50fb682783ec8b8340841bf43018bb20c022ddc105193916760ee82d9075e)) (q (ReplayFast.packedGroup 6 0x4ce60288410d5204cc6168b6909462c4432f82f90466087c18e8bb7064a0cb44dc8949180a143c224850b202e306c2ac855d08ca30da196c1391f723ecc3a9850f0ece1cd2192c133185a2da42518b110466087c17c865f09b226e46028fb91f1211243a88c1b0eb21f641cb840c863b1aa4251834f03c21702119c6a9099608cc290854e858b41f410f4133858a26e40998f53125904ce14682c5137204cc269821e82672c445b482f9058a26e409984d9063a3094619851522224cec348925682672da41928bb706b62c4417c82c513723c2c25287430ec63ef41b381170386061c09988ed1f6630942878948864b2c445b482f9058a26e4355867f2222087c6198f81063b197c24c84d9180a3094224851521120c1480b87f90b32476a162c2c505190c1632f832527963f1a162cb6905e624b4251907d1622087c7dc875122aa3012146c017153d087e162828d175a087c606875518250b5e12e87c30d750a365af828d1cd6087c60682f305ae47fc34f82030fee1ff43ac876906860d9412a82bf04f2288c2f2818885af087c606828d181e17a42f58c131822159c48782552776080c8c1421f851a303c7358b5f05ae16a460a8c130d4e0c14104940323fe0bd460885e9057e087a182cc1314460a346078b5f05ae16a460a92670bc205bc58385e91f82484410187f70ffa1d643b48355248d0b5e1468c0f175a0b5c2d48c1485af304c16b820906390b5e1828b5f05e61bf43a1874705ad0c769258a2285af0a3473582e724ce3fdc16b84ad160e03cc7f2939a860b2d7c179828d1cd6303c2ad8699069a288c10486fd18261d0c7b090510d7a111c9339059160e17a484086a5031e13d4287850318110b5e3ba8ff7030212b2162c01715290a36609828d0bee0b1416b82dd051a17fc16b83550162214c1fd83ae85af0b5c606828d0bd2288c00b8a9504120c147e08b06860b00bc60a84a3181614345fc42d7a4ee304c2b28c23160e0a3432f85f7182217a45118b5f234245b2146cc131c360b5c60a828d246e2a3216bc28d059315b48fc428d851a0b160058c14851b304c1628c0d002e2a540b78a2304120a32162c667002e2a542b28f8d2596167c5118b0704520bc47d1875118261d1430d820304124c24606428d94463044a018b5e8503299410489fa84c729ac2868a66849b437430a424980da02442169082846b101464e422da2aa1fa2113c1b5036204149d940af883a106405783b2844700bc012421f8baa18520e3c88d16422d2c2ef86af1ed6142c2868b311676527c0f091e105ae30fc25788730c310086590883b080e2d2c7a28b470bb21a143e586ad051a4664594802110fa281c1ce8a7316422bcc2249477168604bc2ad88cd0f65071631283e721fd04fe1d580f8826f34e410f90d8825f08246b340a18d623e72041c20905e6235a040c66d297901f621287dc80ef0f0c3b9405da08e1e1423b8433271e4632026c11b157d00de026805d00ee00bc01b856900f901de9b59177005e1384639856900ed0176017805d009a193411b91770102138c5374081a2ee139496a875522ee49dc1d488990ace085a03fc5d70a7d017611e804d00ba00bc03ec08122ee31cc270875500ef45cc44c405d809a00bc8bb849d09c608f411c823501f222642b385d7026e015e16c8434809b45dc03f86b100ba01dc1a7824928d2189c0e3865103c22b14268812f0322088c98f80571f86401401980fb060a07144398439044e0cf42b58417045a3b947688f271e2e3bcc50c838b009a436a03bc05d00fe1ac403e917700ee020c050835701aa194416c82e7048e0dc41b681c71f8606bc9e4822310e610e47f4922124d203ec09f822d805e53fa09fcee51cd23b447938f171de62864024838b21b504264398a1881432bec03f407780fe45dc57d807705ce0dc41b681c709a2428401789f280ef094402ec07f0a6608d411e80a124460d3c31381c70ca2078457d805d08b60914268832d066604bc98f82231f6219246b48cdb1ab201dc69140a18142091432840a195f645dc01782630ca20b9c1b890a113e501fe8bb80a118e6138403f93b3021204140178b2b075101fe03e917709c231cc73280a100fe08b48bb8c7309c204fc6db866f26ca08f409588c1050237fa116d36b22ee00bc63984e1049a226209fc52b058a3cba050c07d22ee0f041b18321014204fc63984e11c2608b41248371004e3adc2c58e8a84930d3c19b93b702e2139a116cc7309c2384c1b18e65007a3c2c1b88eb70af60dac705413f81420b9c16c9177048231cc2708ecf005e4e2c65a40e3a90225aa050c07d22ee0f04190831d06ae0b241248c7309c23bfc70980a1004e20a41168e8b0066038a050ce131dfe0d5c1b1813f1cca0cd401e812b1136430c05042378c7208da164c31d06ae01f48bb83c106c60c8411a826318e6138477f8e131d1604fc071858b1d6d038e0718db70782066c0d281dd1d46390406a836f011a06f401d84231e3a0a8c14f8f311de2170ca08413f9c263bfc071813f086202fc85f86d70e7e0b2218ed177090d04fe7458e13064210c4732909101fa04fa162c9cb1566046c4ea407d80fa1ac416285750aad0b160f0807c854b3b6c2198ee280fb45dc27292d5069e0a9403e84fb0b1a19bc11e812b058a0c7489983ef24f20c149d981b4863b) (q (ReplayFast.packedGroup 6 0x257a18ec65f0d3e0c663fb8759072d0b9630d82bb840611f2143c31b128a25445529299035508761ff8e66842b472c05883550bca087410a827480e701cc5d141998332045c35d87430e8a41443b288211a4d066605883551ece06cc0e188aa81534ea42a04073833201cc15f82e5197231f4668407380e62fcc1b282f50eca1d64693914d031e095410183df14b6097466793f5218d025e05880970eca1d143ac86bb241e453204bc36706ca070c15f8d95018a063c9bc407399a2492c0cc831903c21ac41a78a5b129e0c240398cc5050e1d243a186dd20a20c7404b85d928ba06bc7d4809b0152063c8d782bb04aa103c2e89497212d0c7652d8ccf27be2e8a143c073198a0a1c92f8b46850f0a1c3588318850f0a1c18cc2e519710a1e143828d83b20d3c1c280b91f850a1e0cc8c6b050e1ac4296428798d614b41438ba30d761d2c3cd874d05e631ac1a790c5194e1a1c1468c8f273e1284224862908d60e747ce8cc50aba3e9466742e58a1a31aa143c117219a51c463541c785660bf4866923303ea0a1c096942d0ce20ff20ccc01715bd01ce1a7864d0bc601cc8634097822e0b940cc8097038d0b961a786b10d0a3e7461a946926a906663588c6b0f422b7c0f08199271a3f0c4f68c8f0942143c224851e85772b7c1c082bf03c21ac41a781b51ece026c52d82bb0d0a3e74662939d050a1cc417586fd17450aee52d8ccf174609747ba8348851b43a42534271a2321802118c60505761c6c50041cb802e0ed208ac6430c8a04520c5c17f193906262f08188830f44fc53b4149922e2a22091c579005e16a42e993a10c0e2fc417886590e9d02e645a80b9087a064205cc14914de08c43ba82e701720f0495e8123116a091c27d85e30b0a1e8c0cb93e10a55052617380b903b20f0411892bd116a091c1a781490f46061c1bf86ab09f5061e05c82e7078222d414692bd0396048c0a4837305ca0b4c7f481130316236c473926109b9052605c83c1257a0b9c09181970292178c45884fa82930b4c16c828d01720f0412392bd05ce048c0cb8dfb02922bec4588360829300d41a78373029202ba091c8b5048e07641a79061024605fc0d74123878207640c381230eea1e8c27d42318bda02e20c1c00b29fd02fe83a85931e8e1df42e987bf0b6502e605f80b903b20b9c0c18dfc817f02e405f8e0d05ce060a0e7d1850c1d072e45a8190817f072c05c82d305ce09c408e80bf0306382208ec11d048a286208ec5931c2d02fe17382d3039609c41c680b902b20d8c9f4877b0efa1c5480781cf017e08c480485450372060c6fa811d1c2508c67088f2d048a091c76f91371d9902fe0ac8321017e40247088f2d048a0f6c76f40bf864202fc0dc8231030637d41988e0684e33d5c2c693e90eee40fc216838d12f207fe2da83f8823b121408e41cb81720a341738e0f0307021409940b9851a07640ac82e506c601d405c8319217e1b5438a81830396073c0db81ff1d423c8c78380950a8a21cc7928f27090a3c64311811d06623b720ffc15903b20c6485f86d50e2a0d8c0c181cf0a66072c0db86d120c61b3c3b590330f0a02e416c81ff1cda11b429584e9110507fe03a81ff023a0c847828e9f1b560cc419a81130cee3b6c3e68eee83ff121478d80751afa1514721941f1d4d060e0ec828d1d6605640ec8319217e1b448318d7d030607fc21e8191012638d20ffc1d91d75060e0ec83191d62056485f86cf0f0a0cb208ecd53023902e614681d905b2060c05c80e101b203947628e390126064421e8ec31d8e0e34a6e8777207e0fe42da85b928723ab20c1c1d900ea060c146815905ca42fc36786d10f0a418c18e833303fe02540d08873064a3acc6be832d1c6d07fe199831d02b242fc36890630d9e0a340ec82d905a609c4a31860f06ae0dac0ff833c86d735f471841ff864a019c0de8ddd054e07fc6be8e3286af0764759427186660c740ac90bf0db21e4c36786bf03b20a341728093032221cc21182711d8a3a6473d8441037a33ea138c2d903b2056485f86d90f261b3c3b582d31d623aec1c683f90b6a16e422182711d590cce0ac90bf0daa1c541b181cb0d8606dc7388159217e1b5438a83630d860c7436890630d9e1e140ec807503060a341728095034221cc7438d7d1c5e0cb4716431d82b242fc36a87150da2418c367878500ea07640c1828d05ca0b4c1b18afb124e10f418e8ce303420ccc3618d7d1c550cce1998324867b35f471443339d7e3af4196c38d29b90c966be8e3a863b056485f86d50e2a0d8c0e582d305ca2bec0ec892708461b643c984431d810c6607080e51d690a3604c843903210616274852a812f005c3428afb012e007401b907d0ca20b9c1729029032214940c281e3091a13ea0f1cafb0d0a19441b680a0830b19c42b68184812f2bec1ab85ad03c60a3404c831905ce025c2ec8dfa812f033404c80971b210c660668099012e0c646b18dfa851b1ac40a58afb03220c740f185ad06ae1ac42ec828d1bf50c760f186b10aae1554266843909f10a3621e8554826704cc61d802f151a002c3ef82030c9a175c3428b1111ba236449685330caa2edc602828d0972005c10e8a9f14560bc47e0933b1a421b1c21b82a303760b0c684428d826630ec0178a8d00161f7c1018b110cb219e43f187450c360a32119d20b0d75) (ReplayFast.packedGroup 6 0x2bc01c801704c600ac055806328061c62057c039002e098c06980af0056080c10493090275034e01c801704c606ac055820100c61c62057c0391249018e01c801704c606ac876802b015602b42a0813b004a082453d93bb04aa034a01cc02b04ee018c00b831f21da0d4423180af136608044d384bd015a00e2057c01708c600ac1a880af134e500c101820929622ec2057c01708c600ac13b83510bb212f4056856d076e53c45d882550f2900e6092812d0cd602bc180935325ce04ac01c40af880e00ac13b84bd0bb202ba096c0ad0bb20084359812d02a60c0427d412d880e17640ef80310c62141444e8408824f196c8ad40b780420a6a031c06324ce02da069c0ad080e53c46a3864306020ddc80040b7805600bc6bb8017016e2b4c65a82092072500c06940b7a1da177c01080f909da4ac48e880b728ee0a442a0917d04220a5c0cb863707fe271434992d302060ceca0e909f0c2d034e9dd818f072a1132031d26700c5015e0a48021804200bc02b90ed01a600ac13b81270d22075425e80ad076e015c06981d5294217a401085d3025a04ea0eac00b0041049e01085d301a6015c343834f1f3a04ec09685e92942002a069c057024e008487680d2824f00840ea802f024d075602b802b04ee00840058125880e02b409b8124824f00842e9813b11d604b40938056825b015c01582730042046418e87f700e21d648b641278bd212c40568267024d034e2ef86af1ed604b4005402180420a6402b868710260084059c01708c5008602b86870042081c65f80570d0e19341a786ab0df500860108cb500ae1a1c4098bb080e3318c658402180ae1a1c1a780d3114a07540108d77016600aa010c057005609dc0698309097a02b42848267003a01c401c94f104d6102c0108631042d008602b834f0d0e22940158277097a1424056826700e253c401c826b081637e42f481fb03fa101c11f8d77042e0c7431c802106722b6c12541d5869e015c34380d3114a35dc1798057069e1a1c45286af1ed61a340158d77025a11342ae825d249e16f2096c5730d5e07ac7c7831481a700ac10485d90bbe0d4417989a704ba3492062cb750a1a2e3a059c44d04ba0824693875b05d61ec418890a908d231c2055caeb0a1a2bb202bc0570bbe0c7a040c5b50015015e1a7805718aa1aac2b5910c80af005c02b8945005e0fb202bc675001651dc18f402b805602cc02b8063805e315202bc08100c6083c87680570d1e02c42f3834f0156031416f40aba05e0df202bd0ed010200ac0318687041e02c42f38057069e517c05586430c8a18dc15581f9025a0ebc0ea8d8927a2065c1098939073102ae10780ab018b0ffc9e840ab80c6083c015868721da0204062840301a602ac33888c904360aaa055d0ed0bce076416f80aa83b31a1c0ec836f1b12093c1c78b2a81a7179c1a786870162114427f8d9503660dbc0b88c4a818b4f4410740818a2e083a015c20f0102145c015408180c6083c02b80b318aa174c4a2402b841e02cc03182750ba629ec32f844d0aba35dc040802b031e42043af87fd0d3e17a489e8cbe810302cc53d82f90cbe02040c790810eb61d7c38187fd08ba3f1c29a8c5e8103126410780b10166018c1a78d95036607646398451104a02041fa900b00e500ae0598a7b21da1a1c10780b100c60d3c6ca88350366076408b821d056e034c1678383075e0994062840304aa080c0158d7715a6097c7ac42b79aae4f4213ac063041e015c059800b196909ce1c98b72843b018c343820f0bce02cc281882f0c6213841b78f0a841f02cc031831b041e133c10e895f0ba61f6c00585310bd20c7210ec0b3005e083a059c0b300c6192c1a786ab065a09ca059c0630dce1b24485924b0f3e1814059406380c6087413a9273002e0d5456980971aed0a6600b8ad2852f37cc9ee803884eb002c2ed827512a202c4203841c84eb00bc13a8215004a251213ac00b005e0854012813b254e0b8c18c8b8c843b018c107831b099e08742878275005e257a148d11f01f109d600590010c86119210ec063041e194c18d84cf0d421fdc3ac802f12be0e5c005420fa88628e2100c2f30cb617ac2b090df0fee1d643ec914d088e157a089c65d0ca62902031c063057a09ca056c19708b240da031c33121da018c28b83550d0e192c10a85e7016202b4a6f93d107fe399c062820f1bae26942bb81970a5e06cc33493c4815b43b410a83551b8a4f448d4839107fe375c1ef80c5053222ca031c6670a2e018c15985a30ae20ada031d0ed0a2e0a5c00b8063275202b4a528e58815b0a5c28b8063275243b4333864b015a0f7c10d89b080c70c1c03180ad841e0802031d0ed0cce0d5432580630ade044c0cb80391bae02b413a86910cf9044e3218507043a0eba031c3550d0e19246ff8113015a086c7b78d8725760a4403194f4860f199c00b83550d0e192c3228335060e065c9e283c4866b199c98842978a2e0cd41aa85e701620a5c19e82b304820eba19ec20f04364f1c48043358cd61a1c32580c507be0aac16682b306ba4bd2198c31b12a207240cc8332864b15743fd86210b790af632586a7064a0cb455686870662072615e81c886632ab434383310667005c5524331955a1a1c0cc8950865b0c6c2ef945e864b3ff42f48355142e1a643538325057e1872192d26724f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2fba053c00500ea02b47548edb005603c476a806702763a040dc8edf084e035c061805f1a36534c76981fd0072191c76b86e11dca0ad439081a1014d04ee01c8005021a3b5a061c0ad00720014322863b1ae635d40ac801b293102b606380c9111638f40798e070186225476a8005015a09dc13f827b1d923b4c0fb826c8257001431d8647018e35cc13b827b025503be3c2925b1db500e609d8edb00723b640768e3d008e3b7c236925b0eee418c077413b88da00e476c8edf1c0e3b6c02088fa80733b7c01c812d884e3b6a095c33f1da5041e703805f8152430201cc46d1dbe3b5c0968ee1090a3a0402f8e0700723aa42a481d703ba511202fc05f1db6001431d80a901ae032406380f501e63b5475481b9001a0a8c14f8ee51da607f41368fbf249634da02fc00500be03cc0958ea880bf056400280c71c0e015c0ae8e53020e017c09881dd05fa0d62096ced70932001431d8647092600141978ff48257056c72980af802e041c0c5403982563b6a002c0d3000a3b8476f80391db202bc7d68eda815f00e476c80c30192031c09d8ea9112a3b540968e07000a3b840548edf22061f5c36786d904ee09fc13d876b0f263b247698cf31d223b942da85c729963b7201cc0c30192031c09d8ea9112a3b540968e07000a3b840548edf0072440c3eb86d904ee09fc13d87931d923b4c6798e911dca171c05780b7884a3b7201cc0c3019200e4063813b1d5222540968e07000a3b8476f8d731aea05640b2816b1ca6009c081848b0912335c6f280b71db504ee0968e070076001477080a929aa04ec368412d9db63b7c21380f31d5203b471e80051dc202a46af878f0f1a41fc8318d3d1ca603bc00483b908da11cc7408173004d03be076812d1c79001676f80d71db603bc71e80051db2011c03b878d0277418c0964005827603d476a80ef1c7a3b7c76d84270152035c0028ec9211e1c9a002c13b01de38f476d80391ae635d40a480f31d523b7c21380a901ae4cac9be853309d211043c68707207e418c09688831a7a001476e8e5309fa05fc0138e9b1be206520a4c3e900aa120c23f86490b02353a09dc0ef1c7a381c05480d7213a00ec3fa40b79daa3b2405b90a30e4d00ae71e8e071dbe109c05480d700561e3c22085431dbd04b606b809e81df00e405480ed01de381c754805721823b7c76d84270152035ca75412b88da12143d48e80824b104c76e40579d52015c70340d381a638f201ccedf0192031c7718429007214f475480f31116381c71e80af81523b7c06b94eb213902b605485fd1a7500e67718edb01a638f401c8ea901e602b201cc08b00da3b7c21480a901ae04ac01c8edf085202a40928e0701ea3b5414f8ed3015e1e3c3c6907f207e418c0968edd071a39b485283f708ee3a6c27490031d0104b63938ec903ea536a092cedf085202a406b94e7005700ec03a81c301523b7c0618d731aea41fc68d910329aa0564a4c816700563b847298103004e11b4338848124b6112c76c83871bca08d201ccee5024a3b5407a8e0701ee3aa403680a91dbe04b437f878f0be602a483f8d1b077a4cd4881846d1d0205640b38038825b3aa40458edf085202a406b812b8d9a064a092c08b00da3b7c05480d70546206c17b878d1d52418c0798d7d1c0d034e07880ed04a102de70384551d9102ce1458ae0815f02a476f80d7088102b6703803b1dbe10a40548cf681570f8477040a99dbe0f3476d40719d365324740406382f63a0202bc1592932059c2428039804e394a015cea91c0e52640b386e51ca5008601080b3007202ac02b802b00e2008412e875700c602a42f182bf0159015e01080568153008403180a90165018e031800b053102a600b86a70bbe02ac01c802b00e209743ab82bf22da1d743e48021087e4afc8fb40718042018c00592c5134e0ed422686870bbe1a9c43e4021815202ac0318039004200ac03880b721ae219c8b64071815e177c054803900c6002c01580d3258a113403889650412348435a8fc081a702bc2ef80a9015600e4031800b005645b412e875b0ebe1d5c17587fd057e497c4a28cb512ca082c90840af815202ac031802b134e23fc5d840a98156018c01585e301520c7c4d394030402080c89d89b2815302ac0158063007200840578951016e43b48b6875f0ffa3f1c28780a8815f00ac03180390bc602ac00580af258a11344b290ed0a824ea4287915d018b0afc9d340af8bc645b412e875b0eae0bac15f86fd040651d407c80ad8d4e1872055c351015609cc01c8063001635dc27681c90bbe25941a9892911fa43b42a092b123a24ea414b850f07ea4a5499d9305018902ae01c802b00c607241a885df0042002c6bb896506a624a447e834b24be08243a187451ec21d947e3926f06ce14dc5b84057802e015a031c039015601ec05590ed015a018c015827704e6150409240ab80c607244a283330072197c0108951005602ac12a890f0bd23f0413c915a815711e49dd4063804200e4190802b04ee15e403189510392197c17c80ab1eb2420404782571e9e005c552828724be082436382c30e864cec8b08fc10a6e1d1c21b84ef00d2144454e87ac815700e4015875b05d6497c19940638072018c03dc4070bb20c742f4883d0b9e143c12a8fc7212a3d62031c03900560b8c00b87f7118624a201cc03900f6) (ReplayFast.packedGroup 6 0x3b6c00e8427000a3a0423981bd020200347cc8701053a36f450c80b31109034e76f802100363b640238001008a3b84299802b1db60f2c2138015802a00147404015837253e423980150e1d006e00d804781be3b7a00dc0210a6600040238ee101ea034c76f8edb0782109c00d40f58056381c6a58ede808f03d47408047000a381a023c04700560f7406c40f581ea11cc76d40f5808e426c010853300563e5438a8d0f29f23a6c0cd8ea881b3440c06c87f481e30a7406a40158f0a411c1dc801502810016081805102e6001206dce070056337206bc01d00021e3c124829d01aa10f46548ee481a705fc71340cf85e2203c7de40c38bba4a7c1bb86a7087a44444e2404582fe0112053c3890eee41fc3b7878f233e3b241238ed501d601da04ec5a913e5017e1e18eda809b00ac29589cb1dc500e600b803702a900ae76f8edb007200ac7548159000235d40d28e53009a381c0ae8e8100be079c04e8ed90712029a059c43b1db9029e01e81a905de024c0ac815504d200da04ecd731aea105c1b78ed680bf00e40158ea9034a394c0268e070a6600f41e78e471db5013601c802b1d520694729819d1d3603fc0d48edb084e35cc6ba805f009a3a040af8ee1013a14cc2a4854d1dc61a6c23b871d09ee105476e409d82b200040158ea903ce017e0ac803922660f040158ea900820dc476b40419d520d8c00b8edb084e01b476a80eb00823b9450c86170b4253443a087c10b62048c2d94041833a06a402083751dad010674d837d230a3b8c0df8040809b00ac754803902b244cc1e0804f033a3a6c0d48edb084e01b40008d731aea42140268045059615242a68ed902aa3b8c34d8389005e06fc04e8041051e35e2026c03902b244cc0158ea9210a1edc299801707820694729819d1d3606a476d842701263b84026846d28a60fac053877b20fe1e9c3c793011daa091c02f811b09722b2405692bd143201ca056c8f723ae3b8c27b8edc80bf14cc02f84c2814f3b6c736812480bf024c0008d73001611f40f294210b0d01360ac802b1d5242140aa803902b200ac7549133034a35d477087b7002e394c76d8d7307d600bca33854b1dc611bc0268c488073017c01c80a700563aa486a8ed6814f00ac7549029066d00e601c8ed900be02b40598e07079e029c71e40b382b200ac7548151006605549db81710e3e091c77093c303660d54571827d12c102b6056805f00563aa40ac8ed7029e00b41b880cf112102b6236805f00723b6471e802b1d52056433883ad015a394c021801d005e030c4488d9720fa3b6c05983cd262236f40398edd08762862061ce3d00723b6402f80ad1ca6010c1d6846d02b253f418180b3803a000476d83cd1b7a3b7446580551c0e0cac50c82b1087635aa056c0391db2056400b880a80bf3b5402f8251015a3a040158ea900723b6438f8ee11db611cc2138e3d0faa02ba056ce3d02b200e476c801704a202b472980431db6109c02f80af81be423c04f40ad80aa1bda053c03b26521b44831906c80bf056400083c1273500e61ec803880af539474040399c7a037c09684430f1a418ca18402b82b200040158e0700723a040b1815b1dc2394c02280511db63b6476f83890786005c07488151d36040402b8e3d0742142c06d405780723a040ac815b1ca600ac70380510002058c77080451db23b7c76d83c3002e205474d8427037201a402080391d0205640158e070002058c77080451db23b7c76d8389078603a421382471d92467c3b8878f0a861102020c08d1daa092c144829f1dae02cc769403982b201040158e070072015c76f403982b20104085802b1c0e3b840b480391ca5015e07493b708da000402294c71db63b6477182a5078e496c29e8f78808300ac70381590002010472981691dc2011476c8057005a007c04383c11db60e24053805f00cd029e0008d01005e0274051c8731dad027676d8ee514324a1483a40678002015c00f80871db601b476f842701d2005c1e0810f005a011476c8e9b036e02340e18d731aea3b8c29e801b1c7a3b5c0aa8d45006e019c76a824b05120a7c1518ed31dca0a2c3c440679dc600040228ed9048e3b242be801f010e4ea494582471b1a51d48f08e5a80af00040228ed9216a3b8c02b83c11dbe0a94074853d003638f4027815100bf0b2c0104057838644cc0d6404587d201547248247273501060158e0702b2040c01cc017276500ae03a81c302da3b8402b82a51db6059c7299499020603840ac815108da005c64e8ed9220a01040e98d5c800b005c098400181a6001477180ad1d523b7c29e84290152035c04584410f1a1e2c3c890630e2a074404f8001008a00ec3668ec91c0e091c76a82c10145006e9ad9430800b001476c8edf0036381c0618d4b01a5006e0028ed9015a02a476f80f501da3b5471e94310dc61e4ca2b8ee5039e3b5a002c005007202b4754805f1dbe035c0158e0701ea03b476a8e3d0116006c7708edb00da109c0578e53035a010c095809d0db61e0476b82a30c1e3b9200dc01b000a00e40568ea900be3b7c68c87170f26357c76d405f83723b5c0868e80803702b47548039000a191431d8d731aea05640b1801b1d0100ae0568ea902763a040dc80750186019c0028edf01ae3b6c213802b01e23b5402f8d1b29a63b4c0fe80a70122023476e8e9b0222)) (q (ReplayFast.packedGroup 6 0x2f92016c00d1dba000476d8e6d20fe1e3c0258ede800311b400d8ea90076003476e80151ca600ac0008e07007a00b4a72817900ae02cc0878e9b008215247718edf079e06fc27b80e51dcd0106595804c805b3b6c77080011c0e0f4c00a8e53007a00ac01680d91c7900b600a801b1d523b6c77080011c0e0f4c729803d001a3b74216802b033a3a6c07f8edf01ca01e436886d920261e4c090849b08810006236801b1d5200ec76d800d002a00046b98d7502ee05549db8151046e41c474d802d003e021c01b90850f6e141c0208ee108de3b8c2a583eb00fa519c71e404180363aa40068edd0056152477184f7005e277201dc00d1dba3b6c1c6842d00363aa40008d751d0200ec021846d08ee11cc7718ee1030215240f380b7012644cc1e08017006e3b7c02080bf11ee3b92021c0151ca63a0407e800d1dba3b6c1c6842d00da006c7548091009e1be481f906311060fe42da80471dc613dc74d819d1c7a010c04f80dd014a1ae476a827703d2096c9688ed2808f3b6c0068edd009e1be481f888309d2011c00d8ea900aa078483740559fce3b5a023cedb001a3b741c6842d1d02011c50c83be809f003476e8edb1d02011c1c6842d077e005472980fd005600048c68d0f1dc63a6c76b80950211011e00a8e5301fa003476e838d085a00ac00087770ef640fc7ca83f90286463468783211dc63a6c76b809510e6378448c403b9c0e3b6c1ea80151ca600f40068edd1db610b40158edf01ca53ac03c401b80763a04023801b00fa38f476f8edb009e0f3c1e5805d2265013e0068edd071a346c83f8edf01d20054729802b08960154a008e06808f011c76f853d01d206ec015804e8077011c76f853d01d206ec015803b2096013e38981cc8077005472980fd008e00ac027401b9db60f0403e8e3d008e3b7c29e80e9001a3b741c6801b1db2017c770846f089641fc01d401b801a3b741c680471dbe14f4074842f0056006c2208e070f1e015483f844a80bf0f0403e8e3d008e3b7c29e80e907d2036c01dc78f0075015623680470a1e0054237805508ee018c0338ee080bb05ec770404fa31a3b6a023ced7008e3b8476f80011dc601f471e809310e63b940558edb001a3b741c6907520fe1e3c6af40479db6011c1e68ede808f3b8c76f8edb0056005472980471c0e00f407080790db21e4c0068edd009710b4221404780ba013c025804700fa38f476f80e900e201d4027800d1dba3b6c216806d0122017c21e8ee500ee3b5408e93e920fe035a03bc2a30511017e04980e9001a3b741c6842d00da0244000852901aa13a414e820c80bb003476e8edb085a0e34027805f00ba1e3476f80e9263101c60db81b900e1017e76c804b001a3b7476d842d002a394c01585331dbe03a400d84411c0e1e343c890630e2a34f471e913302f653e4740405da07e003476e818507ed013e76d800d1dba005402f8e5280973b6c0068edd002a394c1e0805d0096013c02fc46d090a39b402f8e8080970054729805d1db2012c1e0800d1dba3b6c1c6842d005614cc26a84d71dbe03a4220878f20fe1dc467483a32332027202ec3c1001a3b7476d838d085a0054729802b00020fa476f8e0701d200f403c801d0d9e1e141dd80a31431013e76c800d1dba3b7c0748edb00ee1e3c3c6907f207e33a46a48a1909d24c9a006c0b71db6013c754800d1d3606dc04680a71dbe0264015800101e2109c03680e90a863422006c05d014e3b7c0698ed90786109c0278ea901d210540578099005600046b98d7501aa0a740d1869b0a8e522423684851d0206e4006405d9dbe013c75480e900560172053cedf009e3aa4074802b08720176771805d037614f40e6405f9f2e3c5202ecedb0e1e03bc02f802b01a63b643898d1b145e381c83f8ee3009e3aa4057801524b60154031805d00cf019c740405f81a6017c76c404f9dbe3b6c01580d31db2013c7038a2f0db21e4c07280d300ee3b6202bc0151ca603ec07e8056809f01f471e80d31db202bc04c8001009e060404383c11db60e2421380a70776286421d894b1dad037e06f8ed881df11b406980ef1db1037e053925a81a7104c05bc07d1c7902ce08594e4815f01f471e80af1dc63b8400a8e531db611bc2098edf1db2496c3b68da0815f01f471e84131db210546b98d75015e3aa48c5854b004102be00a8e531dc202bc74d80ff036e341476f40af9dbe3b8403e8e3d08263b6400a8e5308ce012c0578e81033a3aa42a288d0815f02bc0598ee2815f3b7c03e8e3d1dc2067475480af08263b62057c0e90a7200ac0dd81cd0e261e941eb80ae816713f480140af8a720054729802b1db611bc262407d9db63b7c21380151ca6010c1e680ae80ab11b423b8063276e3a02023c00100aa021c76f8edb079a087c02380631dc610f42918a190b42356a031c46f08ee018c77040479dbe0f3400e8133008b051463e401b945e432403e40158056005476c8edf003638f40d28ea903423a6c0db80210a6603a40e687170f26017c6e48eda802b006c71e81a51d52068474d81b7004214cc0158edf01d207343898d1b020e3b7c76d8427003638f40d28ea9004214cc01580e90002011477083cb002900ee20980b70881006e00d8e071dbe00ec01583e501b1006e00d8ed9004200ac00080451dc2011c76f80d31d52066c7cd8e9b0782) (q (ReplayFast.packedGroup 6 0x2340478089000e194c977808b0ea2032c2da800f017a02ec89f80910ead02fe04587f710c63f1c287808b0fc6001c7ad8675112e498c25c88930042367c011408b802e022c10180be8117001c01787590e8a023404540bf818602fa045c0d1210246cc04540d19072186c43140bf8eb2001c00b8223017d032e0058006818711f4003408b802e20da044c0cb002e022402a80068113032c06180070112174c003808d011e002c49d88a901161f7a065d36b0111030e0178006817f46dc4284089800e00bc044830910d2001c06188bb00ee1d6c05f40c3804a001a05fc83f2366223a05bc4d9173d022e1018ea4800f022c3979051000e023404783471159022e00380bf10660084045808f12b2010c49f91af016d02fe00388ad01861d743e480bf1246085449f8deb0a2e254a05fc0cb000f001c01040919a8616546aa4089802e20fa003c64b0d52001c8c88f6d0122022c04786870b4e02c467880d119f9001e00b86a901a602fc8d6885b0112001a05fc94d01ae41f405f40d7a0fa1aa406b40d38d52136426580bf01ae211205fc08d011e02fc424883910b6010c428850b109619741a393db25de1d7428785e90f9220f442b40bf81b2046c05f882701a6010c45440d98116023c400880523661d7436e91af1032010c40f40d7902223a444b91b30eb61d4c54e926110dd034e045808f02360a0c05f88a281a348947f540cd857e1942065c50b1205030e8d980b6817f409c8d940b7802e217a043cf9b010e03b40d840b59a16343434d40b38b5604ca04cc017014901b630381390e1901765f280170082046c2c3402b933200ac03389928057266402e89971316008c353802b132a16ac872898d13161124011926712fe005c023855d19da256c5b180208057005c023802324ce25fc17886a70aba242c4c3806d131a43941cf88d70a1608244c7802b12b501b617884490cca4d1467686bd0ece256c3a18e5680bb01744c98023133201b400d80818f6e0082036c0230b5601bc4ca405d80460174933809880bb005c023897f13321f7c10180230d4e28f402e40239332266c0058023132616a4094899480470204021899b08fa080c011802f12fe3f5c03640819336002c010898b0f96142c4c7407785d60b9200dc1330036019c01c401b80ee006c4ce8081136e04cc2ea8685069e24ba03bc2231375006e00b8077044626ec04089b70266203440480470166257403789b50ab6006c05a40b380ee09dc0598988816b499c4c040b3808e02044db8133101a202417982f50dfa4eec81c86c70e86095414f81b701ce3d8483589b505fe437a03bc223137604cc0408809002e011c104820512ba05bc93389890bd22604179865f270601dc8ad80e719ce4f32040c095026602d410180b30072020493382dd02de26042f4865f0ff609540c440b58166005c02380810266499c0b78a3d130102ce01c8017008e257410494031311020604089ba815f459c2a940ada1e604ba055c659209102a682184b2814f06f49fc40a580aa2b92051c6650279027e26c8a6e813b0aec6904099a4c21a449588ff30cd619342b3949d23961f7c6b6805f0a02124409b8391074d0256033813280732d9404a8039176604cc9338b0d0cbe1a9c2ef84971ffa00f430e40398266492c01c8095985e00bc4674039944e025458680390dce30aa01cc03910a90256933813281272a7410f407d8946008203cc7591f0d01de90887f70eb242040df8f590ff21d4c8ad913f27060c9c0738261020207bc39585192082065203ac96b13f2046c51c406d802e011a026d07d0041011e4bd806d0042011c026897c80e313543ba406f8bee0b22036c97500cf010c0104047801616a44bd804712ed018e00b8aa080bf50cc2c2404380be4784021937f0185010e35680f9027e010ca3a405f8d5a177430e806300be091c2798abb035204fc9af405f8bba017c356929f0c3a01b4033872308f501b68148da680cf13642ee85490d5a1874858929f20fa017c32692c9073606a4930911102aa27141af843b033e01ba031c067230618f435685dd11f24b2483e806d09b2055494f930900be069c0cf811500c61502036c4a300cf04fc983406381960334306405f80be193435680d10811017e2b3917d23c20ddca3b405d8baa09344874057a266089a02acaaf2726002c203805700aa4234298405780aa2abc25a8b7d026501561118ad6809b0134933896c809f0974192404da0fa25c43328c7d057e33e42f4915b05ce25ba025c5330041011e2b6841f008e460c0128974808f15b42fb83c912e648ac91d8970808717749984041a9162b9201ec2bf0bd2456a01dcba50df900e62b085eb002900b632e915a80571784210401ba4be1d143b2865f05e21d0c35e874709d63f04690916126763e8c1b382a90586070423a84370a6e1eb200ac25d05f216f2006c0c70562439a000c0011db6003476e80151ca600ac76f80a91cda1dfc36c801b1c0e00f4499401b801a3b740008edb015239b43bd87a70eee40fc0168533071a10b4015801b1dc2131c0ff800a8037006c75480011db63b7c38f80de805b0054729801b1d5201f471e819d1d3603fc0498edf000200ec76d800d1dba00ac6b98d751cda1ddc383802d016a039407581951c0e3b540bb9133210a02b46c4837905ce4af401c862d0bc6) (ReplayFast.packedGroup 6 0x336c6d985891b5d018e07b80930c9602a4005800d08460f04039804d000209041228d6919b6018c17381e71b6614cc74740638036193434b868f0c961a5402e9159016a06940cd817119ea3504691909d0d9e1afc28580a6801b18bc315814501aa003403140a98c5e1a54a1b864b012603dc00d864d0c561a5c34780d5012a44c4054805d1b7636cc05a81a5033605c467a8d411a46040434e84011b5d02a6317869529050256064848e8127021401084d707e100fe0498d228037006c0548095048235a466d803f0b1a11b46d5832b1b65025604a801a8153006c051c62f0c5609142d140958c5e18ac2d140898c0a53fc6df40638c5e192c34a82af286e0ac4a7f8dca8037006c04482d3003a018a049ccdb02c23562044c02100360074326864b09f613240498089012a0b6c1668946812b18ac3198095055e0ab419c40958d1e3dfc2ab4089899211b43158631297a0222049c64b0036193427d84c91f75018e326864b09f6149c01040358b5e008429380108037006c325803500e60004026c5971b5500d61748e6f003a30a4005403387aa36aa00dc2e700360d6c6d2401b848a192c66d82411ad200fc174846d005e01cc6d5859307aa36fc8038db31b5e039490b4011802e004401080330c96006c3ba84d90caa0d3c0f0805709e5006e031801a803f046c01c401b803e2ed4600804d0042004401a8b0f1ea6006c08d8b671c4a08cc0c78255003e2d9c2858c1903324fd4514825d186100d600f8bb5009a197c01a801f1802234c00880210d5214cc5b380930036046c9a3803915ce1d0c10f81c31ec2132c057409380424dec0084035803e3004469804d004214cc00886690cd6087c5878039023600d400d403985e20c3c3a2876500720d9a031c0e3002101360108011058a2a4c224809314ca197c00f8a9b006629dc026801b153a1d44365875928961ff47ac81c5242216dc1da404d8022199c9bd8020806f005c01b40398ea21d943fb8fa31f72028c1b28fc724220aa4073851b01b9007e00f8063002e02a200fc01f00c6005c53b401f812a0be4031801f0cb6004401c80b3009a087c00b808f13ea006c0b781390bd20c9c9e590de809b01340084063803e004407680ef0266019c01c808f0036018c2ad82f10cb62a747c481390ea21b2c7d987450eb2512c3fe851d0c36349c22790df040a0a9c2f5837a81df007c50480ed01de02cc10a803881df0044047924b02de006c5a685e927022d8c80a40ed802204cc3ff801f026603b4008865b24ce492c0b78af50bd24e0c86f81c30fee0d5403040ed900e004200fc01f026502a6532809380fa004200fc0930022005c9338a65003e0bcc574401f8022499c00b808f003609dc0338039050229942ad865b003e0c32049c093012a00e4059855b002e0c8413b865b0022023c00d936b1506497c178801f8e921d0c35e87b9025e117c00f4093812a00e400b8011011e006c05492110fee1fe43a2875324be008483e809314ed02a600b8011012a00e409986a70cb600cc2f485950c2a0afc1b287650ece1d143a9925f030d018e026821e806b023c0084033802204cc345869910a5007e0088a2100422c14104907d22c204e410f4011812a00e40088025005e0046099801100c6007c5168067007208245b59403277640e41898c38803f03b40548067119e007c00b8aa116d617841aa80b1012e2ee435782e1029640bc0ab856b075e05441598340803f005c5508b6b01da00d400f803311ca0d5404b93a9052e2ee426092e081db239489582d101d331f401040a981522ee45b5801703322a8205cc0b90295034e9088fc7086e0bc43b4874d0d960d941b3861b1f46039c0dd80d281af03b407a89cf01e22f3c00b8ab9044a14cc2518b2501de1d0c3a28f610eca03a406b40f58042253407640f1a6d63232076c0ed00e5035e4868fc706ce484421b836501ce06ec15180d681df4d1c62140ed988600bc592850b18ee002c03d8b8081d3142c621402980522f1a071c147004100a60108b6300862f0450a8017150a038c5e480291786499c57b907d129a0bc492f86631776267c3a18139113d038e5e080290b522f0a014d4b317920084014800a800f001c14440df800e21fa06ec0071a11036e00392a881b3001c18b40d7800e1eb2069c00718f10346003918e8197001c89740c3800e1bba060c007018102fe00386ec8033001c00c40bd800e3fea044c0891b6d02ee6b792f08123472c005408f929a0082045c08b086e10a47a6408b9e9610ac7a8408982ea342a023c65f2349008e0108023011626a404789f1002e011c308896b011202344f44089811626a41a786b10c9a178ca2f92de8047022c4d48023002e0d340f080888047005c011896b13d2023c4f88047011b23fc0154023811a1d0c8288023042a005c02382f3011e27c49ea896a811b080c00b808d008d023e04589a9069e176404788231392008428586b113ba3dac7d484072002527ca788e4b0982088406a408f8042022ca3489a8811b1bf4015408ba5be008c00b8047011625ac4f9806701c640e49dd9403031e09549fa89f08117005c0cc8046811302c495c400f8d32105ca3185bb0369001e003802f017e003c046808f0112001c32992ef0bd2022c3fb8fdd0fc61d940658fcd06ca0d9c15f853b110e21ec2ea89ea801f)))) (q (q (ReplayFast.packedGroup 6 0x2400a803f000e1aa4013811b00124d1c067805b00d6132c01c803480130024013800704120084354806d18a615fc00884d500d24f0c597406d80120824013800700da3ed403780110afe2dbca018c5080db001c0048209004e01b426a80110afe16ac627406d804e002410480070d5201a4036857f00223f3c9c4887519f2163c6a8406d800e499c58a406980b6497a00fc2f10d8d00260108069001227fc4158533004e001c83e8a31003e28ea034c0090002001c35483631eda0d6c6d34027804e258c036808d00d101b64ec8685004e258c00385d90042486c015806904120bd415f93a713b501a64eb806713b5009e1aa80970055005601080098946001e0368069002a0224005808b28ee2f545968009193e005c5618027000e3254042c2bf0529002600a800b001209dc15c806c804f01b400a80690112002ca3b808b17aa4a9c5964009811600245c38215004d0026013808b0126002410a80848127022c034821517a9009e0458015001601b4a3b8a44801302240458009042a2cb2004c00901260054179808b0016472c48d80268127022c5238215193d0026179808b002a0224005806d0b1a41ac12a834327761d7c3ac82030ffa1d9423e8fdd02320d941b38a45165a10dc0dd80db0011022e00a8025011300bc00a4085802e2b0a036c01500160054017806d1942009400a406d802a01b40178b2e80f345cc008406d802a005c56380770eb61fe490885e9121e09547ac8b8880d300840008015069e0196358845680c70d3c501405d8cbe3f1c7dc90810d3e05341934015995a00540338ca2802b2e2c02e80011716018c5988cad069e1abc5018cab0aba492c52580150bd25302031c001195a177c031834f0d5e1a6c0328a4b01620b848188de880cb00040318cad069e280c65586af0bbe1a6c5c5825d11fe2b240e38d8280c72e2c02eccad17b60084356805d1496005c56482f304121b1c17a86fd03860afc3a191e1219e3d84351405d9716066400b8ac880b71d0c3a28f610eca3f1c9ff8366809b0e7c008403f965a019c597403b81ce02f201acc7500ce31ea019c0171515007607385f50ec21ebc06180cb00d60c8a006c01714d9002697884db0ea217a403c4005801619d40528b9b0956001452a85db001100165a08675014a2fac329800d22b6001405d400d8cea2fac0528b9b168212ac00689370ca6002c2da82c105860074002811923fe1fdc13c818c800b08a4005867517d602945cd8b41001a330c2b680650bd24eac0028c890e8612a43928452803b136c3a78305086e17d40dd87af017d0036329800b0b6a001c15f82c3001a00746cd803b25e100265a0893717d6002c0048027804e001e09383650b2a001a013c653057e003414f801d09b61d3c182843701ce06ec05e401d84521654125820323fd003669393bb0eb6080c3a992f30495002632985b5198615b4004800d1a4e08cc444875b0ebe1d643a987fd0eca4bc4055869f1fba11c41b382a102be03f421b80d0801b16d412a85cd0bd247fc3e784da8013194c8ad82f50eae457421b81ed0e59001e3b3875325e100160528c89168212ac25240018c62192c31580090002001c24c8033010a4a1c00280330012000400686950d1e185404280070c960862002c46d092605d40028d151a2216fc01f40078002003434786950c2a001c6db800100124a1c0bd864d0d2e1a3c325869500ba001405a40079b6e009c0008009001a1934347864b0d2a1854943803307820fa400e8021099215245f28035009a001c6ac404d801a19343258d1f1b3201b401fc59300e5001e01a8d230c9619345f2806d000e01cc2c98dce806b00046df400780d20a8c07381b901b2375421580068067000400686950d1e18540264027806600d401f9193004d00fe000800d078236646ef8d2b1bb6375404582a300d2070400340359bb200ce0009193250e00cc6f78d331bda11dc2c980d6806700248c9802707d200040068dbf1a4636ec6d98da91b260a8c0e080eb01b1009e004868f0c96138c26e81810aa900060008020803b021400440019b66000400883cd1b5500061e0800d1b2636cc07580270a660024326864b003a0fa46d58da9084e353422280010f1e090c83f8d6919d215f42c680631995007600e80090d1e155c2a780f310e63692004c009004f0034a484009801a094401f8009004e018c11c864f0c9a192c02082030c5e1a540198a0104aa4eec5d440338c960222013c1f3001218bc34a871b268251842e6800b0066372a004c58d19b6009c1e0823b1b6600d43de87c10f0a1b646d5932900121f4201ac3c1003a1634315868f0c9616c42d9800b006a0084898888500b634c417d884680c718bc34a802f001608c4479404d8c9a192c94384fa807f003412940338c5e192c34a871b0b9a53fa013c033002100366d98dab001a006e1e68010801b00743258093001a006c01f8063004e09140008095009a01ca04ac01b0126003401f8063004e1934317868f0d2a00bc0058155286e348c482809500d9018e049864d0d1e192c0118be500160ba4247403f801a192c0498d590782006c0518cdb004e038401190bf005e1b540aa87151a46012ca7c40279ab21a5c347869519b600fc0b3802701690036317862b01ee02a4005800d00c616346d585a3250e0904122843b1ad2) (ReplayFast.packedGroup 6 0x141400340558a0e001a024c407000d00be2918006803b1a1c0034019814a00743438019000d00ae03380048033142c02e400980aa00bc00c8007004200ac343800900b20124021803f000a0d4c1da8209018a0bd202ac1cb001201640cc802a8033142c02a4005800a0062011c005004501d6002807480e700140394077800a4e2a037c00509bd01ae002886080d300145ad4065800a2fda030c0051521017e0028a8080bb00145584059800a2fd202ac00518dd01260028cd2807b001451c403b800a298201ac00514a100ce0028a1e805f001452f402b800a2e9a012c0051425007e0028ba8802b00145bd4013800a2902006c00513f1002e0028c70801301bc002800903c21132004c021000a005c1da8a5f001200641048ba70dfa03341d84009800a00840218cd2800b002c0488009000a00d4111800d1346002c0cc8992801b002400684b91f9a1f8c3a2811b044600bc918400d8042002c1118b6318c9001600580910009002e010800d0016078c006800b0026010c004802f08fa080c00f801516060094593849f13ed009623e82030ca616940178043130a076c2eb856700be13340128011096a27da012d2b1026a160a00ac47d040600547eb401f943a28144188fc1013a458400f933b086e0a8c0e0803a802b12d403c4013801a004c01481e30015004e00a802f001a002400982031fae43ac5754015801a010c1b48499001201dc3b387f906ce3f1c0e1850f0aa1004ea3a8024801b0024111800d146a23d40098bc1005e2c6400580210a6600cc7e6849918ca51bc01e40138042088c0068b730012004c7e687e3069e078403040139ee60082006c02f0012088c01a8005002a12e401589830026268a002c021005e0034490802f044600d400b80048013005c02a82230042010c00b800b00122a2c53e8043002e088c009802f14d9011ea618006803b016c0104013801616d432c82f900b201243a9913f064e1f9c00980472102229c154875f0eb21ff43b28fdd06ca10dc00e40138cb201243a9913f0fca0be47e68059254e004c3a9832709de13c48ae92a30e06039c0b181f129f24094a3940498eb61fe402490811fba13bc00340598092001c02c875b0ff2470484040598092001c17c86590ea644fc2c885950e0613c4023404980f6002a009c2f9227e0c9c024836506ce039c150816329f21c4c3888d2d0e0e08bc50880a700260f8c9ed404985f21d943b187591ec2129402e83a4801f004434c868b03c2027c00780570f39006624a801922562504665814501d100666458cb5173a19740358bed002e2b6417980190d421fdc3fe87590ed20d141b381c300c9006600b8ad905e61974274893d0a1e147402c87450eb20c3c1868343068a03fc02481ed031e065428185050e12111c00c87d90ac6101c66440598a3a146c0358bed0a66197400b8ad9127a1d943fb836706ca1a7c07382a301ba03040ac904100b201a471240598386143c9d4851d002e2b64179865d09d2063c0ca8e55089e08cc187932d04aa1d0c34c83550d7a43fc02c406b996a0d3c343806a80df189c010406d8c821a141378d8280d700fc6654065973a1d1435d806513d201a608d8c6680cb13a45ce87450d76395438480ff0dfa01240c786bf0e1e1bd40db81590242332c010850d28a6073464580e723c2143c5474063841202b2000c0010ca9016e000914e8097000456d403f8002449a01ec0012841009623e800d804a0032019c2f10fc61f843f587451ec21d1c3b480d324223f1c055836506ce17c42f98a5d03820b0c06e400d806a00440068017001600cc01484b50fe63d9428785e90a1620f4003403382b200cc4278a6d155212d493190a70fe63d943f187e10fd6143c0dd84370eb23d843b4836501ce0a8c06e90890a262adc003882f082229f2019c00100660564005803d093212d40108b19146a2dcc0ed803f28f65084632403f8e8a1d6403084531eb21a4c13c92cf0aa500f67e687e30fc21fac3a287470ed2114c918830b13220d9c1b280e70cb202ac978832903720a849538f630fe610dc06e403380161a1413b85db06aa00cc7e687e30fc21fac3a287591ec21d1c3b4845306ca080c15f829304aa349c57788a101a64bc43f9822b01bd00ce00084b50042453c632400d806a004455a8015001a00d40088ab5002a19d47e687e11ec200cc8538fc70386143c00b802123c20292019c03500222ad401980159f9a1f843a387e30e8a194c01e8277007e005458c8881005100fe7e687eb0ed21f843a38f611306205c4d18fc725e20d9415080de807b3f343f587690fc23d8401e8983102e27044b389a31f8e0d947b290a703760b0c16084370a1a037201ec6531f9a1fac3b487e10e8e1f8c3a2801500522c64a0c836702b63ef201ac001069e019401040159f9a1f8c3a2859b268e2bba007c0010caa078400740098002018a003c03d00122f64003803d0012005405b8034802b0054004803d15f2005c54382f1134200fc5e5822d005100fe01e8009000e41f401a403d8042001c00a834f03c21aac2e040398f3a004201acbd30a1a00a2004c017001200d400a8a68806b005c01a8009158d00d6010865f19f200f463e40279ea60082004c009011e001a004c04b004e002400a8007004200d4033803f1236313408d803920fa31d201ac02118a6)) (q (ReplayFast.packedGroup 5 0x104002400f85e60c240cc803b28064f5412e820300ee1d7400287c90bc64bec01b40038612003c2ec804905da001c0c78003207201dc00240078092176400380550c8600c2007c5d9009215b4a6b85d10bd2095416a400d804200a400b800d00ba003c01e81990029003e006801700ba010c0028029001e082400a808305ea0214004400d8052005c009806b0032003402f850b007e00740178044803b177c021800523c2070c0d4819f06ce1074003876507ea00243e28de2802700a400987430e8a3d843b2836706ca070c15f91e10d464342009c0290026010c00282f30a661aec37e811b0412008c015850b003a016c3fe81db004a187c8b391e080570bcc3b4875f06ce0d948a6834301ce06dc14f82c70e7a0732012c4610c7e044c31440138052010c002800f00260094104802b061a1eec488402b8ed212dc1b24029802e018403482f30052003c01080430d5a0014285801d00b600cc10486fd11ae1d2400487b9170a04bc039400f801e00ac019802d005100ae007801700c200a41ce806900561d243e4850b0042177c8cc8043008e0fd40028de3001100ae02b86fc801f005c007801500ba066401e801504ee019c002820927760bd4010808500dd003e1ce800f0056005c00c800d00be177c2858021008e33e400485e9009d003e007802d8042004e02d850b0039003e2868013005a019c0028021073a003c011811b24a61d2436e8c7d057e0a1404d935e805b00d401286ad05ea0afc6a84013802e14341ce8203289e00140268209006a31f467c8053057e17a4016801280af080c104944f0009003e1ce804307e6003a01fc50b0042007401f4053804a2484264904d00ea4ee2025c07b00363842023c0490831010632d80368007159c0c780491ae2407412a85e9000609c49778047273d00de89d807280030004328400f809a0012000c0010d622bec1b890e90322155400790b9087208f412c8036801f1ac40c885250aa9000600780410002178c020400185ce0b6401d8017014a01cc16980012562007ca1a807f0012060c2b082d68083003c16c82e7057e005c0028073000200ec020820924a6018c3a4839d0dba1f24142809b0976106c0298008801f01c400b81e1069e015c3288afb09e6003c02540018d6207842aa9469022e07841a781af031e01b40008afa80db1ac405c862721d219440c884390a4a00dc31a811f1212416c03640018de6045c000808b0d6202e401180170c4e01d4a3481e1069e06bc0c780a1000a0294104811b20720052045c01700e2003a003c049000d00461e1801081130f94008407b87aa004203cc3d1002101661e38010800f) (q (ReplayFast.packedGroup 3 0xc0068006800700843418002801b1354001400b89b2000a000c00106b5001600180810006002c013800480170004a804005800a3ca403c8f1a800b002c006871f000900360008f1b001e012c006817c801f003c01c91331ce9003e78d80030002005c025805900a2389c7898c9d020a021c349926121163c22002c0051c210036063835d1e11002e78980591e35002603e8002800f012c70680058096022478d40038006000601086b1051a0002001c00d01320034032800b003e003c00482f30bb2000c1a1834504aa063c28580491ac2001a001c01f0332003c00485d905e60c243ad82eb0dfa142c10180770006) (ReplayFast.packedGroup 1 0x120084003800100060034005817d000a3fd400d8f04800300140008003001a3c0c0088f04800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33414 : (runProg 6 (evenMask 217) (s33414,get4 s33414 0) p33414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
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
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h56 h63 h64 h78 h79 h84 h92 h93 h99 h102 h104 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s33414 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3983,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z859,Z5215,Z859,Z859⟩,⟨(R u102 Z1900 102),(R Z5667 u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2863,(R Z6786 u99 99),Z2863,Z2863⟩⟩,⟨⟨(R u84 Z184 84),Z4347,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5338 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2219,Z5797,Z2219,Z2219⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7217 u28 28) u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4582 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5439,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2342 u110 110),Z6092,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3430,(R (R Z7696 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z590,Z4801,Z590,Z590⟩,⟨Z1656,(R Z5554 u93 93),Z1656,Z1656⟩,⟨Z2596,Z6452,Z2596,Z2596⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R Z5248 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5688,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u57 Z2941 57),(R Z6865 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4397 u93 93),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u7 Z1135 7),Z5361,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2246,(R Z5825 u56 56),Z2246,Z2246⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7356 u28 28) u92 92),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4640 u56 56),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1341,(R Z5471 u106 106),Z1341,Z1341⟩,⟨Z2428,Z6192,Z2428,Z2428⟩,⟨Z3503,(R (R (R Z7753 u28 28) u92 92) u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z683 78),Z4830,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1734 u38 38),(R (R Z5578 u56 56) u93 93),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2662 u99 99) u116 116),Z6520,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4266,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),Z5283,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2052 u38 38),(R Z5755 u106 106),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u121 Z2960 121),(R (R Z6997 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4462,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,Z5390,Z1184,Z1184⟩,⟨Z2262,Z5853,Z2262,Z2262⟩,⟨Z3324,(R (R Z7456 u31 31) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z515,Z4688,Z515,Z515⟩,⟨Z1393,(R Z5496 u56 56),Z1393,Z1393⟩,⟨(R u46 Z2467 46),(R (R Z6254 u28 28) u92 92),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3551,(R Z7793 u31 31),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z723 7),(R Z4862 u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z5611 u106 106),Z1818,Z1818⟩,⟨Z2746,(R (R Z6568 u28 28) u92 92),Z2746,Z2746⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4308,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R Z5310 u56 56),Z1046,Z1046⟩,⟨(R u46 Z2143 46),(R Z5774 u106 106),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u57 Z3032 57),(R (R Z7131 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4506,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R Z5412 u56 56),Z1223,Z1223⟩,⟨(R Z2291 u106 106),Z6008,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3376,(R (R Z7593 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨Z551,Z4775,Z551,Z551⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5524 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6332 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨(R u78 Z800 78),Z4884,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u52 Z1835 52),Z5634,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u126 Z2813 126),(R Z6652 u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4001,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,(R Z5223 u93 93),Z882,Z882⟩,⟨Z1909,Z5672,Z1909,Z1909⟩,⟨(R Z2875 u127 127),(R (R (R Z6839 u28 28) u31 31) u92 92),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z194,(R Z4360 u56 56),Z194,Z194⟩,⟨Z1105,Z5345,Z1105,Z1105⟩,⟨Z2228,(R Z5804 u56 56),Z2228,Z2228⟩,⟨(R u126 Z3195 126),(R (R (R Z7252 u28 28) u92 92) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4595,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5446,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6128,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3445,(R (R (R (R Z7736 u28 28) u31 31) u92 92) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z596 u92 92),(R Z4814 u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1663 1),(R (R Z5563 u56 56) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,(R Z6468 u99 99),Z2611,Z2611⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4200 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,Z5253,Z917,Z917⟩,⟨(R u7 Z1986 7),Z5693,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6902,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),(R (R Z4411 u56 56) u93 93),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R u7 Z1148 7),(R Z5376 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,(R Z5832 u56 56),Z2250,Z2250⟩,⟨(R u126 Z3302 126),(R (R Z7413 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4651,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R Z1365 u28 28),Z5479,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2449 u79 79),Z6204,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3519,(R (R (R Z7759 u28 28) u92 92) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u78 Z692 78),Z4836,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u102 Z1744 102),(R (R Z5584 u56 56) u93 93),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2668 52),(R (R Z6538 u28 28) u92 92),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4279,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5289 u56 56),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u57 Z2086 57),(R Z5759 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2964 121),Z7049,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4478,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5395,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2273,Z5858,Z2273,Z2273⟩,⟨Z3337,(R (R Z7491 u28 28) u92 92),Z3337,Z3337⟩⟩,⟨⟨Z523,(R Z4699 u56 56),Z523,Z523⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5503 u56 56),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2487,(R Z6268 u99 99),Z2487,Z2487⟩,⟨Z3568,(R (R Z7823 u99 99) u104 104),Z3568,Z3568⟩⟩,⟨⟨Z777,(R Z4866 u106 106),Z777,Z777⟩,⟨Z1822,(R Z5615 u106 106),Z1822,Z1822⟩,⟨Z2764,(R Z6592 u31 31),Z2764,Z2764⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1056,Z5319,Z1056,Z1056⟩,⟨(R u46 Z2154 46),(R (R Z5780 u56 56) u106 106),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 Z3047 121),(R (R Z7136 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4555 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1227 84),(R Z5419 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3385,(R Z7624 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z559,(R Z4781 u56 56),Z559,Z559⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z5529 u56 56) u93 93),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z6362 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3619⟩,⟨⟨Z811,Z4892,Z811,Z811⟩,⟨Z1859,Z5639,Z1859,Z1859⟩,⟨Z2825,(R Z6680 u104 104),Z2825,Z2825⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4011 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),(R Z5230 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u102 Z1956 102),Z5676,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2913,(R (R (R Z6843 u28 28) u92 92) u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4374 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1123,Z5350,Z1123,Z1123⟩,⟨Z2238,(R Z5811 u56 56),Z2238,Z2238⟩,⟨(R u126 Z3201 126),(R Z7262 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4603,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5451 u56 56),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,(R Z6142 u99 99),Z2402,Z2402⟩,⟨Z3470,(R (R (R Z7741 u28 28) u92 92) u99 99),Z3470,Z3470⟩⟩,⟨⟨Z615,(R Z4819 u93 93),Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z5568 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2617 52),Z6484,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4241 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R Z5269 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1993 7),Z5698,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),Z6917,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4422,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨(R u71 Z1165 71),(R Z5380 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z5839,Z2254,Z2254⟩,⟨(R u126 Z3306 126),(R (R (R Z7446 u28 28) u92 92) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4664 u56 56),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1384,Z5486,Z1384,Z1384⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6216 u104 104),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3530,(R (R Z7765 u28 28) u92 92),Z3530,Z3530⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4842,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u102 Z1757 102),Z5591,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R u52 (R Z2689 u20 20) 52) u56 56),(R (R Z6548 u28 28) u92 92),(R (R u52 (R Z2689 u20 20) 52) u56 56),(R (R u52 (R Z2689 u20 20) 52) u56 56)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4291,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5296,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u121 Z2121 121),(R Z5764 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3018,(R (R Z7085 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),Z4491,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,(R Z5400 u56 56),Z1212,Z1212⟩,⟨Z2277,(R Z5866 u56 56),Z2277,Z2277⟩,⟨Z3352,(R (R Z7530 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z541 u79 79),(R Z4711 u56 56),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u126 Z1544 126),(R Z5513 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6292,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3574,(R Z7831 u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z782 u14 14),(R Z4873 u56 56),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u52 Z1826 52),(R Z5622 u56 56),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2770,(R Z6612 u104 104),Z2770,Z2770⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4332 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u93 93),(R Z5324 u56 56),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2196,(R (R Z5786 u56 56) u106 106),Z2196,Z2196⟩,⟨(R u121 Z3060 121),(R (R Z7178 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4562 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),(R (R Z5428 u56 56) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2302 46),Z6056,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3412,(R (R Z7648 u28 28) u92 92),Z3412,Z3412⟩⟩,⟨⟨Z573,Z4790,Z573,Z573⟩,⟨Z1640,(R (R Z5544 u93 93) u106 106),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z6408,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩,⟨⟨(R u1 Z827 1),Z4899,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),(R Z5644 u56 56),(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u63 Z2842 63),(R (R Z6738 u28 28) u92 92),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4027,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),Z5241,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5682,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R Z2928 u104 104),(R Z6856 u99 99),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4384 u93 93) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1127,Z5357,Z1127,Z1127⟩,⟨Z2242,Z5819,Z2242,Z2242⟩,⟨(R u126 Z3208 126),Z7301,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z450,Z4624,Z450,Z450⟩,⟨(R Z1337 u92 92),(R Z5467 u106 106),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u63 Z2415 63),Z6176,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3488,(R (R (R Z7748 u28 28) u92 92) u99 99),Z3488,Z3488⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4823 u56 56) u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R u65 Z1704 65),(R Z5573 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2629,(R Z6506 u99 99),Z2629,Z2629⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4259 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z948 84),(R Z5275 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2018 71),Z5703,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z6941 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4444,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z5385,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2258,Z5845,Z2258,Z2258⟩,⟨Z3319,(R (R Z7450 u28 28) u92 92),Z3319,Z3319⟩⟩,⟨⟨Z503,(R Z4682 u56 56),Z503,Z503⟩,⟨(R Z1389 u92 92),(R Z5491 u56 56),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2459,Z6236,Z2459,Z2459⟩,⟨Z3546,(R (R Z7778 u31 31) u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),(R Z4846 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1787,Z5596,Z1787,Z1787⟩,⟨Z2735,(R (R Z6556 u28 28) u92 92),Z2735,Z2735⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4300,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1027,(R Z5304 u56 56),Z1027,Z1027⟩,⟨(R u121 Z2128 121),(R Z5769 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),(R (R Z7118 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4501 u56 56),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z5406,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2287,Z5984,Z2287,Z2287⟩,⟨Z3359,(R (R Z7589 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z546,(R Z4723 u56 56),Z546,Z546⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R Z5518 u56 56) u93 93),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2507,(R (R Z6310 u28 28) u92 92),Z2507,Z2507⟩,Z3591⟩,⟨⟨(R u78 Z796 78),Z4879,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u52 Z1830 52),(R Z5629 u56 56),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6638 u99 99),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3835⟩⟩,⟨⟨⟨Z163,Z4342,Z163,Z163⟩,⟨Z1077,(R (R Z5330 u93 93) u106 106),Z1077,Z1077⟩,⟨Z2210,Z5792,Z2210,Z2210⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7193 u31 31),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4571 u106 106),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1248 57),Z5435,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2332,(R Z6068 u31 31),Z2332,Z2332⟩,⟨Z3424,(R Z7659 u31 31),Z3424,Z3424⟩⟩,⟨⟨Z579,Z4795,Z579,Z579⟩,⟨Z1652,(R (R (R Z5548 u56 56) u93 93) u106 106),Z1652,Z1652⟩,⟨Z2560,(R Z6424 u99 99),Z2560,Z2560⟩,Z3645⟩,⟨⟨(R u65 Z847 65),Z5206,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u38 38),(R Z5663 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2854,Z6761,Z2854,Z2854⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3994 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,Z5216,Z864,Z864⟩,⟨(R u102 Z1902 102),(R Z5668 u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2864,Z6789,Z2864,Z2864⟩⟩,⟨⟨(R u84 Z186 84),Z4350,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5340,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2221,Z5798,Z2221,Z2221⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R (R Z7248 u28 28) u31 31) u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4583 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z5440 u56 56),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2344 u110 110),Z6104,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3437,(R (R (R Z7733 u28 28) u31 31) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R Z593 u92 92),Z4807,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1657 u92 92),(R (R Z5556 u56 56) u93 93),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R Z2607 u116 116),(R (R Z6456 u28 28) u92 92),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),Z5249,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1977,Z5689,Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R Z6866 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4399 u93 93),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u7 Z1139 7),(R Z5373 u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2247,Z5826,Z2247,Z2247⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7358 u28 28) u92 92),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z467 78),Z4643,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5474,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2429,(R (R Z6194 u28 28) u92 92),Z2429,Z2429⟩,⟨Z3505,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z686 78),Z4832,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1735 u38 38),(R Z5579 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2663 u99 99) u116 116),Z6524,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4274 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z999 84),Z5285,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5756 u106 106),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z2961 121),(R Z7018 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4473 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1196,Z5391,Z1196,Z1196⟩,⟨Z2263,(R Z5854 u56 56),Z2263,Z2263⟩,⟨Z3326,(R (R Z7469 u99 99) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z517,Z4695,Z517,Z517⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5497,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u46 Z2469 46),(R (R Z6256 u28 28) u92 92),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3563,(R (R Z7798 u99 99) u104 104),Z3563,Z3563⟩⟩,⟨⟨Z758,(R Z4863 u106 106),Z758,Z758⟩,⟨Z1819,(R Z5612 u106 106),Z1819,Z1819⟩,⟨Z2749,(R (R Z6576 u31 31) u99 99),Z2749,Z2749⟩,Z3801⟩⟩,⟨⟨⟨Z87,(R Z4315 u93 93),Z87,Z87⟩,⟨Z1049,Z5314,Z1049,Z1049⟩,⟨(R u46 Z2147 46),(R Z5775 u106 106),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z3033 57),(R (R (R Z7132 u28 28) u92 92) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4507,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,Z5413,Z1224,Z1224⟩,⟨(R Z2292 u106 106),(R Z6012 u104 104),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3380,(R (R Z7594 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z553,Z4776,Z553,Z553⟩,⟨Z1606,(R Z5525 u93 93),Z1606,Z1606⟩,⟨(R u57 Z2524 57),Z6340,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3614⟩,⟨⟨Z803,(R Z4886 u56 56),Z803,Z803⟩,⟨Z1836,(R Z5635 u56 56),Z1836,Z1836⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6656 u104 104),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4002,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,(R (R Z5225 u93 93) u106 106),Z884,Z884⟩,⟨Z1911,Z5673,Z1911,Z1911⟩,⟨(R Z2876 u127 127),(R (R Z6840 u28 28) u92 92),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4362,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,Z5346,Z1108,Z1108⟩,⟨Z2234,Z5805,Z2234,Z2234⟩,⟨(R u126 Z3197 126),(R (R Z7253 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4596,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,Z5447,Z1296,Z1296⟩,⟨(R u62 (R u46 Z2354 46) 62),(R (R Z6130 u28 28) u92 92),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3446,(R (R (R Z7737 u28 28) u31 31) u92 92),Z3446,Z3446⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4816 u93 93) u106 106),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u1 Z1666 1),(R Z5564 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u116 116),Z6472,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4221,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z935,(R Z5255 u56 56),Z935,Z935⟩,⟨(R u7 Z1987 7),Z5694,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R Z6908 u31 31),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4414 u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1158 71),(R Z5377 u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2251,Z5833,Z2251,Z2251⟩,⟨(R u126 Z3303 126),(R Z7425 u31 31),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z478 78),Z4653,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5481,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6206 u99 99),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3522,(R (R (R Z7760 u28 28) u92 92) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u78 Z695 78),(R Z4839 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u102 Z1750 102),(R Z5588 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u52 Z2669 52),(R (R (R Z6542 u28 28) u92 92) u99 99),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4283,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5290,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u57 Z2091 57),(R Z5761 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7058 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4482,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5397,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨Z2274,(R Z5860 u56 56),Z2274,Z2274⟩,⟨Z3339,(R (R (R Z7522 u28 28) u31 31) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z529,Z4702,Z529,Z529⟩,⟨(R u126 Z1539 126),(R Z5506 u56 56),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2490,Z6272,Z2490,Z2490⟩,⟨Z3569,(R (R Z7824 u99 99) u104 104),Z3569,Z3569⟩⟩,⟨⟨(R Z779 u14 14),Z4868,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1823,Z5617,Z1823,Z1823⟩,⟨Z2766,(R Z6598 u31 31),Z2766,Z2766⟩,Z3809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4322,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1062,Z5320,Z1062,Z1062⟩,⟨(R Z2160 u58 58),(R Z5781 u106 106),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z3048 121),(R (R Z7138 u31 31) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4556 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,(R (R Z5421 u93 93) u106 106),Z1228,Z1228⟩,⟨(R u46 Z2296 46),Z6044,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3386,Z7627,Z3386,Z3386⟩⟩,⟨⟨Z561,Z4782,Z561,Z561⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5530 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R Z6364 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩,⟨⟨(R u1 Z814 1),(R Z4895 u56 56),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R Z5640 u56 56),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u63 Z2836 63),(R Z6688 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4014,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R Z5233 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1957 102),(R Z5677 u56 56),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z6844 u28 28) u92 92),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4375 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1124,(R Z5353 u106 106),Z1124,Z1124⟩,⟨(R Z2239 u99 99),(R Z5814 u56 56),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u126 Z3203 126),Z7291,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4609 u56 56),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5452,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2404 63),(R Z6152 u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3471,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z618,(R Z4820 u93 93),Z618,Z618⟩,⟨(R u65 Z1694 65),(R (R Z5569 u56 56) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2619 52),(R (R Z6494 u28 28) u92 92),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4247,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5270 u106 106),Z943,Z943⟩,⟨(R u7 Z1995 7),(R Z5699 u56 56),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),Z6934,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4430 u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1167 71),Z5382,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,(R Z5840 u56 56),Z2255,Z2255⟩,⟨(R Z3315 u127 127),(R (R Z7447 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z493,Z4666,Z493,Z493⟩,⟨Z1385,Z5488,Z1385,Z1385⟩,⟨Z2454,Z6218,Z2454,Z2454⟩,⟨Z3531,(R (R Z7767 u28 28) u92 92),Z3531,Z3531⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4843,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1762 u106 106),Z5592,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R u52 (R Z2691 u20 20) 52) u56 56),(R (R (R Z6550 u28 28) u92 92) u104 104),(R (R u52 (R Z2691 u20 20) 52) u56 56),(R (R u52 (R Z2691 u20 20) 52) u56 56)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4295,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5298,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u121 Z2123 121),(R (R Z5765 u56 56) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7097 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4493,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1213 84),Z5401,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2278,(R Z5869 u56 56),Z2278,Z2278⟩,⟨Z3353,(R (R Z7568 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z543,Z4715,Z543,Z543⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5514 u93 93),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2503 u110 110),Z6300,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3575,Z7837,Z3575,Z3575⟩⟩,⟨⟨Z783,Z4874,Z783,Z783⟩,⟨Z1827,Z5625,Z1827,Z1827⟩,⟨Z2771,(R Z6632 u99 99),Z2771,Z2771⟩,Z3825⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4334,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u93 93),Z5325,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2198,Z5789,Z2198,Z2198⟩,⟨(R Z3069 u127 127),(R Z7179 u31 31),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4564 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R Z5429 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2304 46),Z6060,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3413,(R (R Z7651 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z574,Z4792,Z574,Z574⟩,⟨Z1641,(R (R Z5545 u93 93) u106 106),Z1641,Z1641⟩,⟨(R u121 Z2550 121),(R (R Z6410 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3641⟩,⟨⟨(R u65 Z840 65),(R Z4901 u56 56),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5645,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u63 Z2843 63),Z6744,(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),Z5242,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5684 u56 56),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z6858 u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z247,(R Z4386 u93 93),Z247,Z247⟩,⟨Z1128,Z5358,Z1128,Z1128⟩,⟨Z2243,(R Z5820 u56 56),Z2243,Z2243⟩,⟨(R u126 (R Z3210 u110 110) 126),(R (R Z7322 u28 28) u92 92),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z456,Z4625,Z456,Z456⟩,⟨(R Z1338 u92 92),(R Z5468 u106 106),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u63 Z2418 63),Z6184,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3498,(R (R (R (R Z7749 u28 28) u92 92) u99 99) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u78 Z679 78),(R Z4824 u93 93),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1706 u99 99),(R (R Z5574 u56 56) u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2632,(R Z6508 u99 99),Z2632,Z2632⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4260 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),Z5277,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2019 71),(R Z5705 u56 56),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),Z6945,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4447,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),Z5386,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R Z5847 u56 56),Z2259,Z2259⟩,⟨Z3320,(R (R Z7452 u28 28) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z509,(R Z4683 u56 56),Z509,Z509⟩,⟨(R Z1390 u92 92),Z5492,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2461,Z6244,Z2461,Z2461⟩,⟨Z3547,(R Z7783 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z714 7),Z4847,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,(R Z5608 u106 106),Z1788,Z1788⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6558 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4303 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1030,Z5305,Z1030,Z1030⟩,⟨(R Z2131 u106 106),(R Z5770 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R (R Z7128 u28 28) u31 31) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4502 u56 56),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),Z5408,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2288,(R (R Z5990 u28 28) u92 92),Z2288,Z2288⟩,⟨Z3372,(R (R (R Z7590 u28 28) u92 92) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z547,(R Z4770 u93 93),Z547,Z547⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5519 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R (R Z6312 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3593⟩,⟨⟨(R u78 Z797 78),(R Z4880 u56 56),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1831,Z5630,Z1831,Z1831⟩,⟨(R u126 Z2807 126),(R Z6642 u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3837⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4343,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,(R Z5333 u93 93),Z1079,Z1079⟩,⟨Z2212,(R Z5793 u56 56),Z2212,Z2212⟩,⟨(R Z3118 u116 116),Z7196,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z387,(R (R Z4577 u56 56) u106 106),Z387,Z387⟩,⟨(R u57 Z1254 57),Z5436,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2334,(R Z6076 u99 99),Z2334,Z2334⟩,⟨Z3425,Z7682,Z3425,Z3425⟩⟩,⟨⟨Z581,(R Z4796 u56 56),Z581,Z581⟩,⟨(R Z1653 u92 92),(R (R Z5549 u93 93) u106 106),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u52 Z2564 52),Z6428,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3647⟩,⟨⟨(R u65 Z849 65),Z5210,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,(R Z5664 u106 106),Z1897,Z1897⟩,⟨Z2855,Z6780,Z2855,Z2855⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3995 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z873,(R Z5219 u56 56),Z873,Z873⟩,⟨(R u102 Z1903 102),(R (R Z5669 u56 56) u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2872 u127 127),Z6790,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4358 u56 56),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5342 u106 106),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2222,(R Z5799 u56 56),Z2222,Z2222⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R (R Z7250 u28 28) u92 92) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4590,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z5444 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2345 u110 110),Z6112,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3441,(R (R (R (R Z7734 u28 28) u31 31) u92 92) u99 99),Z3441,Z3441⟩⟩,⟨⟨Z594,(R Z4810 u56 56),Z594,Z594⟩,⟨(R Z1658 u92 92),(R Z5559 u93 93),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R Z2608 u116 116),(R Z6460 u31 31),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4192,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z910,Z5251,Z910,Z910⟩,⟨(R u7 Z1981 7),(R Z5690 u56 56),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R Z6874 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4403 u93 93),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R u7 Z1141 7),(R Z5374 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2248,(R Z5829 u56 56),Z2248,Z2248⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z7367 u31 31),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨Z469,Z4649,Z469,Z469⟩,⟨(R (R Z1363 u28 28) u31 31),Z5476,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2432,(R (R Z6196 u28 28) u92 92),Z2432,Z2432⟩,⟨Z3506,(R (R Z7755 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u78 Z689 78),Z4833,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u102 Z1739 102),(R (R Z5581 u56 56) u93 93),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R (R Z6534 u28 28) u31 31) u92 92),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4275 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),Z5286,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z2055 u56 56),(R Z5757 u106 106),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2962 121),(R (R Z7043 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4474 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),Z5393,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2264,Z5855,Z2264,Z2264⟩,⟨Z3328,(R Z7474 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z519,(R Z4697 u56 56),Z519,Z519⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5500 u56 56),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2472,(R Z6260 u31 31),Z2472,Z2472⟩,⟨Z3564,(R Z7799 u99 99),Z3564,Z3564⟩⟩,⟨⟨Z764,(R Z4864 u106 106),Z764,Z764⟩,⟨Z1820,(R Z5613 u106 106),Z1820,Z1820⟩,⟨Z2758,(R Z6580 u31 31),Z2758,Z2758⟩,Z3803⟩⟩,⟨⟨⟨Z88,(R Z4316 u93 93),Z88,Z88⟩,⟨Z1050,Z5315,Z1050,Z1050⟩,⟨(R u46 Z2149 46),(R (R Z5776 u56 56) u106 106),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z3034 57),(R (R Z7133 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4508,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1225 84),(R Z5415 u56 56),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2293,Z6016,Z2293,Z2293⟩,⟨Z3382,(R (R Z7596 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z555,Z4777,Z555,Z555⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5526 u93 93),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2535 121),Z6352,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3615⟩,⟨⟨Z804,Z4887,Z804,Z804⟩,⟨(R u52 Z1837 52),Z5636,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u126 Z2816 126),Z6672,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4003,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),(R Z5228 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1914,Z5674,Z1914,Z1914⟩,⟨(R Z2877 u127 127),(R (R (R Z6841 u28 28) u92 92) u99 99),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4364,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,Z5347,Z1116,Z1116⟩,⟨(R Z2236 u99 99),(R Z5808 u56 56),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u126 Z3199 126),(R (R Z7254 u28 28) u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4601,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5448,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2360 46) 62),(R (R Z6132 u28 28) u92 92),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3449,(R (R (R Z7738 u28 28) u31 31) u92 92),Z3449,Z3449⟩⟩,⟨⟨(R Z598 u92 92),(R Z4817 u93 93),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u1 Z1672 1),(R Z5566 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z6476 u104 104),Z2613,Z2613⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4224,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),Z5256,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5695 u56 56),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2950 121),(R Z6910 u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4415 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1161 71),(R Z5378 u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2252,(R Z5835 u56 56),Z2252,Z2252⟩,⟨(R u126 Z3304 126),(R Z7429 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z480,Z4654,Z480,Z480⟩,⟨Z1378,Z5482,Z1378,Z1378⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6208 u99 99),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3525,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4840,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u102 Z1751 102),Z5589,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2674 52),(R (R (R Z6544 u28 28) u92 92) u99 99),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4286,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5292,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u57 Z2095 57),(R Z5762 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7072 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4486,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1209 84),Z5398,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2275,(R Z5863 u56 56),Z2275,Z2275⟩,⟨Z3341,(R (R (R Z7526 u28 28) u92 92) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z535,Z4703,Z535,Z535⟩,⟨(R u126 Z1541 126),(R Z5509 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2499,(R Z6276 u104 104),Z2499,Z2499⟩,⟨Z3570,(R (R Z7826 u99 99) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R Z780 u14 14),Z4869,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u52 Z1824 52),Z5618,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2767,(R Z6600 u31 31),Z2767,Z2767⟩,Z3818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4330 u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1070 u93 93),Z5321,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2189,(R (R Z5783 u56 56) u106 106),Z2189,Z2189⟩,⟨(R u121 Z3058 121),Z7167,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4558 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,(R Z5424 u93 93),Z1232,Z1232⟩,⟨(R u46 Z2297 46),Z6048,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3388,(R (R (R Z7643 u28 28) u31 31) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z564,Z4784,Z564,Z564⟩,⟨Z1634,(R (R Z5542 u93 93) u106 106),Z1634,Z1634⟩,⟨(R u121 Z2544 121),(R Z6368 u31 31),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩,⟨⟨(R u1 Z817 1),Z4896,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z5641,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u63 Z2839 63),Z6690,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5237 u106 106),Z897,Z897⟩,⟨(R u102 Z1960 102),Z5678,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2926 u116 116),(R (R Z6845 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4382 u93 93) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1125,Z5354,Z1125,Z1125⟩,⟨(R Z2240 u99 99),Z5817,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u126 Z3204 126),Z7294,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z436,(R Z4610 u56 56),Z436,Z436⟩,⟨Z1322,(R Z5465 u106 106),Z1322,Z1322⟩,⟨(R u63 Z2407 63),Z6166,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3472,(R (R Z7744 u28 28) u92 92),Z3472,Z3472⟩⟩,⟨⟨(R Z621 u14 14),(R Z4821 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1695 65),(R Z5570 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u52 Z2620 52),(R (R Z6496 u28 28) u92 92),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z945 84),(R Z5271 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1996 7),Z5700,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2954 121),(R (R Z6936 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4432 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z5383,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,Z5841,Z2256,Z2256⟩,⟨Z3317,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z496,Z4675,Z496,Z496⟩,⟨Z1386,Z5489,Z1386,Z1386⟩,⟨(R u46 Z2455 46),Z6220,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3534,(R Z7772 u31 31),Z3534,Z3534⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4844,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1773,Z5593,Z1773,Z1773⟩,⟨Z2719,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2719,Z2719⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4298,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,(R Z5300 u56 56),Z1023,Z1023⟩,⟨(R u121 Z2125 121),(R Z5766 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),(R Z7098 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4494,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u84 Z1215 84),Z5404,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2285,Z5956,Z2285,Z2285⟩,⟨Z3355,(R (R Z7578 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨(R Z544 u79 79),Z4716,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5515 u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6304,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3579,Z7850,Z3579,Z3579⟩⟩,⟨⟨(R Z784 u14 14),Z4876,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u52 Z1828 52),Z5626,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z2800 126),(R (R Z6634 u99 99) u104 104),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3830⟩⟩,⟨⟨⟨Z141,Z4340,Z141,Z141⟩,⟨(R Z1075 u93 93),(R Z5327 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2202,Z5790,Z2202,Z2202⟩,⟨Z3071,Z7189,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R Z4565 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1244 57),Z5431,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2308,(R (R Z6062 u28 28) u92 92),Z2308,Z2308⟩,⟨Z3415,(R (R Z7655 u31 31) u104 104),Z3415,Z3415⟩⟩,⟨⟨Z576,Z4793,Z576,Z576⟩,⟨Z1642,(R (R Z5546 u93 93) u106 106),Z1642,Z1642⟩,⟨(R u121 Z2551 121),(R (R Z6412 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3642⟩,⟨⟨(R u65 Z843 65),Z5196,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1871,Z5648,Z1871,Z1871⟩,⟨(R Z2848 u56 56),(R (R Z6754 u28 28) u92 92),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4038 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R Z5244 u56 56),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5685,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R (R Z2930 u104 104) u116 116),Z6859,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4394 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1129,Z5359,Z1129,Z1129⟩,⟨Z2244,Z5821,Z2244,Z2244⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z7353 u28 28) u31 31) u92 92),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z460,Z4631,Z460,Z460⟩,⟨Z1339,(R Z5469 u106 106),Z1339,Z1339⟩,⟨(R u63 Z2420 63),Z6188,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3500,(R (R (R Z7750 u28 28) u92 92) u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u78 Z680 78),Z4826,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1712,(R Z5575 u93 93),Z1712,Z1712⟩,⟨(R (R Z2660 u99 99) u116 116),Z6512,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4262,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),Z5278,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2023 71),(R Z5753 u106 106),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2958 121),(R (R Z6961 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4458 u56 56),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R Z5387 u56 56),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2260,Z5848,Z2260,Z2260⟩,⟨Z3321,(R (R Z7454 u31 31) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z512,Z4685,Z512,Z512⟩,⟨(R Z1391 u92 92),Z5494,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2463,Z6248,Z2463,Z2463⟩,⟨Z3548,(R (R Z7787 u31 31) u104 104),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z716 7),(R Z4859 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1790,(R Z5609 u106 106),Z1790,Z1790⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6560 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4306,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z5307 u56 56),Z1032,Z1032⟩,⟨(R u46 Z2137 46),(R (R Z5771 u56 56) u106 106),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7129 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4503 u56 56),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),(R Z5409 u56 56),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2289 u106 106),(R (R Z5992 u28 28) u92 92),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3373,(R (R Z7591 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z548,Z4772,Z548,Z548⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5522 u93 93) u106 106),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6316 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3594⟩,⟨⟨(R u78 Z798 78),Z4881,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1833,Z5632,Z1833,Z1833⟩,⟨(R u126 Z2809 126),(R Z6644 u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3841⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4344,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1082,(R Z5334 u93 93),Z1082,Z1082⟩,⟨Z2213,Z5794,Z2213,Z2213⟩,⟨(R (R Z3119 u92 92) u116 116),Z7198,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4579 u56 56) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5437,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2336,Z6080,Z2336,Z2336⟩,⟨Z3427,(R (R (R Z7688 u28 28) u31 31) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z583,Z4797,Z583,Z583⟩,⟨(R Z1654 u92 92),(R Z5551 u93 93),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u52 Z2576 52),(R Z6432 u104 104),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3649⟩,⟨⟨(R u65 Z854 65),(R Z5212 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1898 102),(R Z5665 u106 106),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2857,(R (R Z6783 u28 28) u92 92),Z2857,Z2857⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3998,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z881,Z5220,Z881,Z881⟩,⟨(R u102 Z1905 102),(R Z5670 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2873 u127 127),(R (R Z6808 u28 28) u92 92),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z189,(R Z4359 u56 56),Z189,Z189⟩,⟨Z1103,Z5344,Z1103,Z1103⟩,⟨Z2225,Z5800,Z2225,Z2225⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7251 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4594,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u93 93),Z5445,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2346 u110 110),Z6120,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3443,(R (R (R Z7735 u28 28) u31 31) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R Z595 u92 92),(R Z4813 u93 93),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1659,(R Z5560 u93 93),Z1659,Z1659⟩,⟨(R Z2610 u116 116),Z6464,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4199 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z915,Z5252,Z915,Z915⟩,⟨(R u7 Z1984 7),Z5691,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z6878,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4410 u56 56) u93 93),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1145 7),(R Z5375 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2249,Z5830,Z2249,Z2249⟩,⟨(R u126 Z3301 126),(R Z7379 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u78 Z472 78),Z4650,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5478 u56 56),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2438,(R Z6200 u31 31),Z2438,Z2438⟩,⟨Z3517,(R (R Z7758 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u78 Z690 78),(R Z4835 u56 56),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1741,(R Z5582 u93 93),Z1741,Z1741⟩,⟨(R Z2665 u99 99),(R (R (R Z6536 u28 28) u31 31) u92 92),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4278,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1008 84),Z5287,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2083,(R (R Z5758 u56 56) u106 106),Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R Z7046 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4475 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5394 u56 56),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2267,(R Z5857 u56 56),Z2267,Z2267⟩,⟨Z3333,(R Z7482 u104 104),Z3333,Z3333⟩⟩,⟨⟨Z522,(R Z4698 u56 56),Z522,Z522⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5501,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2486,Z6264,Z2486,Z2486⟩,⟨Z3566,(R Z7808 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z775,(R (R Z4865 u56 56) u106 106),Z775,Z775⟩,⟨(R u52 Z1821 52),(R (R Z5614 u56 56) u106 106),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2761,(R (R Z6584 u31 31) u104 104),Z2761,Z2761⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1053,(R Z5317 u106 106),Z1053,Z1053⟩,⟨Z2151,(R Z5777 u106 106),Z2151,Z2151⟩,⟨(R u121 Z3046 121),(R (R Z7134 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4554 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1226 84),(R Z5418 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2294 u106 106),Z6032,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3384,(R Z7601 u31 31),Z3384,Z3384⟩⟩,⟨⟨Z557,Z4778,Z557,Z557⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5527 u93 93),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2538 121),Z6360,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3616⟩,⟨⟨(R Z809 u79 79),(R Z4891 u56 56),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u52 Z1838 52),Z5638,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6676 u104 104),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4010 u106 106),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),(R Z5229 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1923,Z5675,Z1923,Z1923⟩,⟨Z2908,(R (R Z6842 u28 28) u92 92),Z2908,Z2908⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4371 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,Z5348,Z1118,Z1118⟩,⟨(R Z2237 u99 99),Z5809,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u126 Z3200 126),(R Z7261 u31 31),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4602,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5449,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2401,(R Z6136 u31 31),Z2401,Z2401⟩,⟨Z3469,(R (R (R Z7740 u28 28) u31 31) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z599,(R Z4818 u93 93),Z599,Z599⟩,⟨(R u1 Z1675 1),(R Z5567 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u52 Z2614 52),Z6480,(R u52 Z2614 52),(R u52 Z2614 52)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4235,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z940 u20 20),(R Z5268 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),Z5696,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),Z6916,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),(R Z4416 u93 93),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R u71 Z1163 71),(R (R Z5379 u56 56) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2253,Z5838,Z2253,Z2253⟩,⟨(R u126 Z3305 126),(R (R (R Z7444 u28 28) u31 31) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4655,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1379,(R Z5485 u56 56),Z1379,Z1379⟩,⟨(R (R Z2452 u79 79) u127 127),Z6212,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3527,(R (R Z7763 u28 28) u92 92),Z3527,Z3527⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4841,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1754,Z5590,Z1754,Z1754⟩,⟨(R u52 Z2680 52),(R (R Z6546 u28 28) u92 92),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4289,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5295 u56 56),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u57 Z2099 57),(R Z5763 u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7078,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4489,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5399,Z1210,Z1210⟩,⟨Z2276,Z5864,Z2276,Z2276⟩,⟨Z3351,(R (R Z7527 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R Z540 u79 79),Z4704,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5511 u93 93) u106 106),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6284,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3572,(R Z7827 u99 99),Z3572,Z3572⟩⟩,⟨⟨(R Z781 u14 14),Z4871,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1825,Z5620,Z1825,Z1825⟩,⟨Z2769,(R Z6602 u99 99),Z2769,Z2769⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4331 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1072,Z5323,Z1072,Z1072⟩,⟨Z2194,(R Z5784 u106 106),Z2194,Z2194⟩,⟨(R u121 Z3059 121),Z7175,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4560 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R Z5425 u93 93),Z1235,Z1235⟩,⟨(R u46 Z2299 46),Z6052,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3390,(R (R (R Z7645 u28 28) u92 92) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R Z569 u28 28),Z4786,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1635,(R (R Z5543 u93 93) u106 106),Z1635,Z1635⟩,⟨(R u121 Z2547 121),Z6404,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩,⟨⟨(R u1 Z823 1),(R Z4898 u56 56),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1868 u99 99) u116 116),Z5643,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u63 Z2840 63),Z6698,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4025,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,Z5240,Z899,Z899⟩,⟨(R u102 Z1969 102),Z5680,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z6847 u28 28) u92 92),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4383 u93 93) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1126,Z5356,Z1126,Z1126⟩,⟨(R Z2241 u99 99),Z5818,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u126 Z3206 126),(R Z7298 u31 31),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z440,Z4614,Z440,Z440⟩,⟨(R Z1336 u92 92),(R Z5466 u106 106),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u63 Z2413 63),Z6172,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3475,(R (R Z7747 u28 28) u92 92),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z632 78),(R Z4822 u93 93),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u65 Z1703 65),(R Z5572 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2623 52),(R Z6500 u31 31),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4255,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z947 84),(R (R Z5274 u56 56) u106 106),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1997 7),(R Z5702 u56 56),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),(R Z6939 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4434,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z5384,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2257,(R Z5844 u56 56),Z2257,Z2257⟩,⟨Z3318,(R (R Z7449 u28 28) u92 92),Z3318,Z3318⟩⟩,⟨⟨Z499,(R Z4681 u56 56),Z499,Z499⟩,⟨(R Z1388 u92 92),Z5490,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u46 Z2458 46),Z6224,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3545,(R Z7775 u31 31),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),Z4845,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1779,(R Z5595 u56 56),Z1779,Z1779⟩,⟨Z2732,(R (R Z6554 u28 28) u92 92),Z2732,Z2732⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4299,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1025,Z5301,Z1025,Z1025⟩,⟨(R u121 Z2126 121),(R Z5768 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),(R (R Z7108 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z334,Z4495,Z334,Z334⟩,⟨Z1217,(R Z5405 u56 56),Z1217,Z1217⟩,⟨Z2286,Z5964,Z2286,Z2286⟩,⟨Z3357,(R (R (R Z7588 u28 28) u31 31) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R Z545 u79 79),(R Z4722 u56 56),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1584,(R Z5516 u93 93),Z1584,Z1584⟩,⟨(R (R Z2506 u104 104) u110 110),Z6308,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3589⟩,⟨⟨(R u78 Z795 78),Z4877,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1829,Z5627,Z1829,Z1829⟩,⟨(R u126 Z2803 126),(R (R Z6636 u99 99) u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3833⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4341,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1076,(R Z5328 u93 93),Z1076,Z1076⟩,⟨Z2207,Z5791,Z2207,Z2207⟩,⟨(R u52 Z3079 52),(R (R Z7192 u28 28) u92 92),(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4570 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),(R Z5433 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,(R (R Z6064 u28 28) u92 92),Z2310,Z2310⟩,⟨Z3422,(R Z7656 u31 31),Z3422,Z3422⟩⟩,⟨⟨Z577,Z4794,Z577,Z577⟩,⟨Z1646,(R (R Z5547 u93 93) u106 106),Z1646,Z1646⟩,⟨Z2556,(R Z6416 u31 31),Z2556,Z2556⟩,Z3644⟩,⟨⟨(R u65 Z845 65),Z5202,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1893 u38 38),(R Z5650 u56 56),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2852,Z6760,Z2852,Z2852⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4039 u56 56),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),Z5245,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5687,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z2939 57),(R (R Z6864 u99 99) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z4396 u93 93),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u7 Z1132 7),(R Z5360 u56 56),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2245,Z5823,Z2245,Z2245⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R (R Z7355 u28 28) u92 92) u99 99),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4636,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1340 u92 92),(R (R Z5470 u56 56) u106 106),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2423,Z6190,Z2423,Z2423⟩,⟨Z3501,(R (R (R Z7751 u28 28) u92 92) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u78 Z681 78),(R Z4828 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1726,(R Z5577 u93 93),Z1726,Z1726⟩,⟨(R Z2661 u116 116),(R Z6516 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4263,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z5282 u56 56),Z969,Z969⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z5754 u106 106),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z2959 121),(R (R (R Z6992 u28 28) u31 31) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4460 u56 56),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,Z5388,Z1182,Z1182⟩,⟨Z2261,(R Z5850 u56 56),Z2261,Z2261⟩,⟨Z3322,(R Z7455 u31 31),Z3322,Z3322⟩⟩,⟨⟨Z514,Z4687,Z514,Z514⟩,⟨(R Z1392 u92 92),Z5495,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u46 Z2465 46),Z6252,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3550,(R Z7791 u31 31),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z4861 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1791,(R Z5610 u106 106),Z1791,Z1791⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6566 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4307,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1038,Z5308,Z1038,Z1038⟩,⟨(R u46 Z2141 46),(R Z5772 u106 106),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R (R Z7130 u28 28) u92 92) u99 99),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4505,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1222,Z5410,Z1222,Z1222⟩,⟨(R Z2290 u106 106),(R Z5996 u31 31),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3375,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z550,(R Z4774 u106 106),Z550,Z550⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5523 u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u57 Z2516 57),Z6328,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3596⟩,⟨⟨(R u78 Z799 78),Z4883,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u52 Z1834 52),Z5633,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6650 u99 99),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3854⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4345,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1088,(R (R Z5337 u56 56) u93 93),Z1088,Z1088⟩,⟨Z2216,Z5796,Z2216,Z2216⟩,⟨(R Z3120 u92 92),Z7199,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4580 u56 56) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5438,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,(R Z6084 u104 104),Z2339,Z2339⟩,⟨Z3428,(R (R Z7693 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z587,(R Z4799 u93 93),Z587,Z587⟩,⟨(R Z1655 u92 92),(R Z5552 u93 93),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6440,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3651⟩,⟨⟨(R u65 Z856 65),Z5214,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1899 102),(R Z5666 u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2858,(R Z6784 u31 31),Z2858,Z2858⟩,Z3895⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33414 ok33414)
