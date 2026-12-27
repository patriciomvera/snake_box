import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s17639 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 74772159660040) (lf 155653) (lf 155653)) (lf 16644571321) (lf 128108608659657) (lf 123158724870216)) (node (node (lf 5435957261) (lf 1044917583901622294) (lf 5435957261) (lf 5435957261)) (lf 57729796874309) (lf 136905775325369) (lf 134702523580428)) (node (node (lf 4228128799) (lf 1044953873154637912) (lf 4228128799) (lf 4228128799)) (lf 12544200349672429731908) (lf 3244351) (lf 138002265882656)) (node (lf 26941055082509) (lf 1008928926708908190) (lf 126455380754476) (lf 138001461477438))) (node (node (node (lf 2483101701) (lf 1071957875511640072) (lf 2483101701) (lf 2483101701)) (lf 106115691389105) (lf 1126029114627145898) (lf 8265123235300205346880)) (node (node (lf 14161191059) (lf 972867685371379744) (lf 14161191059) (lf 14161191059)) (lf 1663051) (lf 25636356158) (lf 1130507970007253012)) (node (lf 10625756967207516225552) (lf 1777753) (lf 3244369) (lf 137999715713060)) (node (lf 3288719399) (lf 15369789635) (lf 125357211287616) (lf 1130525565012131902))) (node (node (node (lf 1122313) (lf 1044909887320621064) (lf 1122313) (lf 1122313)) (lf 13490495683) (lf 15973810352) (lf 1130493675550572552)) (node (node (lf 100066162565266) (lf 972867685371658276) (lf 100066162565266) (lf 100066162565266)) (lf 1605772) (lf 3244301) (lf 1130511268676403222)) (node (lf 6778363941) (lf 8120901705) (lf 3457381) (lf 1103492970520854566)) (node (lf 11879686289) (lf 128108474425541) (lf 136354475212896) (lf 1130525565817438282))) (node (node (node (lf 1187981) (lf 828753600833699860) (lf 1187981) (lf 1187981)) (lf 4899528771) (lf 1859795) (lf 137997836746760)) (node (node (lf 10671579283) (lf 972881985465417790) (lf 10671579283) (lf 10671579283)) (lf 1513254010252492816) (lf 3227943) (lf 1130507970409906202)) (node (lf 126456052375714) (lf 1126021967331868826) (lf 3506553) (lf 138000118448170)) (node (lf 101717107859607) (lf 135805324288167) (lf 105565330604086) (lf 666607517010395144)))) (node (node (node (node (lf 548883) (lf 7969732104954111623176) (lf 548883) (lf 548883)) (lf 1564735) (lf 16712016101) (lf 126458065109076)) (node (node (lf 3288604689) (lf 101165136740374) (lf 3288604689) (lf 3288604689)) (lf 57730333810761) (lf 1121531563521802424) (lf 1130514566540247052)) (node (node (lf 6375596059) (lf 972885277557702724) (lf 6375596059) (lf 6375596059)) (lf 119311307530437) (lf 3522881) (lf 138003608223776)) (node (lf 97318390292621) (lf 53332689952801) (lf 123157516910646) (lf 16845832272))) (node (node (node (lf 4630618117) (lf 882780299124572168) (lf 4630618117) (lf 4630618117)) (lf 106115490054320) (lf 1957999) (lf 9150593983432754987092)) (node (node (lf 696341) (lf 104465953177632) (lf 696341) (lf 696341)) (lf 1486246157188972619) (lf 3219847) (lf 1103509461987557396)) (node (lf 2886000675) (lf 729173) (lf 3424597) (lf 137999715794980)) (node (lf 4228243499) (lf 15504007331) (lf 126457259802696) (lf 1130525565414785092))) (node (node (node (lf 109960827576452) (lf 828753600296828940) (lf 109960827576452) (lf 109960827576452)) (lf 15369543875) (lf 203416228479026) (lf 1103478674856214536)) (node (node (lf 5972959255) (lf 882806693175001126) (lf 5972959255) (lf 5972959255)) (lf 6376005711) (lf 3211535) (lf 1103500666028621846)) (node (lf 125355869642914) (lf 136904298930377) (lf 3391851) (lf 1103503965637296166)) (node (lf 450611) (lf 1099004218327990436) (lf 136355146301546) (lf 138003205521488))) (node (node (node (lf 253969) (lf 972878684514615316) (lf 253969) (lf 253969)) (lf 1646665) (lf 2040053) (lf 1130525561388253192)) (node (node (lf 10403094669) (lf 107764488208452) (lf 10403094669) (lf 10403094669)) (lf 696403) (lf 3195179) (lf 137999044706330)) (node (lf 10994736874783114616866) (lf 6510321755) (lf 3391869) (lf 1130507971886301232)) (node (lf 105015642742935) (lf 9076870068535266394278) (lf 125356540198966) (lf 828744803935240200)))) (node (node (node (node (lf 1335429) (lf 855785093397463048) (lf 1335429) (lf 1335429)) (lf 12886466742) (lf 1925227) (lf 126458870415456)) (node (node (lf 11879456909) (lf 1044917583901933590) (lf 11879456909) (lf 11879456909)) (lf 128107668906181) (lf 893021) (lf 1103464382010146836)) (node (node (lf 10671579287) (lf 8560262135479863541828) (lf 10671579287) (lf 10671579287)) (lf 1098997070630109380) (lf 3211591) (lf 1130494776941264932)) (node (lf 97318390243469) (lf 15101313240) (lf 1736788) (lf 138003608961118))) (node (node (node (lf 11074084997) (lf 74772159971336) (lf 11074084997) (lf 11074084997)) (lf 13624713411) (lf 16040943847) (lf 1130484879457419272)) (node (node (lf 116558232961156) (lf 130854232637472) (lf 116558232961156) (lf 116558232961156)) (lf 14698504387) (lf 3350935) (lf 137998775877654)) (node (lf 12013838499) (lf 729161) (lf 3359063) (lf 1130496976098770982)) (node (lf 7449600047) (lf 55531981545509) (lf 125358553464916) (lf 16844980294))) (node (node (node (lf 1155085) (lf 7969669061156398088212) (lf 1155085) (lf 1155085)) (lf 13490495621) (lf 2007219) (lf 1103486371437723656)) (node (node (lf 5972959241) (lf 972878685722574886) (lf 5972959241) (lf 5972959241)) (lf 7449731147) (lf 3326223) (lf 1130531059885998102)) (node (lf 1368103) (lf 136354006204616) (lf 3359091) (lf 1130500274902138922)) (node (lf 20669939748) (lf 57731273252903) (lf 125355869110316) (lf 138004279394384))) (node (node (node (lf 1302673) (lf 972858889278717972) (lf 1302673) (lf 1302673)) (lf 40136939708425) (lf 16712130743) (lf 1130534357481406472)) (node (node (lf 10335977612) (lf 122058139484230) (lf 10335977612) (lf 10335977612)) (lf 14295916739) (lf 3244337) (lf 137999715434528)) (node (lf 11544125602) (lf 6510338139) (lf 3383707) (lf 1130514568956166192)) (node (lf 9076626847213796245654) (lf 1108016365720846502) (lf 8486457137089800208438) (lf 8559964864919107715080)))) (node (node (node (node (lf 1597603) (lf 101164197216264) (lf 1597603) (lf 1597603)) (lf 35738356162593) (lf 131407411962059) (lf 128658296356966)) (node (node (lf 1812127763) (lf 101165405093914) (lf 1812127763) (lf 1812127763)) (lf 127557845983428) (lf 16779215036) (lf 1130494775867523092)) (node (node (lf 14966579351) (lf 999917870841004102) (lf 14966579351) (lf 14966579351)) (lf 5570617367) (lf 3162443) (lf 134702523777060)) (node (lf 846773498580123788) (lf 7181475939) (lf 1884262) (lf 138001460543550))) (node (node (node (lf 13221601413) (lf 909801896888844296) (lf 13221601413) (lf 13221601413)) (lf 15235375299) (lf 16040927409) (lf 1130488177992351752)) (node (node (lf 100066162565266) (lf 127550328799264) (lf 100066162565266) (lf 100066162565266)) (lf 13624713357) (lf 3227913) (lf 1130500273559961622)) (node (lf 15235080355) (lf 66526426865737) (lf 3408225) (lf 1130507971215212582)) (node (lf 11215908654132681342992) (lf 59930162274341) (lf 128657491050586) (lf 134705744511046))) (node (node (node (lf 147337511043085) (lf 972858889278324756) (lf 147337511043085) (lf 147337511043085)) (lf 15369674949) (lf 2023603) (lf 137997836664840)) (node (node (lf 155033153003538) (lf 972878685991010346) (lf 155033153003538) (lf 155033153003538)) (lf 14966972619) (lf 3211553) (lf 1130494776270176282)) (node (lf 10847144912193109418018) (lf 52232909840411) (lf 3408249) (lf 134701583482922)) (node (lf 34638307581975) (lf 131407277777123) (lf 8265096202707324796972) (lf 1130534363252768862))) (node (node (node (lf 1187857) (lf 747680004065984534) (lf 1187857) (lf 1187857)) (lf 57730333745223) (lf 25233924200) (lf 1103472078054785036)) (node (node (lf 12617678988) (lf 118759604551760) (lf 12617678988) (lf 12617678988)) (lf 981901281160872082) (lf 3391797) (lf 16443179040)) (node (lf 1417261) (lf 778271) (lf 105564659515436) (lf 1103503966308384816)) (node (lf 12886417590) (lf 66527500755017) (lf 126456722931776) (lf 8559982879317617229832))))) (node (node (node (node (node (lf 286725) (lf 972852292208558088) (lf 286725) (lf 286725)) (lf 12953559213) (lf 16712016103) (lf 128656283091016)) (node (node (lf 2214731785) (lf 7969732112650693017622) (lf 2214731785) (lf 2214731785)) (lf 44535120437257) (lf 136904835801273) (lf 1130507969470382092)) (node (node (lf 6375612447) (lf 1071975470918910040) (lf 6375612447) (lf 6375612447)) (lf 12544200349672429731860) (lf 3277119) (lf 16844980256)) (node (lf 59926403915789) (lf 123160269275294) (lf 136350985551916) (lf 16845832262))) (node (node (node (lf 4630585349) (lf 855758701360300040) (lf 4630585349) (lf 4630585349)) (lf 106115557171377) (lf 7315742821) (lf 8486511185782886891584)) (node (node (lf 10403111059) (lf 101166210138144) (lf 10403111059) (lf 10403111059)) (lf 58829979607107) (lf 3162371) (lf 137998641971220)) (node (lf 1335331) (lf 6510288981) (lf 3342673) (lf 1103492970386636836)) (node (lf 4228259887) (lf 15369789603) (lf 116561655005256) (lf 1130531062570352702))) (node (node (node (lf 1188989885118226436) (lf 8191327221019652587528) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 117111478853827) (lf 1900720) (lf 1130494775062216712)) (node (node (lf 2214780949) (lf 828755801064947750) (lf 2214780949) (lf 2214780949)) (lf 1695823) (lf 3293453) (lf 137998776188950)) (node (lf 6778298373) (lf 123709622493385) (lf 3506533) (lf 1130514568285077542)) (node (lf 12953460881) (lf 128108474179749) (lf 126459138850916) (lf 1130531063375659082))) (node (node (node (lf 11611021453) (lf 855785094202769428) (lf 11611021453) (lf 11611021453)) (lf 56629748359235) (lf 1859763) (lf 1103500665089097736)) (node (node (lf 14698143899) (lf 999903583229689918) (lf 14698143899) (lf 14698143899)) (lf 1513262256791076880) (lf 3309863) (lf 1130511268944838682)) (node (lf 15436529831) (lf 1126021967331803290) (lf 3539321) (lf 1130525563669954602)) (node (lf 135802102669479) (lf 131407143526567) (lf 109963377180726) (lf 7969660047360073564168)))) (node (node (node (node (lf 548899) (lf 828753600028393480) (lf 548899) (lf 548899)) (lf 4362592311) (lf 15638241481) (lf 123159932829786)) (node (node (lf 5436088337) (lf 972878684648833046) (lf 5436088337) (lf 5436088337)) (lf 48933703852041) (lf 1121530463204868280) (lf 137998105182220)) (node (node (lf 4228112407) (lf 1044942872669372484) (lf 4228112407) (lf 4228112407)) (lf 119311307530389) (lf 3547567) (lf 134705744511008)) (node (lf 95119232770189) (lf 12986944728738600517712) (lf 136351656640566) (lf 134704671424600))) (node (node (node (lf 2483200005) (lf 7969876220142187741192) (lf 2483200005) (lf 2483200005)) (lf 1597507) (lf 7449960551) (lf 9150593986731289870426)) (node (node (lf 5704425477) (lf 12348604448) (lf 5704425477) (lf 5704425477)) (lf 12175328519692063694914) (lf 3252619) (lf 1130531059751780372)) (node (lf 3422871587) (lf 8120967257) (lf 3473749) (lf 1103500666968145956)) (node (lf 7449468971) (lf 15772442819) (lf 136352864600136) (lf 1130534361507938372))) (node (node (node (lf 13422895236) (lf 972878683977744396) (lf 13422895236) (lf 13422895236)) (lf 125908377182403) (lf 2023669) (lf 1130500272620437512)) (node (node (lf 5972877321) (lf 101166210400294) (lf 5972877321) (lf 5972877321)) (lf 7449747535) (lf 3244303) (lf 1130522263792844822)) (node (lf 1026915284114751620) (lf 1117015867454554312) (lf 3211631) (lf 1130525563401519142)) (node (lf 417811) (lf 1099005867796758692) (lf 100067101294636) (lf 134705073340496))) (node (node (node (lf 647185) (lf 882786896194338836) (lf 647185) (lf 647185)) (lf 44535120453701) (lf 2007269) (lf 1103509461182251016)) (node (node (lf 12684845205) (lf 111063023042630) (lf 12684845205) (lf 12684845205)) (lf 6107603027) (lf 3244331) (lf 1130525562596212762)) (node (lf 1342130966160048171) (lf 6241869909) (lf 3416479) (lf 134701986136112)) (node (lf 7010591510958326464662) (lf 1071984270166999206) (lf 126456051843126) (lf 675614715594063880)))) (node (node (node (node (lf 1597573) (lf 882806691161735176) (lf 1597573) (lf 1597573)) (lf 12886466718) (lf 61030076604459) (lf 128657893703776)) (node (node (lf 11879456905) (lf 1044917583902015510) (lf 11879456905) (lf 11879456905)) (lf 119310502109321) (lf 25502253148) (lf 1130485979774369812)) (node (node (lf 12819095707) (lf 118753162035270) (lf 12819095707) (lf 12819095707)) (lf 1098997070630109332) (lf 3227975) (lf 1103475378200330276)) (node (lf 103915728511117) (lf 1843422) (lf 1785946) (lf 134705745166440))) (node (node (node (lf 13221568645) (lf 972852292208869384) (lf 13221568645) (lf 13221568645)) (lf 14161584323) (lf 16040943823) (lf 1103464381204840456)) (node (node (lf 1237015) (lf 5369282592) (lf 1237015) (lf 1237015)) (lf 15772246211) (lf 3514795) (lf 1103472078725873686)) (node (lf 15235063971) (lf 991321) (lf 3490135) (lf 1130500274633703462)) (node (lf 1450033) (lf 59930430971973) (lf 126458065109076) (lf 134704670638150))) (node (node (node (lf 1206988890464952324) (lf 8559964871516177481748) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 125908377215173) (lf 2056439) (lf 1130507969201946632)) (node (node (lf 1261056276323024904) (lf 999900283486847014) (lf 1261056276323024904) (lf 1261056276323024904)) (lf 6375989319) (lf 3408153) (lf 1130534358420930582)) (node (lf 1324087980348203042) (lf 136354476007624) (lf 3391859) (lf 138001058709546)) (node (lf 20669939732) (lf 61029808136231) (lf 136350985551916) (lf 138004682096720))) (node (node (node (lf 1695889) (lf 1044916484390387732) (lf 1695889) (lf 1695889)) (lf 48933703852103) (lf 16577781943) (lf 1130485979237498892)) (node (node (lf 12617728148) (lf 127555697705030) (lf 12617728148) (lf 12617728148)) (lf 14295916691) (lf 3309873) (lf 137999849668640)) (node (lf 15704883371) (lf 6510338139) (lf 3408255) (lf 134701986218032)) (node (lf 9076653869361651826838) (lf 1908841) (lf 119859653066816) (lf 828747002958528520)))) (node (node (node (node (lf 106663500726404) (lf 972878683709308936) (lf 106663500726404) (lf 106663500726404)) (lf 175926223028272) (lf 131407411765419) (lf 136354877866086)) (node (node (lf 10134659219) (lf 101165405175834) (lf 10134659219) (lf 10134659219)) (lf 118760746287240) (lf 7449862207) (lf 1130496974890811412)) (node (node (lf 14966841503) (lf 1044953867785797702) (lf 14966841503) (lf 14966841503)) (lf 6375923735) (lf 3195211) (lf 1103486373316771876)) (node (lf 846771849111306380) (lf 7181492323) (lf 1917034) (lf 1130514569895690302))) (node (node (node (lf 11074183301) (lf 8560199052099731406856) (lf 11074183301) (lf 11074183301)) (lf 1613893) (lf 1949928) (lf 134699301470216)) (node (node (lf 10604437650) (lf 828753601907441700) (lf 10604437650) (lf 10604437650)) (lf 1654980) (lf 3326217) (lf 134702523662358)) (node (lf 12013887651) (lf 5973385289) (lf 3490145) (lf 1130511269750145062)) (node (lf 1369129474381430800) (lf 13134568226422340206660) (lf 136354072559706) (lf 138004279394374))) (node (node (node (lf 1206988890464952324) (lf 1044916484389994516) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 14295801989) (lf 2056419) (lf 1103492968507588616)) (node (node (lf 1270064574955216914) (lf 972878686393663536) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 16040714443) (lf 3244321) (lf 1130496975293464602)) (node (lf 127005875298467) (lf 122610245066955) (lf 3424633) (lf 138000118366250)) (node (lf 101717107957927) (lf 128108608643239) (lf 8265123224305089069100) (lf 1130534363923857512))) (node (node (node (lf 1140957193) (lf 101165136347158) (lf 1140957193) (lf 1140957193)) (lf 48933166964745) (lf 25233924184) (lf 1130493675819008012)) (node (node (lf 1302559) (lf 122058139484240) (lf 1302559) (lf 1302559)) (lf 1744981) (lf 3424565) (lf 16845832224)) (node (lf 26941055131685) (lf 123710025195679) (lf 109962706092076) (lf 1130525564072607792)) (node (lf 136352328261814) (lf 66527500738633) (lf 128655746220096) (lf 738665108095631368))))) (node (node (node (node (node (lf 548869) (lf 1044909887320227848) (lf 548869) (lf 548869)) (lf 1581245) (lf 15638257865) (lf 119860995244116)) (node (node (lf 3288473609) (lf 828753600967917590) (lf 3288473609) (lf 3288473609)) (lf 48933166948361) (lf 1121531563521933528) (lf 137998105100300)) (node (node (lf 2080595991) (lf 1044957171689521246) (lf 2080595991) (lf 2080595991)) (lf 12544182333624451366932) (lf 3350935) (lf 134704670638112)) (node (lf 97318390292645) (lf 122610177917086) (lf 1490998) (lf 138002266783818))) (node (node (node (lf 1409392645) (lf 8560145008904202862600) (lf 1409392645) (lf 1409392645)) (lf 106115624304824) (lf 7315742765) (lf 8265123239698251857992)) (node (node (lf 14161207443) (lf 101166478606368) (lf 14161207443) (lf 14161207443)) (lf 1486237360290619458) (lf 3187075) (lf 1130514567077117972)) (node (lf 2617548835) (lf 5973385289) (lf 3375445) (lf 1130514568150859812)) (node (lf 7449485359) (lf 15772475619) (lf 123158724870216) (lf 1130534361105285182))) (node (node (node (lf 9664798852) (lf 8560262102494514708488) (lf 9664798852) (lf 9664798852)) (lf 125907571876035) (lf 811059) (lf 1103475376321282056)) (node (node (lf 1543675913) (lf 828759099599880230) (lf 1543675913) (lf 1543675913)) (lf 5436465227) (lf 3326221) (lf 1130514567211335702)) (node (lf 125905692565637) (lf 136904298930389) (lf 3408231) (lf 137999850012710)) (node (lf 105564995944592) (lf 1099005867797004484) (lf 136354743648356) (lf 1130534361910591562))) (node (node (node (lf 1155205) (lf 101165002440724) (lf 1155205) (lf 1155205)) (lf 6912811079) (lf 1728691) (lf 1130522262853320712)) (node (node (lf 14698111123) (lf 1044939579503476798) (lf 14698111123) (lf 14698111123)) (lf 12396644407632502259728) (lf 3326247) (lf 137999044624410)) (node (lf 1400875) (lf 1126020317460381850) (lf 3187075) (lf 1130531061228175402)) (node (lf 105015642841255) (lf 135805726941351) (lf 119858981978166) (lf 8559955857719852957704)))) (node (node (node (node (lf 1161964990027153412) (lf 747672310303211528) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 11732417495893667069982) (lf 16712016073) (lf 128657491050586)) (node (node (lf 5436219409) (lf 1071957876451164182) (lf 5436219409) (lf 5436219409)) (lf 57729796874249) (lf 2056427) (lf 1103509461450686476)) (node (node (lf 6375596055) (lf 972885277557784644) (lf 6375596055) (lf 6375596055)) (lf 117112149942421) (lf 3195205) (lf 138004279394336)) (node (lf 103915460059277) (lf 12986944728738600517664) (lf 1572928) (lf 138003206307928))) (node (node (node (lf 9463472261) (lf 8560172030501967134728) (lf 9463472261) (lf 9463472261)) (lf 4765294659) (lf 7449960527) (lf 1103458883646619656)) (node (node (lf 14295408787) (lf 12348686368) (lf 14295408787) (lf 14295408787)) (lf 14698537163) (lf 3293443) (lf 1130534358286712852)) (node (lf 11208532131) (lf 794713) (lf 3490133) (lf 1130525563267301412)) (node (lf 4228243495) (lf 15772442787) (lf 119860995244116) (lf 138002265882694))) (node (node (node (lf 13422952585) (lf 828744804740546580) (lf 13422952585) (lf 13422952585)) (lf 14295834821) (lf 2007267) (lf 134702523547656)) (node (node (lf 2214764553) (lf 909828290939273254) (lf 2214764553) (lf 2214764553)) (lf 5302214727) (lf 3260687) (lf 1130525562327777302)) (node (lf 125355399856260) (lf 123159866671304) (lf 3285391) (lf 1130531060959739942)) (node (lf 12282388643) (lf 1892455) (lf 8264961094718503436332) (lf 138003608223824))) (node (node (node (lf 385055) (lf 81369229738004) (lf 385055) (lf 385055)) (lf 48933166964805) (lf 2007253) (lf 1130531058946473992)) (node (node (lf 12684845197) (lf 12348686406) (lf 12684845197) (lf 12684845197)) (lf 745555) (lf 3326251) (lf 1130534358689366042)) (node (lf 1342130966160039970) (lf 6510321749) (lf 3441021) (lf 138000521019440)) (node (lf 9076653869361651925158) (lf 1108013067185963174) (lf 128655075131446) (lf 675614716265152520)))) (node (node (node (node (lf 1335443) (lf 101164197134344) (lf 1335443) (lf 1335443)) (lf 12819284126) (lf 13355938164705535475786) (lf 126459138850916)) (node (node (lf 1204243) (lf 747682203089240090) (lf 1204243) (lf 1204243)) (lf 128106595131529) (lf 2056381) (lf 137998641659924)) (node (node (lf 14966579355) (lf 122052099571782) (lf 14966579355) (lf 14966579355)) (lf 1098995421161226388) (lf 3293511) (lf 1130496975964553252)) (node (lf 103915460010125) (lf 1843416) (lf 1835104) (lf 138004682702958))) (node (node (node (lf 10000375941) (lf 999873890375745544) (lf 10000375941) (lf 10000375941)) (lf 15235326147) (lf 16040911055) (lf 1130485978969063432)) (node (node (lf 450583) (lf 118753161953312) (lf 450583) (lf 450583)) (lf 15772377291) (lf 3178761) (lf 1130494776001740822)) (node (lf 11476983971) (lf 66526963769429) (lf 3318163) (lf 134702523793446)) (node (lf 11215908654132681342992) (lf 59930430971941) (lf 136353669906516) (lf 134705073340486))) (node (node (node (lf 147335631970308) (lf 101165002129428) (lf 147335631970308) (lf 147335631970308)) (lf 117111478853765) (lf 2023651) (lf 1130511267736879112)) (node (node (lf 1269787) (lf 1044936279760633894) (lf 1269787) (lf 1269787)) (lf 7449731143) (lf 3195163) (lf 137999044313114)) (node (lf 1324114368627269666) (lf 1117015867454554312) (lf 3252619) (lf 1130507971483648042)) (node (lf 20669825044) (lf 13208364209916567371846) (lf 7822320301741961707564) (lf 1103503968992739416))) (node (node (node (lf 1695903) (lf 6125012669280108625942) (lf 1695903) (lf 1695903)) (lf 57729796874311) (lf 2039929) (lf 1130488178260787212)) (node (node (lf 12617728140) (lf 111063023091786) (lf 12617728140) (lf 12617728140)) (lf 14698569923) (lf 3326257) (lf 138000118136864)) (node (lf 128654404575394) (lf 794719) (lf 3441023) (lf 138000521101360)) (node (lf 9076653868811560468630) (lf 66527500755045) (lf 123158187999296) (lf 693629114103578632)))) (node (node (node (node (lf 1089541) (lf 999900281473581064) (lf 1089541) (lf 1089541)) (lf 175926222913568) (lf 1126030764498763978) (lf 136355146301546)) (node (node (lf 10403094675) (lf 972878684917268506) (lf 10403094675) (lf 10403094675)) (lf 127556839309448) (lf 25636487262) (lf 134702523645972)) (node (node (lf 999903581552459926) (lf 999917870841004112) (lf 999903581552459926) (lf 999903581552459926)) (lf 1540282755513466950) (lf 3178833) (lf 1130507971080994852)) (node (lf 846773498580074636) (lf 15504023779) (lf 2031736) (lf 138001460625470))) (node (node (node (lf 13221666949) (lf 972852292208951304) (lf 13221666949) (lf 13221666949)) (lf 55531042054213) (lf 15973810352) (lf 137997836353544)) (node (node (lf 12215050386) (lf 792723699739787300) (lf 12215050386) (lf 12215050386)) (lf 1654924) (lf 3178765) (lf 138001058545686)) (node (lf 15235113123) (lf 8120901717) (lf 3514795) (lf 134701315047462)) (node (lf 106114751766673) (lf 13134568226422340206628) (lf 125359358771296) (lf 138004682096710))) (node (node (node (lf 9731940485) (lf 828752501322055700) (lf 9731940485) (lf 9731940485)) (lf 15369543813) (lf 2056403) (lf 1130514566271811592)) (node (node (lf 155037179559963) (lf 882809992917844030) (lf 155037179559963) (lf 155037179559963)) (lf 16040845519) (lf 3293473) (lf 1130500273828397082)) (node (lf 12215181474) (lf 122610245001371) (lf 3449251) (lf 1130514568553513002)) (node (lf 105015777091751) (lf 135805726957799) (lf 8486511174787770613804) (lf 828743704423596040))) (node (node (node (lf 2214731789) (lf 82468741054486) (lf 2214731789) (lf 2214731789)) (lf 57729259986953) (lf 206716307046488) (lf 1130494775330652172)) (node (node (lf 2214846491) (lf 127555697705040) (lf 2214846491) (lf 2214846491)) (lf 51132995625029) (lf 3473717) (lf 138001460477984)) (node (lf 26941055131661) (lf 123160269373646) (lf 116559775957036) (lf 1130534360165761072)) (node (lf 16644513974) (lf 15638257893) (lf 116561655005256) (lf 101164196823048))))) (node (node (node (node (node (lf 286739) (lf 828752500516749320) (lf 286739) (lf 286739)) (lf 1548461) (lf 136904835915977) (lf 125358553464916)) (node (node (lf 5435957257) (lf 855785094336987158) (lf 5435957257) (lf 5435957257)) (lf 57729259970569) (lf 1121531563521933496) (lf 1103492968776024076)) (node (node (lf 4228112411) (lf 107757508804676) (lf 4228112411) (lf 4228112411)) (lf 12544200349672429617172) (lf 3506497) (lf 138003205521440)) (node (lf 103915728511147) (lf 1843297) (lf 116560447045686) (lf 16443179088))) (node (node (node (lf 2483134469) (lf 882780298453483528) (lf 2483134469) (lf 2483134469)) (lf 106115624304816) (lf 7315693613) (lf 8265123246295321624660)) (node (node (lf 1220629) (lf 101166881308704) (lf 1220629) (lf 1220629)) (lf 1486246156383641666) (lf 3195139) (lf 137998642053140)) (node (lf 2885984291) (lf 8120901717) (lf 3391829) (lf 134701180911652)) (node (lf 3154468903) (lf 15504007363) (lf 125357748158536) (lf 138001863278660))) (node (node (node (lf 109960827576452) (lf 8560289124092278980616) (lf 109960827576452) (lf 109960827576452)) (lf 14295802051) (lf 679987) (lf 1130496974085505032)) (node (node (lf 2214780937) (lf 855785095410728998) (lf 2214780937) (lf 2214780937)) (lf 5436465223) (lf 3162383) (lf 137998776270870)) (node (lf 94569074278532) (lf 136903762026697) (lf 3457383) (lf 1130522264866586662)) (node (lf 1466419) (lf 1099005867797004452) (lf 136354877866086) (lf 134704670638160))) (node (node (node (lf 1417357) (lf 101165002522644) (lf 1417357) (lf 1417357)) (lf 12027736546106405347394) (lf 9224480056518695862450) (lf 1103503963624030216)) (node (node (lf 119857371898002) (lf 107764488126532) (lf 119857371898002) (lf 119857371898002)) (lf 1728595) (lf 3162411) (lf 1130514567479771162)) (node (lf 1342097980676988962) (lf 9224371956382669815962) (lf 3219847) (lf 1130534359763107882)) (node (lf 100617327796375) (lf 1108016365787996386) (lf 123157516910646) (lf 6051207670890045292552)))) (node (node (node (node (lf 1204357) (lf 8560036922513145774088) (lf 1204357) (lf 1204357)) (lf 106115691372703) (lf 1117020816129425608) (lf 125359358771296)) (node (node (lf 9731940489) (lf 82468741365782) (lf 9731940489) (lf 9731940489)) (lf 57730333745161) (lf 2056411) (lf 1130534357749841932)) (node (node (lf 6375858207) (lf 1044942872669454404) (lf 6375858207) (lf 6375858207)) (lf 119311307415701) (lf 3162439) (lf 138004682096672)) (node (lf 103915728511141) (lf 12986944728738332016672) (lf 1638472) (lf 134705074077790))) (node (node (node (lf 10000343173) (lf 909801896486158344) (lf 10000343173) (lf 10000343173)) (lf 5033746499) (lf 13503516619794991923246) (lf 1130480481410842632)) (node (node (lf 14295408773) (lf 118759604551712) (lf 14295408773) (lf 14295408773)) (lf 15772278987) (lf 3318163) (lf 1130488178931875862)) (node (lf 11476967587) (lf 8120901705) (lf 3539285) (lf 1130534359360454692)) (node (lf 7449468967) (lf 1876069) (lf 123159530176596) (lf 16442327110))) (node (node (node (lf 109960827576452) (lf 675621313334919188) (lf 109960827576452) (lf 109960827576452)) (lf 15369576645) (lf 2007251) (lf 138001058430984)) (node (node (lf 5972959253) (lf 101166210482214) (lf 5972959253) (lf 5972959253)) (lf 6375989323) (lf 3293455) (lf 1103509462121775126)) (node (lf 125355869642884) (lf 136354476007636) (lf 3482023) (lf 1130534359494672422)) (node (lf 12282388627) (lf 61029942616135) (lf 105564659515436) (lf 134705744511056))) (node (node (node (lf 1216014783430770704) (lf 1044916484390305812) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 57729259987013) (lf 16712130791) (lf 1103512759717183496)) (node (node (lf 12684796045) (lf 118759604551750) (lf 12684796045) (lf 12684796045)) (lf 14698586323) (lf 3178801) (lf 134701180551200)) (node (lf 129204227498147) (lf 1826911) (lf 3359103) (lf 1103492971191943216)) (node (lf 9076653869361651925142) (lf 1108016365787996326) (lf 136351656640566) (lf 7969669054559328321544)))) (node (node (node (node (lf 1597587) (lf 909828288926007304) (lf 1597587) (lf 1597587)) (lf 1581121) (lf 13355929156955920744490) (lf 128658162139236)) (node (node (lf 1812111379) (lf 828753601236353050) (lf 1812111379) (lf 1812111379)) (lf 128107668906121) (lf 2007229) (lf 1103472078591655956)) (node (node (lf 12819095703) (lf 127550328799302) (lf 12819095703) (lf 12819095703)) (lf 1098997070629994644) (lf 3342663) (lf 1103478676735262756)) (node (lf 846773498580123812) (lf 6913040483) (lf 1867876) (lf 1130511271360757822))) (node (node (node (lf 11074117765) (lf 1044909887320539144) (lf 11074117765) (lf 11074117765)) (lf 14161633475) (lf 131407344877774) (lf 1103466580228128776)) (node (node (lf 100615985488019) (lf 127550328717344) (lf 100615985488019) (lf 100615985488019)) (lf 1053962173398212802) (lf 3211529) (lf 1130496975025029142)) (node (lf 12013854883) (lf 6510288981) (lf 3375457) (lf 138001058676774)) (node (lf 1369121227842879504) (lf 57731139018789) (lf 123159932829786) (lf 138003608223814))) (node (node (node (lf 1206988890464952324) (lf 81369229426708) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 125907571875973) (lf 2023635) (lf 134699301781512)) (node (node (lf 50029859659795) (lf 1071957877524906022) (lf 50029859659795) (lf 50029859659795)) (lf 7449862223) (lf 3178785) (lf 1130493676758532122)) (node (lf 1324114369164197927) (lf 1794139) (lf 3375481) (lf 1130511270018580522)) (node (lf 1499191) (lf 13208364209916567371814) (lf 8043735273822407524396) (lf 1130531064717836382))) (node (node (node (lf 13825720464) (lf 738672804677025814) (lf 13825720464) (lf 13825720464)) (lf 44535120453641) (lf 206716307046488) (lf 137998104789004)) (node (node (lf 103364428988556) (lf 972888582535184458) (lf 103364428988556) (lf 103364428988556)) (lf 14698569875) (lf 3375413) (lf 138000520839200)) (node (lf 15704875170) (lf 778331) (lf 1409068) (lf 1103500667773452336)) (node (lf 136902151184567) (lf 57731273498697) (lf 125357211287616) (lf 693629114774667272)))) (node (node (node (node (lf 872488965) (lf 1044936277747367944) (lf 872488965) (lf 872488965)) (lf 106115691421873) (lf 1126030764498763946) (lf 8265042170506912530496)) (node (node (lf 12013707411) (lf 101166075904032) (lf 12013707411) (lf 12013707411)) (lf 127557845983368) (lf 25636487230) (lf 138001058529300)) (node (node (lf 6510092321) (lf 1044953867785797712) (lf 6510092321) (lf 6510092321)) (lf 1540282755513466902) (lf 3211601) (lf 134701180829732)) (node (lf 3288719403) (lf 15772459235) (lf 116561118134336) (lf 1103500668712976446))) (node (node (node (lf 13221798021) (lf 999873890375827464) (lf 13221798021) (lf 13221798021)) (lf 11953868501719538221060) (lf 1949872) (lf 1103472077786349576)) (node (node (lf 12215107735) (lf 972878685588357156) (lf 12215107735) (lf 12215107735)) (lf 13557596300) (lf 3195149) (lf 1130507970141470742)) (node (lf 1351717) (lf 6510288969) (lf 3391845) (lf 137999849930790)) (node (lf 12953460909) (lf 13134550210374361710628) (lf 126458870415456) (lf 138002265931850))) (node (node (node (lf 11611021453) (lf 8560027921910960783380) (lf 11611021453) (lf 11611021453)) (lf 8412670170696942895236) (lf 2056371) (lf 134699301863432)) (node (node (lf 1270064574955216914) (lf 104465953243198) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12396644407632502259728) (lf 3162407) (lf 138001058578458)) (node (lf 15436406946) (lf 1126021967331868874) (lf 3473785) (lf 134701583564842)) (node (lf 105015777091735) (lf 131407277777063) (lf 8634085127377715462188) (lf 666607516339306504))) (node (node (node (lf 3288473613) (lf 972859988789952534) (lf 3288473613) (lf 3288473613)) (lf 48933703852101) (lf 136905775456473) (lf 1130496974353940492)) (node (node (lf 2214846487) (lf 999917876880851032) (lf 2214846487) (lf 2214846487)) (lf 51132995624981) (lf 3522869) (lf 16844898336)) (node (lf 24741897609229) (lf 123160269373598) (lf 123156845821996) (lf 134702926594110)) (node (lf 136352328261814) (lf 136904835916005) (lf 119860189937736) (lf 74771488571400))))))
set_option maxRecDepth 524288 in
private def p17639 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x263c35880e9019a1a4a527c2d30d85293608981d9018e1bf2525c76903b21ae20efc1df1431292604d8a46830b04bc0c24a47823202ea522c149029a04bc0cc49938136264a28bc5050a2d0626246818902e527564ea806e948700dc0c58a41825e051a4d6c06f135a036249ac06f05ca24d42634971812207120c2c48d030a05d2383c12d12e11b2e38386ca947f044c1094a3d80ce066a51dc435087528e624a81c500e2024451bc973013a03e251ac03b006e03e2519c495091a28c60bb819a945f12343ca4a2d85920b4c3d8469592e602744c786950d2603343584a2b805e2542514c5230a0a1312513c09103220712258c4b10a4528961c3837c895b14d42564a2389361b4a510c4930ab215ac2b44a1f805a03e2383c7070d62034431a47078196032431e46cb8d961c1c0638664943b01c44e14a1b813602f24b5c2eb067a0dac4b544b3896614b250cc2210421285e24780e7092a0054007809d028e064407c455d885210f22adc55d0ab52856370898f0d7d284e246859a9423263c36f45278ad6149a507c2b70f3528360bb87549417088436f4a09822608524c7c111131d1a5606380c50d29281e2b8856f0941281636d84130dcd25de038897693f700c44fd437f86fe18e2501c3df088528060cf81a10e6127fe3b1831b0eb51cfe169873e93fb02744ce49fb891a01140258073086e10142214993822e264a4c2c985086d27e637a89f7818e1ada4fac70101fe1b124f0c9e10d5e03f435849f381f61bd407e80ff0db6263c35b49f1836610fa273c56509cd253e018894e934b12340b9817702f2048c4d249ef803e01524f6c06f137e26224f5c55509c11c560c0817d0e2927a608b81df017d12e62aa84b893cf104c3a149e584620b024f1c0750429278607f81050da9277e3a183d30f5912fe2b384be9307260c0db49dd83ae26224edc6d907a61b924ecc4e702d926fe4df84e093af03f4037805513ab131c2b284bc81ef1254016802f01ed129600f84af0086055425a800b094a143c13349d385a20b543d645158a2e12c603784b109a112be26f84e3094a12bc25a851500092746265806e895701bc26384cb094a12ac25a8513000b001402149cf80de099c26585550a2527360c581729397048c0bb49c9891e0e124e3c01502ed2716209822f06b20aaa4c2c2c31309270e01780449383101421e49bf8aaa132a279c4af09e526f608281090d9900160028266934302340428660933710141f3497183ba05723bec495091a26844b8814f0efa065c3cac13502ed1df60a78795037b08840ee8210829f053c0de41b583ae085c0da41bd92e21cbc3a78125137a06f44d089bf0efa06243b381a71382266c10a81d702a613842aa84cb00ee0b0c037499b934226f40c48767034e046c3ec898100de132c25584e11312075c4cd49c1937a1c3c0de8083132e19c24cdc99b042126fe4b8872f0e9e04944d08179137e2694044870e937f06f4161898100ee046c3ec49a5834201bc4c284cb042e12ac10884e103ae054a4b8c9bd134205e40c581910ece1df40cf89a501f6046c3ec870f1302022403784cb095613844b8874f130a262410b81d7042125c6096897102b926964d2870e836b06d44a58152934b26f44d08191006e06f424a8213045226940228670937b12544de811301e926f64d089b71336084a4ddc56709a926de24a848d137506f64d08495091a01c410981bd136e26ee0cc89b9833a04bc0bb49b780c626824dac48f05721ef43d587d304d626c43ec89b385b20e124d8c2c7021201bc26384a50a3a26be1b882de935b13542b384c8895312a44d5c4c900dd26864d0879492ef12544bb49a193421df411089a98426269e03881c49343262c3b3857702f61cbc0be868f0e1e268433889a5934a045c4d149a5842a077c4d1c0c70da5268601b899f811e01124cec11312e5266e11087949333022c3e94997805a01124cac5730a9315ac2a4499383be02e24c8c4e300de12bc267498f891e261a4c5c48d02e5053e4c5870e82930524008814e931b0a4c025498b81f6123c07e80ff0dda261c36949898252054a4c3c0a301cd26160da898380de13bc2b284c693030b4c3de497f80e208524bec12d02b925ee18780b092f30dbc1c94977812608a41094975924a11da4b9c48f01cd25c60ee879492df123421b8075042525b6236824d062104e609b813908cd25ae181852d08f612ce259856092d308144b3c46d0931259603082c089f315ac27c4963894a147417049618236084a4aec47108d207dc244494988d2257227bc56f0ae213da27dc1d30926252427d495f88d21262294c55d0a512576201848492b711a420684848a6314942b8853092b3070c03b431f865a02d418f495788b611344974955856a0aea1e2c46b0789254e174830092a3024c022494f852e012a4a6c94d107a09d4419494d8512210413c88309297137c2b284ee85130a241398836929315742b64133826204cc2334947891a19a44a2c2d9056d250e21d894185ba01da49fc0a105f124f616282e2891711a4245493b8126012249cc295009124de28789358aca14721bfc65d06b219a21bec37f00ea0df2499c207093124c622e844f125f081424c492d826a05c2495c479077a24a62ac853f8ad614fa493c49f124b155c491c5710add248617882f30035) (q (ReplayFast.packedGroup 6 0x99a368c49501e91a4e26882d505a61f6408c89a30e1d134626882d3058e1f3408c8a2d0e05134603a848d086e0f3406e89bf145e03ec36886930fa209dc26882e08d271b4403a848d086e0f3406e8a2f01f6123c13e84d10d26283c133822b045e0adc3804a0f81f6144c2aa84cb00de06a417087608d2701d407d80dd145e123421b83cd0da209f4268848f141e292c17283870d26144c2aa84cb00de06a41be87628d27123c133822f06fa1a4a525ca0f0f9a0464516c0c70d8d283e03a80fb01ba28bc2468437079a1b4413e84d114ae1d840d484aa89a3123c24685210a461554282851309a2099c037822b045e06a415b875c926b0e2449a46d1896203744df84290366283c3d181171322031c3684a0f941e28b437e450f92c6143a516c4b101ba06f437d4a0f941e0dbc08d80c70e99289651282e4941f12c406e8a0f0f42288e0de8790941f09f403a848d086e0f345078117018e288a507c075091e12343ce838905ca14842aa851304ce08ac1178a0e944712c406e8005023a1af60de86bc8547104c153416d8352002400580df054605b24e9c27d09551a4e03a848f091a1f0415b87b7045608c434944b1896210fa3d5c9d30f7a0b343e2474d8f42046435f44b18962037239fc4c700dd1c7610c85ce896326fc22142a994aa068c3aa41bb80de260c263856509de297c3aa817b0e39037607d81bb0552045c3d584b10de61ce43a5873f010601bc263856509de037452f873281bb12c437980830f5603ec0dd874b0e7e01bc26385650a3a037421c874d0e8a26061c4828d05c912c624680dd037626042588709010629ec3bd821914ea048c09481770ec528360bb8123085927be36d85b7825210b2258c7ab00ea123406e8437079a03ec25885b714c210b416986fe8b6f1234091812914cd12c603a848d01ba10dc22d845309620fcc1f644b1810626043d580dd01f629ec2db84b1139701bc10c89ee8b6f1234169876d043229d4091812902ee1d6a258c0dd085226443d580fb096216da4c8c70d0ded16de06e8a7b0eda16dc3ba49818f5601d424680dd086e0f341548117037603ec37e8a0d0f42020c516842c8f570aa408b8005092a1eac0d681a1034e1d5435c87688f570aa408b8005092a1ce40d481a30e621ae439940dd8552045c06e82d785ae06bc0d8873885af1d3c0d687a481bb298c0dd82d70fb2001437680fb130201bc264856709aa01d4247848d01ba0d643e282b70f7a08c43d5827113621f4a16bca6303760b5c3a5899105aa1eda4c8c9910ec604a407d8075091e123403784c90996159c2aa84e90a2605b420987c1056e1edc115823107a61a4e34987a8932303ec03a848f091a05dc00c8123056e1f04168842d07a61eda16bca630552045c16b849b0e710b5e16b81170936283216bc2d701f6045c21683d309361e6235cc18901e91ad60bb812302a919ee535867a8ce7126c3aa45b7871209dc16f42a99446001435781bb0d9a01d4247848d05521adc0bb8019056e1b141ac86b10d8e14061c984df871216da216c99102a90aa651181bb0d9a293c35a842d01f601d424681a705521b4c21b83cd02aa138c29a84cf09bd0aa651186b5034e06ec3668a4f000a1abc07d85010d8a0d6420986b1010601bc26485670a360aa2280c0fb00ea123c24682b70d8608ac11883d30d8209c413385130aaa132c26fc06f01061ac2261c45b08a612341f886188377288c08c86b502361afc358845300ea116c24681bb04321ae44e5842d035a020c07d84c309c614d4267806f05960b543d844c3835a082c0a941bb9446046435a842d02361afc0d68075091a06ec0aa83cd086e1b4c1e986c2885b1234091812902ee1ada0ddca230232046c35f86b50d62020c28081ad09be1594277842d0376292a216c11914461ac404186b502361afc0d680fb09c614d4267806f09c2155427584c300ea116c229848d0ce61adc094816d085a272e3698a77086d19ce08c86b1010612340b9818902f229ac3394501835a03ec4e584e10aaa14041064a7b80ea29e6246843708b6114c53bc43907d929d60d08075091a10dc1e681551297252c0dd4a73837e262a533c1770de9288e0638a67144629c608d86fc9447031c51187088aa715ac2a9844894df062415e4a6794ce02cc22f8453041207640fa858494db01bc263856506fa14741c382e489e312e42784a0d891a048c0948a0c94d7007c0294a69879a10da52dc0530cf929560d4819f0ed10016002811514b62952533c0c70de529960d8876694c7020c530c0870e05297e10c81ba94bb031c3804a5b800a288e18d80c70dfd1a4e1388266800b263c08a86cd149e044c35f86930d6a28bc35b81a90d62020c07d806f0996155428984c70aca12d40028a2294b30f340af400580ea123421b89bf079a1b0c368827d0009295e1c482e4937f01d424683df086d1a4e08a8113131e03ec34989bf0d621afc3668083035a293c03784cb0aaa13844e5c48d1312054c4e586b6937f04544df8a55818e1c22526c2d7130126fe1bb8a4c82af26fc0ab4a4d8d26263c089845f08a605440fa8a548e1b29343864a55891e1792526c4390e1d1a4e526869293df131c2b284ef03751a4e4c781150d9a293c08986bf035a1ac404180fb00de131c2b284bd0d2627bc3394a53842e29460bc81c48d27) (ReplayFast.packedGroup 6 0x131c2b284d7000a1e9c49bc06f098e159428e87bb84ee0b823d4c49b0fa51e965318063087e018c526810900ae1e943bd81ab00de132c2aa84e1098e159428e87a9000a26bc3c1c799042608843c147a98f521ec23d3c7a707121bfa3cbc7390f2e084a3d4c1ab000a1d143ce812907a608540eb81588f4f1e64109821702421bfa3d2c06300ae1ae6084849b0d711d3604882c08d731ae404387d28d7306a4526806f098e159428e87bd149a26bc3e94057800a015c35c8a2f0eaa08540f489f88d731d3403180570ef6001406a86b905ae06940d782130e661e5e11087368d7312340b98179149a042403784c70aca12f435c477b8efa1e923a6c0570eaa27fc35b89e90ea5015e03180d500ae28bc3ad8a2f0ec209dc5268109141e06ea06ac08500f6021c3b0877503121a2a02bc06304120b5c06a8a4d021201bc2638565097a126c02b46b9887e0624535868b0cfa1a1413b83d30955015e002848d0ece05cc0bb8179025e1cbc4da802100ae1a3a06ac3590f7e021c03187c5149a042400280d50eba06ac03784cb0aaa13843a6877b0f3608540f486b88ef7126c3e2474d835600143a1849b0f3613ae4ee821481ab123451781770e86048c0d789df0859018e247848d00c6035416d82b70f6e08ac11887a904e21d343e644b9897213aa3a6c2c7010e123421b83cd05c224dc06b472d810a0b344e9472181fa1c22251c2c5045e035e13b826681ab018c3e087cd0f6e08bc13b80d50f42035c3b184a30e3b26fc4de46fb92962622251c005042609dc03187c1010e128c0cf877b04421e42251c2c50375035e002821503ae1f34043848d145e05dc3a58123025e1cb40108043096a1594251800d01ae26c206ac0630f6e09dc1628087020e03543b184b1835206ee0378963098d03562468a2f02ee1d2c09781ad0df61cb2031c1bb000a123c24680d5096210dc38e82b70032004c11880770582018c048839308860ff4202814b0e421d3413b82710f4d1d361b986008e3b06ec1ac89a30d73297426844b183760d6416d87ad13460c6c26840d586b20424002848d01aa10dc25889810ec21d543ad821312b21eec221875107be2802258c005091a1e6c3df875d0426021c1648a2f02e61d0c0df89a50ee1035606a849505860b6c3cd87bf0eba021c5178743134a1ae43b841bb83760824002848f091a1d340b281a90e3a0b6c15b84370032004c1188077058201e4031809108860ff40a589ed09611c763a681a903760d6408484d10f7e026404382c913591a26344819902fa1c720ddc20902120014247848d0e9a05940d4879705b60adc03b84370032004c11880790582018c048844307fa052c4f687b10dfe1db416481ba93db042416987bb0e0606ec3ba49af84ee26ba3cbc3590f7e021c08482c900de13242b384d5000a036404a80ba8017048c005812904ce29643a1474d86b204243a689810f2e1d6a3a6c7bf05921d343d649d593aa014a390c7210eda27160bd8576937f27a43c849b18f9a0b144d88763034e27b24d8c7cd058a0a844d28a6f0ef5268e3cd89e90f09260624681770032123c16d82b68f2f0b4c1ac8005091e12343a682db056e006411882c10f2e1eec3e4c1770ec11eee043827713611e5e24681a300ee05dc04887508e9b1234380875d0f7e020c517817704ee1d0c09781ad0e4a1bee037802109961b0625c80428d7b0ae414e400594c60012306c1bd0ea5134636683590d890016002811909a212c637f80c70d850a8e50789c481bb05b415140058c1a12c406e8005023a06f426887828c1b03742688693145e1d6c07d81170f3206a403784c70aca147430687b709a2126c3de46938f6e0b243d8460d89a203744df87b70dfe1eec4c087b089a3001406e8a2f01f61344349860d0dda1b6c4fb81ab00dd18363e484d101ba28bc247848d0d82183435e811b0eaa1e943cb84130f351af6360874d0d26134400280dd145e03ec37d86bd00dd1b063a687c90d82046c53880c70d7d1b063a6869309a203ec36089a300dd1af63a687c90962037407d84c90ace135406d80990d7a1afa4e2c75503561e924d1c0dd145e001437dc11d149e1df2360c74d09620374002811d037a1bec063874d0d26037403a848f091a1b341ac86c5056e268c11886c08e9b1f2434984d101ba28bc07d80b3022e1d343aa87a5035601bc26485670a361e5c4e2879a8f2f0374517869301f61f2426887a50eaa06ac0378075091e123415b89a304621e5a527c1ab0d6e0c6c3b147c98d26134406e8a2f01f6283c03787c913ed292e187834c93ef1a4c26880dd000a01d4247848d14960adc4d182310dc51f264fb80dd145e1a4c07d84d1141e01bc266854d0a0613242b384e909aa12c40388a4f01b20024003809902ce05e4530826904fa09ec13b87d10f921b1c3d38a530232100c1c98a65012e1a9a532c30f06a927de06e8a2f0d2603ec2688a0f00de131c2b2851d0ec21bd413b89f714ae1d8a530c0dd145e1a4c07d84d1141e01bc266854d0a06132c2aa8513096201c41338a5f879a294e0b181c503ae085c1064a4f80de13342a685030996155428984c90ace13a4138822d04ce0f340af81630246075c0b38a530419292e06e8a2f000a28b65098a050dd927de06e8a2f023227da507c1a914c9268e26585550a2608ac00c827114b2))) (q (q (ReplayFast.packedGroup 6 0x123435b82b7002e25cc4b146b7894a00143e486850d6d1f2606b80090a2a0b5c25280050d0a021c3d580090dda1b6437383d309451a1624a848f0d091e9e0048a2c8d6f002437444a5894a1adc277c00914260014247848d09de0b6437487bf01ce104c00a87c88d6f035c33e84a5894a1e2234dc69b0d85129606b8a13000a123c24684a5131e039c00a809d02ee283c33d815f079a1e9c16c86b70d491e9e06b87a7094919ee246848f000a039c00a8177013a263c50987a705b219ec35bc10b0da61b14356c4130d6d19ee5078a130d4a1cc433d83d30da6031435646a5810e0b0c25186c5018a1a923d3c48d091e0014073801502ee283c13b8087058600243d347318ece0f4c39844a584ee021c161800914261bb40d884a5145e281416c87a6894b002437681b104ee021c1618a130db20f4c2528a0505b2252a252c0090312129433a49638dda252e24d86ea8f530024002807712b21b940e08a388f2f06b439840d781ae00243c2ca150dc2123c00286a181ce027406286a081af298c0048005092a123c3cb80d70d0a1ba206bca630f2e00240028495091e035c372868581ce01dc04e878481af298c3cb80d70352002416382770d0a1e9e28a81ba8f2f002416e85150586035c0d487970f130024002848f0d471b944c780e70d86027434dc0c50d45035e06b8a2f0d351e1604880f88d37002436d898f0d6e123c00280e7013a031434d40d794f2035c00482dd0f121e1428a81ad0f4d035e03d808701ad1e9e16180090f2f24dc3748753131e0c6c363478580120014247848d0dca1e143ad478980120014247848d0db21cc43c2c9c701cd1456085810f0d9a263c37544a38a2a128a3c1c2190be51bee10a81d70426085c37d467b93ce1d3a0d7c48d0cf5053e16b81af029d1cce50081a70e650026004876d891e164a3a9c2dd0f990f3e1e784c88e9b123c3a3c3750c151cee11782a48e23041c08487a08d330e241c986988d7f0c6c35f46b58dfa06a437a4699891e182a347c4130ea5055e0ab806e8cfb1ea43e646198ace146a001c06f098e159425a8043000610b2306c1c100ed15be39881890cf9133e26f870e879f159c28d82a4837b02ec02bc107012a036a004ca6300ae123c0028009070906ae247848d056d002602b82dd087e0014004878300ae0b7421f8005001206ac3ce821304421e220d5c05705ba10fc004805705b218340d5879b037a1e120d5c60d0012015c16e877b099e06ac13b82c306de123420986030d1e18641e7843b081a057c30e8123094227642b785650ae214742ab82e5065611da347c48d04ee180c22d8453133518360048057099e0b64002860d0f36084c11087848c1b015c16e845308b60fc4004877b000a1234209861907a61e5a267c05705ba133c21f41af834a06bc39944cf8012133c517860d0ea9133e004805705ba1dec16c82c3000a1a3c34c84cf03121cc40d787a713e61452267c4cf01fa19da34cc05105791a3e246875d0f3605cc0df8212899f002402b82dd0ef60b0c33f867d035e133a06ec1d901b3104c2f6400994c6002206bc68b03121d8206ac4d509d2146c06e4009891e015c00289b30011025e15b82310e9a01da004c057000a123c00482c30709002e10c85fa8013025c0d4810700de13242b384d509d2146c004800b01ba1eb2005c00900ae0014247838505ba1ef2004c057000a123c1c280970352041c03784c90ace1354274851b01aa037406c84290996155428987bf04ee002c0b38179087e01cc083806f099a153428184cb0aaa144c264856709aa002452f80d681b3035404b81a9020e01bc26485670a3613a426a80dd0e86277c2db40098012036206ec10701b919ee501843681ab025c0d4810700de131c2b2851d00ae0354002848f070a13be16e87d281ab123c277409780ae025c24780051365025e02b80d50f561a3c0d8810700ae01bc26385650a3a025c517875b145e123c33d4685800a272233dc76109df09dc51240978d1e06c4083894b099e025c08381b100de12340b98179098e159427781b1036e1db204bc1b1020e01bc265855509c2123404b874313be1ad204bc06f045e19ec2648567094e131c2b284b5091a05dc0088015024604bc3888021001a010c04b827b04e21a643a3897b0e7519ee24683d31419133e037848d030a06240b9817702f2048c26784c70aca12f45358684899f01bc2638565097a19ec01084cf14b519ee2638565097a19ea4a5c1b1020e01bc26585550a261d74398875b0f4f0f4c25187608d1f015c06a87ab0ece28bc10482d7020e01bc2638565096a1ef434782770fa51a3e2468043003e008434789cd0e5d14d629a87ad0e3b0b143d84535859a0b1c3df44ab834606b439940d5891e0014031c2dd0709015e03180570f6e03543d384ab0f421c743ec853503560b5409484cf87a610b2255c7a7020e252c3ec87b705aa06ac03784c70aca147417087cc81ab018c02b87d90f6e0b543b18a2f0e9606bc1e980d5099e1e84083894b09561eda4a5c7b704ee1f323d3c0870f991e963a587d908b6114c24687b707e21c861e986188a6b1d2c511843e899f00142468a2f0e9605dc10a81af0246075c0a984e30a6a133c390806e8d73001c06c405794c6018c21f8063149a015c3d286b90ef604240d587a70f3a06f43c447a780de) (ReplayFast.packedGroup 6 0xb5e1ca837c82ab0e4c001848f06fe19a433084df0c7903664cb82bc80af001402b80030ca6125450e80f280af114c002807514f2116c1f8845f01b21d0c3e289df02aa07d402b86c482ab046424d87c081b3001403a8a7905ae114c22d83f10f5603ec22f815503ea0af40288189085a03641e984a90add036624680d9099d10b6229845b07e2000c338874f0da61ef40ec85eb07a209943ed85e3079f0a5415d4155800a01d453c848d0232037425783cf02aa1d8a1e7c1770126002206ec0030ce2126c334400594de0012004c0110089001622d8453091a00140048a2d020e1e6c39c87550ef6104c1f887210f31002600486e109461452004c4a30e210016001800501ee194a002c453079e116c1f8845f000a07d400487430d8a1f144ef805783b217aa004c057079e28b422f8453000a07d400484af01ba27221e9c48d03b21b0c369842d0e41037606e87ab09a20f4c3a784a98e8a12a437943d383b21b0c369842d07a6130a268c07308a6116c1f8848d0bda17ac209874f0f7a0f4415e82bb0fb600b449c40dd80061234321863501ba19c2267c45b08a61d6c1f887310bd50f3e00283cf0d5e128c34d43cf800a117c22981f50012128c1e787990d7e1e821e7c4a314f20e4c26784d1079e16dc3d644cf891e17943a6874b03b21b321e7c2c306b2134438487530132022c4d6400580ae00141e780f7812603dc02244af895e104c24d87a4895f1f641ac8393095e1f4a254c08b09520352257c48f0936133a1e7c00308b6114c24686430cba19c420983f10e421962002c00900060f3c31c86e90daa024c045800500ed0f3e53c800905ba001425283cf0e12022c3a944a58f7e022c38043cf87260b561ac874c83d31e7404586fc837b000c31e808b0cc10556339876680af015c37a875d0ece0b44004815500de06d6045876082ab1d9c16880030c8e024c26585550a261d6c11787310ec2099c05cc26904d61d5c027c033009d015e0018647012601dc3ae8761058a000c323800905ba015c03780810cfe01b6016899e80af1d743ad822f0db61d8c1ac82c5079d002600481a9034e1ce2004c7970ea9001616e82c300de131c26484cb099a15942b385550a9a147426a84e10a06001400480570dd21b54375806987120b8a02bc2c300de13242b384e909aa0b7403981c502f2059c003812901be1d0c1ac874a80130b7403980030012075c02b80690c71015e039800300ae194c034c045001e02e202bc073000602e40078057008a0dfa004c217041a0b7416180730e721e743d08799085206cc001812902b20f4421c899114ae19b4134804c800b13242b384d50eaa1d7436d876306b206f2001c00500060b54004821503d201b40aa89e100d20b64342415580da0554004406d80060024002821503ba084c24a822900da000c0048005042a07a45178685036a01a416e877c80db000c34a8009800a123c246806d0012039c00b82b705b201a2036c005091e123400480e7002a05dc004898f000601b43be81b585aa284c4f9841313e901b6002848f00c601a64c782d500d2031c086870880d31ac408186cc8013129416a806900da000c0048005091a1b6436e84af131605dc0bc8213042a048c0da44af80120b54034806d0006001437d86da89470b7453c42d589de00140018a630cf613bc25784a50006002436c86e50dba0684251877d05aa0f4c4d289ee8d371bac18d86e4895f13bc00184af0d2b001433dc21503ba002436f44af8006117c22984af0cf6263c34d867d947e282411081f08cf7020c00486d4895f000c002848f08be114c24684af0426085433d898f01ce07c400a822102ee1ccc4fc467b8006001410980090db2068450586dc895f12bc277c0050d2912be25280090dba1b9c36c84af09d70b1437444af8012000c002806f134a132c36d855509c213aa252c0030012001422f8453042608541108a1103e1000e00480030f09035e16e81ae812f0b343cc4003812e035c0018155887e0b6c0d74003891e035c0048005000626cc28a4003891e002400286a3012e035c25584a3091a123c002800301ce005c15b867b05b219f2001c4ab0946002437686dd0db2276c16a808513de05540d582310dc609c4001415580121bb416a89db02aa1b62251c009000a0b6c0d58017046225cc37186dd0dca008c1388085008612d42b284c700de0b1c374442d8d5a1b4a06bc0d7012e10fa0aac009091a05dc091842d02aa1454257827709dd035e3c480d7012e06bc06b84a5012e128a34dc083010a1bda251c48f000a039c00a898f091a10dc03b8177079a01e41c284ab0012145425186c50b6f0c6c3e044a3859a128c3b085b70e89129606b80090dce025c00486dd000a123c1c28009059a068c042851500de131c2b2851d0f761ba206bc097000a123c06b898f01ce027434d8097091a123c00280d701ce00540bb82a9013a263c00482dd0a2a12940af83cd07be1a82154ca5505521d42350c6a50fa21efc3968774894b123c002809701ae039c04e898f094a1b1c06286a6894b0b0c04b84ab00120b7428a8a63126d035e00482dd0a2a298c16186dd0dd21b940d18936812f0024002848f012e1b843508a14812f035c002848f091a129435b8a2f0d0a025c3d346b78d6e12943d446b7894a0014247838501ae12940048005091e)) (q (ReplayFast.packedGroup 6 0x376001864281b3000c32040d7800618f205cc0030c690256001863080df000c31c406b8006194a02dc0030cd900ae1d5801a801314741714007800a117c2298007131e19f2003c005000e08445398a13000a001c50c8009000a29ec10a40098d1e1df2003c4a901aa0014110821300e203640eb8007000a0884109811b00060dfc247848d0b71001e53780050442084c03881df13c2001c0e28997092a0fc40cd40078006190c32381a70826001c33840058012035404b802b000a123c073809d00d5014e03f8181004e014a006c00d095a138a004c00500060254004806f145e1254113800500b6263c001864b0c6a18f410c80b9018618c205cc0030c8e192c24a80e90c5e06640be85ce812b016c329406f800a263c22f845303ea1254004822703f1016e02d806b812e12544cf80f880b7027450e89728013002405c402b80e20112004c06b00120014001865d00b619c40018a2f0c8e0b440d4863d020206f403784c90ace129c001848f093619a408a80e7142e196404a809d0c8208bc31881270056003202dc0030c7a0404517848f091a10e402d83cd086e057c03a801501cd0356001864e8013002405cc00300d6194a04bc02f092a287a004c005001201ae0498495008a265c01780f88013284c4c780030c86197431e8635035a04040ec80070ce20b442098647131606140c481790c8218bc03e802713a9001e001848d0cc206f4162806f09961554270800702b2048c09481770c8d001e00184390cda0f4432c4005800a28bc0038a2d00121b8436a86dd0432125411380030c7227ec36e8a2f0db6125436b819702f615e2004c007000618e404980d8800f00243cd8005000e10fc04b86fd01fa1da40448a2f05521e6403784c90ace146c11781af05ba1e84023c3590549002624a8007044e00145178003091a002432e87710e02130c10c802d011e17ec26780d70f8a10ac02385f88013001c004843e801701c40398384801300140038495044e00240d780730da200b40358442801328bc001864b0946035c0054007800e0024001865301260af421d802d00d70f3c0244007800e000c32e8093000a00243e28a2f0eba041c15187bf094a10ec165806f00d6024c26484cd0ace1534274850302ce037c528406b945e1d74001865d0246049c0af872500621342003c009000e001406e80b901ee01ac0498a2f0546123c21d8155082603542b3854b085e0f340af801100920a5c16b415593321c3a07bca2f036a1bd205cc005145e001c00480dd020e0a8c05c843b01ee1eac03740f78126132426685670a9a13a428180df038a05e40b581670246049c0af84d10062104c39740df8126041c10b81bf041a294c0eb84d10022057205cca2f05461d9c3b082d10eb6024c247806f098e159428e8a25145e02e206ec107145e0a8c00186710c8e0b4406a8567099206f40374009800e123416e843708720f34004879b012e1e740f4879901ba1e8a004c005000e10e4517848f020e00243ae87bf094a1eb43e181a9058e09d45364009820e0014246800705ba10dc1e68439085228bc02d809302aa00240e2817901be06a407b816d0e061bfc3868081045e09d433b8267144e14443788567024e13a40b3416d835205e40aa8093091a10dc1e6808b00fa05b43d882d5005a08bc093804902ce09a4276851704cd03de0bc80f685ab1ca40c8868a81ef06a40aa810700de13242b384d509d21ae40b340df82aa28bc37a80df0ec100260028155145e123400382dd087210dc1e6810700b6085c07b8009003a05b438180810ced05b6045807d0d150556166871c801306a4049810700de13342a68503041a075c004815c81ef28bc37a87610a6a037e3b2875b0116037613a822f0a1e099a02dc0030c8e06f433086590cda06a4162822f00af09d44e74007800e13bc3cd4007800e1f04380848f07261efc1c483770c15001e00380f701b900760498996800f00140aa805b003a10e404981c502f228bc0b683930e22015c03784c7099215942b3851d09aa13a416a87cd0ec20d640b3800701bd0b5616a87d70f6e09d4170401d945e05b402d8057003905b60d486b50ec61d841ac869880b70b3434940578726015c16a87cc80af022c16a8708803b024c388848f087206fc00e80570f99007603784cd0a9a140c26585550a2613242b384e909aa123c00e805786b2164a00eca2f0ec61f5c0b68a53079a1edc13a8266800b007437380050dc212ac36e86d50dc213ac04481011395007602b80050f3610fc27782dd0ed21bf404480fd0e7206840018653091a1e7421684c70aca12f44e48071086e110c26f84d10d060074018805b095e1c52277c6fd0f420d6424785010f39011e4e08046895f125424689b902e5015e0028057087d002e001848d0ce2191c31e84130015015e246805700ea10dc0388005092a117c2298227095e04640fa86d109de137c22144ef8006190c325863d0c6a08640ec85e089bf00b4268c4050091133e24785f306ee1f02261c75d0ee2125434444af892a001411384a3095301b436844a38006123c325863d06fe1e0a02bc05700da0af2216c2c500de023404586f680af123c0318154800b123400280fb00ae1b8437386d9035a29ec51686ed030a06240b982d10dae19d40bc802713aa020437443f1806225421e9c07d13ad) (ReplayFast.packedGroup 6 0x1c761ba832b0d451b8e37181ae87170dd41c5465988f224ac2ac84450cb10c760538321063a11f238ac43708751c460a0857e8d4b05042c145d980ca096c16045d7873a0ff41e2457185b611022a9c4730d490da62eb83690bb1151e21185470add0e6e1cd89950aa5159e11e85710ace150a2bcc1410af1154e215849c89db07242a984ec8daf02a436b452f881a122a183c52f060d1c3e1ba849c8e1b0d441c843ab83920c4a180c3c707560d9c17483750601197632e847a8e1314bc2a847038692256a380c1b308811bfe202843a8dfb050437dc1c903a117b611b85ec8def102421d46f38032004c379441580e61bd21cdc39b0856105237ac1c50d8d1bce11c82310d1d1bc61ce83fd06211b4620186d08ddb0a64019829e8cbb072432e46eb87f2170a374c31d08f51b9e056801a8dcb096c27545078a0e0872371c0a703a51b8612786608dbf02a40e946dd815225aa36dc0a70a691b6610087188aeb005c00980b08ab7156c2ba4257849e095a36bc47b0ab21ac627c85270d611b5622383028cff0ffc33f46d389061ff2368c46f07cd0c761f7855886030c0418e826b07150a3e1c4800885130a3c14446cd811a06ea363c2db087d1b1619a83068d87103422146bf849e07a235cc03f05811ade12882c08d6b102c127829c87930c1c0eac3c903a91ac6181844703a51ab6510847c8a43021c290467584fa19d22b8c4230ae11a860408054885b022c2164137826e1ab22f1c1150d41028e05185e28943082c250441d80f629aa001c0030839156e2ad84788aa302a42a84189868a0622357c015001e0532356c1db02c119de23981f10bcb118c1f6438185ba046c1c0442182521792147c28f08410a26147884105122112147c677051d054e09281ad02a504be097814a8d4f0bbc16846a588ce12141d4c3a900351a8e4ba849c826b04d40ba46a185b20d741c0469b8272057a314c329065a0ccc31442eb86d60bac180469985a20ada34ac22108851a4e24e892508f51a3e0a381e88a0f0f1c283468b81aa126203ec07d05060a1c48b407d920e0a344854025804a01f402a468988c206ba342c2590cfd19d613a86748d0724c40d7467f873a0f122aac2070aa912ce259847c8cfb09dc47c467b851623b233bc27b04ee09f448f4009882600220aac9c501bd001e0038154851f0a3c145828d12350a3e489828f122d19d61378828877b0e6421183bc8ce70e7418842238932088c10043bb872e0eea1f7c4f903a90fae1f7845507d519c607f88948cdb09c44744669857203c2332c2b50335198603382c08cbb156432cc4f903a1195632588148ca70db41c64203840606fc114464f88d224ba325c2770506239a0fbc47103ee0662323c36d060113c627881b68c87030c3f446418c82031c066884c8c832154062887a8c7b1fb431cc0c30fc10c7e1b6831e8c6b11c40cc4631840e019c0ce4535840e14d2317c4f903a514ce06380cd109d14c61ce83ec863f0ba42998531063d14ce05485328bc7044405d452185be1b04290402d805a178a2fdc033131917ce03984368bdb08e423345e5834e05622f1c08f009116e6017804a8b6f0d1c4b64571847a15be1cc83ba88030ad415f4257873a1002122c24504ae006a2b6c80b119209c4465440188020f122b5c46f033115a620681988acf0d9c18044fd86c613f22b2c1c903a5155623584988aa30ba419483028a5f074c1e4c3c90a5d0f661ec8466827b04d40af413b827604f4233454f825a057a2a6c085010e22f22a5ca070aad151e4948478807700ec0584541807e006a29ec3a702d311cc2334127833e049c0bd81688a77044405180c08a6b019c07c453385d20c8c181452d849a077a291c2ef12d9146e17781b48a3306d422e84988a2f123c24c451588d224ca289c40909c5144617782d48a1f0bbc0d7450d891a1262285c40b0789142612c81ae8a0b0ad4151450384b207a2280c39f033513fe23d855712461274277c429087513b62ac847a89d702bc0d744e987460e8400d44e3873e0c42270c34712b5137e097817489ab288423d44d1801e051a267c9e5056d133601d814c89970e940cd44c9806624e21d6c117017500ae1d6802a898f01b407844c38592104a25cc11700ed12be1118498895b003c02244ab8326126210fc21f093112a608d8940894f10cc03b44a5890a097a0cac1950931128e10280f28927093c4ab83c48913045c05f44878972010a242c2350466119a224c109082510be04d8a1d017507ce04d80ba83d707ac22c81f2885b0b2452b442187e625321bfc00306fd107e01d814685130a2c144441d891e251a18bc56b062d104e2b2873e879f159428c43cb8a1614221e4c50b09fd0f1e29e853a875714f429943678a7a14b21b2c54f0a8d0d8e2a78540862715c418943618a0a148a1afc5670a190c5e2b48492862b15b424943138aa21122188c46b078d0b8e246841e85af11a424242d588da0c4a168c48f06c10b1624684208553123c1b142a3891e0d92133c48f06bd083623583ca83d311ac1e441df88da0c5a0dac46d062106be23683148337123420e419988d2121a0c4c469091106162478366800f0a84003417d88de25220b6c031127505ae001866882cf000c332415d800619820aac0030cb9048e0018658820f000c32a40f78006192a06fc0030c8d)))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc2b882b682f70db42c8414f800e0af40a782ad07fa05b402f86f482ab082c2e5414f800e0af40b6805f029d03de07b815501b105b602f8443000e0af415a83f300be001c21f84290d260b0411d847d05d2189a060c47b0ac2135421286130602180a02fc1210406001c0bd82bd0de2175c12e8147025a0ff4098816d025209241ce8175134e11ac15b81ab07d610a4349849906de1da4168855301d603041a5805e851f154c0fd834b120105ee090820302f610ec090843902ea26a44d3834b0706080424d422981ca1d7210bc499146e03d2101c00702420e7c0e282bd058208ec15a8093134e11ec2ac8527040610a421c834b051217fa101c2e302e2005407380f1014e164417586c50c1506e6019804a834f0e7c1888771007e0f120bdc5f3038905d603981c4829f1b1c37982b6805300a43504121840a001c23581210932053c0df89b6829f081407a80f90b02107a098c46302621cca094c01509a10486102800708d6126422d81e901bb03d407c8581013a27f401e800500df08c400d405f80be21643f180c710a1017e02f87ef019a21fa02fc0c3018a200a003c17b040a11ac02f849908b6140c0bd846b040a017c24c802d02ea053c003802d02f611ac102849901ae0e1c52180df091a117410b82210e0e03dc06e8a01134204a403780e9132607f44f081d713e2048426d84d713d6104c0ac82c314d101be0d783c30885001e52180df006e123c24680d7040608a40a38019025a160406e800700de069c15b800301fa05740de82c3051d05d60bd846b040a017c24c802d01aa053c0ba80f306a6264c365417588ba03a4284414f88d6081424c8a4301be01ac00281a9024605740338259058e1bcc083800304d6043c0de81ba80bf05ec2f786f1040a085c016846b0932116c06a80d903d20ae4002822101ee035c4d0817501e601bc4c980fd0172026434783870242136426e89bb09e6036c1bf815502f2017c0cb81b9095204f40a74155891a05cc0aa468f94ca1a3a0bac48d0b02019c0ba81548bdf05ec1028217005a11ac01b8a4309321a5406b848d01be175c2f780e900de03f401d8015028e05e40df80f7033e26844c289f08d2b0f0c15c820508d6126406a869500091a3e31481668bdf00dc102846b093217bc03381468bdf081407985818032005424780e7133a01d428cc1ab00090eb60f883ad03d905ee2c0817b005a11ac2f781af0a3211840f445ef81de1d9228cca43006e04fc23585190b0205ec0d781df08ae1174230846505de0bc41798321032a0f14100814707e604b41c9836f148e07c434782e308521a8c27bc4f703a207242f7451988d605ec2c0878506a614623c2c58102f603bc1a981de8c570ddc1ba862a8b770c841ca45818b761602347c2bb128a0e4a2c0c5810d1e019c0bd85d700c20aec15681c50deb10dc21f40e181c203ca347c5810d1e019c0bd806105761bd415b458188d61234016849901de0d2c10086290b011a3e033817b0d1d1e0e15882ba8937238447f849b1205191e07182d08b0321a440d80cd115d15ee2c0857a82f7019c0bd83fd0c8d1da622b83ec8bff17fc349421988e6174c233417b843205e40bd864792e2110a0bdc21902f225c40bd45bb86a20e520bdc17b087e10a41f98393072a0dbc19086a30b75162e3b4858a8b770e54190839305ba0dbc214823b04b2018403b837b093a15cc29385ba82f70ae40bd45018ed216120bdc259043205e4280892d07860d2c314817a8c0b10942e4447d88fa156429386930c0a16bc175860a8c0b0dcc32386048eeb07c405284668b7716ec17585b48a0308641a5862900c20f0c280877502f708040bd477582f205ca280c02d0a0210cc3ba807682f7236c45f817b11b108660338971043116062c085828efb09d4146881484330864221458187f216023bdc17105891dc61cf82c514820c4210cc2b90431174e0e68770843310fc2e983c3078211ac28182190726187e16e8436843310dc03a82dd0426001424c80ed055218a41a582010432187c47f45d387860f041f980670a020b14219850300c201dc09e8429005a1dd41c9836f0ba51dd607d834b0c52080440d88f711b623bc46888f9010a0b340d089368ba7156c2e94771839e006a3b4c20b0b191d9e4b780048ecb126410080d48c4f0dd4313461d822e084a30dc61d0856186a2ffc3770bfd086647088db043222ba313c3770c4d187e1ba861e8ec700f4058476188e2188a04fc09f0142119a311c1cf03d9188608a838289ef13dc24e461f8c3e1884311837704ca23c23aec2f705a11756103850c8ab7156c24e432f864e0cbc2ea475b853e1bb40224417828219620b2c1650542105a3abc1f903311d56146863e8e0711c4381475388de0d243a8c40705ad1d3e1a4839487530e9c1d4474d849a0aea36fc247035d1b5651482de8a5311bc201819889f7072436f4315862a13ec29486d48e970db41b4474588ae256a2f6c2db0bda0ada3a1c44307e20a7239fc0f301ea1ce601a80b08e670f1401f81468e63249c23d472f814a02f2245c34d09151b8e37182a28e1302a4384472d80e60e0a10ec11f043905a6235839d02d116ce2d983f90b4512ce25983048d8b0db4362468f8032004c1d0868e8e530d4c0da46e385b20e0a173c2e7088e1b8a392c32f09a91c8622b830905ad) (ReplayFast.packedGroup 6 0x21e0118283010d0aae155835700150dee20c869881cf0f8c073432782060c9a19ac0230a410be613b8086814b079c2338485014a248417c4327859224d218cc10105c3068c2094289890a1502043c087008508de16c823684c30f741ec424b849620ac13b890c849709ac138883c841717dc10585e882b317e410585ea82ab05542e7407b82b201ec0df81d1016105660df8469040205643c541d180da07062fd82c080f711a40df820100f504de0e887c680f711b409b807b0e7206fc0e0407b84960a2401081bf02f20b8403d8260849711a40df831908d209a423681bf05160804125431984021e1a170c46904021a02153c2e10a3e18641534289837e0c8c23481bf051204dc0df8318864711a436c431988da033401d81988513080437c4261883a1b0426041d98b460cd42d24137826e027424b806701e904de09b81bf08d208040e0c199019a1be20ccc46904021a720acc39502ad04de00781c1037e04da0abc46902ae142419385c082af11a42368323065616d209bc0450161049616384b0816311a4100864c815710c41f440998416179a03ec5790b410036006858e8067047c283838c801b110c058804f088601f401980b10512055c13e8275100200341878638801b10ec218807d0332046c144815704fa09d44118443006602c408a87f7026e20341e881d904c20c6404c807104760c84214836f06f617c40d6849d0ae613e42938125060a02ac006815886f7110c24681f70a2a07120ccc43b08660662144c37b00fa0a2413e82750fd90a261bd807d051209dc3f8437b887610cc08c8199833201da0abc43b0866110c03e803301620a2413b880502ae2094254811b038202442ff837a82af10ec218807d051209dc05884430066055c0ec880f0bca207a0abc07d051209dc40f8443087610c403e803301620a2413b880501fe022c16385e502ae203a1bdc5ef007a030c3f24157835a09940ab4289908222e414489430232031c4494289888610ec03e8033086602c445c8071038202442ff85ef007a03344394199801606641c140b180fa0dec33a80b1121e09c442040b184ee09ac41640338512024c0248033016209e41378275121902c6058890f04da247a058c26b04e6244203ec0b1087610cc221837b051220dc03e84a50c1a17fc03b80910bde003c01e8a4710de0f9444845ff868a0e0a2f7c5ef034e0ad400545ef84be08c415e44a581620dec41b8119094a22422f2c48d08d204dc1848138894b031c45b437b831a110a058c443031a02c2027c093009d0636049804c816310ec2198443091a11a414480b110620a04413818d070a20542578515134d06360c6819988860dec4a18091056a0af20c6c43b0866188415a82a30e420d32058c48d08d2126414688b300fa02c40c6830f0bc9063645981990bde097c11a8231057a0064162818d094917be01e85e5819a21b2252c25f046a08c43bd41998886138c0c781a7056a0df209bc48d026d02c614680b1116504de2a784e3026e0584008801904bd04de23484710332057c09b8011094902c61a2828d00fa0334063886d111e00f404d80b08b970d0c1ca45b39152031c443457b818a218a040c4590bc9015e04080568ae30d1c29644dd8812137422141e984b207a228bc46b0a2d155633585550f9d15be234846d06a1155613b87b883a309dc3d9412b810e02143b94125824a04ac0e8454b8e2216f228bc1910291142623685ae89ef01d44a1435b88da24ca11bc23706b60ada27ac09f003513ce0f681f1022e1dd405d40f7892a065c07b4417884e105a278c46d0a2d137612786b507e2083226dc5190462001226cc03d0369053e1d2814e899710c426544cd91be0f44463443d8d4a17120f1c1e301a210f20f1c80901921f9a09cc16302be078c09c41338266133226bc119017d0e761ce83ff0621134601780b0899f02a431744b3810a13c4021447d82b6051a1f4c3a507d1116e1a482d6836f02340db82e106c213d221ec0c71105107e17783f8882b07f411243f9849a06ba1f2c0c501862012069c0870116034a1d0c1bf087907a634481e88737046c10a4177827605da180c125001a054a175c067057d0a86211856e84970d443c5416d87e610ea0a2c54b08ed04861d0824b0789039e1f2846681830bbc17980e680bf1e541f4843102ed001e02f82070242001c10080c1028a012c06a8554818311ac0ce81c1009a1a2a03fc0f901ea027401d405f80fe16ec02f407f800e0304314805f8242001c235805f02da01fc2eb86f107fa00fc09f8249057a10ec20a8429099e06ac1c9812902620dbc1ad85530d2613da147c6410ffa190c3ee416d80be0484003816d05820af411d825905421054267870d06de0d7414785830c0a171c1cd85c8851f1a4c214843b07e603c4053859105d212ca0b6c05f0242001c2ce825d02da10fa12ec429040725e4349416d857a0abc15a8169934e0e141c9414f88620b8a02fc05f000e030612c82c080ff0e7c1fe843105c624b41f5405f8b3a053c0b6805f0242001c06086f109be0af437885d704ba051c096813102520e74235820307d6123c3b48429051e05a4349873103f60d2c08788d911de236c42588f903520b1c13a807f037503060b682eb0af616cc060836d0c220fe430042eb8242053c1a5820112010b0e1b6860a8407)) (q (ReplayFast.packedGroup 6 0x15e2cb80570155037e2cb80ab87ea166203bc0190026052a035c4a5047e12942d3405d8c26163a02bc3f300ae0e4c1ca836f064213fa02bc05707e6141c02e8473015605cc21d84350886070c03b8a1d00d610a423a862901ee056a035c3f3087610d422181c300ee083c07d80e712d201ac0ae81070246037c0de82810249039e2368473007a0c3412384db0ba612bc07381ec80bb015c1f984430876070c21a807700ba0e4c08a84a280bb015c1f98443038610ec21a80770852017408b81d902b71a4c1b782f51262191a08bc05707e6110c0e1805d08ea03de1f9834f0eb502ae0a7843101560e84496408180e21cb202ec47307e6017428781df035e10ec22e846108ca06140f1405d88da015c1f98507030a020402e82d9088610ec0e184a901ed0176040805d0372015c23683f3022e0e4417a833302d623fc2578442822f02041f98057030a141c236832108f6155c4918247088610ec0e18429086a127c15b820901ef00141f4408187e60174288832101020dbc27f4081872611d41a9405d8a5a020402e805707e6141c0a4846d08e6045c107846d07e6090c12a83090bf6086451d898b12b203da040c52d00ba11b42398081022f143c3a681af0dfe117423284310bd90206236847307e6090c12a83090ba6119c51d84da80bb11841fc40578552015c0b6843500ba020408d805702da11d4154805d086a02042e5837d0232080423981ef07e613ac20f8243143a0a72040c3850c220e0a02ec4750552015c0b6820108da0fcc02e808102b607941098113022e248412a81e70dd9045e1f9844301ce269c06a806d07e228ca040c47500ba08041f9861d0ced017602b811705de191c154816d0102045c21a815b00b9045e154805708ea0804040815b07e6045c49084b104aa1bb405181e7853a0c2c263411788e60aa402b847502da10d42e5808104020f8c21481e703de117c1018321022d080e23683f305321bb4121821883cf11b40f380e709b6035421781ae810311d4100847307e602040f641a9805e06ba02ec22900ee017414282b10035045e08b8692830b10c421d411786ee1d1a052c33d065616ba02fc6270939015e154847308ea0fcc1018057086a0fac1f3834f0309015e02b8203055211d41f9834f070601c43ad405784060aa4239847507e60d3c02b8435074e0faa02bc20308ea0d3c31482a908e60fcc1008057086202ac05281e50935015e10184750c520d3c10088ff11f20b243c582a9079a0fcc08b80a500be079c0f288d9111623840d4810b053e1bb4477806d0ba6212c1158056814b0fcc0c2815b0f1a1e2c239829f05321bb424285ff014a13d444588af018621a21d3c3e7030b0f8c14f86ed12a2110208bc20308ea0d3c100862911f21e343c588ff055209a423983cd03ae0fcc468811709e6017c46c842109ca0d8421688ae822f23fc239846108c60e9c20c81f10146045c44e8699017623dc0c2809b06b221a405485ac876f01b414e42a98552118c232820306da11d410083530e52091c26c42a9876e10a4154836f06661a4a1fdc37d0706045415143b784060db4239847506a60fcc1f384610b9e0b52154c20306da11b423a820106a60ccc154878d05ea08a4177851b0672154a154c47504020d4c19988fe81c72224063881880bb0aa4071805d00ed0bd613f83fb04cf0dd42de405d857a099c02e82f486db080c199836c840705b4214833304050db62fe83b706da183a309c3fb0b2d0b0e1b582c28c0f01ec4d344d988da0b5419c85b901aa086219cc4d905a907660ec83fb067216c22fec60707f617f21f5c43507d50ede19e82e9015211ec2ac8527060a0edc37444eb88ca174c12a84ea8c230d0c291436d86da1b5a306c37506561a4a276c77f126509fe1bb827e83c711b423385ed06120aea065c1e309da2284065887689db078c3fd42e785ce13b22d4c207147903ce08980f2847f0fd42d4422d845a08fa305c74f04010e3e08f838e8c0b072438445c7861e1d8a2d5c5ab0b8a0fdc2e346038ce6097a300c921035d17fe247846705eb0bdc17a801a8bf30b2c17245f7861a24fa082c5f701fa041443c45f78ce221d22bdc57b102113d601784f48be309043c145ef8de20ff40c7844288b3216c1f2888082ef165c211859a82771164228845f08ca05da02fc46308b2117c232813b00bd17ae166873a8bd304444c340dd892a03722f3c3870e9512961fd86ea850b017435b427f86ea1892125c27f049609ec139826d105109fe25285e7050a09fc41845e7920e0a2c41344a5894a24222f2c65511d9173e05780ad075115762ae870e89c316dc22b84e087470964090c121078a11841d181af0dca1b9a2e0c15f0a9e0e8c18845b388de14c44be86728b4b0d1c29144f1840a13c22d1c40b000d129625289128b43102c0a3c5410982093c1d18147006e0b022bcc5b310210516458888d018e2082080c103020205122a0c24f0a15148618782ce8a2b0b2c366450991462214063880a8183030407843dd92b20f72260c24f04190b6616c84c0859f00f42ba825e808f0b3c0234171803205c2018c0310095141e0df8442898710c437f44c184620ada258c45708ca07ba252c24b050620ca10dc4290e02086a20ec11b07051066231845503d90fa649781c487bb081411343d98116130a144c12d0511) (ReplayFast.packedGroup 6 0x23c163826b04ea231442488a31192235418984bf004e235c0d280fd1355009e04988c5119e0b1c451808f10920c4c25e8089118e13141b083cf00f201a44698027119a17ac1ab8381070e24f2013c093118a228c04788490e6a1cdc11881031186009c1884069812623140478849119e228c18984c506c20b1c03c80688207106c09d823704c217ca013c02709ce233c039819f024e0f4c0818411112e234c1ae82b68627014c188c94f11750c3628480cd1492218207fc509019a03fa02ac07900a903fe0f9886081fb03f407f830b912e028c44242f78d561aa424c40e581ca0bdc2824203840610240734195840205a2090c40b024106460cf82ec829b1abc51a8195032205320cac1950291082e2c580ab04150b6e1ef854e84af095c16d827d04ea200216dc8b3051a1ffa16cc35706f90b4e16e8392855f0e9436842a983f211c4100425784ae201207cc47112b5027607c80f5013a134214cc54b023e01f214ac29503710a4602b80aa84ff205c40e83590fe503ce079862a84ab093c0034253868614b2128c329065a16ba124c00f049102d605a8588833b01b40ce804c818b215c40080c510f9083e14b82a882d3115c0b441e78616079c14d41a991960b4c4694049809213240d441fb880a0fb2090c253024106262388188807f11cc2eb83fd0de214c401f847c818303040d741918b021cfa0bdc4a7087505de0bd859481b3035c0ae80d905b605aa032c25100ca10020b4c46108ca13ca0adc2e9064a159a0aac2ef0531052e03a843681ef084c25840ab815605cc24683af01ee019c1038631061a291207bc07b126502ae07b817307e6061405540f788ea03cc0b980f703f60ebc0aa858f041e052c21884cb055e10fa0a5c3af081e110c0c6814a82ab03dc2dd80f701e605cc26183af08ea07ec23b85590a7e056c0aa81770876110c219816882ef123424c84c303f60b641ca83930522135c16080ef051d055610885010efd03de23a80f303fe05cc23c8559075e05542c7820f068203dc2ec804b06a609fa07bc3af0b1e0d04079821108ea0d5407b817711c1055623a80f303fe05cc23c85590a7e0644199815b02a9064623a80f303fe05cc2188405032211044b880a482ab055423c420f856a0af4265802d081e052a0c8c4790ab205cc1d28431080a19940c8415b84220ebc4aa823b02b623940ac81770775056e108825502b5055607982110aae0df4107815511c5083e20b820e82ab03cc20b8154832303cc1d78211032203da186c0650d7103de18b841701ed0be61268682842b085411240f388ea03ca0c7c2910cc103ce0c7820503fa08944f18215097203cc50e80d509320bd637c86bb018e1932107c375041d0bc604d873e85b70e242a54195832a01fa157c2af02d1083e2ee85cd0bb60e5c10741bd85b606f2176c08b064d0bae4bf822685cf188c52381ea84ff0df447f88ef11f2206c13b827e833b024c0ce420d8816083216cc06d081e0a54160405f89d2017a161c5330c790ace01082f882e300ac0b8801a85530a540da42558522255204cc0990be9090e12a82430fc905c60b882b305890a6637182d0850b15ec443425f89b60b0212ec3591075095e45c8277116d095622c80cd018e214a124c01704bd090e1f287f0847f08fc12142398472202a122c5830c1a15fa121c8ef0cfa206a11cc8cb04ee233a0a5c14b047108ae2f2822b0cda206211fc23f103209cc40a423f84f619ea11cc81f11fa09dc479423387fe15aa115c64b04d6204a10dc8050da6200a10cc53d075208620b2c3990a8e05941de420f85da0eaa0b9c3330b3605cc2c242038dc2001a0f4c02d0b7203e20e4c40b098105ce02e84770ab213e40b9813f0df505ce02e84770ab213e40b984fb0b2105ce0b981e90a0602bc05684e882e7165c02e81c908ee156427c85650dfa05cc05385350af9072602e84770ab214fc15084f9040505ce211847b0aae07240b984d482cb04fc070c23b02c902fe05e80e1017d080e32e823b07620b9a035c06b0b5507b604685f8837b11840de40a1861a02820f3c2330bed079603984f683c70bc436f41d9834a14520dfc3ff0b65022604483188207040c1ec41bd84720dea0b2c5a902ca0baa0c8c8e502ef082c213815482e70e642a382fd0625051e19083950c51037e12683b70581029612682c080bb01741f980570a0e08440b9847503f61e04276405f848a142a02ec05f00ba0fcc0a3405f81be017c02e824d12ca17641f980450539017e02f8321072a029402fc19100be05cc1f9873108f6158c1e5821b0b19017e0bb805d07e61bfc2218931085210d44ac820500ae11d402f8647083a105202fc47b0aae248c161805e82ef05dc2dd817703230fcc12e843a831f01c4039821507b905de02e8257014a05dc26a417380ae140202ec05d026201aa0b6c00b0725056e28088e082971df440c827d11d901761f9805d0d0a04c41b640f78bce0da41b585da814302843b1405780ae0fcc073805707e603dc21d84430296071412b85f3073e15020a5c3f300ae124c07b413188ea001a073c46b0876110c073813105b61c54271818f0a1904c60df82bd0ece12aa073c443037e10ec23585d70de210d42f782490932039c28c412592ca011208bc46302620c4207bc475000e015a073c1ab0426110c15e8191134d))) (q (q (ReplayFast.packedGroup 6 0x1ae004844307e602cc035843f085201ec004843f085211a41c9813b0c62091203dc46b08d211b42e285b10b8611dc2ac855f0d260d9418d83d5088a133a035c009087e10a422183f308d611a4218840507be163c03585c50e3a0e4c2de406b88d211b403585b50b92056c1c9817680d7112c228817303ea0824398405d801204ac0468648809f0c841c88156803b04ec4c1400980ba002400e846b08d211b403d8149009e18fc21e832f008d013e00e818c808f0d44331400988d605e40a4801d031a05e4023805d009e0074235846908720fcc2c7846d0c5a197c31f866f087a0b2c326865704e625c433182210c760d2c328808b02020e1c0d8800880bb017400e858f08d211b43d7827b06a21f1a02ec01d0b1e11a4236827705160d443d9404f803a163c027868d005a1552027c01d0b1e11ac234804f029e017421e86790e4e00b43aa404780d605e4023804f08d611a4236839502ee18a439581830d5a10f2035c01d0add013e00e846b089a112c23483f300d6061409a83ec808f0074023807f0b1e013c04082770ebe05fc39340818c8a05fc31f407f8e3e05fc3ac401d892e11b405a807f0102007431f86ef018a040a00ec01d08d211ac08b80c7010a02c405b40c788d211b40a340b788d6165a058c3f3013b105c2bb4085831e14d43828663013a031c364407f892e11b428b807e81030214040409d892e11b405182f0810b193437c849708da0bd4066811105e2049a040c6f9092e193417a80cd03e6049a00ec081003a02c4042879302f60172042c081003a11a40fe80570e16021424b80bb03e6003c17b8951019a19aa040c01d0c0e020423481fd00ae1c2c24b846d013a1cfc0888084813b11a40fe80570e1602dc042c0850d9d020624b8793044a015c08d839301e50076089846908d6125c236807b0292020421e80c50c7e007404e40c58dde11a40fe849708da031408880b70e7d044e234846b0226045e03d843c822701ec234846b08da05241918959028e10ec169834f0e5502c60e180b08207031406681f30d2d02c6049807108d2080437c80b1019a0bd40f9819881e7125c22782250236044c3c782d108d203ca062c46b08da0334063869102061aca042c497018e030c3358a2b05ed020623584690292020202ac20b0efd014603382b104820afa003c4dd010a001c0628096807f01542c74007800e080c2048051007e1702028c007040600fc204800708e2080c08b8193134e014409480bb135207d2028c193040605d40ce40078812001c02883c4800f1024003824f04b206420cec4090a261c520c9c409088506460fc848a818b001c1a64031840e00c202ac0c50486095c146827500aa1f7a0a7c14f09c601aa0c5c393095210fa039c07312ee097a0c3c0a90d6105b648283d111e1059613b858e82770a4420b40c585860312093c69d0d3e126205ac06d013900ee01d812904061aba04bc097016a0e5412840b5812e0cc42c780b50e8a0b5205ac0970662163c09380b512ba081402c80b912d102d604b832d12ba0e5405a40978c9e114c0b3809705ae0a54092412f89fa0eea093ca2b0d8504160dc85b903bd040e357803a81ff11bc3a840fd80ae11e205fc58f017e08fa073c42302c9036e28d831d0a1d02fe01681b90581026e433848310e102260ea8304810f10c4157408588120e8a02ac0c30fd50036031843e800f0e541c9808508d6001c204874f0dee003416e8481086e14c41ce867f037e1c1c0ed82030252136c14440078b46001c12a8054810b0214235850d091a021c0c9809107d1021e042846b091a021c04d81c5095e022204dc46b0a1a0e7c073818708720b8a044c393073e0b0412c8541072a00341a84087857a0ad40b640858886020e20485a2810310f438c406994361cbc0d74059943602fa02ac7430391014e04281270042121a018c0310339014622a8756807311c42b440298a76135c39782d0804f1334472400d88121bdc00682dd04661c52012c62b0156099a011c09b0b8d000645180010046202c01288850186270c43040258046202c000802710c2033c46884ad0bf6232452388d3005209a446781a901160e24012806d109100a6000804c804f008c40580011385008e02080d111a203344308509013601042e388c90ada008c39c82c080470bec46580230106009c25b8042804f0d7c11640258daa00a2000c0511092232c01c88a3119e0b1c01380790102002c1c3835705be147c4dd8619097e01542f5802500022334430835d1492225c08280da80a300e404788a3061a202a023c051058100e646788d300720e24451403991a6232c01c88491146233c01382ed00d2233c16480871016024c462819f1186022428f8619097e014c466822f008e0a9418d889706ae17a4442405380f2106c02988bb09be05e402c40878082021a034c8d700d22314049880b1146021e03880fe80d3233c164802700f206940f6851d08261124086830a8073232c4698087011e202c46788d3004e01a401c88c880d30b2419a40399146024446288cf004e00e40c888c2807300e404788cf00d203f40c584df025e0f0c0d340fd90160acc45d4087810e01a625d8361004e233c1648068810f023c40588cf0572021c4644089804e233c034c07905bd009e467802711a209cc4654027919e01e411c88cb0126) (ReplayFast.packedGroup 6 0xb6406380b901ae030c04a8575004a00144fe837e804b12540d580750d7a0092086c051092a07dc02d818d05d6013205bc52900a1020e04180851061022e05b809d0116043a05bc10d105a02dc41b40ab922e02ac420410f8162209a072c0e50fed043604f81651215031e0288205012e0d1c4af80c70217120c0f480d4818f0144102895f012e0d1c0f4805b818e016a084c3b30791040e00c8762804f014420680268203100c02840fd82fa014207dc40d00a103de48a891d014a20fa003c00700a1037603382c100ce037401440f583960c02079c21b100202bc3ff40d981b209fc0b288f111320d6447540e981d2204c0b288e681d302dc04f881481cf1f84439808f10d9039641c8359107d036606c88f481c3211c12e87f881bf037c45988b9011e200206fc0df02ca02c440240df8ffe027445b40db9112030c45640d991f60d6444d40c7824602c40ae40c580be0b52060c2630b1d02de135858e816309d42c740af84e6163a055c2710b1d029613d858e813f0a0c2c7409d851a163a047c27d0b1d023613c858e81170a042c7408584de163a041c2870b1d020619d858e80ff09b42c7407b8516163a03cc3310b1d01de132858e80a7081c0294073811e01ca024c20f009101ae02685b900e20302034c8ab090622d2032c30f007d0146028859c80c70fdc2c740618452164a02fc2ef0b25015e30b84250ba1014602885970406168409840558a1e164a028c0ab01fa15642a4853f00ae015402884910cb204fc030839900bd0146028858f00c2108c39240618b361234014805480a3015405580fd0ab2014436d83ee80a302ac07e85590a92015c02a80030a7e039c09f85a90b36164436e859300ca01440b780e50035017e07082a080bb1a9c2c940558156015c04e4053891a28c42c080f4809f0f6c1f08012808f092c14d858e801300242ea404580120532021c0090d3500de0048132806b002409c4029801224ca012c009042d0066004809e802f002424c40138012119a001c4e10b96048400b800300260df401282f90069000e00b8029003202bc00980a50e9a048403080ef004a259c0228002806b084401b4029814a019c05780ad02e200d400b80ef01d2004c1268069005100de0ff820b11c500a64b3837d023a00a40ff8173008d00d6009801706fa08444b480350c5602ac1338083074500d6036816a805307f410a4017814a037c009824d0a1e148c14b840b01d21a9c0fe8029073615e4278820a8027093433080530012093410680130be2143c05280350ba61d34156806d0a460c844aa85cb0b4a0bbc247826901d21a641b78a4902aa03ec05684f10432080406f814b028a0fcc30d80fd0ac2158c1e383cb0b2a036c03e821d03b20e3a009c5cb00ba138402a80a50d6a05240318009006e02943a68013056e01d41268043009e138402e81af08ae117400b843f043e088c0f74017840203da009c1e3014a004c00b801900aa138402e85cb00be01dc031c063001210fc1be80d90445018e06a80ef12cd017606f80370e9a10e420286c7086d015603680a4806f0174052806d00aa0be401b40558ae2079c2db4037814a00dc004824d00aa06ba029c5a1029100de052806d03ce0024052824d091a014c01b8601025a0652029c0630822118435f8253014a01b4126826912ca0714100805305322174066880680a7229444f87fd00a6229a031c05d001209340d785710576106c246892d02d2088c21f405d814a002402ac0ef0a19013e23285d3006a06ba023c62b0f21010e0f980bb05e606ba010c009125d007e115858e803b0cfc2c7400d847a163a005c1870a7100262368009092e02d2004c00d003a0024227843f003e0a8c005401f803e002421f8047089a112c03581fb003a0ad430f401f803a002421f800b80160df40318119008e01ac004846b0896114424b84690316089c30581f500a9003600e801f06ba0454004800c803f01fc027808100d6011c226844b03f60074004843f05ba10dc0048047087e10a403c83f300d609a400e836f003e1dac39e871f03420084259817900b9007e0048411003a045421f894100f204ac030804704d2007403d801f045e010a00fc01f004219e2021c2cd008612d41e782aa80f701ac023826900121dbc3a087230d0e06840108181096501e600e8115008e09a422686570cb60b34117807b0822066c2538079054e197a03dc06b008e113422581fb00f60072040ca43057901fe023844d089601ac0fd801d058a01ee30f8009087d01ae0238269003a0dbc0048497088610fc1f9840505b610a40b1813d032e017431f87270e2e1c7c2a687130e320b1c0cf81e103ba1acc38d810b0375017623584690ab610f2027c0090885011e023858f009e09ec14587ae809f011c2c7865f04e6195a00ec00900ba04ac035804f08d611a4227807b0eee1e2c1c887c70faa1b244f482c901461e7c168810f034618ac00e826680f711a42368393069d0176004807b04d201ac027846908da192432f86670c66198c02e82c9069e028c32683870c6e27a417281090ca20b8428e407b809e011e234846d008e163c234846d06a204da035c009088610fc235806b029205e416d807b0f96199c3bc87b50e92068413b82c7036d01ee086831b00121ebc3b5873d00ba0b240d0898280d7013c03584690b39)) (q (ReplayFast.packedGroup 6 0x3c00c80fd064215dc0548141001a0ba40444019800a1662000c0010049005e00085ae802b00040bb401380020112007c0010b2100260008608800b00140038596800b00042c88001003e0044054800f001212440bb810900c600341dd854306ce00142238304801f0c840718080801302a4008801f003600540718321062a023400080a9002603ec22180e3064200241cb8187062a15142b983d507ae127424f82c706f2005c11d83b9001e1d0c515885e802f06b41048151030e134c05483c9060e054c0e389eb03ea274405980d2802b02a4004839700c6003404089530a5614941b1836512460efc1ea83d70286030418380f5093d00160068305005a0c1a001c001001e0e4c12482cf148e00fa000c003000200bc2ca400180020054011800f061e016c06f801d070e001400c8021002e0af2010c2d9019a008200ec001002a008c007830f003a028c01f401d861e19a2002c00100460154002805d014601940074005800201540118387001e0c3c00285e30cd100160008023070e017c0f283fa8003007400880d7000201d4082816701b6009c02f80c5036a029c01b81f3000a032c01e811f000e0d6c03e4027870e009a000c10502ce0e1c000802785b200d2000c10501ae036c1c3805f018a06d419c80a7000a00f41c4802b083a0fec52482310ba607d40008026806b0dcc01d402f814a0e52004c02f00f20022017c0fb09dd002627780fb0012001c0a484ef004615dc2cb814100ee2302004c0090856166a005c11f066e002c329402d89220bfc17e812f03a5006e0eb80108003006c0004027806a0002011c0b90001007e06b8010801f0a74007401980fe0064058809d0fbd00663f2816510dd00460368000801f000402380b901160062000c0410022038405b800f003e0004008804101c202dc00780070a42016401140018022010407080070002043c0138249014e02dc0078393148e0a3a013c0410022038405b800f003d004605b8010802b00b42fd806a8023000406b810b0002003c020834d01ae00bc0088015039a0eb400f830900850046011800f004e004407440278002009c020834d001e00e40518a4700ba007c03780d8804f01041a6800f04b6007a008c041004e0ebc290828f001f0004026804b00e20044007815f017603240f5402f8002117406a807300920432013c0070002035c0858041069a000406b802705b21db402f804301ca0b9a013c61504ce01dc4784001805e02f426b800106ee0182000c001005e122426b80b701f2238a000c041009e00bc05e8015016e0584000848909ae03ec070802702da01841b88098805f00bc020804f01a201a4028807b019e0c7c04d407b805e013c0348051008203440bb8321023e0e3429c852700f615442c3407b80820c8408f838d0a6e248c2504069805e013c1ba8051808203442d78177012d013e02880c700460444027405183a20102027c8df02ca2042017c04101c200bc01681c0805f008c063804101aa03840888811050a027404f88e5005e2372020c0b5017d00f61f980f300f60594028403b81ee00ae0158835015e210a015c07b02ca2462002c005012203f200dc1db009d004e020808f069a004a00cc0830075004e07e8005808201fc04880050b72011a002c07f007a008c0208005011e024406d85b902ba02840348013046a259c056802901de03ac01582bd003210fc363814b070606f200cc0f101da0e0c34c40138082008c002809101b601fc2dc815d00d20284036801900260734123803d00350246047807f0082008c2dc80b90106292c01d408f808201fc04783948107020c055408f804602e42dc815d000e00a4221852105820244089403b9052243c0478906804b15d401d802480d30b3c1e08102806f0f0c01b405180d20142079c0f300a103fe07f8050810f021c0284005800a0aa2089c005038904460028500821f0624028410d8c6a0142085c56900a10266002809882131c0c02840f9800a056203ec00500f903c6002817481db00144d340e78ea60142072c00512c1038e4ad805081c30d2402840db85ae014206bc47100a103461a38050819f00142cf40c9800a084a063c0050421030e20380508173120c02840a5868a014204dc0050bc10216002858c8083014407d804108e2116c042834702ee0c842c880a50aa1021607c805080ff014403f840d000a0144042807f00461644174809b02ee0aa44ad83210606029629385390716165204dc051000a01fc01182a908b502361da8108810b01442b8807f80a20214439809b00fe21b405282950fc101fe028808510e6026c435807f10d902161f9886d01ce023404288710bf621aa036c00503f1010600281f9004500e60288005039e0054238815f03e218743b0401781da005a017c5c70a42014423f83c10031008e4568039005e206406880cd01c623e44338023003d00e6028802f103200e4020402f915a00bc47c80c9019e22242178866805f17ec03680db10ce00bc092406d80da10bc05180f0808322b402080cd01c6286c43340b58a5e014202ac1b90b72015204bc6050b110086070802101620392010c835105e0d643fa400580a200141028097016a0082002c0510c9e103400240b58216001202cc7dd02ca2192012c03d0c05001624a80c7016a01440fb810d092a01643b680970692) (ReplayFast.packedGroup 3 0x880010006035c07d80e30526110c04986610225000e0008007010a001406180e7002a03fc1908002800f00040038005010e039c00a80ff0642005c05483150846109c06e85de800f001400080e7002a00240058001000e039c2de400980020214073801501fe0c840618003002d00160068005002a00242df800b86ea002c042400d8002038400080fb053d000e08f8375071a00cc29b81b312461572000c0070032003c07e8087064200040068003002a02a402b8314800700640808443031a000a006c2070052019c00980528003006c007800d0032040401480310152025400081068037)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17639 : (runProg 6 (evenMask 217) (s17639,get4 s17639 0) p17639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h76 h78 h80 h84 h87 h90 h93 h99 h102 h104 h107 h120 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4133 u20 20) u29 29) u84 84) u93 93)
  have u67 := (R (R (R (R Z4134 u20 20) u29 29) u84 84) u93 93)
  have u5 := (R (R (R (R Z4135 u20 20) u29 29) u84 84) u93 93)
  have u69 := (R (R (R (R Z4136 u20 20) u29 29) u84 84) u93 93)
  have u12 := (R (R (R (R (R Z4754 u20 20) u29 29) u76 76) u84 84) u93 93)
  have u26 := (R (R (R (R (R Z5074 u20 20) u29 29) u84 84) u90 90) u93 93)
  have u43 := (R (R (R (R (R Z5106 u20 20) u29 29) u84 84) u93 93) u107 107)
  have u63 := (R (R (R (R (R Z5114 u20 20) u29 29) u84 84) u93 93) u127 127)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17639 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6788 u80 80) u104 104),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),Z2695,(R (R Z5525 u29 29) u93 93)⟩,⟨⟨(R u7 Z338 7),(R Z7200 u80 80),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1830,Z3107,(R Z6062 u28 28)⟩,⟨⟨(R u7 Z713 7),(R Z7764 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z2157 u58 58),Z3609,(R Z6328 u80 80)⟩,⟨Z1088,(R Z2451 u127 127),(R (R Z5068 u20 20) u84 84),(R Z6536 u28 28)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6847 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1637,(R Z2770 u118 118),Z5625⟩,⟨⟨(R u65 Z422 65),(R Z7407 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1871,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6136⟩,⟨(R Z782 u14 14),Z2242,Z3691,(R Z6376 u99 99)⟩,⟨(R u7 Z1135 7),(R u121 Z2541 121),(R (R Z5121 u20 20) u84 84),Z6592⟩⟩,⟨⟨⟨Z141,(R Z6876 u104 104),Z141,Z141⟩,(R u102 Z1739 102),(R (R u120 (R Z2929 u104 104) 120) u128 128),Z5976⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z7548 u99 99),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z3375,Z6204⟩,⟨(R u26 Z882 26),(R u12 Z2262 12),Z3780,Z6426⟩,⟨(R u120 Z1224 120),Z2589,(R (R Z5176 u20 20) u84 84),Z6664⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),(R Z7097 u28 28),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,(R u43 Z1767 43),(R u121 Z2961 121),(R Z6012 u104 104)⟩,⟨⟨(R u78 Z626 78),(R Z7737 u28 28),(R u78 Z626 78),(R u78 Z626 78)⟩,(R (R Z2053 u38 38) u56 56),Z3501,Z6260⟩,⟨(R (R Z967 u67 67) u84 84),(R Z2344 u110 110),Z3863,(R Z6476 u104 104)⟩,⟨Z1375,Z2648,(R (R Z5418 u29 29) u93 93),(R Z6743 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6802,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1553,(R u120 Z2703 120),(R (R Z5546 u29 29) u93 93)⟩,⟨⟨(R u7 Z342 7),(R (R Z7252 u28 28) u104 104),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1835,(R Z3120 u128 128),Z6080⟩,⟨⟨(R u7 Z720 7),(R Z7799 u99 99),(R u7 Z720 7),(R u7 Z720 7)⟩,Z2164,Z3619,(R Z6340 u80 80)⟩,⟨Z1105,Z2463,(R (R Z5095 u20 20) u84 84),(R (R Z6552 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6858 u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1658 u80 80) u128 128),Z2825,Z5772⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z7444 u28 28) u80 80),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,(R (R Z1895 u5 5) u38 38),Z3320,Z6162⟩,⟨(R u1 Z823 1),(R u43 (R u12 Z2246 12) 43),Z3710,(R Z6384 u104 104)⟩,⟨(R u7 Z1143 7),(R u121 Z2548 121),(R (R Z5133 u20 20) u84 84),Z6620⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6961 u28 28),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u102 Z1744 102),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z5986⟩,⟨⟨(R u12 Z553 12),(R Z7589 u28 28),(R u12 Z553 12),(R u12 Z553 12)⟩,(R u7 Z1986 7),Z3384,Z6218⟩,⟨(R (R Z912 u84 84) u90 90),Z2285,Z3803,Z6438⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z2611 u118 118),(R (R Z5188 u20 20) u84 84),(R Z6676 u104 104)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z7133 u28 28),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1818,(R u126 (R u121 Z2992 121) 126),Z6020⟩,⟨⟨(R u78 Z683 78),(R (R Z7743 u28 28) u104 104),(R u78 Z683 78),(R u78 Z683 78)⟩,(R u57 (R u43 Z2086 43) 57),Z3519,(R Z6276 u104 104)⟩,⟨(R Z1046 u5 5),(R u62 Z2351 62),Z3874,Z6500⟩,⟨Z1384,Z2661,(R (R Z5425 u29 29) u93 93),(R Z6754 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6839 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1601 u87 87) u93 93) u127 127),Z2719,(R (R Z5567 u29 29) u93 93)⟩,⟨⟨(R u71 Z363 71),(R Z7276 u99 99),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1858,(R u62 Z3191 62),Z6102⟩,⟨⟨(R u71 Z742 71),Z7813,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2183 u110 110),Z3644,Z6352⟩,⟨Z1114,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R (R Z5105 u20 20) u29 29) u84 84) u93 93),(R Z6560 u28 28)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6864 u99 99) u104 104),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z1692 65),(R u120 Z2852 120),Z5960⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z7452 u28 28) u80 80),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R u102 Z1902 102),Z3328,(R Z6176 u80 80)⟩,⟨(R u65 Z845 65),(R u43 (R u12 Z2251 12) 43),Z3716,Z6404⟩,⟨(R u7 Z1149 7),Z2570,(R (R Z5151 u20 20) u84 84),(R (R Z6636 u99 99) u104 104)⟩⟩,⟨⟨⟨Z247,Z7049,Z247,Z247⟩,(R u102 Z1751 102),(R u121 Z2953 121),Z5994⟩,⟨⟨(R u12 Z564 12),(R Z7593 u28 28),(R u12 Z564 12),(R u12 Z564 12)⟩,(R u7 Z1993 7),Z3390,Z6228⟩,⟨Z917,(R (R Z2292 u76 76) u107 107),Z3833,Z6452⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2623,(R (R Z5229 u29 29) u93 93),(R Z6684 u104 104)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7163 u104 104),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1822,(R u121 Z3048 121),Z6028⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),(R (R Z7751 u28 28) u99 99),(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,(R u121 Z2117 121),Z3547,(R Z6296 u80 80)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R u43 Z2402 43),Z3881,Z6512⟩,⟨Z1391,(R Z2665 u99 99),Z5468,Z6762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6843 u28 28) u104 104),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1614,Z2757,(R (R Z5577 u29 29) u93 93)⟩,⟨⟨(R u1 Z398 1),(R (R Z7355 u28 28) u99 99),(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1865 u99 99) u104 104),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z6120⟩,⟨⟨(R u71 Z749 71),(R Z7827 u99 99),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u43 Z2204 43),Z3661,(R Z6362 u28 28)⟩,⟨(R Z1126 u118 118),(R u57 Z2512 57),(R (R (R (R Z5110 u20 20) u29 29) u84 84) u93 93),(R Z6576 u99 99)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6869 u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u65 Z1704 65),(R u120 Z2911 120),Z5968⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z7481 u80 80) u104 104),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,(R u102 Z1957 102),Z3353,Z6192⟩,⟨(R u65 Z853 65),Z2256,Z3759,Z6416⟩,⟨(R Z1206 u56 56),Z2579,(R (R Z5168 u20 20) u84 84),(R Z6646 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u14 14) u38 38),(R Z7078 u80 80),(R (R (R Z271 u5 5) u14 14) u38 38),(R (R (R Z271 u5 5) u14 14) u38 38)⟩,(R u102 Z1755 102),(R u121 Z2957 121),(R Z6004 u99 99)⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u29 29),(R Z7648 u28 28),(R (R (R Z620 u5 5) u14 14) u29 29),(R (R (R Z620 u5 5) u14 14) u29 29)⟩,(R u71 Z2018 71),Z3470,Z6244⟩,⟨(R Z943 u3 3),Z2310,Z3859,(R Z6466 u99 99)⟩,⟨Z1358,Z2640,Z5270,Z6708⟩⟩,⟨⟨⟨Z334,(R Z7189 u80 80),Z334,Z334⟩,Z1826,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6046⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z7759 u28 28) u104 104),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,(R Z2131 u107 107),Z3564,(R (R Z6310 u28 28) u80 80)⟩,⟨Z1076,(R u63 (R u43 Z2420 43) 63),(R (R Z5060 u20 20) u84 84),Z6522⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z2674,(R (R Z5516 u29 29) u93 93),Z6777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z6789 u80 80),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u126 Z1541 126),(R u120 Z2697 120),(R (R Z5528 u29 29) u93 93)⟩,⟨⟨(R u7 Z339 7),Z7211,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1831,Z3117,Z6068⟩,⟨⟨(R u7 Z714 7),(R Z7765 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z2159 u58 58),Z3610,(R (R Z6332 u80 80) u104 104)⟩,⟨Z1095,(R (R Z2452 u107 107) u127 127),(R (R Z5071 u20 20) u84 84),(R (R Z6544 u28 28) u99 99)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6851 u104 104),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1643,(R u62 Z2777 62),Z5633⟩,⟨⟨(R u65 Z424 65),(R (R Z7413 u28 28) u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1888,Z3317,(R Z6144 u99 99)⟩,⟨Z811,(R u43 Z2243 43),Z3696,Z6378⟩,⟨(R u7 Z1137 7),(R u121 Z2542 121),(R (R Z5128 u20 20) u84 84),Z6596⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z6878,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,Z1740,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z5980⟩,⟨⟨(R u12 Z547 12),(R Z7568 u28 28),(R u12 Z547 12),(R u12 Z547 12)⟩,Z1977,Z3378,(R Z6208 u99 99)⟩,⟨(R u26 Z884 26),Z2279,Z3782,Z6428⟩,⟨(R u120 Z1228 120),Z2602,(R (R Z5178 u20 20) u84 84),Z6668⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z7128 u28 28),(R u102 Z289 102),(R u102 Z289 102)⟩,Z1768,(R u121 Z2962 121),Z6014⟩,⟨⟨(R u78 Z629 78),(R Z7738 u28 28),(R u78 Z629 78),(R u78 Z629 78)⟩,(R (R Z2054 u38 38) u56 56),Z3505,Z6264⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z2345 u110 110),Z3864,Z6484⟩,⟨Z1376,Z2652,(R (R Z5419 u29 29) u93 93),Z6744⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z6808 u28 28),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u63 Z1560 63),(R u120 Z2704 120),(R (R Z5559 u29 29) u93 93)⟩,⟨⟨(R u7 Z343 7),(R Z7253 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1836,(R Z3123 u128 128),(R Z6084 u104 104)⟩,⟨⟨(R u7 Z722 7),(R Z7801 u99 99),(R u7 Z722 7),(R u7 Z722 7)⟩,Z2166,Z3620,(R Z6342 u80 80)⟩,⟨Z1108,(R Z2475 u64 64),(R (R Z5100 u20 20) u84 84),(R Z6554 u28 28)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6859,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1659,(R u63 Z2836 63),Z5821⟩,⟨⟨(R u26 Z460 26),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u26 Z460 26),(R u26 Z460 26)⟩,(R Z1897 u5 5),Z3322,Z6164⟩,⟨(R u1 Z825 1),(R u43 Z2248 43),Z3712,Z6386⟩,⟨(R u7 Z1145 7),(R u121 Z2550 121),(R (R Z5136 u20 20) u84 84),Z6628⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z6997 u28 28),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,Z1746,(R u121 Z2949 121),Z5988⟩,⟨⟨(R u12 Z555 12),(R (R Z7590 u28 28) u99 99),(R u12 Z555 12),(R u12 Z555 12)⟩,(R u7 Z1987 7),Z3385,Z6220⟩,⟨(R Z913 u84 84),(R Z2289 u107 107),Z3820,Z6440⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z2612 u118 118),(R (R Z5208 u29 29) u93 93),(R Z6678 u104 104)⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z7147 u104 104),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1819,(R u126 (R u121 Z2996 121) 126),Z6022⟩,⟨⟨(R u78 Z684 78),(R (R Z7748 u28 28) u99 99),(R u78 Z684 78),(R u78 Z684 78)⟩,(R u57 Z2089 57),Z3521,Z6284⟩,⟨(R (R Z1047 u5 5) u29 29),(R u62 Z2354 62),Z3875,(R Z6506 u99 99)⟩,⟨Z1388,(R Z2662 u99 99),(R (R Z5426 u29 29) u93 93),(R Z6757 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6840 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1603 u87 87) u93 93) u127 127),Z2735,(R (R Z5568 u29 29) u93 93)⟩,⟨⟨(R u71 Z366 71),(R Z7285 u104 104),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1859,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z6104⟩,⟨⟨(R u71 Z745 71),(R (R Z7823 u99 99) u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z2185 u110 110),Z3645,Z6354⟩,⟨Z1116,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z5107 u20 20) u29 29) u84 84) u93 93),(R Z6562 u28 28)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6865 u99 99),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z1694 65),(R u120 Z2854 120),Z5962⟩,⟨⟨Z493,(R (R (R Z7469 u80 80) u99 99) u104 104),Z493,Z493⟩,(R u102 Z1903 102),Z3337,Z6178⟩,⟨(R u65 Z847 65),(R u43 (R u12 Z2252 12) 43),Z3722,Z6408⟩,⟨Z1182,Z2572,(R (R Z5152 u20 20) u84 84),(R Z6638 u99 99)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u14 14),Z7051,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,Z1752,(R u121 Z2954 121),Z5996⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z7594 u28 28),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,(R u7 Z1995 7),Z3433,Z6232⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z2293 u76 76) u107 107),Z3835,(R Z6456 u28 28)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2632,(R (R Z5233 u29 29) u93 93),(R Z6688 u104 104)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7165 u104 104),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1823,(R u121 Z3059 121),Z6036⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),(R (R Z7752 u28 28) u99 99),(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,(R u121 Z2119 121),Z3550,(R Z6300 u80 80)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R u63 Z2404 63),Z3882,(R Z6514 u104 104)⟩,⟨Z1392,Z2666,(R (R Z5513 u29 29) u93 93),(R Z6769 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6844 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2761,(R (R Z5579 u29 29) u93 93)⟩,⟨⟨(R u65 Z415 65),(R (R Z7357 u28 28) u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1866 u99 99) u104 104),(R u63 Z3231 63),Z6124⟩,⟨⟨(R u71 Z751 71),(R Z7828 u99 99),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u43 Z2207 43),Z3663,Z6366⟩,⟨(R Z1127 u118 118),(R u57 Z2518 57),(R (R (R (R Z5111 u20 20) u29 29) u84 84) u93 93),Z6580⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6872,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1712,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z5970 u80 80)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z7491 u28 28),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z3359,(R Z6194 u28 28)⟩,⟨(R u65 Z854 65),(R u12 Z2257 12),Z3762,Z6420⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z2581 u58 58),(R (R Z5170 u20 20) u84 84),(R Z6648 u99 99)⟩⟩,⟨⟨⟨(R (R Z273 u14 14) u38 38),(R Z7080 u80 80),(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,(R u102 Z1756 102),(R u121 Z2958 121),Z6006⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z7693 u28 28),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u71 Z2019 71),Z3471,Z6248⟩,⟨Z958,Z2332,Z3860,(R Z6468 u99 99)⟩,⟨Z1369,Z2643,Z5285,Z6712⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z7192 u28 28) u80 80),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1827,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6048⟩,⟨⟨Z705,(R (R Z7760 u28 28) u104 104),Z705,Z705⟩,Z2136,Z3566,(R (R Z6312 u28 28) u80 80)⟩,⟨Z1077,Z2431,(R (R Z5061 u20 20) u84 84),Z6524⟩,⟨(R (R Z1442 u84 84) u90 90),Z2680,(R (R Z5517 u29 29) u93 93),(R Z6779 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6791 u80 80),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u126 (R u78 Z1542 78) 126),(R u120 Z2698 120),(R (R Z5543 u29 29) u93 93)⟩,⟨⟨(R u7 Z340 7),(R Z7217 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1833,(R Z3118 u128 128),(R Z6076 u99 99)⟩,⟨⟨(R u7 Z716 7),(R Z7766 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z2160 u58 58),Z3613,(R Z6334 u80 80)⟩,⟨Z1103,(R (R Z2453 u107 107) u127 127),(R (R (R (R Z5088 u20 20) u29 29) u84 84) u93 93),(R Z6548 u28 28)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6854,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1655 u80 80) u128 128),(R u62 Z2781 62),Z5680⟩,⟨⟨(R u65 Z428 65),(R (R Z7424 u28 28) u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1893 u5 5) u38 38),Z3318,Z6148⟩,⟨(R u1 Z814 1),(R u43 Z2244 43),Z3707,Z6380⟩,⟨(R u7 Z1139 7),(R u121 Z2544 121),(R (R Z5131 u20 20) u84 84),Z6600⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z6879,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,Z1741,(R u57 Z2946 57),Z5982⟩,⟨⟨(R u12 Z548 12),(R Z7578 u28 28),(R u12 Z548 12),(R u12 Z548 12)⟩,(R u7 Z1981 7),Z3380,Z6212⟩,⟨Z909,Z2280,Z3786,(R Z6432 u104 104)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z2607 u118 118),(R (R Z5181 u20 20) u84 84),Z6672⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z7130 u28 28) u99 99),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,(R u43 Z1773 43),(R u121 Z2963 121),Z6016⟩,⟨⟨(R u78 Z632 78),(R Z7739 u28 28),(R u78 Z632 78),(R u78 Z632 78)⟩,(R Z2055 u56 56),Z3506,(R Z6268 u99 99)⟩,⟨Z1023,(R Z2346 u110 110),Z3866,Z6488⟩,⟨Z1378,Z2657,(R (R Z5423 u29 29) u93 93),Z6746⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z6813 u104 104),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z1574 u29 29),(R u120 Z2709 120),(R (R Z5562 u29 29) u93 93)⟩,⟨⟨(R u7 Z344 7),(R Z7256 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1837,(R u126 (R u121 Z3155 121) 126),Z6094⟩,⟨⟨(R u7 Z723 7),(R Z7808 u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,Z2171,Z3633,(R Z6344 u80 80)⟩,⟨Z1110,(R Z2477 u64 64),(R (R (R (R Z5102 u20 20) u29 29) u84 84) u93 93),(R Z6556 u28 28)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6861,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z1663 1),(R u63 Z2839 63),Z5954⟩,⟨⟨(R u78 Z473 78),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u78 Z473 78),(R u78 Z473 78)⟩,(R u102 Z1899 102),Z3325,Z6168⟩,⟨(R u65 Z840 65),(R u43 (R u12 Z2249 12) 43),Z3713,Z6392⟩,⟨(R u7 Z1146 7),(R u121 Z2551 121),(R (R Z5149 u20 20) u84 84),(R Z6632 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z7043 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,(R u102 Z1749 102),(R u121 Z2951 121),(R Z5990 u28 28)⟩,⟨⟨(R u12 Z557 12),(R Z7591 u28 28),(R u12 Z557 12),(R u12 Z557 12)⟩,(R u7 Z1990 7),Z3386,Z6224⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z2290 u76 76) u107 107),Z3823,Z6444⟩,⟨(R u121 Z1276 121),Z2613,Z5215,(R Z6680 u104 104)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z7153 u99 99) u104 104),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1820,(R u126 (R u121 Z2997 121) 126),Z6024⟩,⟨⟨(R u78 Z686 78),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u78 Z686 78),(R u78 Z686 78)⟩,(R u57 (R u43 Z2095 43) 57),Z3525,Z6292⟩,⟨(R (R Z1049 u5 5) u29 29),(R u62 Z2360 62),Z3876,(R Z6508 u99 99)⟩,⟨Z1389,(R Z2663 u99 99),(R (R Z5427 u29 29) u93 93),(R Z6759 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6841 u28 28) u99 99),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z2740 u61 61),(R (R Z5572 u29 29) u93 93)⟩,⟨⟨Z387,(R Z7294 u80 80),Z387,Z387⟩,Z1860,(R u126 Z3199 126),(R Z6112 u80 80)⟩,⟨⟨(R u71 Z746 71),(R (R Z7824 u99 99) u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z2187 u110 110),Z3649,Z6356⟩,⟨Z1119,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z5108 u20 20) u29 29) u84 84) u93 93),(R Z6568 u28 28)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6866 u99 99),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z1695 65),(R u120 Z2857 120),Z5964⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R (R Z7470 u80 80) u99 99),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,(R u102 Z1905 102),Z3351,Z6184⟩,⟨(R u65 Z849 65),Z2254,Z3756,(R Z6410 u28 28)⟩,⟨(R Z1203 u20 20),Z2573,(R (R Z5155 u20 20) u84 84),(R Z6642 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u14 14) u38 38),(R (R Z7072 u28 28) u80 80),(R (R (R Z269 u5 5) u14 14) u38 38),(R (R (R Z269 u5 5) u14 14) u38 38)⟩,Z1753,(R u121 Z2955 121),Z6000⟩,⟨⟨Z599,(R Z7595 u28 28),Z599,Z599⟩,(R u7 Z1996 7),Z3443,(R Z6236 u80 80)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z2294 u76 76),Z3854,Z6460⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z2634 u59 59),Z5248,Z6690⟩⟩,⟨⟨⟨(R u71 Z331 71),Z7175,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1824,Z3071,Z6040⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),(R (R Z7754 u28 28) u104 104),(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,(R u121 Z2126 121),Z3551,(R Z6304 u80 80)⟩,⟨(R (R Z1074 u69 69) u93 93),(R u63 (R u43 Z2407 43) 63),Z3883,(R Z6516 u104 104)⟩,⟨Z1393,Z2668,(R (R Z5514 u29 29) u93 93),(R Z6772 u99 99)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6845 u28 28),Z35,Z35⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2766 u118 118),(R (R Z5582 u29 29) u93 93)⟩,⟨⟨(R u65 Z418 65),(R Z7358 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1867 u99 99) u104 104),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z6130 u28 28)⟩,⟨⟨(R Z754 u80 80),(R Z7843 u104 104),(R Z754 u80 80),(R Z754 u80 80)⟩,(R (R u43 Z2210 43) u59 59),Z3689,Z6368⟩,⟨(R Z1128 u118 118),(R u121 Z2535 121),(R (R (R (R Z5113 u20 20) u29 29) u84 84) u93 93),(R Z6584 u104 104)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6874 u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1726,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z5972 u80 80)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z7517 u104 104),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z3372,(R Z6196 u28 28)⟩,⟨(R u65 Z856 65),(R u12 Z2258 12),Z3763,(R Z6422 u99 99)⟩,⟨Z1222,(R Z2582 u58 58),(R (R Z5172 u20 20) u84 84),(R Z6652 u99 99)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z7085 u28 28),(R u102 Z286 102),(R u102 Z286 102)⟩,(R u102 Z1757 102),(R u121 Z2959 121),Z6008⟩,⟨⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R Z7733 u28 28),(R (R (R Z623 u5 5) u14 14) u29 29),(R (R (R Z623 u5 5) u14 14) u29 29)⟩,(R u71 Z2023 71),Z3473,Z6252⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z2336,Z3861,Z6472⟩,⟨Z1372,Z2644,Z5293,(R Z6738 u28 28)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z7197 u80 80) u104 104),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1828,(R (R (R Z3097 u28 28) u58 58) u64 64),Z6052⟩,⟨⟨(R u7 Z707 7),(R (R Z7761 u28 28) u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2141,Z3568,(R Z6316 u80 80)⟩,⟨Z1079,(R (R Z2448 u107 107) u127 127),(R (R Z5063 u20 20) u84 84),Z6532⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R u120 Z2693 120),(R (R Z5522 u29 29) u93 93),(R (R Z6783 u28 28) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6796 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u126 (R u78 Z1546 78) 126),Z2700,(R (R Z5545 u29 29) u93 93)⟩,⟨⟨(R u7 Z341 7),(R Z7248 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1834,(R Z3119 u128 128),Z6078⟩,⟨⟨(R u7 Z719 7),(R (R Z7798 u99 99) u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z2162 u58 58),Z3618,(R Z6336 u80 80)⟩,⟨Z1104,Z2454,(R (R Z5092 u20 20) u84 84),(R (R Z6550 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6856 u99 99),(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z1656 u80 80) u128 128),(R u62 Z2790 62),Z5761⟩,⟨⟨Z440,(R (R Z7434 u28 28) u80 80),Z440,Z440⟩,(R (R Z1894 u5 5) u38 38),Z3319,(R Z6152 u104 104)⟩,⟨(R u1 Z817 1),(R u43 Z2245 43),Z3708,(R Z6382 u104 104)⟩,⟨(R u7 Z1141 7),(R u121 Z2547 121),(R (R Z5132 u20 20) u84 84),(R Z6612 u104 104)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z6881,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u102 Z1743 102),(R u57 Z2947 57),Z5984⟩,⟨⟨(R u12 Z551 12),(R Z7588 u28 28),(R u12 Z551 12),(R u12 Z551 12)⟩,(R u7 Z1984 7),Z3382,(R Z6216 u104 104)⟩,⟨(R (R Z911 u84 84) u90 90),Z2282,Z3789,Z6436⟩,⟨Z1235,(R Z2608 u118 118),(R (R Z5185 u20 20) u84 84),(R Z6674 u104 104)⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R (R Z7132 u28 28) u104 104),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,(R Z1788 u3 3),(R u121 Z2964 121),Z6018⟩,⟨⟨(R (R Z651 u69 69) u93 93),(R (R Z7741 u28 28) u99 99),(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z2083,Z3517,Z6272⟩,⟨(R (R Z1044 u5 5) u29 29),Z2347,Z3868,Z6492⟩,⟨Z1381,(R Z2660 u99 99),(R (R Z5424 u29 29) u93 93),Z6750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6816,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1585,(R Z2716 u84 84),(R (R Z5566 u29 29) u93 93)⟩,⟨⟨(R u71 Z361 71),(R (R Z7273 u99 99) u104 104),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1838,(R u126 (R u121 Z3156 121) 126),Z6100⟩,⟨⟨(R u7 Z725 7),(R Z7810 u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,Z2177,Z3642,(R Z6348 u80 80)⟩,⟨Z1113,(R Z2479 u64 64),(R (R (R (R Z5103 u20 20) u29 29) u84 84) u93 93),(R Z6558 u28 28)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6863 u99 99),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u1 Z1672 1),(R Z2848 u56 56),Z5956⟩,⟨⟨(R u78 Z484 78),(R (R Z7449 u28 28) u80 80),(R u78 Z484 78),(R u78 Z484 78)⟩,(R u102 Z1900 102),Z3326,Z6172⟩,⟨(R u65 Z843 65),(R u43 Z2250 43),Z3715,Z6400⟩,⟨(R u7 Z1148 7),Z2560,(R (R Z5150 u20 20) u84 84),(R (R Z6634 u99 99) u104 104)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z7048 u104 104),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u102 Z1750 102),(R u121 Z2952 121),(R Z5992 u28 28)⟩,⟨⟨(R u12 Z559 12),(R (R Z7592 u28 28) u104 104),(R u12 Z559 12),(R u12 Z559 12)⟩,(R u7 Z1992 7),Z3388,Z6226⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z2291 u76 76) u107 107),Z3830,Z6448⟩,⟨(R u121 Z1277 121),Z2619,(R (R Z5222 u29 29) u93 93),(R Z6682 u104 104)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7156 u99 99),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1821,(R u121 Z3046 121),Z6026⟩,⟨⟨(R u78 Z695 78),(R (R Z7750 u28 28) u99 99),(R u78 Z695 78),(R u78 Z695 78)⟩,(R u121 Z2115 121),Z3545,(R Z6294 u80 80)⟩,⟨Z1056,Z2401,Z3880,Z6510⟩,⟨Z1390,(R Z2664 u99 99),(R (R Z5429 u29 29) u93 93),Z6760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6842 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1606,(R Z2744 u61 61),(R (R Z5573 u29 29) u93 93)⟩,⟨⟨(R u1 Z392 1),(R Z7322 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1864,(R u126 Z3206 126),Z6114⟩,⟨⟨(R u71 Z748 71),(R (R Z7825 u99 99) u104 104),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2188 u110 110),Z3651,Z6358⟩,⟨(R Z1124 u118 118),(R u57 Z2509 57),(R (R (R (R Z5109 u20 20) u29 29) u84 84) u93 93),Z6572⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6867 u99 99),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u65 Z1703 65),(R (R Z2877 u87 87) u127 127),Z5966⟩,⟨⟨Z531,(R (R Z7472 u80 80) u99 99),Z531,Z531⟩,(R Z1923 u69 69),Z3352,Z6188⟩,⟨(R u65 Z851 65),(R u12 Z2255 12),Z3758,(R Z6412 u28 28)⟩,⟨(R (R Z1205 u20 20) u56 56),Z2576,(R (R Z5165 u20 20) u84 84),(R Z6644 u99 99)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z7077 u80 80) u104 104),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,Z1754,(R u121 Z2956 121),(R Z6002 u99 99)⟩,⟨⟨Z612,(R Z7596 u28 28),Z612,Z612⟩,(R u7 Z1997 7),Z3469,Z6240⟩,⟨(R (R Z942 u3 3) u20 20),Z2295,Z3858,Z6464⟩,⟨Z1341,(R Z2635 u59 59),Z5269,Z6704⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R Z7188 u80 80),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,Z1825,(R (R (R Z3092 u58 58) u59 59) u64 64),(R Z6044 u80 80)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z7755 u28 28),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,(R u121 Z2128 121),Z3563,(R Z6308 u80 80)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),(R u63 (R u43 Z2413 43) 63),(R (R (R (R Z5059 u20 20) u29 29) u84 84) u93 93),Z6518⟩,⟨Z1427,Z2669,(R (R Z5515 u29 29) u93 93),(R Z6774 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6846 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1634,(R Z2767 u118 118),Z5591⟩,⟨⟨(R u65 Z421 65),(R (R Z7401 u28 28) u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1869 u99 99) u104 104),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z6132 u28 28)⟩,⟨⟨(R u12 Z777 12),(R Z7844 u104 104),(R u12 Z777 12),(R u12 Z777 12)⟩,(R (R u43 Z2212 43) u59 59),Z3690,(R Z6374 u99 99)⟩,⟨(R u7 Z1132 7),(R u121 Z2538 121),(R (R Z5117 u20 20) u84 84),Z6586⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6875 u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1734 u38 38),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z5974⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z7527 u28 28),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3373,Z6200⟩,⟨Z864,(R u12 Z2260 12),Z3776,(R Z6424 u99 99)⟩,⟨(R u120 Z1223 120),(R Z2584 u58 58),(R (R Z5173 u20 20) u84 84),(R Z6656 u104 104)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z7093,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1762,(R u121 Z2960 121),(R Z6010 u104 104)⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R (R Z7734 u28 28) u99 99),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,(R Z2052 u38 38),Z3498,(R Z6256 u28 28)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z2342 u110 110),Z3862,(R Z6474 u104 104)⟩,⟨Z1373,Z2646,Z5294,(R Z6741 u99 99)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7198 u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1829,Z3105,Z6056⟩,⟨⟨(R u7 Z710 7),(R Z7763 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2143,Z3570,(R (R Z6324 u80 80) u99 99)⟩,⟨Z1082,(R (R Z2450 u107 107) u127 127),(R (R Z5066 u20 20) u84 84),(R Z6534 u28 28)⟩,⟨(R (R Z1445 u76 76) u84 84),Z2694,(R (R Z5524 u29 29) u93 93),(R (R Z6786 u80 80) u99 99)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17639 ok17639)
