import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1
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
private def s26508 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119852807749656) (lf 90117) (lf 90117)) (node (lf 2886000675) (lf 1080976068271767616) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 972859989864153110) (lf 58829979623499) (lf 58829979623499)) (lf 3244303)) (node (node (lf 106507) (lf 1035913683047809052) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 8634103163766457532500) (lf 58827831877675) (lf 58827831877675)) (node (lf 696403) (lf 7453376409769309945894) (lf 696403) (lf 696403)) (lf 100064618266648)) (node (node (lf 7674638256168252833928) (lf 900818886352961588) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550840499) (lf 999892584891760648) (lf 12550840499) (lf 12550840499)) (lf 122610177917086) (lf 100064618348598)) (node (node (lf 87421711769747) (lf 9150485880549023481910) (lf 87421711769747) (lf 87421711769747)) (node (lf 1859779) (lf 122058139861004) (lf 1859779) (lf 1859779)) (lf 15772434634) (lf 1117009263874179079))) (node (node (node (lf 1597573) (lf 1035940071326973976) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 1117019159478976576) (lf 55528894275589) (lf 55528894275589)) (node (lf 8634058123378647646346) (lf 7674737332057157451802) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3211553)) (node (node (lf 112711552868493) (lf 8634103132980131954716) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695816810634) (lf 9150639022727563657306) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 5906276372) (lf 936849889374634032) (lf 5906276372) (lf 5906276372)) (lf 128652189450264)) (node (node (lf 7748434236364146507923) (lf 7822338320538517733428) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101167217918116) (lf 122054918340616) (lf 101167217918116) (lf 101167217918116)) (lf 15504023779) (lf 918836583665713163)) (node (node (lf 18143888236557) (lf 8855473083357955145782) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295834757) (lf 7453178241490100633620) (lf 14295834757) (lf 14295834757)) (lf 62129386946608) (lf 1080990363735162982))) (node (node (node (lf 1409392645) (lf 1080989262411497496) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 9150566955237920948296) (lf 125905692565637) (lf 125905692565637)) (node (lf 663631) (lf 936849888300892192) (lf 663631) (lf 663631)) (lf 3326257)) (node (node (lf 1695889) (lf 9150422824656682041388) (lf 1695889) (lf 1695889)) (node (lf 96768634470564) (lf 5534689829625983565832) (lf 96768634470564) (lf 96768634470564)) (node (lf 729161) (lf 122060287705176) (lf 729161) (lf 729161)) (lf 981870486713761803)) (node (node (lf 810733704834072708) (lf 8486529193584326639668) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1107986125593821334) (lf 6051207673089068548108) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15369781412) (lf 116557292929088)) (node (node (lf 1302559) (lf 8412616119798322495546) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 999907978860085268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577781943) (lf 1053928081825431576))) (node (node (node (lf 319495) (lf 6863008536317934354460) (lf 319495) (lf 319495)) (node (lf 12416508069) (lf 8855419052257054507084) (lf 12416508069) (lf 12416508069)) (node (lf 5436416017) (lf 828759099465662500) (lf 5436416017) (lf 5436416017)) (lf 3211625)) (node (node (lf 2214731785) (lf 9150638997438796218412) (lf 2214731785) (lf 2214731785)) (node (lf 132503030849709) (lf 7305631303900850290696) (lf 132503030849709) (lf 132503030849709)) (lf 136354006204616) (lf 1116987274916986924)) (node (node (lf 18143619768341) (lf 8855274924974350483510) (lf 18143619768341) (lf 18143619768341)) (node (lf 102816283967642) (lf 999887087601975308) (lf 102816283967642) (lf 102816283967642)) (lf 57731273498697) (lf 918844284206678088)) (node (node (lf 4362346527) (lf 8855464078357723643962) (lf 4362346527) (lf 4362346527)) (node (lf 48933703852041) (lf 999890386807996438) (lf 48933703852041) (lf 48933703852041)) (lf 3227907) (lf 100059853537304)))) (node (node (node (node (lf 548871) (lf 131948912050200) (lf 548871) (lf 548871)) (node (lf 15235063971) (lf 1053958868151468096) (lf 15235063971) (lf 15235063971)) (node (lf 113813212455107) (lf 828750302701420570) (lf 113813212455107) (lf 113813212455107)) (lf 3195157)) (node (node (lf 1155211) (lf 8412616103305648078876) (lf 1155211) (lf 1155211)) (node (lf 10994736881380117200906) (lf 8855473099850629562452) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 679955) (lf 999917875672842278) (lf 679955) (lf 679955)) (lf 9060220952)) (node (node (lf 1812127763) (lf 1026919677798383668) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 122058139828232) (lf 12282388643) (lf 12282388643)) (lf 122610177917086) (lf 981884783385329718)) (node (node (lf 120407060603027) (lf 9150503894947532996662) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 999917873928011788) (lf 14161633475) (lf 14161633475)) (lf 7584178279) (lf 1080983764853276683))) (node (node (node (lf 1597575) (lf 1026937269984591896) (lf 1597575) (lf 1597575)) (node (lf 15369281699) (lf 7822338331533634011208) (lf 15369281699) (lf 15369281699)) (node (lf 5369339978) (lf 936833391868379162) (lf 5369339978) (lf 5369339978)) (lf 3162407)) (node (node (lf 6346382602072256233604) (lf 9150666010240467468316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 8855491123045232099428) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564368533) (lf 999917876343930928) (lf 14564368533) (lf 14564368533)) (lf 774704900767711243)) (node (node (lf 46731190542357) (lf 9150503893848021368884) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 6051198665889813790732) (lf 1499191) (lf 1499191)) (lf 15772475619) (lf 1035930175722176523)) (node (node (lf 17594132414476) (lf 9150666024534118629430) (lf 17594132414476) (lf 17594132414476)) (node (lf 15369609349) (lf 828750302298767380) (lf 15369609349) (lf 15369609349)) (lf 811059) (lf 1117019160754192486))) (node (node (node (lf 10000343173) (lf 1080992560946429976) (lf 10000343173) (lf 10000343173)) (node (lf 1324114368157466630) (lf 9150611991234194735176) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14027448523) (lf 7674737335355692335136) (lf 14027448523) (lf 14027448523)) (lf 3211591)) (node (node (lf 1302663) (lf 1116987273641459756) (lf 1302663) (lf 1302663)) (node (lf 96768634421388) (lf 7969660047360073564168) (lf 96768634421388) (lf 96768634421388)) (node (lf 5973385289) (lf 999913479773749318) (lf 5973385289) (lf 5973385289)) (lf 1053928081825431563)) (node (node (lf 7822230220957683957892) (lf 8855473082258443518004) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 7674521151578461880332) (lf 16711622837) (lf 16711622837)) (lf 57731273252903) (lf 125353654517824)) (node (node (lf 2080595991) (lf 8855355991966666555450) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 5903651740395191353366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 991336) (lf 981879282806915096))) (node (node (node (lf 1368199) (lf 8043600157037493141532) (lf 1368199) (lf 1368199)) (node (lf 12416508041) (lf 9150611993433217990732) (lf 12416508041) (lf 12416508041)) (node (lf 132505178595529) (lf 101166076461092) (lf 132505178595529) (lf 132505178595529)) (lf 3162479)) (node (node (lf 5436088337) (lf 7822239241346715402292) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833297) (lf 720650714149552136) (lf 132503030833297) (lf 132503030833297)) (lf 6107578394) (lf 98960341893131)) (node (node (lf 48930482233367) (lf 954863182198341686) (lf 48930482233367) (lf 48930482233367)) (node (lf 532511) (lf 828753600296828940) (lf 532511) (lf 532511)) (lf 66528037642341) (lf 1053952273028038728)) (node (node (lf 2214830097) (lf 9150639005135377612858) (lf 2214830097) (lf 2214830097)) (node (lf 14564270279) (lf 891813891356016662) (lf 14564270279) (lf 14564270279)) (lf 3211529) (lf 1026920777309929496)))) (node (node (node (node (lf 286739) (lf 981894675969933336) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 1053962166686400576) (lf 12013887651) (lf 12013887651)) (node (lf 129206375243971) (lf 7305658335394219212826) (lf 129206375243971) (lf 129206375243971)) (lf 3277079)) (node (node (lf 1155085) (lf 8412670146501176623132) (lf 1155085) (lf 1155085)) (node (lf 102815948431523) (lf 9150666041026793046100) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698569923) (lf 7969786166841337839658) (lf 14698569923) (lf 14698569923)) (lf 109960491499544)) (node (node (lf 10403094675) (lf 1116991671687970868) (lf 10403094675) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 999907978054778888) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 655392) (lf 1035927979182309430)) (node (node (lf 120409073901723) (lf 9150539923744552026166) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369576643) (lf 828744804740546580) (lf 15369576643) (lf 15369576643)) (lf 876647) (lf 1117012562409111563))) (node (node (node (lf 1335443) (lf 1117009263874179096) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 9150503904843137646664) (lf 12148121765) (lf 12148121765)) (node (lf 14027432139) (lf 7305658338692754096160) (lf 14027432139) (lf 14027432139)) (lf 3162411)) (node (node (lf 7527046286980775231620) (lf 9150395803058917769260) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26391299309604) (lf 9150666050922397696102) (lf 26391299309604) (lf 26391299309604)) (node (lf 5906251846) (lf 122059079745606) (lf 5906251846) (lf 5906251846)) (lf 837755296490422283)) (node (node (lf 83418980732527781374738436) (lf 8634031088580233429044) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 828743704692031500) (lf 101717107859607) (lf 101717107859607)) (lf 15772442787) (lf 1080966172666970123)) (node (node (lf 88521223397517) (lf 981886979388473402) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026932878649868420) (lf 999887088138846228) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 2023635) (lf 1117021359509012586))) (node (node (node (lf 11074117765) (lf 6715425576528734748700) (lf 11074117765) (lf 11074117765)) (node (lf 15503515811) (lf 8855491107652069310536) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 936836690403262496) (lf 14966972619) (lf 14966972619)) (lf 3162443)) (node (node (lf 1695903) (lf 8486457131592242069548) (lf 1695903) (lf 1695903)) (node (lf 96768768688294) (lf 828744803935240200) (lf 96768768688294) (lf 96768768688294)) (node (lf 8120901705) (lf 122059079090246) (lf 8120901705) (lf 8120901705)) (lf 1116978478823964700)) (node (node (lf 3691192343) (lf 9150666023434607001652) (lf 3691192343) (lf 3691192343)) (node (lf 3959775259) (lf 828747003226963980) (lf 3959775259) (lf 3959775259)) (lf 135255434215622) (lf 128649974513675)) (node (node (lf 10805829783) (lf 8855392020763685584954) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 828750302432985110) (lf 1646665) (lf 1646665)) (lf 16712130745) (lf 98960341893144))) (node (node (node (lf 9739988966106397196292) (lf 8043618171436002656284) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589961) (lf 9150639015030982262860) (lf 12416589961) (lf 12416589961)) (node (lf 132505178546321) (lf 828759099599880230) (lf 132505178546321) (lf 132505178546321)) (lf 3342703)) (node (node (lf 11879456909) (lf 8633895980591412068404) (lf 11879456909) (lf 11879456909)) (node (lf 3691421747) (lf 6272640657369000624136) (lf 3691421747) (lf 3691421747)) (lf 122610245001371) (lf 954862086109429812)) (node (node (lf 48929945329673) (lf 1080963973643763766) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362477601) (lf 7453250294686092181516) (lf 4362477601) (lf 4362477601)) (lf 13282160193960349040712) (lf 1035940071326973963)) (node (node (lf 88521290514576) (lf 981894675969933376) (lf 88521290514576) (lf 88521290514576)) (node (lf 119310502125705) (lf 101165136936982) (lf 119310502125705) (lf 119310502125705)) (lf 3326217) (lf 102258876825624)))) (node (node (node (node (lf 1106053) (lf 1080973869248479256) (lf 1106053) (lf 1106053)) (node (lf 55528357404707) (lf 1080989262411497536) (lf 55528357404707) (lf 55528357404707)) (node (lf 129207314768067) (lf 936849887898239002) (lf 129207314768067) (lf 129207314768067)) (lf 3244315)) (node (node (lf 81000833945388945089052676) (lf 9150539909450900865052) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167055019) (lf 8634112174264247173210) (lf 129205167055019) (lf 129205167055019)) (node (lf 5906276434) (lf 101166479114282) (lf 5906276434) (lf 5906276434)) (lf 125353654517784)) (node (node (lf 12013723795) (lf 8412616116499787612212) (lf 12013723795) (lf 12013723795)) (node (lf 29140413874196) (lf 999913475612999688) (lf 29140413874196) (lf 29140413874196)) (lf 6913040483) (lf 1116992772475125814)) (node (node (lf 8043618171440365453450) (lf 8486529194683838267446) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14295867593) (lf 6125012668180596998164) (lf 14295867593) (lf 14295867593)) (lf 7584161873) (lf 1117018059967332363))) (node (node (node (lf 1089541) (lf 1080983764853276696) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 9150539933640156676168) (lf 15369412773) (lf 15369412773)) (node (lf 114362968260748) (lf 7674638256163890004000) (lf 114362968260748) (lf 114362968260748)) (lf 3178801)) (node (node (lf 1187979) (lf 8043600165833586163756) (lf 1187979) (lf 1187979)) (node (lf 97318390292645) (lf 6051162634893771505672) (lf 97318390292645) (lf 97318390292645)) (node (lf 729173) (lf 122059348181066) (lf 729173) (lf 729173)) (lf 900805696441352220)) (node (node (lf 99516339626117) (lf 8486484157588052852788) (lf 99516339626117) (lf 99516339626117)) (node (lf 1107986675685277862) (lf 7969660049559096819724) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 57181383442468) (lf 1116994971498381370)) (node (node (lf 87971467575444) (lf 1080966172667019322) (lf 87971467575444) (lf 87971467575444)) (node (lf 1630279) (lf 936849887495585812) (lf 1630279) (lf 1630279)) (lf 1728691) (lf 819740897712504856))) (node (node (node (lf 1351813) (lf 8486313007608072929308) (lf 1351813) (lf 1351813)) (node (lf 127005875298467) (lf 8486457149184428113996) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436448841) (lf 828753601907441700) (lf 5436448841) (lf 5436448841)) (lf 3178833)) (node (node (lf 1140957193) (lf 9150566939844758159404) (lf 1140957193) (lf 1140957193)) (node (lf 1369129474381414416) (lf 999881589775319048) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 136354006204616) (lf 972891875701358672) (lf 136354006204616) (lf 136354006204616)) (lf 1035922479140667403)) (node (node (lf 86871553228934) (lf 7822257256844736544822) (lf 86871553228934) (lf 86871553228934)) (node (lf 12550815914) (lf 6272613637970259607564) (lf 12550815914) (lf 12550815914)) (lf 135255433986214) (lf 136347495432199)) (node (node (lf 14966579351) (lf 8855419042361449857082) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745223) (lf 720658410730946582) (lf 57730333745223) (lf 57730333745223)) (lf 2040049) (lf 1053941275965161496))) (node (node (node (lf 13490004101) (lf 9150422815860589019164) (lf 13490004101) (lf 13490004101)) (node (lf 101166211170440) (lf 8634058127770183745620) (lf 101166211170440) (lf 101166211170440)) (node (lf 1080978823360118928) (lf 936849888703545382) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 85770966892568)) (node (node (lf 14026940553) (lf 8043618184630142189620) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 747672311913824264) (lf 3959873587) (lf 3959873587)) (lf 122060489179290) (lf 1116991672695062580)) (node (node (lf 50031738740763) (lf 8412616117599299239990) (lf 50031738740763) (lf 50031738740763)) (node (lf 6644359235) (lf 7969786150348663422988) (lf 6644359235) (lf 6644359235)) (lf 7181459531) (lf 1117004866834595916)) (node (node (lf 10805821584) (lf 1080973869248479296) (lf 10805821584) (lf 10805821584)) (node (lf 119311039013001) (lf 7674755344256643710998) (lf 119311039013001) (lf 119311039013001)) (lf 3260685) (lf 1116994970222805016))))) (node (node (node (node (node (lf 155653) (lf 125351036977176) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1117004865827602496) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 122055857864726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3260687)) (node (node (lf 221195) (lf 1053928081825726492) (lf 221195) (lf 221195)) (node (lf 10994520700901422022666) (lf 8855464092651374805076) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6107603027) (lf 7674737338654227218470) (lf 6107603027) (lf 6107603027)) (lf 100064886702104)) (node (node (lf 1204243) (lf 918833285130879028) (lf 1204243) (lf 1204243)) (node (lf 12148170915) (lf 891813890416492552) (lf 12148170915) (lf 12148170915)) (lf 14967062686) (lf 100064886784054)) (node (node (lf 102815008792731) (lf 7822338321638029361206) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624729795) (lf 101164465848332) (lf 13624729795) (lf 13624729795)) (lf 15772434602) (lf 1117009264881107028))) (node (node (node (lf 1138823) (lf 1080976068271767576) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 1080992560946430016) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8634058124478159274122) (lf 999907979262738458) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3244321)) (node (node (lf 95118293049477) (lf 9150611967044938924060) (lf 95118293049477) (lf 95118293049477)) (node (lf 8633913990596238000266) (lf 9150666044325327929434) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14564368595) (lf 972878686393663536) (lf 14564368595) (lf 14564368595)) (lf 136348502523928)) (node (node (lf 1220629) (lf 8043699249423435006004) (lf 1220629) (lf 1220629)) (node (lf 101167217918100) (lf 5534689831825006821388) (lf 101167217918100) (lf 101167217918100)) (lf 15772459235) (lf 954865384912748602)) (node (node (lf 15944730714125) (lf 9150620988537844842550) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369576581) (lf 7969687075554907602964) (lf 15369576581) (lf 15369576581)) (lf 16174948529) (lf 1117019159478976519))) (node (node (node (lf 2483134469) (lf 1117018059967332376) (lf 2483134469) (lf 2483134469)) (node (lf 125906229436549) (lf 8486529204579442917448) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302214727) (lf 972878685319921696) (lf 5302214727) (lf 5302214727)) (lf 3309887)) (node (node (lf 1302667) (lf 954857684640202796) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 5682263782215928414216) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 991321) (lf 118759604682840) (lf 991321) (lf 991321)) (lf 1026906486276390940)) (node (node (lf 954848892909928580) (lf 8634103146174271488052) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416639157) (lf 6272568601973985820684) (lf 12416639157) (lf 12416639157)) (lf 1892455) (lf 116557561364544)) (node (node (lf 2214846491) (lf 8633977048683239768122) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 999913476418306068) (lf 127007083520195) (lf 127007083520195)) (lf 136356019617974) (lf 1080949679992307736))) (node (node (node (lf 581639) (lf 819740898383806492) (lf 581639) (lf 581639)) (node (lf 11208532105) (lf 9150566957436944203852) (lf 11208532105) (lf 11208532105)) (node (lf 101553901283135817486237712) (lf 7305703376888051138596) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3228009)) (node (node (lf 3288473609) (lf 9150666019036560490540) (lf 3288473609) (lf 3288473609)) (node (lf 16174686383) (lf 7674566185375712411656) (lf 16174686383) (lf 16174686383)) (lf 1794139) (lf 819754097556504628)) (node (node (lf 13745439023113) (lf 9150422830154240180278) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362559543) (lf 828752500785184780) (lf 4362559543) (lf 4362559543)) (lf 66528037642343) (lf 954873081225707592)) (node (node (lf 35736342732825) (lf 9150611983537613340730) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729796874249) (lf 747680008495218710) (lf 57729796874249) (lf 57729796874249)) (lf 3252619) (lf 900819985864507416)))) (node (node (node (node (lf 155659) (lf 136347495432216) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 1080980466318344256) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 7305631313796454940698) (lf 120410416455883) (lf 120410416455883)) (lf 3227925)) (node (node (lf 1269899) (lf 8855337961075482624028) (lf 1269899) (lf 1269899)) (node (lf 96218878664867) (lf 9150621005030519259220) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698586323) (lf 122056931606566) (lf 14698586323) (lf 14698586323)) (lf 4295163915)) (node (node (lf 3422740499) (lf 1035926877187342388) (lf 3422740499) (lf 3422740499)) (node (lf 12282388627) (lf 101164197412872) (lf 12282388627) (lf 12282388627)) (lf 5973352481) (lf 981884780365135883)) (node (node (lf 120409073885339) (lf 8486457137089800208438) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235375299) (lf 5682272796012252938260) (lf 15235375299) (lf 15235375299)) (lf 925803) (lf 1080983766665396314))) (node (node (node (lf 1204363) (lf 1035944469373550616) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 8043699260418551283784) (lf 99517413499043) (lf 99517413499043)) (node (lf 43985633099788) (lf 999917874867535898) (lf 43985633099788) (lf 43985633099788)) (lf 3211559)) (node (node (lf 7526974222789667537028) (lf 810742495222071340) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131661) (lf 9150639028225121796196) (lf 26941055131661) (lf 26941055131661)) (node (lf 118761551708308) (lf 972874283515314224) (lf 118761551708308) (lf 118761551708308)) (lf 810733703893778460)) (node (node (lf 46732801155093) (lf 8043735278220454035508) (lf 46732801155093) (lf 46732801155093)) (node (lf 3691307031) (lf 6124985642184786214924) (lf 3691307031) (lf 3691307031)) (lf 15504007363) (lf 1035930178205564986)) (node (node (lf 15944663597068) (lf 900822184887844922) (lf 15944663597068) (lf 15944663597068)) (node (lf 15369674885) (lf 7305631310497920057364) (lf 15369674885) (lf 15369674885)) (lf 679987) (lf 1080992560946429963))) (node (node (node (lf 11074084997) (lf 1117021358502264856) (lf 11074084997) (lf 11074084997)) (node (lf 1324114369164140550) (lf 8634112164368642523208) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 14027448519) (lf 999907979665391648) (lf 14027448519) (lf 14027448519)) (lf 3227975)) (node (node (lf 1433735) (lf 8412616112101741101100) (lf 1433735) (lf 1433735)) (node (lf 11879702699) (lf 999880490263674888) (lf 11879702699) (lf 11879702699)) (node (lf 8120901717) (lf 936857581124190278) (lf 8120901717) (lf 8120901717)) (lf 1080949679992307723)) (node (node (lf 954862087519248516) (lf 9150620987438333214772) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136351858475188) (lf 675616916899020812) (lf 136351858475188) (lf 136351858475188)) (lf 6912794663) (lf 126452897726528)) (node (node (lf 253979) (lf 8043735281518988918842) (lf 253979) (lf 253979)) (node (lf 1035937878814244998) (lf 7674539171474529533974) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 991320) (lf 1116987273641295896))) (node (node (node (lf 1630343) (lf 8486322014807327686684) (lf 1630343) (lf 1630343)) (node (lf 12416589989) (lf 8855473095452583051340) (lf 12416589989) (lf 12416589989)) (node (lf 132505178579145) (lf 999917875538624548) (lf 132505178579145) (lf 132505178579145)) (lf 3244399)) (node (node (lf 5436219409) (lf 8043600170231632674868) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 6272631650169745866760) (lf 16174686353) (lf 16174686353)) (lf 6107512858) (lf 98965375156276)) (node (node (lf 48929945346057) (lf 981884780365217846) (lf 48929945346057) (lf 48929945346057)) (node (lf 483383) (lf 7305658327697637818380) (lf 483383) (lf 483383)) (lf 62129454227529) (lf 1117002666804314119)) (node (node (lf 4362346525) (lf 9150666026733141884986) (lf 4362346525) (lf 4362346525)) (node (lf 13490512009) (lf 936849887629803542) (lf 13490512009) (lf 13490512009)) (lf 3227913) (lf 1035927976698888216)))) (node (node (node (node (lf 548883) (lf 1026930672914726936) (lf 548883) (lf 548883)) (node (lf 15235113123) (lf 1080983764853276736) (lf 15235113123) (lf 15235113123)) (node (lf 129207314784459) (lf 7674611231267590848538) (lf 129207314784459) (lf 129207314784459)) (lf 3293463)) (node (node (lf 42333143932933) (lf 8486457122796149047324) (lf 42333143932933) (lf 42333143932933)) (node (lf 129204227498147) (lf 8634103167064992415834) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 891813892698193962) (lf 14698569875) (lf 14698569875)) (lf 116557292929048)) (node (node (lf 12013707411) (lf 7527172400960118521908) (lf 12013707411) (lf 12013707411)) (node (lf 1482805) (lf 891787499989942280) (lf 1482805) (lf 1482805)) (lf 5906235424) (lf 1080963973643681803)) (node (node (lf 120409073868947) (lf 8634058111277509328950) (lf 120409073868947) (lf 120409073868947)) (node (lf 14295867587) (lf 7674521155976508391444) (lf 14295867587) (lf 14295867587)) (lf 876623) (lf 1117012563684425818))) (node (node (node (lf 1597587) (lf 1026940568519524376) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 8043735289215570313288) (lf 11611185285) (lf 11611185285)) (node (lf 114912724082829) (lf 999890387479085088) (lf 114912724082829) (lf 114912724082829)) (lf 3195179)) (node (node (lf 647185) (lf 6863008545114027376684) (lf 647185) (lf 647185)) (node (lf 26391299309580) (lf 9150666053121420951658) (lf 26391299309580) (lf 26391299309580)) (node (lf 5906251798) (lf 108864000032838) (lf 5906251798) (lf 5906251798)) (lf 837755301926486044)) (node (node (lf 99516339626131) (lf 8855392017465150701620) (lf 99516339626131) (lf 99516339626131)) (node (lf 135802102669479) (lf 7305577262904345001996) (lf 135802102669479) (lf 135802102669479)) (lf 8634112179769926238370) (lf 1080966174479351866)) (node (node (lf 86322065875085) (lf 1026922976333267002) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276696379524) (lf 828753600833699860) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 2023603) (lf 1117021358502264843))) (node (node (node (lf 1155205) (lf 810733699129049116) (lf 1155205) (lf 1155205)) (node (lf 12282355879) (lf 9150639012831959007304) (lf 12282355879) (lf 12282355879)) (node (lf 14966972615) (lf 999917875270189088) (lf 14966972615) (lf 14966972615)) (lf 3195211)) (node (node (lf 1695919) (lf 8634031084182186917932) (lf 1695919) (lf 1695919)) (node (lf 1450033) (lf 7305586267904576503816) (lf 1450033) (lf 1450033)) (node (lf 5973286937) (lf 999913480042184778) (lf 5973286937) (lf 5973286937)) (lf 837764092583575563)) (node (node (lf 84022336846697872777953286) (lf 837769590544482358) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 7305604284502109274124) (lf 32439015923739) (lf 32439015923739)) (lf 135255434215590) (lf 128652189450304)) (node (node (lf 14966595743) (lf 9150539925943575281722) (lf 14966595743) (lf 14966595743)) (node (lf 48933703852103) (lf 7305631311597431685142) (lf 48933703852103) (lf 48933703852103)) (lf 136905775325369) (lf 900818886352863256))) (node (node (node (lf 79791760533807327459983364) (lf 8412553052910864777244) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099600830600) (lf 9150666036628746534988) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1080978823360118984) (lf 7305703377987562766374) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 3252619)) (node (node (lf 14026940557) (lf 8855256909476329340980) (lf 14026940557) (lf 14026940557)) (node (lf 3959857203) (lf 828753600028393480) (lf 3959857203) (lf 3959857203)) (lf 120410684874907) (lf 954862086377865268)) (node (node (lf 48930482233353) (lf 1116992771199598646) (lf 48930482233353) (lf 48930482233353)) (node (lf 4362469408) (lf 7969759128750899150860) (lf 4362469408) (lf 4362469408)) (lf 13282196222757368004680) (lf 1053954470104891403)) (node (node (lf 88521290514576) (lf 1026930672914726976) (lf 88521290514576) (lf 88521290514576)) (node (lf 14564335817) (lf 7674737329858134196246) (lf 14564335817) (lf 14564335817)) (lf 3178765) (lf 900822184887795736)))) (node (node (node (node (lf 1138821) (lf 1117002666804314136) (lf 1138821) (lf 1138821)) (node (lf 55528894275619) (lf 1117018059967332416) (lf 55528894275619) (lf 55528894275619)) (node (lf 8043708269824413548682) (lf 972878684917268506) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3277083)) (node (node (lf 81000834017446539126980612) (lf 8634058096983858167836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 8855473103149164445786) (lf 129205167022243) (lf 129205167022243)) (node (lf 48384216547348) (lf 7453376411968333201450) (lf 48384216547348) (lf 48384216547348)) (lf 126452897726488)) (node (node (lf 14161207443) (lf 8633977045384704884788) (lf 14161207443) (lf 14161207443)) (node (lf 3557064724) (lf 936823496263729160) (lf 3557064724) (lf 3557064724)) (lf 7181475939) (lf 102258876825611)) (node (node (lf 8043618172539877081226) (lf 8855464076158700388406) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15369609417) (lf 6272586620770541846548) (lf 15369609417) (lf 15369609417)) (lf 7584161841) (lf 1053968763756265483))) (node (node (node (lf 872488965) (lf 1117012562409111576) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 8412697192288196706376) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 999895885037305888) (lf 1695823) (lf 1695823)) (lf 3211569)) (node (node (lf 1187975) (lf 8855256905078282829868) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 6272523563778688778248) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973385289) (lf 972891881070067792) (lf 5973385289) (lf 5973385289)) (lf 918820090991050763)) (node (node (lf 117108525670533) (lf 8634058110177997701172) (lf 117108525670533) (lf 117108525670533)) (node (lf 1107986675685277846) (lf 999880490532110348) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 6778798116) (lf 109960223064128)) (node (node (lf 87971467575436) (lf 1116994970222854202) (lf 87971467575436) (lf 87971467575436)) (node (lf 6912811079) (lf 972878684514615316) (lf 6912811079) (lf 6912811079)) (lf 135255098540210) (lf 85766202163224))) (node (node (node (lf 1105927) (lf 8633886960198017777692) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 8634031101774372962380) (lf 127005875364007) (lf 127005875364007)) (node (lf 7583965261) (lf 828755800930730020) (lf 7583965261) (lf 7583965261)) (lf 3342673)) (node (node (lf 2214731789) (lf 9150611975841031946284) (lf 2214731789) (lf 2214731789)) (node (lf 1369155862660481040) (lf 675614717875765256) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14564360392) (lf 122059750178896) (lf 14564360392) (lf 14564360392)) (lf 1080958476085461003)) (node (node (lf 100065692762246) (lf 8043618185729653817398) (lf 100065692762246) (lf 100065692762246)) (node (lf 12550815898) (lf 828750301761896460) (lf 12550815898) (lf 12550815898)) (lf 1108012517094375590) (lf 136348502523968)) (node (node (lf 999887088878043286) (lf 9150566947541339553850) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 48933166964745) (lf 6272631657866327261206) (lf 48933166964745) (lf 48933166964745)) (lf 2031856) (lf 1080962874132037656))) (node (node (node (lf 13490069641) (lf 954848888547180572) (lf 13490069641) (lf 13490069641)) (node (lf 101166882275464) (lf 8855419056655101018196) (lf 101166882275464) (lf 101166882275464)) (node (lf 1080978823360086160) (lf 972878685722574886) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 85771235328024)) (node (node (lf 11879587985) (lf 8412553066105004310580) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 6494019600652427411464) (lf 3959840803) (lf 3959840803)) (lf 120410617757850) (lf 1116991671687872523)) (node (node (lf 85231410240267290920763402) (lf 8486403093894271664182) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630403) (lf 792710507210866700) (lf 1630403) (lf 1630403)) (lf 7181262891) (lf 1117004865827602443)) (node (node (lf 10805805200) (lf 1117002666804314176) (lf 10805805200) (lf 10805805200)) (node (lf 972891882211819656) (lf 999913476552523798) (lf 972891882211819656) (lf 972891882211819656)) (lf 3293453) (lf 109955995140120))))) (node (node (node (node (node (lf 286725) (lf 126450682822680) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 981901273039798336) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 6125039693076896153626) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3293455)) (node (node (lf 352267) (lf 1080949679992602652) (lf 352267) (lf 352267)) (node (lf 10994736873683535806474) (lf 9150611997831264501844) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 745555) (lf 999907980068044838) (lf 745555) (lf 745555)) (lf 102258473893899)) (node (node (lf 1543675923) (lf 954862082686713908) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 936849886690279432) (lf 12148170899) (lf 12148170899)) (lf 122610177917086) (lf 900819990092513334)) (node (node (lf 120407194837147) (lf 8486421108292781178934) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 7453376395475658784780) (lf 14161600707) (lf 14161600707)) (lf 15772237994) (lf 1117009265149542484))) (node (node (node (lf 1204359) (lf 1117004865827602456) (lf 1204359) (lf 1204359)) (node (lf 11611185315) (lf 1117021358502264896) (lf 11611185315) (lf 11611185315)) (node (lf 1679437) (lf 7674755346455666966554) (lf 1679437) (lf 1679437)) (lf 3277089)) (node (node (lf 112711552835717) (lf 9150620974244193681436) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633913991695749628042) (lf 8855473108646722584676) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311307530389) (lf 122058140155952) (lf 119311307530389) (lf 119311307530389)) (lf 136347495104523)) (node (node (lf 29139004465171) (lf 8633995059783214399540) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517749035156) (lf 5682263784414951669772) (lf 99517749035156) (lf 99517749035156)) (lf 15369789635) (lf 981886979388424203)) (node (node (lf 18143888187405) (lf 8855491097756464660534) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674957) (lf 6125039689778361270292) (lf 15369674957) (lf 15369674957)) (lf 16174940336) (lf 1117019160485757030))) (node (node (node (lf 2483200005) (lf 1080990361923141656) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 8634103157169387765832) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 647243) (lf 122058140024864) (lf 647243) (lf 647243)) (lf 3350935)) (node (node (lf 1433739) (lf 981879282807078956) (lf 1433739) (lf 1433739)) (node (lf 96768634470540) (lf 5903624711100845686792) (lf 96768634470540) (lf 96768634470540)) (node (lf 729113) (lf 14899675240) (lf 729113) (lf 729113)) (lf 1035913685262712860)) (node (node (lf 954862087519248530) (lf 8855464075059188760628) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136901614297269) (lf 6493929530858903093260) (lf 136901614297269) (lf 136901614297269)) (lf 7047274567) (lf 119852807749639)) (node (node (lf 2214846487) (lf 8855337977568157040698) (lf 2214846487) (lf 2214846487)) (node (lf 127007486189767) (lf 999917874464882708) (lf 127007486189767) (lf 127007486189767)) (lf 2039929) (lf 1116978477548142616))) (node (node (node (lf 1122439) (lf 7379517370382741323804) (lf 1122439) (lf 1122439)) (node (lf 12416589991) (lf 8486529206778466173004) (lf 12416589991) (lf 12416589991)) (node (lf 114912858317001) (lf 7969786163542802956324) (lf 114912858317001) (lf 114912858317001)) (lf 3309929)) (node (node (lf 5435957257) (lf 6863008549512073887796) (lf 5435957257) (lf 5435957257)) (node (lf 11879686289) (lf 7969714090555602108424) (lf 11879686289) (lf 11879686289)) (lf 50033349713947) (lf 837768496066019380)) (node (node (lf 48929945346069) (lf 900819985864589366) (lf 48929945346069) (lf 48929945346069)) (node (lf 532539) (lf 7305649320498383061004) (lf 532539) (lf 532539)) (lf 62129454243913) (lf 981894678989979720)) (node (node (lf 2214830105) (lf 8855473085556978401338) (lf 2214830105) (lf 2214830105)) (node (lf 57730333745161) (lf 6494019608349008805910) (lf 57730333745161) (lf 57730333745161)) (lf 3318163) (lf 954863182198259736)))) (node (node (node (node (lf 286731) (lf 918844280247222296) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 1117009263874179136) (lf 12013854883) (lf 12013854883)) (node (lf 129206509478091) (lf 999887088541499418) (lf 129206509478091) (lf 129206509478091)) (lf 3162391)) (node (node (lf 1400971) (lf 9150485866255372320796) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 8855491114249139077204) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295916739) (lf 828759099868315690) (lf 14295916739) (lf 14295916739)) (lf 9328656408)) (node (node (lf 3025491222364862709779) (lf 1053941275965259828) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 12550824099) (lf 7674737322161552801800) (lf 12550824099) (lf 12550824099)) (lf 720976) (lf 1026920779927552054)) (node (node (lf 102815008776339) (lf 8634031089679745056822) (lf 102815008776339) (lf 102815008776339)) (node (lf 13758963907) (lf 5903633724897170210836) (lf 13758963907) (lf 13758963907)) (lf 925799) (lf 1117012562409111559))) (node (node (node (lf 1335435) (lf 1053958868151468056) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 8633995070778330677320) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167988748) (lf 828752502127362080) (lf 5167988748) (lf 5167988748)) (lf 3227943)) (node (node (lf 7527046280383705464964) (lf 7822230229749414133804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 9150666049822886068324) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973368903) (lf 936857586492899398) (lf 5973368903) (lf 5973368903)) (lf 810733704162213916)) (node (node (lf 29139004465157) (lf 8412670159695316156468) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717107957927) (lf 6272559594774731063308) (lf 101717107957927) (lf 101717107957927)) (lf 15504007331) (lf 1053944574500093963)) (node (node (lf 17594132365324) (lf 918836583665762362) (lf 17594132365324) (lf 17594132365324)) (node (lf 1026937276964864194) (lf 7453205263087864905748) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 6577340466) (lf 1080992562758418538))) (node (node (node (lf 1122437) (lf 1117024657037197336) (lf 1122437) (lf 1122437)) (node (lf 10847144912192639614982) (lf 8855473093253559795784) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14966989007) (lf 891800694129475616) (lf 14966989007) (lf 14966989007)) (lf 3293511)) (node (node (lf 1695879) (lf 9150485875051465343020) (lf 1695879) (lf 1695879)) (node (lf 11879702695) (lf 5903633718300100444168) (lf 11879702695) (lf 11879702695)) (node (lf 5973385241) (lf 999917877820325958) (lf 5973385241) (lf 5973385241)) (lf 1116978478555529244)) (node (node (lf 1237015) (lf 8855491096656953032756) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 6125012663782550487052) (lf 1531963) (lf 1531963)) (lf 127008828350631) (lf 126450682822667)) (node (node (lf 253975) (lf 8412670162993851039802) (lf 253975) (lf 253975)) (node (lf 1035941177416278150) (lf 999883789738131478) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 8121024600) (lf 819754091852234776))) (node (node (node (lf 1122313) (lf 9150404801462079504412) (lf 1122313) (lf 1122313)) (node (lf 11879620745) (lf 9150621000632472748108) (lf 11879620745) (lf 11879620745)) (node (lf 114912724066449) (lf 828755801064947750) (lf 114912724066449) (lf 114912724066449)) (lf 3285391)) (node (node (lf 9731940489) (lf 8412535051706494795828) (lf 9731940489) (lf 9731940489)) (node (lf 1080961229026328720) (lf 6493992579054663139336) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 50033282596890) (lf 900818890580885556)) (node (node (lf 18143619751945) (lf 1026920777310011446) (lf 18143619751945) (lf 18143619751945)) (node (lf 483359) (lf 828755799320117260) (lf 483359) (lf 483359)) (lf 66527500738633) (lf 1117002667811340360)) (node (node (lf 4362346521) (lf 918844280247222336) (lf 4362346521) (lf 4362346521)) (node (lf 119311039013063) (lf 972878684648833046) (lf 119311039013063) (lf 119311039013063)) (lf 3260681) (lf 1080963973643681816)))) (node (node (node (node (lf 548899) (lf 1035937872303685656) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 1117012562409111616) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129206509461699) (lf 7674638252865355120666) (lf 129206509461699) (lf 129206509461699)) (lf 3162395)) (node (node (lf 42334217805837) (lf 8634031075386093895708) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167038635) (lf 8855464095949909688410) (lf 129205167038635) (lf 129205167038635)) (node (lf 981901281160872082) (lf 972878685991010346) (lf 981901281160872082) (lf 981901281160872082)) (lf 116557561364504)) (node (node (lf 14161191059) (lf 7822320306140008218676) (lf 14161191059) (lf 14161191059)) (node (lf 3557179428) (lf 999910177078067208) (lf 3557179428) (lf 3557179428)) (lf 5906235424) (lf 1116992772206690358)) (node (node (lf 6862900449933387776138) (lf 8855419040162426601526) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15369609411) (lf 7969669061156398088212) (lf 15369609411) (lf 15369609411)) (lf 1648379043383132238) (lf 1035953267949748324))) (node (node (node (lf 1597603) (lf 1035947767908483096) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 8634031099575349706824) (lf 15369347237) (lf 15369347237)) (node (lf 13758980237) (lf 828755800662294560) (lf 13758980237) (lf 13758980237)) (lf 3260715)) (node (node (lf 647199) (lf 819749694476828716) (lf 647199) (lf 647199)) (node (lf 24741830492172) (lf 5460866824533992112136) (lf 24741830492172) (lf 24741830492172)) (node (lf 5503500310) (lf 936859785516154954) (lf 5503500310) (lf 5503500310)) (lf 85766202163211)) (node (node (lf 117108525670547) (lf 9150539922645040398388) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669463) (lf 7453151215494289850380) (lf 135802102669463) (lf 135802102669463)) (lf 1876069) (lf 1116994971229945914)) (node (node (lf 88521223348365) (lf 1035930175722225722) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026937276964814980) (lf 828755799856988180) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 1859795) (lf 1117021359777448042))) (node (node (node (lf 11074183301) (lf 8043591149838238384156) (lf 11074183301) (lf 11074183301)) (node (lf 15503581351) (lf 9150666034429723279432) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 972865487422292000) (lf 1712209) (lf 1712209)) (lf 3293515)) (node (node (lf 7600842271574581133446) (lf 9150539918246993887276) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62126769446957) (lf 7674521149379438624776) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120901657) (lf 999917878088761418) (lf 8120901657) (lf 8120901657)) (lf 94562295316491)) (node (node (lf 100615985488019) (lf 7379535399074901999670) (lf 100615985488019) (lf 100615985488019)) (node (lf 32438948806682) (lf 7453178237092054122508) (lf 32438948806682) (lf 32438948806682)) (lf 127008761233574) (lf 131948912050187)) (node (node (lf 10671579287) (lf 8486484160886587736122) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874311) (lf 7969714098252183502870) (lf 57729796874311) (lf 57729796874311)) (lf 16711884985) (lf 1026919677798285336))) (node (node (node (lf 9740205138888510980100) (lf 8633913981795782049820) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101166882275492) (lf 8412697198885266473044) (lf 101166882275492) (lf 101166882275492)) (node (lf 941365585509941392) (lf 891813892429758502) (lf 941365585509941392) (lf 941365585509941392)) (lf 3187075)) (node (node (lf 10805715081) (lf 9150404814656219037748) (lf 10805715081) (lf 10805715081)) (node (lf 3557187619) (lf 7453232278088559411208) (lf 3557187619) (lf 3557187619)) (lf 122060489244874) (lf 981883683873701940)) (node (node (lf 1269787) (lf 7527172402059630149686) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 828759097855049740) (lf 1597507) (lf 1597507)) (lf 13282196226605860044872) (lf 1080976068271767563)) (node (node (lf 10805821596) (lf 1035937872303685696) (lf 10805821596) (lf 10805821596)) (node (lf 14027399305) (lf 999907978994302998) (lf 14027399305) (lf 14027399305)) (lf 3195149) (lf 954865381221548056)))) (node (node (node (node (lf 1204357) (lf 954875276826345496) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 1053968763756265536) (lf 55528894341157) (lf 55528894341157)) (node (lf 8634004080183119200394) (lf 122058139975706) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3293467)) (node (node (lf 95118293082253) (lf 8855419025868775440412) (lf 95118293082253) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 9150621008329054142554) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48384216547348) (lf 7674737340853250474026) (lf 48384216547348) (lf 48384216547348)) (lf 126450682494987)) (node (node (lf 12013756563) (lf 8855337974269622157364) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 999917873659576328) (lf 99517816152213) (lf 99517816152213)) (lf 6778806307) (lf 102263910039610)) (node (node (lf 1286173) (lf 9150611981338590085174) (lf 1286173) (lf 1286173)) (node (lf 13758963845) (lf 828747003763834900) (lf 13758963845) (lf 13758963845)) (lf 7583965233) (lf 1053968765970890854))) (node (node (node (lf 1409359877) (lf 1035953265466703896) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 8634058121173113978952) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465227) (lf 792721502327144480) (lf 5436465227) (lf 5436465227)) (lf 3244337)) (node (node (lf 1302673) (lf 9150404810258172526636) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 6493884492663606050824) (lf 95119232770189) (lf 95119232770189)) (node (lf 8120901717) (lf 122059750834256) (lf 8120901717) (lf 8120901717)) (lf 954848891969896476)) (node (node (lf 117110136348821) (lf 8855419039062914973748) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 666609717644263436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6980149284) (lf 109960491499584)) (node (node (lf 86321998758028) (lf 7527172404258653405242) (lf 86321998758028) (lf 86321998758028)) (node (lf 6912794691) (lf 122058139926548) (lf 6912794691) (lf 6912794691)) (lf 16712130791) (lf 1026906483658555416))) (node (node (node (lf 73735) (lf 8855247889082935050268) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 9150539935839179931724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448785) (lf 7305676355290286866468) (lf 5436448785) (lf 5436448785)) (lf 3318163)) (node (node (lf 3288473613) (lf 8855473077860397006892) (lf 3288473613) (lf 3288473613)) (node (lf 1369155863667154960) (lf 999883788798607368) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 16644776148) (lf 122060287049816) (lf 16644776148) (lf 16644776148)) (lf 1080958477897957420)) (node (node (lf 100066162565254) (lf 8412553067204515938358) (lf 100066162565254) (lf 100066162565254)) (node (lf 12550750362) (lf 7305631306099873546252) (lf 12550750362) (lf 12550750362)) (lf 62129454243941) (lf 136347495432203)) (node (node (lf 1318945) (lf 8486529196882861523002) (lf 1318945) (lf 1318945)) (node (lf 57729259986953) (lf 6493992586751244533782) (lf 57729259986953) (lf 57729259986953)) (lf 3187075) (lf 1116991671687872536))) (node (node (node (lf 900799099506311300) (lf 981870486714056732) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166882259080) (lf 9150566961834990714964) (lf 101166882259080) (lf 101166882259080)) (node (lf 1080978823225868432) (lf 122058140074022) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 98965106622488)) (node (node (lf 14027071633) (lf 8633913994989921583156) (lf 14027071633) (lf 14027071633)) (node (lf 3959840787) (lf 828755799051681800) (lf 3959840787) (lf 3959840787)) (lf 999919527894007962) (lf 1116991672963498036)) (node (node (lf 85232590831888008332066826) (lf 8633977046484216512566) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1663171) (lf 936849886958714892) (lf 1663171) (lf 1663171)) (lf 58830449360938) (lf 1026937272333533268)) (node (node (lf 2617548835) (lf 954875276826345536) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 936831192845123606) (lf 1663051) (lf 1663051)) (lf 3162383) (lf 112155286831128))))) (node (node (node (node (node (lf 548869) (lf 128649974513688) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 1035944469373550656) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 6272613645666841002010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3326223)) (node (node (lf 614411) (lf 1116978477548437532) (lf 614411) (lf 614411)) (node (lf 10994736881380184383498) (lf 8634112170965712289876) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 680003) (lf 891803992664358950) (lf 680003) (lf 680003)) (lf 102263909990424)) (node (node (lf 1812111379) (lf 981883680853590068) (lf 1812111379) (lf 1812111379)) (node (lf 12550856883) (lf 972878683709308936) (lf 12550856883) (lf 12550856883)) (lf 14966964382) (lf 900819990360948790)) (node (node (lf 102814874558611) (lf 8855355989767643299894) (lf 102814874558611) (lf 102814874558611)) (node (lf 15235342531) (lf 999910177346502668) (lf 15235342531) (lf 15235342531)) (lf 129207784521898) (lf 1035947767908483083))) (node (node (node (lf 1335431) (lf 981901273039798296) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 1117024657037197376) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 999913476820959258) (lf 44535388921869) (lf 44535388921869)) (lf 3195173)) (node (node (lf 112711552966797) (lf 9150638988642703196188) (lf 112711552966797) (lf 112711552966797)) (node (lf 1417261) (lf 9150621013826612281444) (lf 1417261) (lf 1417261)) (node (lf 14295916693) (lf 7969930285327948841008) (lf 14295916693) (lf 14295916693)) (lf 136348770959384)) (node (node (lf 29139004497941) (lf 8855355988668131672116) (lf 29139004497941) (lf 29139004497941)) (node (lf 101167217803412) (lf 5903624713299868942348) (lf 101167217803412) (lf 101167217803412)) (lf 15369789603) (lf 1026922978950807610)) (node (node (lf 17594132414484) (lf 9150639002936354357302) (lf 17594132414484) (lf 17594132414484)) (node (lf 14295867525) (lf 6272613642368306118676) (lf 14295867525) (lf 14295867525)) (lf 811091) (lf 1117019159478976523))) (node (node (node (lf 9463472261) (lf 1117019159478976536) (lf 9463472261) (lf 9463472261)) (node (lf 1324087979878400006) (lf 8855464086054305038408) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 647239) (lf 101165808025632) (lf 647239) (lf 647239)) (lf 3162439)) (node (node (lf 1695883) (lf 1035922479140831276) (lf 1695883) (lf 1695883)) (node (lf 95119165653132) (lf 828743704423596040) (lf 95119165653132) (lf 95119165653132)) (node (lf 8120901657) (lf 7969930297422576746566) (lf 8120901657) (lf 8120901657)) (lf 1035913683047514123)) (node (node (lf 954862087049461892) (lf 9150611980239078457396) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622839) (lf 7305586270103599759372) (lf 16711622839) (lf 16711622839)) (lf 7047274535) (lf 119852807749643)) (node (node (lf 270367) (lf 9150485882748046737466) (lf 270367) (lf 270367)) (node (lf 927851487757353094) (lf 122055723646996) (lf 927851487757353094) (lf 927851487757353094)) (lf 8121024600) (lf 900814488306286616))) (node (node (node (lf 1237127) (lf 7822239228152575868956) (lf 1237127) (lf 1237127)) (node (lf 11879637129) (lf 8855464088253328293964) (lf 11879637129) (lf 11879637129)) (node (lf 132505178595533) (lf 972878685588357156) (lf 132505178595533) (lf 132505178595533)) (lf 3342697)) (node (node (lf 3288604689) (lf 819754092523339828) (lf 3288604689) (lf 3288604689)) (node (lf 16174686381) (lf 999887087333539848) (lf 16174686381) (lf 16174686381)) (lf 6107578442) (lf 98965106720820)) (node (node (lf 18143619768329) (lf 918834384642506806) (lf 18143619768329) (lf 18143619768329)) (node (lf 532535) (lf 7969732107153134878732) (lf 532535) (lf 532535)) (lf 66527500755017) (lf 1026930675263766600)) (node (node (lf 35736342732817) (lf 9150620990736868098106) (lf 35736342732817) (lf 35736342732817)) (node (lf 14027399367) (lf 828759098526138390) (lf 14027399367) (lf 14027399367)) (lf 3178761) (lf 981884780365135896)))) (node (node (node (node (lf 548875) (lf 954873077803057176) (lf 548875) (lf 548875)) (node (lf 15235080355) (lf 1026940568519524416) (lf 15235080355) (lf 15235080355)) (node (lf 120410282221763) (lf 828753601236353050) (lf 120410282221763) (lf 120410282221763)) (lf 3227927)) (node (node (lf 1663115) (lf 9150503880653881835548) (lf 1663115) (lf 1663115)) (node (lf 129204361732267) (lf 9150639019429028773972) (lf 129204361732267) (lf 129204361732267)) (node (lf 14295916691) (lf 7305703380186586021930) (lf 14295916691) (lf 14295916691)) (lf 109960223064088)) (node (node (lf 10134659219) (lf 1080962874132135988) (lf 10134659219) (lf 10134659219)) (node (lf 12550824083) (lf 7969885227341442498568) (lf 12550824083) (lf 12550824083)) (lf 720928) (lf 1035927978913873974)) (node (node (lf 120407194820755) (lf 8855392018564662329398) (lf 120407194820755) (lf 120407194820755)) (node (lf 14295834819) (lf 6272568606372032331796) (lf 14295834819) (lf 14295834819)) (lf 925775) (lf 1117012563415990362))) (node (node (node (lf 1597579) (lf 1080980466318344216) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 8855355999663247949896) (lf 125906229436579) (lf 125906229436579)) (node (lf 5369339916) (lf 828753601639006240) (lf 5369339916) (lf 5369339916)) (lf 3309863)) (node (node (lf 7527046286980976582794) (lf 8633886968994110799916) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 9150639029324633423974) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973270551) (lf 972886383511928902) (lf 5973270551) (lf 5973270551)) (lf 819740903416971292)) (node (node (lf 46732801187861) (lf 8486457135990288580660) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957911) (lf 6493920523659648335884) (lf 101717107957911) (lf 101717107957911)) (lf 15772442819) (lf 1053944576715079738)) (node (node (lf 88521223397525) (lf 954865381221597242) (lf 88521223397525) (lf 88521223397525)) (node (lf 954875284611940484) (lf 7969714097152671875092) (lf 954875284611940484) (lf 954875284611940484)) (lf 2023651) (lf 1117021358502264839))) (node (node (node (lf 10000375941) (lf 9150359765465805717532) (lf 10000375941) (lf 10000375941)) (node (lf 12282290339) (lf 9150620998433449492552) (lf 12282290339) (lf 12282290339)) (node (lf 13893198023) (lf 999913477223612448) (lf 13893198023) (lf 13893198023)) (lf 3342663)) (node (node (lf 1433759) (lf 9150503889449974857772) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 6124994647185017716744) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 972886378143219782) (lf 66526426865689) (lf 66526426865689)) (lf 1116978477548142603)) (node (node (lf 2080579607) (lf 9150639001836842729524) (lf 2080579607) (lf 2080579607)) (node (lf 3959840795) (lf 6272586616372495335436) (lf 3959840795) (lf 3959840795)) (lf 135805189808295) (lf 126453166161984)) (node (node (lf 10805829787) (lf 8634031091878768312378) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 6125039690877872898070) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712130777) (lf 837768490630152216))) (node (node (node (lf 40133852209157) (lf 837755296893321244) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416491657) (lf 8855491109851092566092) (lf 12416491657) (lf 12416491657)) (node (lf 132505178579089) (lf 7305676356389798494246) (lf 132505178579089) (lf 132505178579089)) (lf 3309935)) (node (node (lf 10805715085) (lf 8486322028001467220020) (lf 10805715085) (lf 10805715085)) (node (lf 1466419) (lf 999889286356828168) (lf 1466419) (lf 1466419)) (lf 122610245066907) (lf 918833289090400308)) (node (node (lf 48930482233365) (lf 1035927976698970166) (lf 48930482233365) (lf 48930482233365)) (node (lf 1432179869768663070) (lf 7305676342096147333132) (lf 1432179869768663070) (lf 1432179869768663070)) (lf 66528037642313) (lf 1117002668079775816)) (node (node (lf 87045020344130017658339344) (lf 954873077803057216) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912455614601) (lf 122058139942934) (lf 114912455614601) (lf 114912455614601)) (lf 3293449) (lf 1116992771199516696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053952271081603096) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 1035953265466703936) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 792718203792261146) (lf 129207314800843) (lf 129207314800843)) (lf 3195163)) (node (node (lf 80999653353768227677749252) (lf 8855392004271011168284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082649251) (lf 9150612001129799385178) (lf 102816082649251) (lf 102816082649251)) (node (lf 1744981) (lf 122058140106794) (lf 1744981) (lf 1744981)) (lf 119856096296984)) (node (node (lf 10403111059) (lf 8043681235024925491252) (lf 10403111059) (lf 10403111059)) (node (lf 3557179412) (lf 7969930263337716285448) (lf 3557179412) (lf 3557179412)) (lf 1859683) (lf 1116992771199516683)) (node (node (lf 8043492070650799079562) (lf 9150566945342316298294) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15369674947) (lf 5903651739295679725588) (lf 15369674947) (lf 15369674947)) (lf 1974385) (lf 1053967666459263076))) (node (node (node (lf 7158066364012550996100) (lf 1053962166686400536) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056197) (lf 8855392028460266979400) (lf 12148056197) (lf 12148056197)) (node (lf 14027432077) (lf 828759099197227040) (lf 14027432077) (lf 14027432077)) (lf 3309867)) (node (node (lf 9961593097067841011718) (lf 7822239236948668891180) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 26391299260428) (lf 5534653800828964536328) (lf 26391299260428) (lf 26391299260428)) (node (lf 1777753) (lf 972888582535184458) (lf 1777753) (lf 1777753)) (lf 85771235622940)) (node (node (lf 117110136283283) (lf 8412697181293080428596) (lf 117110136283283) (lf 117110136283283)) (node (lf 828762948696850582) (lf 7674512144379207122956) (lf 828762948696850582) (lf 828762948696850582)) (lf 6980149346) (lf 1116994970222805003)) (node (node (lf 720662262378037388) (lf 1053944574500143162) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026937276964864132) (lf 891813891221798932) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 1859763) (lf 1117024657037197323))) (node (node (node (lf 1220741) (lf 8412526031313100505116) (lf 1220741) (lf 1220741)) (node (lf 15503646887) (lf 8412670172889455689804) (lf 15503646887) (lf 15503646887)) (node (lf 5436465225) (lf 122056528953376) (lf 5436465225) (lf 5436465225)) (lf 3342667)) (node (node (lf 1187857) (lf 8855419034664868462636) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 7969669054559328321544) (lf 62126769446929) (lf 62126769446929)) (node (lf 136903762026697) (lf 999917878491414608) (lf 136903762026697) (lf 136903762026697)) (lf 918828887084204043)) (node (node (lf 819742003734659206) (lf 7527109351664846848054) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816351084699) (lf 999883789067042828) (lf 102816351084699) (lf 102816351084699)) (lf 1108012517094375590) (lf 131950724382784)) (node (node (lf 14966579355) (lf 8634058113476532584506) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 999887088273063958) (lf 44535120453641) (lf 44535120453641)) (lf 136905708208312) (lf 1035926877187244056))) (node (node (node (lf 9740205143287027277830) (lf 8855274910680699322396) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 96768164659336) (lf 8486484175180238897236) (lf 96768164659336) (lf 96768164659336)) (node (lf 8855378520966094717072) (lf 909828290939273254) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3219847)) (node (node (lf 11879456905) (lf 837768491032854580) (lf 11879456905) (lf 11879456905)) (node (lf 3557187603) (lf 999890385868472328) (lf 3557187603) (lf 3557187603)) (lf 122060489244826) (lf 1053941277911760948)) (node (node (lf 50031738724379) (lf 7822320307239519846454) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 7305703363693911605260) (lf 5033746499) (lf 5033746499)) (lf 1925227) (lf 1117004865827602439)) (node (node (lf 88521290514576) (lf 1053952271081603136) (lf 88521290514576) (lf 88521290514576)) (node (lf 14564270217) (lf 891795196571336726) (lf 14564270217) (lf 14564270217)) (lf 3244301) (lf 1080966172666970136)))) (node (node (node (node (lf 1335429) (lf 981896874993221656) (lf 1335429) (lf 1335429)) (node (lf 55528357404677) (lf 1080990361923141696) (lf 55528357404677) (lf 55528357404677)) (node (lf 8634058124478226456714) (lf 101165405372442) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3178785)) (node (node (lf 112710479126669) (lf 9150566931048665137180) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633859947400709554314) (lf 8855491117547673960538) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5704925204) (lf 999917875941277738) (lf 5704925204) (lf 5704925204)) (lf 128651921014808)) (node (node (lf 14161240211) (lf 9150485879449511854132) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 972852293282758664) (lf 101716973625493) (lf 101716973625493)) (lf 7181492323) (lf 900822189115768890)) (node (node (lf 18143888236565) (lf 8634112154473037873206) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674953) (lf 7305604288900155785236) (lf 15369674953) (lf 15369674953)) (lf 62129454063665) (lf 1080990361923141643))) (node (node (node (lf 2483101701) (lf 1053967664244621336) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 8855419050058031251528) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465223) (lf 891813892027105312) (lf 5436465223) (lf 5436465223)) (lf 3309873)) (node (node (lf 1433745) (lf 837764092986343468) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 999876092217098248) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973385241) (lf 114361558171728) (lf 5973385241) (lf 5973385241)) (lf 954848892238331932)) (node (node (lf 117110136283269) (lf 9150566944242804670516) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107986675685179542) (lf 5682272791614206427148) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 15369789605) (lf 112155286831115)) (node (node (lf 87971467526284) (lf 7822320309438543102010) (lf 87971467526284) (lf 87971467526284)) (node (lf 6912860231) (lf 101165002719252) (lf 6912860231) (lf 6912860231)) (lf 16712130743) (lf 1035913683047514136))) (node (node (node (lf 188423) (lf 9150395794262824747036) (lf 188423) (lf 188423)) (node (lf 11879637157) (lf 8634058123372137234508) (lf 11879637157) (lf 11879637157)) (node (lf 7583965257) (lf 7969759141945038684196) (lf 7583965257) (lf 7583965257)) (lf 3178857)) (node (node (lf 5435957261) (lf 9150620983040286703660) (lf 5435957261) (lf 5435957261)) (node (lf 11879702701) (lf 828750301493461000) (lf 11879702701) (lf 11879702701)) (lf 16644776136) (lf 1116987273641295883)) (node (node (lf 819742003734659206) (lf 8486340043499488362550) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 102816283967642) (lf 7453205258689818394636) (lf 102816283967642) (lf 102816283967642)) (lf 66527500755045) (lf 136348770959424)) (node (node (lf 2214846493) (lf 8634103149472806371386) (lf 2214846493) (lf 2214846493)) (node (lf 57730333810761) (lf 828753600967917590) (lf 57730333810761) (lf 57730333810761)) (lf 3195139) (lf 837769590141796376))) (node (node (node (lf 1138699) (lf 1026906483658850332) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 8486529211176512684116) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 101166210678822) (lf 1728595) (lf 1728595)) (lf 98965375057944)) (node (node (lf 14027202705) (lf 9150422829054728552500) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 7305676339897124077576) (lf 12282405043) (lf 12282405043)) (lf 14967062734) (lf 837769595577647158)) (node (node (lf 85232590957989897410068490) (lf 8855337975369133785142) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1728707) (lf 972878683977744396) (lf 1728707) (lf 1728707)) (lf 129207851638955) (lf 1053958870097805396)) (node (node (lf 2885984291) (lf 1035940071326974016) (lf 2885984291) (lf 2885984291)) (node (lf 58829040083011) (lf 999917874599100438) (lf 58829040083011) (lf 58829040083011)) (lf 3211535) (lf 116553870213144))))))
set_option maxRecDepth 524288 in
private def p26508 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x359e0e881f890df02044374d3980c234e26a1c0611a85356606d8d669aa3021c6ca45dd80c61772670c1c51aa10a0e04282829627021c6c6467780c635c233ac4c319c119ce0e28dae8ce310fc6c9466f87c22c4a03ac05d00e901c602e807080e70174039417b810605ea123c061048d026e040809a850b0214142417d810605f20bfc08302fd0f0603183c0812f020404b4403810e100a126c0610499092e030824a82a7017c0a94405810e101204cc081013119b622d8428851302141444407810e101a143c085050d005e33980168cc719cc331460b8ce6182a334c6751ab1199e33a86688ca319d432846458c8a19c2332c6450ccd196e322865a8cbb197433746278cba1992312c66d0c49178633b8626802f178400b4d7f81c201746bf4d4d8212017c6a6447d811a11f258bc055162d0fbe07c83ee8837023c20d40b1811202c2056c08901591076047841c8843023c210425d80d20972152c08d05490a76046829c853f023414f42a1811a0a82675c08d19d50a8e04682a2879301ac1e4415f80ce057a03ec06500f902ae04480aa8153022405440af811202ba0acc06702b133a60458ce8832f022c0cb4195811606520ccc08b03310f2e03583ca879b01ac1e64d0d87063432681c04d1a0533960348ce49aff35fc0384db58a5e00da5d6c10f02b7019c0ad4477886e11da0aec06702b9055e03381d102ad2d7e5af81a1033e2cd25afcb5f03462eb231dc06703a20572319c63b0c650f3e03583ce9b67074c2834db183a607e406085068c87197432146578c8a195a30ac6750c2936be082816102a536b601983b49b57022c0eb8da29b53074406a4d739ae60a22679c04d19e5180e4dc836b12e1139627285ac8493018412440b78c0602da6d3c0610656350a6d2c48519d9368e07f8d53889a0352437cd5301352186430836710dd368617180d488c716742314d9f86e207ba6cec6470bcd36361bb8d8c9a87350c05b46538cee194a6cdc08d0596035220fc08f083d17f602e80b70bfa19d42f38075000a34e26ccc2e901a9108e04784229b2f01a416680d48c270cac3094d9581c6110c6c54d9380ba0f5c1e046598cb2118a6c8c46f01a9181e30380b69b1f02dc2fe86750bce01d26c6c57b080d362e1ee85e380ba178a6acc5fd016d34e669c82489a1301546844d5580ba355203bc05d00ed355601f80709a8301746a7462f86e20b72309c05d0c2619743178247002200146a0461380ba17bc3098d589a87355412545df802e02dc6a185de8c6f197431b4d49811a35226c4c10f1b09361e069847a9b0b019c0ec81589b070814162464f8c8a193a6a9cd53016d17fe2ff80b69a8b0d4405b8d4502f536061c88cee9aff188c0f74d7d8bd617da141c351050535ee0428282905b073c0df45fb8c6e19742fd47c18f82049c09588948f8320b409787c0899f120c267849a8c0b181405b4d7985e60c5a314c0ed0c5135de17983149aeb0a146b9c0b71a8618ca318c6750c6135c6100854b049918b6339862c8c47188c2f5c6730bd535be0b381ee9adb03f40fc4d6b8c6618ec16d4d138092344a2fac6770be934de69b82da9ad319dc3194d559aaa18b26afc0611abd359e0e181a1016e02646a9c5fd0cea17ca325c0dd055e0b6a314c089008e02a22f2c047009206f22eec6290c5e17742f285e70c9a354a300c601016d178e05b85fd0c0217742f185e70c96354e6a980749acb02dc1e086011ac719cc3254d618c5e19743264d5f840209226aec0d5005605626adc1090c213566038800302a5355e2fa863b8cee18ea308c611016d183e339860e9aab19cc30046118c0618440a9463f8bca18fa6a9c0070781183633a860c9aa3017c01f80e102ce353e0388d35816e34d42f3461b8cda186a69ecd3d0c5135360e481529a9719d431446178cee185a6a4c2050549191e33a86469a8f02dc6a2c6171a8719dc2ff4d4182a601c469fc60d1a7b19d42f346098cee1822685c08f1a1534ee2f2862e9a7318bc05b85e50c0934de05b86391a6b19d42fe419b8116066a699c4d10ade171a107c20d041e16ea698c1e50a1d34be17f83229a5b034c2834d2b841200da694c48509d1349e08f811d0b7534961ad835d061a0a7a691c5bb1a4300c401985329a3f0544259447d859e0a7a239c473018211f268ec4bb1a37120424c4d19803a00cc1d74cf9840e08141af4b17863a044c0a04a69870633e2533c08f089e0e0c2114a6594ca299c2ae856914d9299e539855f14d529965348a670ac62992586cb0d162e0f545874b0d96262c6c1ec8b0c9a2f02f406085009a2b030406881f296270f7c1e98b12878f01ac1e34d1380ca03d403e46118cda1842688c3010641343e06380cd006d082610382090b753436035844f078d342e22884229a130c7c0a04d0783a61402682c5bd0bad340e07a8d0180ca0fdc03e41fb821e050a0fac1fb017a07d267fc44d08f533f606781f699f703ec1764cf9811e113c20d4cf7889a11ec05e850499eb074c0f84cf1811e0df46784503889601ac1f3837b079113fe28180d109fd0fbe22583ee99e7019407c83f500f933c6218844908350fbe1f7847a99df090c117803699db10042734ceb84160a72263c4c70b9533a608f819699cf1234247803699cb082c167825c99c712142734ce1898227ea66fc2d50561) (q (ReplayFast.packedGroup 6 0x1ac0348ef38a42155a778c12b0e513bbe2bf85508bbb17741244eed8b6a16e410a4eeb854a3ba6183835a9dcf07540ac4ee583fa0922771c04701da01f2770cd0f07913b16047808d0af63b1276fc0d1018207e276ec5290aa135ee21a861d86fa106a277c4ef033517e620185950cba19520bdc351055617e40bd8003002235ea2fcc61d0c3618dc2fc8283000a025a414c38b0b751f5602b83b1076a12a41fd467d8cfa1f543de812b11211f56093812f105119f63ea8857025224b233cc6790d2604bc33e46ab9dba1aac09586bc9dbb04a409386f09abb019c6ae4edb812a06b276cc5690b913b5e28d85369dab169c29d4e5f8a82016472f4ed38a460a3c2c14ed1881a10e2767c305026e0c92766c0a705893b2e1c883a3006d36b600e8dac9bc7023c0468de2847f0224046823f058d3b2611883269bf337e403a4ec789a2172a762c5850e5d3b0e047808d0b5e161a760c1291d493afe28f85ac96db0abc5b64ebd811e022c27c4ebb86ee177a75cc15117dd3ade22d850c9d6b08e42a04b9d97522e740d08b30967f2d641a88b3e9d6708d41614eb185e23aaa757c2f1062d3ab6044808b03793aae09383169d5308746bb4b3f8112022c59f4b9b8a3614e25acc08d17362d640d081a3174d2d665cd8089011a2cb40cf8b588d7f023c0458b988cff1afc754867f025e1a52754c129024e1bca35fc67b0d5a04ac35f4ea797162c8c0d08b8c9d4b120425f849a9d4706f4750c123062d301e28d8281080215f2602c089011606ea5ccc48b09f52d36044808d058d2cfe5a6832b17162f240d28b3e969b02240458c05173206945a64b9b811202340458b4f180e06945cd4e9f86d60d943814e138886384a74ec47b08713a6e01580c302bd3a66241849a9d2f34fc0a94e9580a602b2108c211042616ea749c507017a11e2748c0ff08f13a3e07882bb01593a3607d8e8b83a60352744c2cb05723a1e102829c8097012c03e4a478ada15a452645638ac6159c2af8a469d0b163452a4e83890613a2740c51b0a7539fe59c816b164539f607e80ef166d39ee01d8427013135ee1558d7a9cd301540a34d7b812e17ec6bd4dc1839204240bd4179808639a2004c4450af6037c21380990be618c43288403080a002400a8e1702f20a222fbcdc10bed39e607180709cef04140848b249ceb016401b4e7383fe0ab46bd4e718a5618ce2e085ba85b30b643198d7a9cdb111c2a283c09cd3109c157809b1aae0b6a732c59d05b938d60ea811702bd1e9e2278e688f3f0254217479b84fe0d623c3c0f101591dc618383588e9b029c0df4729890212e424d46d98a3214e2363c2310641052e0888194828b052c00e81448d3b1b64363808301021a740d446d9810e020c36c84eb0f0d1b663a68e710f3e02040428e350e9a1ca40c58e710f3e1b640418081010a39b45a782950b161e6a36cce3d0f4e399436c874d037a062c394c3650e511b6673986d9014e1dc2739ce590e9939b60d98e6d0f3639c42c5879e9ce338f42ec87a69cdb38f43d385d91cda104c27d8e6f8b6a1602736c79f0ee3021c040842b0ee139ae07984788d3b079434e4e6987060f22733c0a705910ede2d4853a875b0eb401083b68b43117c2b585a09ccb17643cf4e6381e602b2730c053086a397e1be83ae9cbb122c2554e5b86020d7a72cc081010a38ca72bc23f064939560c581bc9ca7132c2e54e518b6a150402c837f075d393e11480369c9b0a541af44bd897a126a725c5230b01392620984f49c8f062c27b4e4585de0c5a721c527006d39060f685149c7f149c29280369c7b130c2e54e3b891613d26ccc2e11b3138e625b85ca9c6f04f41924e358db238ce16a82b29c6304bc0d54e2f84720c82716c2950b0538ae29185409c530a541ac4e2785e60d52712c205053d388e04380810855388604380851c3510ae22d842a9c3f020c0408e1d83d606a270dc51b0af9386624184ec9c2f021c22286688c430dec1f483c683df07bc31080969c2b014c0554bcd839a072c5e64e1386ee0f746cec3c11b3a01d26a9c1d301fa354a321c5290b010dbe1b886050c860dba708c0470155383e0ea8117032938362778ce89c1716642a285949aff0dc40e38d7e9c13073419581529c0f04440e781af032935ae15481ff1ad536d62988db49c0b11342834e0389c613fa700c485096137fe27185089bfb03ec0fc4dfb819e07e21c3c387070a16ea6a2c0851a8935ce04283511ae537e669e82489bef36ec1d74df59a7a091a6f9c2ff064137c602980a89bdf0ca40ae4d7d9afa02626d4c0671b5137b628c853a9bd7034c23a4de986a218543188de700220a226f3c351039605ea6f2c1430296044c1904de38a52161a310c5f50c4137866dd83b29bbf114c1e74ddd8a8e166c2ca4ddb88a60f326ecc5230b0d182e30585f69baf0dec6eac453078d36f61568dbc9ba7112c6e54dd18a7e16ea6e7c44b078d373622584749b970dec1e34dc9806a0ec232cc6690cb1371e1bd83ce9b8b08241224d6b9ad60a126e1c03102320c8c1224dc18bd601c26dfc0f3086e02b223bc0f308ed36f602181ff012e17ec1424dbb87020dfc2dd4db985e20c526dbc0fd08e936be08781589b2b120c24c4d938952136a6c6c3d1079935360b38d4c9ae30f4426f433f81de07e219bc3370b660cfa6b0cd610781) (ReplayFast.packedGroup 6 0x8479bc29f01a6107279ac54b0bb913b62d384ec9e67062c27c4f3183163cbe27b85b906bd3cb604180851c4d3cae05f80c1053e00d420e4f29853e0b2c13b4f278a3e15f2792c4530c413c8e091831a9e43062c73c4f1f860e0ce22e6c5690b993c6e2db85569e27059c3094af786020d6a2eecaf70bb92f06100824c96373c145834b0d8ad615942b78aa6949716342c58a4a8d371a6c586466f8d362c6c3378b1e8d372f0434d4efd8aba15ac2b48a4e8ac729242b18a4289df047c2774ef983fa091a708c0ed1c2139e624584f6999f075c0a54cb981be11044374c878a5a00da23ec20b08f92ff608f84f303352f8e2288b8589e214125aec52f082216025a5c03d1cf12b5625c8ad389862832567c20304b92ade14a82c08d8b0aec6f845138a96092202dc06700ca2e1402d85130d8a3c7456646c587ba019c78e8bd88a272e1402d85130246077455b83dd159e06fc033806b00d22d2c5f18555034a152c3624acf87a22d745fe4ab78a262e14033806515a62adc0d281dd00b6048c0df806500ce01a4567806b15b615542a486c495a701945c280671df22b4c56a4bfd80ce0f5c1ee8bfc986301ac0348554970b3bf45c24bd389e2065a0f7c1a501b607ba5c2cbd3170a144c0b18bf78d021a8a5e9c05b170a0f6c1ee85cc970b2e14257805a970b019406480cd0a0e2c725aec0cd017635c25a3ccb90af6325a587c43119e239741d7405b9e3a016a038c2d506e5016e587851300d6016c5a38071189a01ac1e880cd01760f8c23a8c4880e301ac0388c4c968f01ac5ae80d900ce2f4c0348c3102463c6c0e6861280e30f8c21b8c4880b7016c587851302da0384035806700e22fcc0e2806700d62fcc0348613190501c6587806b00ce0f8c5fb8b0f07c601ac0348c87161e144c0e2816d01c2184a02dc05b038a2c3c289806700d605b4070803d07a2033405d8475084a01c421b85e9168e17d4667405b961e144c1e880cd017611d477c842502da038401e806b00b601c42f385e90bea333c2188e1717093be606680bb07a235c621b8474999f069406d80988c17010406d860a961f019403583d10d263be45874ccb855e026a663c3291a85302e605847a97c3080469c4bc187b60f741eb8cd895f30abc69b474b83163ba234dc69b07c20f8c667469b998e0f94665451389821a045e083d100d6019428984df161d144e2608bc117c2144c34d8af90a9635c234dc06b00d215142aa869b03da1d2a57cc06900ca2be26b8c68100d601a42aa8f1e9ab314842a04bc781063562329c6530c552f065e08f211ae22f1c2608f12978f0f6c5e34d7187a21a046b84f2187a21a041f283dd09be3c4e06680c900d6141c6664bc7819a3c4c66e4bc197820f7478a8bc69e3f17343d24bc1819a03240358507178115562ac85af0aa93c760648f07817607e2605c5a304f5182e0d2860a96a72d4c60581a316b92d4e0d2819f16a52f8678383e307c22f841e8868100d6137c6674f1b80d6019c5e9816317553c3620985809e0f13040358be100ca2c3c77ec3d11df31a0426f4ef783fa34e25f0c68117c135c625484e097c301941ea83d707a635c458f4701843a14f2305c0990c1604c2340c7011dfa1a040b38be11b3b12dc28746818e021a0406480bb1dfa07e45f084b71b3a2f3c0b684d71df21276240849c9b3b033406480670a0e2f5a57bc015000a3672380c0c9019a019c03287010a0e2b62380cefd02a2032405d81f9019a0194380850715cd1c0634080c901763bf40fc8be1004a00645e7870109ae2bdc0a383471e0d1a060648681019a141c77b4ad380d6019c0328adb07aa2b4a784c5190a6d3c1e03380651e193bde03580651dee33441f18b109def0f5c1ea8b20990b05445ff4c03825612825f0cc030d022f8478a806b00ca2c741eb8ccc97c31a0422a8be11806032405d80670d1e3c241a381f9179e1c140a88bd498071a0422a869317c301ac03283fa95ef16fc1a28ef68d033c543404693898a130434746819e0e01a43498c8900ce2ffc78c8af7019202ec0fc8c5302ce0d1c34046939e0e019c6428bfb1e32019c0358bf507b6032405d81f917ae03840b98bcf09721a4c033806b17ea01a45f085c5019a02ec03b8c030bde0e642a4862708f2165c2ba4c85895e3c1c78c816b15ee0d1c0358069190a1a0619586809e3301ac0338065163a2b642578b109e2f330465884af17dd3c560668f138192141a784c0c90176019c7848f1302d605cc0fc8bd09e273c2406480bb00ce2fb40b381f918853c2606480bb03f23c2403380651e232c1c0b48ad09e1b3c147868ac700ce0194787c16115a13c360338f051e13019456f4f059e0a059c0b68b909e0b2ea40b18bd09e07059c6224eff80ce019456c8ae702c22b2a57bcefd019203342838af700d63bfc7818f051e113c2e5848bef02c62ef2784c0c9019a141c0338f089e0f3bf406480cd0a0e019c78385d51dfe3c0c784ceb90e1d2bde06480bb00d2019c0328af717c2059c0fc8c329e0f01ac0348c8b9e0a322c2a28c849e0b152c2a38cd09e0701ac0348f018b7a156277ecefd0d131a2477fc06900ce0cda77ec3470d131a241b386809df7062c0dc470183da1c025e7c68f03da1cea355c151179e2f642a48bd28cf31aac33c4ef98d2607b43a04ef780d2019c17f833c9deb))) (q (q (ReplayFast.packedGroup 6 0x3a8a7c8c5d914f23e3e7298aa09f0b0b9c1644f839c36251a7b8c0330042051a49bc291126e3a6605383951d323dbe06684229db30e2c2114e99811e0e541d48423006e0304068818703f206ea49bc27f07fa24b41fe827f1ef624ec70d89369a67386c2c58a94951b0ff47bd44ed89da15f24a2c2131edd23ee1528035084517367c288fb0b9a25145468e990b160e6c6998a349d33162c5474a8d95220e6c7638a36928b25147c282f911f617347298a8c9ba30bbc7cb4a8d951a162c55088a7090604bc24d839b0976294a546caa31152120c097849b073612ec52a49459f0a220c7c288fb1ba107560ea8117032d23c61b388f08f8303f423d45cd91f63e1417c827f07fa25143e085cd151a3b6454745cd9f1e17344538f71114117360978f8309963a642e68a929f073dec5504945928a253c4a1894d1ee224c2627c1751ee923ee7c282f914ce09fc1fe8f83018203442248c4f1f2a3e4447d8f950b163dec7938a9a9f23299c7ca8a8714ce3e541fe8f909f2f05d41ad4f958a423e1a627c1f704fe313a7c5c1eb0359313e1fe8c4f0f831f042c58e1b1ef62a52627cf8b1f2a2a3444a8a0903d6313c2cc8c569f2b3dec7b6889a9f2714642ae85369f233e3c7bd8a998b1a2a627c7cf7b153d3e36241849e9f1724b47bd893a9787291422f8bc2950f2a1c5464f8984f60ae413c4f878b7a154250eca230b1a2872543c58d150d29362c5859114992a262c5859115113e167c1869b88ce3d2a337c69b0cdd246670d89188f7704bc09587ba9f070be47c0c37d08453dfe2b685c89efb07ac2874f7b8906139a4f0c0eb0cb121de2758a1085f321dc17c49dd9c3627842c489dc9eef386c2c589e09ec7386c4f14877811e103c053887310ee06f427b84931ec60b2410280551ebd3d8e16582a5003e051a43bc8730816103c0c48185014e21dc7b182c890ef023c43b4f63939e0b946cd49cf804e032c1524877840a08cc7af487383163d8a25ec027040a366416442f985f213dc2d885b51ec612f443b887308163d54207827f07fa1f041cd83c70ab623ee2c58f271511220e498858b126521de13f83fd10e6176443b8e1b10eb38f45424873939e0d9450444bd85f23d8c7aa84f7092616d42d8847f081e023c1fe8875110612f47bb827f1c36154c2c58f27154912f643b827f07fa386c47d85d9097a04bc43944bd897a23f61b289e291f73db443f487386ca21ca441c27f07fa220c4a2839b0b16347448e488384fe0ff44418877886221da441ce1b11f60d94484487585f213dc23f8f6311fa21d44414f7787523dbc7af4f7189961732525ca4b14a121d67b6836510e93d7e15280cb006d220e44184b91ebd3dbe10285409ec713dc7b0c5b906b53b6676c8a809ebf04bc24d49459c36162c4a24f5d839e035217cc43505f13afe097831a8cfb19f424d4dd19e9e3afa4e6c05b0dd90be621882f88f83386c2c58a828cf313242658a528b8f386c2c58a1885f313cc207808f07fa19e47b582f90b8e05d413f892d1eba386c71389cc85f319e47b5808f09e6103c17c85c78f82171a43bc5a51d1215023e0c5af0efb08d42a0467d8b4e15f22e3c211054a032c1658037059204746e842f99ed60524279817504fe0ff417c85c70cfa12e43be8e1b0f823ddc7b847c19c4e21ca3becf651ead19f62e785d10cfa1df23bfc1e51005171e7b583b30292023c7aa817504fe0ff41088f6f054a0b2c2d2855507d2171c33ece1b0cfa12e45e245c78f8221dc7ba8f6285f313cc1fe877f02ea09fc17c85c71e970b9c2d242f98b7e16f417c477f9eaa3dac707808f04220a9406582cb006e0b2408e82170b760d0428b853b1e951df63e08bbc8d73389c4f446798816103c13f808f03260a4433c877d0efe3d8233cc291032605d4207808f0cf20e6c1d4803700b61bb435c8f770e7519e6205840f011e3d7c1488193081e023c1ce803700d601941fd8679096e12823bfc3a9006e1d8e02d87628efb023c1fe839b073a00dc3bf8e1b0ef93de633c8bc49ec3023c7afc3b3003201647b08f5e9eef04bc7bac1eb034d3dce2be8943129a246c2b585369ee3389c72989ba9edf08441528533019616ec08e80369eab082c16782a48b8f3d3c7aa85c690ef26dc43b8f6d825e1ca24dbce27136d0be67aa82f89ed7007c00e82a5019e06527b4c0bf017a0a940188194829304440a44f6783d6289a7b2c12f09413d8e43b8f569ea73d4c47ec8fd12193d8617282c89ebf0a340c880d49ebb389c4e7492d925a386c4984f5b89363d662d5831690ef389c2c588769eaf389c43a4f5591fa3d4e2be85a90a360d5447d48fd86ca23f22e3c9111212171c2b4890e9ea31324265891e9d7f172c4a8858b129d171e2e3891085f3243447b890b11ce0be42408ebe9e9f132c26687dc9e9b07ac28a4f4b91f60dac4764f49839e07da2fcc4450bf135160e58d449ae7072c6b94dc3821e370a732c0eb1cc93a4e2268e929c17111c7054ccb8b6e0d6a523c0431995157e2af8a468c5f039c3174b1388862c4a7a3c1d717c52f4e0eb8bd28d8b03c43624f4583a20562773c1171dcd1b662ae86d88ce7017c3394f4386020d62277c1d709dd38360eb8e0c99d70b3c6754f2b9e563ce40564f4180a2091279fc37d08393cf620f841d006a0e2472382a29e7709c42d24f39803e) (ReplayFast.packedGroup 6 0x3e6452b8a59043a0c54178855504ae260a461c59111a215544618257116f0d9c45b492188aa0b4c2d248ad915a3e6449048918a3e3cc44488f2b0bb2394c4534fa18bb2229a795c51f1e6222444ef8f2b06fa10742248a810bb2394c7cfc59111493cae4e7851f1e6222447298f2b1e713cf617885ac9e570ff479e8f2b1f3717644514f3d8bb2223a79cc5d9109d3cde10e8db89e5f0df420e84491502164442c4f2b9c3610b478fc2ad1d0120a61c488289c63164446f4c4f8b2229b2540cd591283155412f85a49157085c6ac48919122147c4e788aa925b11fc0ba84f69157394c455812f0bb23cbc0ba8e31012a3dd450148ab825e17647978c4f1191224628f89cf1156176449488b111222442455c8ab07fa3e644578902915722ac457c4cb1ef9224604a867d9e5e05d470e451f939e3cdc79c851f0cfa3a6413f83fd1c36023c4488f3d0316034c692467d8a3e273c79b8f3904fe24b4457847d04fe277c1fe867c925b0ff44e7827f1e6e3ce428f892c915f234c52d8f9b150119f670d8f270aaa29fa2adc5c11e3d147e4e78f371e723cac23e827f13be0ff42ec867d1ca6147c453818b037a13dc091847f093d147e70d857d1146145c28f818b154e156c2d884f68cfb273c72985d91e6e3ce413f89df07fa22bc33e88e114e23e6c555467d84fe0ff425c867c915f29e44578e1b0afa250428b8f869f37087415ac09505693cde01880331e6d22be45789251f3302542164f399e720df420e89451a1d3e461788f569f0738f45474f7f9c7a22627bcc35905de0c5410b82c105a63dde0f583729ed33da418c4f7385ce0b027b7c2570aad226e173889a9ed716444854f698b56127a7afc2e7042e0b027abc21706293d4e22485a49d73394c4a74e119c220b22751c493032613da4a1c091059125064a18f2712813a6675184c31d313a8e2e58e998bb22a3a33ec12f0cf939c60f58bc38972143a554c3071ce1273e4e78f4b1527112479f49df8706113c20e49dd88923d2a4e7c2f91e62052244dc23505811d0617886bd890a16b22e3c35d02ea13aa0a4c5c7029203447c045c785f20d740a4819700661a6c211414985f23cbc0c8819302ea102c20781490b8e1d0435e89cf13bd171e04782079b32226c160820706b1052617c8f2f0bb2171c00c814913b9277e17382c493bb12e426e8f7893af10cc2d182c48b8f023c17c840b1e5e06440c9840f0b8d273e0488e1c9137366401b80a50589171e6cc82c1058a0294112803686af170c2dd428b8732137c44d828b06ae3d54533827f07fa273c23f85b10b6a156c4eb85c706ca27724ebc4e713ad273e14583571d320e9c0a084aa86af0a2c1ab8a8d074e0a440538937926e26de0478ce709560df409a8036926f023c1be84a9006e061c0de435786ae0a44047828b151a0e9c1be803712330c3c1ad48a18b7e0d1c2eb451583ca145241fc08f107d226e2188f4a8eff1dfc43f481389a2135440948778732137a3b3c7671093134426a88168ecf1304529435785220a2c546808f0b42339c1ab46b9811e2124255435786ae176c145829104fe0e9435c81cf03ee065c060803308451ae62ec85a1151a023c35c87671093044441fc37d006d1d9e1fe8e1b02ea12ac25b85cb09d62a5a35cc5d9073205d41fe86b919c62a4a35cc8770d7207ac3b384eb147a15b462b476789d62a8235cc4eb1135168600e8021097b065c068842286af0d5c145827f07fa17641cc837d0846034422481970222045c25584350baa173c19d85bb0a2e0e947b9857d097a20fc3b3821705920b4c2d086b8907f2284554883f024e2f0a3b3c5cd0d73212475c89a48b9b15ac29e44bd902e3ae44be428b84fe023c1fe848b081e102c27b81750b9a273c35c80a7031206141cc83a71ebe08141458211097a0b2406a83c701f603dc07f874d0952176c2de866f074a3a8c48c891a8d730e947a9848b09ee17343b3839913be05d413f83fd0d72389c7bb47679ea6122c27b85cd0732277c20783a5091613dc7b5808f1ed23d540ba827f07fa3d243b38211054a3d7c16581110956175403e827a8ecf16f42e78e5d0ece24dc7ab89b703d612a42608c529ea7122c27b85cd02ea09fc1fe83a51ea53d8e08881409dd718842aa49df891613dc2e6817504fe0ff41cc83a50bb23dbc35c8e1b13be3b1c77549df9c4e3d8a35cc6b9126e389c4ef4f6f87fa3d4a775ce271381277e7bf89de9d471d9c49bce2713851d9e71389dc8b9b103c13f808f07fa17341cc83a50ecd1db602d876c8e77016c39d4767926e386c02d8766926f016c3b448fb82463dd22e6c19305220e9c01b42f985f21734053893711f63a640cd81bd1cd2051c164801f05960a9274cc03100660a94069842291f7033c06888fa93af275c1b28a109a67338c5504a799f06253a49bc5cd05f23e4474c8a79126e029c13f83fd1a6615f42d484ed02ea3a8a236c46d01a929e653c8e9985223a62546c0291edd29e6148828d07fa29e45468a0906ce13ac4c681751dd529e653c8a93142212e405384a10932048c76a874d042e077416482d306e53e4617c85cd052209fc74c8f911f3238f47cd4f9d84fe386a7cdc5d907fa2a3470d8a849f330a4474c827f07fa3e647298e1b14e93e662ec83fd1c362a5a7c8c2f90b9a029c49b83fd1f2213ac27381750b56)) (q (ReplayFast.packedGroup 6 0x313a542c2d5150934ce0ee81b8912b02547c5485b85aa3dda103c2af063505260a4885b1e550526103814910b617641fe8d330b960e64424485b8bb2052424584f702ea3c841038f79129e243444a885a9ef3081c0a48f21091613dc0ba8e3d114e28947ba8127109512f679b89a6840f176410384bd1e553dae13385549ebf265c1b38a149ea7265c79b88d89e73286c546c367133912f60a48207097a0ff470d827f151a0e9c1be842310ae3ce27a6c04f01e202a225ec149097a081c1fe83a519c62a5a797c47d06b138c603e827c897b081c25e8f2a926f116428648138b56139a25ec8130292081c25e8a8d07fa386c13f83a7086a215c49b45a1843a14ea25ec3fd1c3609fc0a48a8d0b9612dc25e835d06b2168418686b8989f313c1ae481382920e941cc88130b95313e13f857c897b16e4246848f097a0d825cdc5b706b12aa672e88fb86fa1b3602b83b0840f052424584f702ea3a8c79082070d9a2aa447d89df06fa10742248a81189e38c453c890b1f3d2aa60a483a5040d29e62c88a2093af149c11485408d9b081c0a483a5040e1b340a48ea313ae0df420e8a790b95275e0a48f2113be3cba366c14909163a8c27b89df040e05d436689d706fa10742248a811c72397409181ab0b2227fc04a88c693af38e472e83ab06fa048c20e81ab1a1e024411689d694f312dc72e83ab0246343c18d85271201275e14882c691f73cfc1d5837d1a1e0c66293822d0a81081e0a48f21040e122c27b88fb13ae29e418c83991552213c446821d173615844528db910da095c78fcd0d0aa92aa655488ad11912aa61fe848b09ee10940ba834d1c3638747ba8123025a12ac25b8f4d1d02037c10e8e730bf6026a18cca7902923c84103848b09ee23ec4eb8319115a213a18cc20711f60ff418c8a031f32232218cc319029129e60a488fb14363c844518319891613dc0ba831893af05d41fe88b110be251c4888a7903d63c7c0d4490b812a3872484c5c104ae0d0247dc1491e423a8c71c8e5d0dcf015c0a046cd83d60dcc169828b9ea63cfa103ce3d0dce102c2078149091613dc0c88ea31e42023c14589d7040e1b343ad88fa8d9b023c7bc86cd11f5081e37c820691f736642d248ed896e23b242bc30d06b11b9e0a4848b09ee05d479083fd0dce215c50d851b0afa09fc7af8e8090af122c42b831906ce21b242bc48b07fa0c1c3cd8e1b1e4e15f455385170c651b9e3738857029123be0918e4491db048c72e48958b9612dc47d8e5c90af3a8c79085cb096e39741be812300ae107418d8d0f0182085c1488e15058d1b9e37388571212277c1fe8e1b1ed609fc4e7835890af215c4ef83fd1c36164413f83590b6616dc2a8836711dd215e1b388ec8dcf215c18381491e423a8c245808f0dce1644554890a90af052424584f702ea3c841fe889510ad2aa62e08aa90b76107429680c1006e385474cc0591f092256183889490af215c18cc1eb1eea048c6ce84aa8293052418c8e989edf08741db43198bb20c6243ac3070b7e16ea18cc31910ea11247c048758632052443a8f6f1c7a16445454f6f94ce2a02795c37d084121d60a4831910ea0ff47958ce314f93cc618383609e573cac1fe8f309e73023c2048037061e0d62798c51b0afa09fc2e34f2b8b9613544134875829221d275cc2d31185393e1b38990829317640a4831907fa3dec7c743b7876e0c520a4c5d902912e6e4278b9b1145368602c83b282930c640a48a6706fa108c210846715020ff47298e4e93bb13246ca455b84ae156a0a4c14906320ff44ee8f7b14ce0ff472988d91b4208742c88a9d1b72155412b899693bb3dec729893e85f30bbc1ac4149863205244ee841e8293052417c82e71d9939c614f83589c9f16447bd8a9c9b433dec54b4b9b843a2e6a4e7c5b30b6e154228fc4550b490c662ec83190a3e21cc7bf451f8bb2147c4e78319011e3a8c2078e4f1ce22a3c3c185911b422a2a738c51f073639c47638a349ce3023c28f8ea307361d8c2078e43042e39c2542c373150a0ada721c5410752390a738c3fd062a16a4177879b0af9393e28f89cf06320e6c49a8ec71229273e2ec89ce950b069418d49cf939e0c645428ad395a6172c5064a859c9e39c454284c3151d2a167388eb909862a1275cc4c311a939c673885cb151d39c673885cb150b22b45424e718b962352727c93503d62246261850e8633176428f889110e60e6c18c8e531a3a2232496c5c10679240610b85408633147c448839b1ca62404097892d0bb228944fd84c9093616442d58a2111560c62496c901025e12e40f581a7125a126a480c51f11220e6c7388d1d120136866ac83a91c9d296e2908a578b823dba448ce531122295c4398fa094af394c44889cf07fa296c52b8da1115a3ce26d0c5d910bd296e4398f9a94af3e7479848f1843a3afa448cf6d112122b610e8e809123224445648d191e22432461c1dd06e522b62ec8eb8912322442ec88ad1ca62442457c2eb1b4122b6457836711e922462ec830707fa224444ac79b1c35224672989468cfb08746f6451f8a3e3cc4448867d112a164444989df0aaa095c43d836710cd19f64e788910cfa234c52d809507fa10b233ec8910a3e277c4e788ad06fa10742248a811186164452c80950cfa281a461c59111a122b644889cf07fa277c45685911186) (ReplayFast.packedGroup 6 0x1bb634986ed1a3a394c52046ed8d2627b47dd46938d260ea42ec86f1072a1f4c24a825911061a4c1d485d90de20e543e984950dda24ec2c5893c8ddb17644ee84950dda3ee467c47d38fa63d0a349c2590d26245c51489fd098224ac40e49178d26245c68e8a2a922f1a4c4ee891693db0c044d2cfb906b5245e4f684b912562032349c2590d26246c51a858b0bb228da349c259092a245c180835b02ea3a0c12c89a50d2628124d2c91b134927c609c82430649269640889f113071334495c1ed0a1d246e22c8f9e922f245c48d85d91105246e4ee8a2f1235245e4958d1d122d12561898494922b007c01881469203062c7b047099f621bde02981bc8d2728cc4138459147912563498495031621cc2ec868119f20d6c2dc84fb08a23cfa24ac259120228243848521092a1bdc48a858b132a0d9c5094915934a260a384ca0912021c2448a8a591e5610042c889ff06ce261248ac2591dd205d448a8a598b223de248acf2b1d0610042c88a588e13240453b8259075224540ba808b15320e5466585b714c615047c8870899970ea43e9835895333a0c2c8898b93160d9c5034a7792021a4c1cd830706b605d43b083a904b22a6453b8ccb0d023a72665c54110ea085c23f8f69093204ac264881094ef164453b4a99860e1d843408e9d09d211fc43a4a098bb21a4a4c1cf2b1d0610044fe8367130524063498259120212542908a09134b05d47ab46f78d2616f429083a907361bc437b44958d2616f4290825910ea26947748187092a148443a82591ca1269618387610a420ea437b49018bb209647e38a87153226940ba8ccb120124561ca89149f8f176412c8ee902ea2a1c54cce8315322a7a504ca091d0628441b38992941328241b3898c934b26942c6899e920324046dc4f5786b615041778f5699f30e6c1d486f119f112561c884949f8b0b2c1ac4fc388a21072349cfbb03161a4c7e1835b07460e442dc830d061e343c20e84fa9f873eec34982590316332c72f8e5109f53f061ad830d061e3b2a7ddc6931c7a3eec12c8a7d1f7f12e468d4fbd84a2155a7ddcfbb097236547ddc259151e369452e4a5f840a297a7dcc1751d053ede1838fb586b63ebe0ba8d289deb07b41b94ec79dea28cc7638a7c9deb3bd47d74fb38256206a7d8c1b9037a03bc0564faf951e28bc52e4fad803e00d41d74fab809a09da7a8c40109d93bd62e584d1145228cc5178a348c6714843194e9d8a4e149472046f7872a1bda67ccccb0a820e5467c8e408def3bd437b854093df13244c0491586b60d74783830d0195244e489891f099224d2489cf5109a224523b8c4d113dd1a4e349887303161da428383a9081613ec24980cd018e0e5401b85b91f551da60618d248de3022404780b9018e3a72349c7710246096434987690e521bc23b8c69307361dc44e6825907520e544894771872a0ea475687d30ee13c1e04580231f4d2c6e531835894d7009c10a829701a928b625c84c3098a20c23e9c9450197032c720469384b20e6c26c83a90fa60d2c3b4802500ca019c05d80c90d26016c0a381f916361a3a3b4cf9d0ed1248e5318e41128a0d6248ec3c70aa9244e7568a631c8200c429384950b76170c1148d588fa713fc12c839b09b20ea43e980250d26051c5e2876300b604ac34747d3860e1d843b4c3a9072a390401883950452390a3b0c08b06b51bde1148e408deb130451c46ef82b20cda12cc3a5072e0eac12c8301027a3ab4192822f06b629ac72081831e0d09661d2839f0dde176423986f707560e5c12c84ff123a1bd434087d319ae128c2548ead1c8228b42e98cbc8ddf1bdc1d5839f072e0e943778301027a3ab4192822f1c82016c3b087691b4a1d92377c6ef0def122c790818b09f6114451f46f588b6117c48946ef872e0e94210825907560e7c27f892319a63e7426f8a6319aa1bd437b84010ddd248e12c839f074a3e5c4914fab928a0d7a491ccd3124624dc48d8a2f122d334e26084c3123d252626184c50fb9249e22885068fa7130426287d2923b252448e8a671f292476493893d129a24742008cd2929325342c889489f53249c49e8a2f1299032e065829e924734a449144c7898e1f6a7d3c35b06ba02345314fa5811602341ae4fa3898a20ea7cec0b9018630160fc8c049c83298c01b8d5b830e0d6a539cd2911b129ae75681bf03723a540c380bb006d298e186830f006d0cfe0dc833f0379297e165829e84b3096424586bf1e42062c27d84511a4a141a51fc3a51e7d28be2008f2a945b0c3429385ba8963017c6ad425987560e7c1d28e3d145a0964258839f145e13042c58a3e945f28bc1cf850d08b6116451f4a2f874a162c53044b19e561004258858b073e0e942608a2e896316442c583a514e629ac24284b107723e5212cc5d904b2298c5208a1508b228f441d4a518982143a51ec4d31c8109667958591080229b43bc8a0304b20d9c4c44a2d9c7a0e7c1d28f9d145a2a7c52f8a3d08b63e7a516c39f145a29442178511012207740dd81bf02ea048c537cf5909d1294622d845914a128b61cf83a514de28b47d0c45f1f3f13042864f9d8bb229c45128a5308b214440f6884a99a711646694f9b8b82095c7c7c5210aa50be617c831484b30c1c29085c106b616ec0458ce704b2154a692c0cf1a493de62c58a9a9e5713ac27381750b4e)))) (q (q (q (ReplayFast.packedGroup 6 0x1c164e6805b1b721c127f9cd1f004d27be07c827a89a313444f74bcf8ec6016c5e78bc29fe3168c5404dfb817e37ea7f7c1cf03353fb60df81bb022239a27f5cedf1b6e16927f4c057028d36462338d909fcf0c2c0cd4cef858e0b2417082a48487090c6774c8d837e06ec0998c8c9e1f0a041584e199e0a2b7c7878ac6968f392c4c6861d040a2d1a646c08b006d316e2918e4b0b0633ac78f4b6d991a2db462d4c91941a386450a4c659e8e0d6a62fc187026606f25bccb7306fa3f0c145ce51051613d25b9c37d0842108c23385a496cf2d9c6488b79055a31925b3cb6705520abc5b94b6796ce0aac62f48b386ce0d944594fe59c0a13e27f1c08f1c8606240dd4fe18b62154a555c18915553f7e16582a09fbb141c27c4fdb8596160a7ecc5231ab23a242c14779817a1de27ebcc6716fe0abc6514fd5840a0a8a7e9c3010645347e2918e5f1c952f563fc884b0fba1f2c1408e26972b2b2434749bf899626fa5a3c0d305392b2656b8baf1592059c5ca4ad795ca2b5c0b68bd495cb05840b18ae492ef347c5a38a2489a313444bb4fd188a60f227e7cc5306e232a278acf15006d3f3668784750b493f2e24981891f8e3f267e184fa9f8f13d427b841d0312343a7e0c18509ed25de4bb84cb130133be6778f571f813b1e68f8ec69f8304cc191495586ca25522fcc57b0bf126fe26889be9f7b28341b289d29f770cf47dac11b0b753ea61ea83e316053e8e2a085b706413de62a085b70a4a149c1928f69826600da7abc303060a00da7a9c3091ea536fe0298dbe9ea70c2c01b4f2b89fe13ec0c28507089a169274ec48b09f606cc72e4c87990e0cfa4a2c9451d3a1692763c9bb06d625ca74ecdeb05493a464f4859113cd394e09e83269ba3339c01b813509553606053843893df27bc4c847718ee227ec2648a0c8ee3132c3b84d3399460dc4621480f8972203a692c9af06d625a268fc36706ca258a665c5bf199533e608981150b75332e1858338990f074c0dc4b998a461df24eeca15141a27744fd4aab892613da548c8e706d623da546c235058d28de14a898d8a46160a37ac45307f512ee37a84cd0975253e54884bf1099252601584e4897712ec40d493191aa12fc3e548d3831613ea462c29f05961692461c8df043a252a424c37b07951ec613d804b04e91da62b08ab08d432694190469f890a347a272c01b028e3ab2014c2d51185009e71e8029118a009c50d84e5060e2a32272c02909c913567da8a96897b28dc694402980520c3c18685b9118a1da425e88d3096e12ac09d87b1109213541c7869f0d42298a3d8c7b50f62212c01b84d3071e294a469c5cb11a61da44628f6f11c1234e3b48029060223142e5894e897b1da40148307060212f44a484cb1262263479b88d29293172c25e47699c7a23144a4851b00520c1c55588bd0ed21d0446c4aab915a25260148301118a24444a4892b0fb929de2958c8694e714b47de4a59890a12cc0a6834093db08742bcc35b062a05d42d584e8805338f42bc84e3118a00a44f6835b02ea29cc517c4e9043a3b524f6ca2f129d15e61ad818b118a032e50a883b1f4624aa014c579027a0c9411b8227118a356c3b089ed0ec200a4065835893db08dc11389a519ce12ac1c784de934b089c11b80369107170412b852b0786155a2bcce3d097b009c46284bd0af20c1c79c4579897a139646280271556282454b8f2b0af2139225ec8c5110612f44708a2f11b112f644188c514ee27b44d282ef060e12f452c84830a3616b24d2c8c514ee220c5cc89a515412e664628a7713da220c1ad81751d063a0410e893e8ed316e43b449ed94ee1f4c18088c513da26944c1883a93db23144f68a149533085c7404a77918a2a3c28d8a77118a2a6449a818b11aa08746dc8ee913212a66547851b0fa629de53e84e51e5512f625e894e94b33d4c49f4a3d81d6167469b4a3782ea34cc2874a3585d611c42d24a2b868a28aa519c4011c3513966948dd109c928be28d84851a5237442d64a2b827a0c8a493c4c50a1923be095831a91a30d242eb48c591a205d444188ef118a34a450887c8918b34a446248ef91a205d444185d911de249c6948839142307b4262850e924f34a416a8ef50b1620da477c5d911de34a42c58a1091df34a450948d191a20d6c7ce88ef124d23461ad8301060e17644688a2b06ce162c4794a2b8b16243a493cd25067d1da60c58e4709f61da44934a2981ea06fa504c18b06b511b6228850088cb119423649fd843a0c524a6c18b173124ee0958eae924b0e1c1e74917837206ec0278146901f1304262880e804f009c441c18b10e61da41ad85b9103b249c27d47d383162bda3bcc0d108e91bb674880ff01a60bb2349c11b02b5125607e81f904b3034423c402784b217147dd830113e21d8434986ed004e00a40658f4284b31a4c1cd8779092a09645478aa10f0712e46ca44958bb2096424a87d3124a24c44a6845b0fb2133428647798ef21a4c3c18fbb0f1e1bb23c1c4950fa6162c2ec893c8ef31a4c1cd869304b220747dd87790f061bb23bcc81d1f761a4c24186ed19da1de240ec4950fa6162c2ec8fa88fa70c043e946ed86021d844f88e9d1f821bb42a047d3869238ba376c1871b011a4e37686930fa63eec12c876306020d6c0c389f10ec23a742a0839519dd1f4e12c86931d8e) (ReplayFast.packedGroup 6 0x32ca143c299051a009a04dc0eb08c500262bd8445084e00241558007000a100c14286370ca9002621382ab0af603ac2228009013617cc3188651050e05dc20249bf80ba363a4bbc03d020e067c070817d1bee01ca4a2c08d059e0352491c3e71bad247608381c302f9244e150829d042616023c7c45b0a211d6e1958c7a8e6b038c03a471f9c7a1d6a34fc5291c5900664088e3900322fdc06680c90a0e1a0434f46f982c605b45eb469f819202ec03381f90eb63bfc0f68bb102c62f5a00cc811004a00645fb81470282048c25b80cd0192141c38f86810df21a7c38a873500d23c841838a590f1d1cd66bc87348d3f0dac39a8f210d3e1e3a408ce3d019a03242838f190d0202ec03386a3098a2ffc0b381f918a51c7e340871f09861c7c26286a28e3f1c7c2e580cd0192141c340881100d63c7462581ed0d451c7e2e580cd0192141c3408811017601a438f86a303f207b4619471f8b96033406485070d02204405d80670d4607e40f6871f17ad2046340875a8ee3085c13b476d97de3c0c58444e5888e07f4272476587fa16023b1c1771a511c7e195854b0e2a17043d247059c5a0a545cd468f81ba291a308c10f1e8917e602f861086df071c1b744e58a9635842894207840e0dca268c2e7046209f2267c0571a32050a265c2351ab112ee024807c8937275c765434b80ae0eba175c2f31d550b46094849a8517148475a418197762c1c0b18bec80b7016c11c85410b6e27c4192813d1f3a2f3c7bc405b8516016c0bdc0a7046a3e1202dc28b074a0a2c1d484e102f600940328067017603240a381f90ec61db402d84cb172905ee14584cf0752275c1ca84e505a216d429185210a7e05ec555818909f63984205850703a63f8a0bdc2eb054616bc2db84e509c228b41e5818109fe28b42708cc102f6043c2fc417b89fe28b4270819d06822f3413285a5086e05ea0c0c5af0b6e00ac0c0811702220d2c1a0833b04d2094c6c88175087219bc0d88ac91a5220421a5ce611fee3b62175c34b05d602fc1718e3085d70d2c12e8f2b05d609d2168c9d705160ea4267839509ca0b44249818909f6104c151828b13ae0ea41ca84e50926062427d840b086239845558103033a134438f8d0d097513462a081031fa212ec28381550eca169225dc4e1069612ec3b8836709a112ee65d8c1b192a2dfc657843f0106072c6f380df00c6351a19accdd199a0f7458e42d18a82085c26784bb09c20b4427f892285a3275c168828b07520e5427283350236043c08c83570bf3055419f433585160e541e584ff099e0cd4270891d0a8213844eb82a309fe1d945b98cc104c213fc27084250b2e17e219ac2d113ae0a2c2678c5b1c9610c4206868f053a28b414589d707520e5427284e109fe1c1408d81190b760d5c19a8cc08e0b275c1458395075213943d3854108620ff401584e10e0a02f4025866f0b9629047bd8a388e0b13fc73084e1033a03541758bcd02f50b462a08217099e0b4425dc913097635dc4df42d1899e275c382828b07520e54272811f023a045c0c0802b09c213fc16889238e3e24761a58cc085a313fc4eb82a30a820d5c3b285a505a236423b2c26b1ff51c164eb828b0752133c1ca84e5022205d42708c5b1c960ff421887a7145a1c142e58c910e770d944e344e589ca00da168ccc104c20b422fccc9f199a33746448cd50a920ddc2fc468f85c61692267c28b13ae009c1d483951e0e133c2098f3311a6124c78a409f813e10e2267c28b072a0ea41d2873b139a1d8c3b6805b0d1e04ac26787648e773c1c491428b93ae0a2c11a82e711361504164808d0a4a148c029809d1f9a009472089448e3f170412b8552815b03b4056417b9712327c6548c2b01ba05ea382c66f00fa3b8c514428b93ae3fcc1458f9d0e3e0eac1cb87051ba11c7e02d871e8e0b1c1414583ab095239447fc47058e0a3564135825f04520a2c1d583970a423fcc5a38fdf1f3a3fc42a9891d1e3e01ac22985c11ba212dc2e589768e0b1c147f98b471fbe0bac145839707563ffc1e484751f3a32dc09a84a900fa19bc38f8f5316f200da38fc73b06ca1c7a7ffc3ab072e031c0668f5316f203341cb83ab018e137c6e84ffd84ca0d027fdc33704be15047f5c5b70b5e0cea65bc3ab05d63fea5bcc527045220b612782148e0b3fac10b870504d6097c136822904763fcc5a382e305d60a2c1cb882d096e3e746e8482d8e0a02b4416813509523b8441f8cb6905b1c140568b791dbe07e4061882c9ff702b47d881bf039e07e27f5c2e305d60a2c2a083ab0a4e0974795c34b00fa09e25a3c2e305d60a2c7f985230a820e5c1d58e95042e08a45a38e4b082e3cac4e6805b1aee1c7a795c6bf1ba220fc06a84a9155606240e981b69ca3398c2d24df78c2e17a25bcc1b71c6a2de25eac0c30a0d2de60db8e1902ea172c5ea44d986ca1f7a145cd191fe6347c72884d916f237dc05e80c10b4a36fc6db81bb03363cac1454df789b23a546fb8feb1fd937de2a085b70b5e37dc02b8ff99fd606fa26cc2eb1d2a3fe411d853f04da097c13583af1cbe0dec26c8a2d196f330c6578b7f160e32dc63d844307ba152406c85dc9ff30b8c17585410b6e16bc6fb801b0032015c4168ff79dbe06fa416c0d5105a06f27fac5c10aad3fce01385230a8208ec1148ff3072e3e747208e3d0ed9)) (q (ReplayFast.packedGroup 6 0x95c3638ff504f609e4370852905a6085c78787b4866b002419a87490cf51a5610b82c28cf7002419a86fd0e321a9c33d8eb10da119ee00483350dfa1c641788ea11d590cd619a867b0d2a3e7406180b903e2006c01581410186057c04586af0d66058c0b68bc88d670d9c34146af811e022403f808b164a2e845cf8b9701b200ec0e383dd088626fa34ac0c3005619ec0af833500da3e7434686eb018602e4015801b011605040f886b7024e2b0c5cb469186ca1bfa33dc5bf068e17643888e5b0cf62bbc2c683650e5519ee3ab858d0e9d0cd67ce83348ab3030c05c81f8866b030c05c81f1003600ac0a080c7018a030c05c86950cfe3574044808b0d5e135c19a86f90cf6156434846af80da1acc0b88ad68d2b006c01581410d2a1acc36e86b711420d9c35746dd81860224015808b174605ac0b98ea717520d1c0af46b391421a0c1b3868c8d2b006c0158141011e022404586b315722d7c1ee86dd0d22135c39486948dbb030c044802b01161b740ac8f051d4e0d1c0a886e28dbb0f7436e873d09ae1d0e77887428dbb0314044802d03c62c9c5d480d900760d1c70985430a9209745d246b3803600ac0a086ad0dba1acc3888eaf0d5d1b76061802b0f2e057c36e4797811a0d1c1a88bb48dbb0d440468b59174e2e3c0b3867a8ab30f7455c4335818e030c35f850082f3110c75d4009951a296c3cb83351e562aec2df83470bb2175c388879d1e56156404783f9018e02e423c80090112023436e854515fe32746478b6f1936098c2cc80df02f2317236ecf2b0b1a1b721fcc39b0de1002606380b904f60fe423c879d011a2af40478c810112022c2a385450012304255ec5470a8a31ba55dcafb0e221e5a546ca5b066a3cac046808b15da1ed43d48a8d05ce1b8455d85410b6e0d7c39c828115e2099c1388abc95e302342a28afe95770cd43cb8aed14b62a3417386e10f523cac3da808d0116097c1368abb05023cc439c4a8d818a02e4044808d15192bb606280b9011202342ec8a8d951a0bb255ecc6d0a92324a52dc79714b60cd255dcaff0a922bc2393c7190e4e1d7a55ccb5317551eb655d87ad15720aa455e47ad85560ab45764797866a3f8c3cb83651f4a3cac39785d90f43162c39947979f4a1c74381c36b0e051c9e1b187388ab302240468eb2866b0cd43d085591fc51c362d98f1a8d87022404581b70e1a1b0c59f87268ab317642ac8ec30b7a1e5a2acc5590172006c6804559811e02342eb82690ab216143cb47a18e9217642df808f011a161457a87978f3a1e5c2c887ac8f2f15742c587968f3b1e842c5879c87f3023c044843907f21bc257ac2570ab11d26046808b0ebe3cc4324c3650e710cd619a86490e921cac1b2874e8e9319243a4855d15ea2bee39c83650ebd2bd62ec875715df0d9439947498e4e0d943a446498c921c4618387608c930cd47ef86490a921c441b3874e95971c7437fc3670dfd1926062802d04ba023c57a808d0c9215142c2879c957f023c04685868c9315ec57843359fbe2bec7f98e9b17aa2b6457e8543011200ac046808b157e2b745808351066a19246b486171ce63704577819d034634245654335811e2c541bb844301162b740448abf00c6030c05c802f00360f0425783d1066a0ec41d9842509522b2c02081f9178e2b9a5eac0c717a92bf6063802f0186008c00d808b0a0e3e9c57e808f01162c5456e83511d892bf60468afc9fe716f41a38e5a95f7031c06280c301723f8c2e08afa9fe3170472d4fe38e320d9c3af4e5b84ae155c2db833895f7095c2ab85b71aba0d02575c08d0116396a36ec6dd0f5a0a043994abb95762bac1578afa9fbf031c061850716210c4601a803306213f4612b82e71f9b09dc7d1cee305913cd60198491186713ec61984f49e6700dc0c98fa69e5702340478dd89e3b03c40554f1984620b0217bc2f7024a0c5a78ac0f500951ee63e687e5025e1ee2788c4f11a0d09360fe824c9e0f16a418a40a181420b22781c4371c293bfe07d82c89db308143184eb58fba08744214eab913204ac42f4e6b908e04ac4a54e6381e206fa730c09d059137267738340990713ec66784f498e70a441af4b6b803e372217ac1d706b500266418c7300122daa056c2f5062d011e02380ac9c6301447314c098a52160a5a8ce3118122d42728c111022a13da6f9c3431be538c60d28b509bef211c25f8a8a936b26d41b5896e9bcf111c79a4c818a8e15146404bab97562cca5d1cb39174606845d74bab975606845cf4b5196b6067c5a84c09834630226c8cf1102e6059c5f64d8f806205026b0c10902f9351e108829c9a531144278861c996f138c228861c9953138c0cb4c9f87020ec264ac3b100660502648c3e71ba5322601d807298b702543e54c1b803a306a619c1d703292e2e0ec815c95872e2c0b38ac2985702140418b4e85b307fc15482d8983700cc1d84bf78f7e07b44404bd781ea359a5e7c33f03a206e25e6c049028d2e5607a81f8971305740ad80bd003a01f25bfc44f07060f3a5bccee304e52dce20984fa968f01641224a59869208e47d14a47827a34ba515c5b509ee13ec1c58fc29453114420d4931898624c24e6c2ff1455195612b85c10a52154a328c41909e918c602c883e886710cc73545f38b321432231c217059110160338fa7022e00da201c54b0a8e) (ReplayFast.packedGroup 6 0x35c5778aed01a9046e08d8331167517fe2a38b3c866317fc0198ddf16662e2c1988b2b0a96045c59280830396331a2ffc447088a26ca08dc63d023617040ae411b8a86045c59281cb06622cac030811b023200c42dd85290a9e2cb410083510bfe0a242bd8b350cba00cc012802b0c7a10ec2208447083a2cdc59984651b9d17fe04181030c6a35a430d85ff02fe111c22284e31666299c59a454f86b60a92198c3310a9d178e2238a8d156a0f5c2f185451679153e08d8119006209743c28b330a9a153c2dd478580620ee44af87a1156a2bc459d8451089a2cd459b88930f092bc65778aed966e113459d495f804a00ac31e80d512be2ad454680f9166d257e01580250c7a035406b803104ba111c2a18117164a020c576895f0bc52bb601580250c7a03540e18b3b164e39f4746878495af2cdc73e80f9164e2ad40b383dd00ed224e599825d04be150c7b58b29156a224c59e4acb8c7a0562333c0e102e601ca31ec667166e2bbc59d863d15da2ad231ec667166e18f421e8b3515962ccc56b8b3907e2343256bc667166e2cec0e9850b164d18f63338b3715de2b5c31e8af095eb008403e463d8c7a2cac3338b3715de2bd40e08da695eb020c59281d716752bbe07280e915dd2b5e2a18acb1666199c59b8af5156a19145938ad707e2142c59c4ad795962ccc06883cc95972bc43338b37087e18f45958061038212bc59c8acb164e03a459d81d7164a39dc19580830c0217e43168167156a0fdc31e8b2b017a012c57d466795ae199a57dcef916512b5e57a80e115ad2bd659d8aed8c7a2cac0e081d903a62c8c7898b268c7b2b5c576863d02ce2bc659181d91675038e07380e315df2c9c3228ab48c7b2cc4134863c87db111c220844516662cdc59a83ed1a192bb63d08ab48c7b18f456bcb271597074c59d4ac3957a2cba31ecb3d156a038455e8b2f0b3618bc31e87930bd635545944abd84ca2cc216ec59b05b92aee2298b3a957303ec6d44a8d84ce1e5c59747a184d22cc2322c04d167a03d403e8cf307d62cdc3d08b328a130b3c5968085059a2cbc02f80d3019e03ac220859d0c0e17fc32286170b2a15ec59a8b3b0a12138c2788b251cee0d440bf49e18b3a278252dc1191f6926d669e807493672cd45bf8b3292db059c448495f87ba2cf24aec2db165125561a6819d032923f60e38668917f021430048b59b7639d2459c5491679224e01f8e129123057c59148598022091a3dac0e500e91e86007879d965e09c45984797801e2cf2198c3311661199e6798ab48cbb02145f0465b8a96111c6b1862d07820054289464d81d60f5c6f3464188622a4a1bac00916790b6e1378b30849300040068df883c307347738b2281372c8c73f8612801f026c732854507aa1674075843f00c6003c1e0864d1ac6189c32e85711c163884124400f801e03ac21f806303c209261b4860083c30054003800f0b3a03ac04d82db054e15141ea843f00c617ac316866300ea09242ba8ab51656098c59482a9165a11f42bb8e0b0c8a181c0f0889081370f5421f863d0c7219046b186670cb639b4705809b06ea0ddc2bb8425166a3f0c59d4785965e03ac1eb8de716561e143c9c26116611e165978b3d0a8a0f5c2ce80eb165200fc03a85ef0c4e1d7e71e85748eaf144c5994753857e36fa3a7c09d037d1d261908d2f00aa050a3a1c2e71e311cf65a88b9c8e7323f450d472f8e5e25b41b589b28e5f0d9c1b2895c8e5726d41b3836512bd1c9e45988b506d622fa391cacf04f91c666218adf02d62f42388c16b02e205cc5c6470381c235ba37fc6ff055a0aa45a246ff96820aac5ee46fd941a221c09789108df304142fc46f380b20ed20bbc177058d1bae0c88af68dcb1efc449812b10b1136626c87e08dc70b9c370c217156d1b7607c84ba8da30d9c4aa46b781ee1ace026807c8d5b397c1d64691845238aa346c01f006a0eca33dc13d1d59192612b827a86a7078c0d341f3868634ba004c0090b96130c0044177803600b41a94009801205dc3c981f30c91008e35f8023011200bc015801b005a19ea324c6a70d7e1e1426680c3004602e4044802f0056006c016875f03f207b4324867b828632340a346498112022c0db8baf02521b420f9c6bf09b905de00480c3017205dc60286d082ef138c00486a7018e030c05c80890056006c045819d03ca07cc2828b61181a068c0bb8bb10e722bac0a0435385ce091219ac0c70186023c0458fdc80130024063802f079e0024063802f078e3e9419a86490112030c01580b903f2135c011802f003600b46468143069234bc1a946498b7a234219acfa50b7a0cd426b85d7068e0d4e3488aca866b3e9432480c3017207e400d802b028e022404581b70cfe0cd433d82f30d5a07ac5ac8353172d19ee37287231de21a1a324c6eb0e861a3219ac0c3017207e4044808b003600ac0a381b70cfe0c5c39486f280130cd4004867b0c921d7a357c34305fe38ba324c335001219ec57586488cf70bfc1a180c7018a030c05c85bf1aba0cea004c33515d62b2c19a867b001201b435986af0ebd1ace33d8335001201b435783630e311abe062802d04ba02e41a4827904f608c42ec82ec8cf70cd4575867b1e02095c2ec8de30d5e1cbc1b287528d5f1e84348c6910e0519ee004806d066a19ec57587268cf72bac39c834305fe))) (q (q (ReplayFast.packedGroup 6 0x2ca401f8201137d003610188b4800b0cc459181cd001e035c0fe8ab50c260ca41988b23039a003c06b80c103fa2ad473f8167164e39f407d8b2f0c422ccc1eb8005000200346fa8734801f078404d825b1666046c0078b2b03fa2ad4071805d06f6053c3008087166a0a242a1824905970f446864289801e2cac2ff869c829f096c599814f078e053c12d8b33089e2cd404383cb0a860a220a7c1fd156a046c0078b2b04b62ccc1e883e9029d07860e581e116490a2604d811b001e2cac07180250c7a0b6c6a1409b8236003c59580e303fa2ad419883ed0135096e012863d051202d40ac825a851307f455a811b01c6003c59588b30bba2cf212dc11b001e2cac0fe8ab501c6096c2a18b3d05b2177212dcb230236003c59581fd156a038c02e854b088e1a7469c895d1a85091e2188474800b01743348601137e179c316800500ee0544123400f801e046c1448b37004a18f43cb8b331676144c2a1825b02be2c8c0e685088513003c1678b2d0236038c59e859b0f262ca46b585770af6190459a400f801e2cdc034863d167611341ba80d4801f01a408d863d167a002406a8abb001e2cca08dc11b165d09361eb87b482372cf408d85470512019c0348b2316560f24126832b0e1d093614481fd156a01ac59983dd00d22cac1658329049a2ca41358b30849b093401f89b487932cc4144806b00d21c34135832500310a260fe8ab50c7a0f242f58b2b0aaa15246cd8b2d0bc6357c6a585e70c5601dc1988b231cfe073419583ed051118ae0fe8ab507ca2ce47928b3a8bd700240fe8ab50c7a365c55d8b3304be2ca416585ea87930f2408d45eb83fa2ad401f8e13166a114459d43c983fa2ad431e85491b362cb42f18d5f1a96179c1e48b33088e17721e4cd8d03fa2ad403b83311cfe0dec1f483c88a9307f455a843b0a92177455d8b328bbb0f742ee45498bc607f60fe879c85b70ca4195889083fb07f46798b3683fb1d5c012863d0c5618f459d81fd010e020c59a8be3164907f63228b27038a0b6c3228b270a162ce459d80e3167a2ca40fe85491e4a2cca2a4c43f0a9234e2289c4531b8d00566a586470a260054736414f81c6009431e85eb0c5a01dc16e814f1cfd026e59181cd013518ae0ac8b228bfb0fcc23a45e385962ad2198c02515950b2e0708b2715de2cdc31e8d6c84970f74736414f8652057a030c6131655009631a8b3306622c94012844316763d1c59a4025829e2cac59d8635166618f40128aef01c617f459b8b2f01a619741658501165a152c5e086530bc5009631a8b3300c22c8c0a78b2b16760cc459280250056092c0e28b270c8a2ad43158d53166e19345978edf1d1918ae05f80d31a0e06247a4424b80c22c8c0a78b2b0656092c0a78b2b0c6a2ccc2a58d4316760cc45928025005618f40438b3508a213c468b80d484972cec1988b250c7a034c1258087170a2cd2125c14f16560184591805f0c0218b431a8b330a96092a0a7cb3b029e0b3c5968085059a2cbc07180611646017c0e686070cae178c069863d0a01178e1988b250c6a2ccc27184f116262cd20a7c62b167617f41988b250c6a2ccc0308b230c9e053c3388ab502ce2c9c33b8b35010e178a327c62b0c9e2ad4338c635151a2cca327c63516660184591862b167617f408180310ce20734327467788a23c42338cb3b06622c9431e808717c62cd2327c05f0bf2181c6a083290c9e001c12e85430ce118ae59d85fd06622c9431a8b3300c22c8c02f8025005618f459b8d53089a2c9c06a81c50a0213c459a80870cd2179c56b8b3c8bfb0094015863d01ae2bbc06a844d166d0cc63c28b2b00c22c8c1988b2f01c60cac3d043318662034c31a8b330f0a2cac0308b230392040c31e82cb165a0d441958677167618ac30b8dff02fd0cc619886351666111c3c28b2b00c22c8c0e4808300be181469d87a111262cbc2fe8513156a257600281511a9d224e0308b230f0a2cac59886351666111c0e4808300be181469d854b04d63b9459447a18c6a2ccc22380611646072404187851656152c6a14331804a00ac31e83308f0b0094015863d0f0a2bbc0718b37165e0b346d18b3a8f0b0b640308b230392020c31a8b33166209a459e8ab50a8a362a3abc7a116550b6621d82d88cbb0184591802b0c7a03fc6cb832b165517b62f680768c6b2aec16c42dd8e6a001412342d98c6a2cea144c2491a8508061f18b3c82372af459540618236018459782cb059a2cb459582890c5608042a18d5e84030a24315811b00c22cbc1668b2b05962cb410087570236034c01983ce8513045c592811b00c22cbc1658b2d06a20b3459582010cba034c08180331ad2185c144817f0aee15ec27184231669018616c8b3300c22cac08d80d3006609541e742d980c22cac16c8ab500ba045c592811b059e2cb4071865d017e020c081863d088e18146a2863f033a0b741b881f1164d0b7607182dd16790b6608b8b250236018459582cf165a0d443228b2706e2038c16c8263165101860308b3a8bfb038c2a58ef712b901860308441088e2cdc4918b3280c30184071865d022e2c9404186050c7e17f455a8645164e18bc2cd8b3c8bfb197408b8b250106046c06980330c7a17f4599854b1bde350a2fec3cf078e150c1e885fc8cbb045c0e58b248c6b18f4283411b804a00ac31e811b0663) (ReplayFast.packedGroup 6 0xb84174874d037a2c4c2338d81081a1144205806919de002c0a4406980620a447f7406794b60562032c7ad16ce05ac2f14019902238e461880650e3e032405d806b00d2019c3ad86810d4600640fc834303da1aac38a475b965a1e92344c2391c5501960328688819b1d6c5f64065819202ec0fc80cd0192019c03285070ed92cb61a4801896573c342da8e488e3f1a0438f4ad183162cac7268ad111a52cae2dc8ae516530a6c1af46f780ae1bda593c29506b927262458ce8937b27244de845b1389272622c845f13912c966868e4a964733e4253879c962b149c10185409627022c7ae4b0d961a2df40758b74961b037406f8ca09603315c2858cda95ff02540004afd85522d8a57dc081010e2d52258c08309612bbe2c08aee95f330f45bd81a1182d26e61b589b895e3018c2238d64940b12145024aef9eaa0b12576c5bb15cb124c248803695af167461b49b38b6a26ca568c41914c527ae4f58365144d253e261894e9597137c5544ac3818202f42834ac18a620a4c2c14abd8326124c0904abb817a034423d4ab5829238ea201c40318fd1f6e19687c3025e1f6a4f0c44113c12ace2cd8ca6956303fc23d4aad8986131440d4aa58b72123424789a51c6d13be2778ccf09552a662d985b70aa52a366f88438905b0a4c298882c94d7104c3214695852614c410a468f81221a52325c68f1aae192a213c0df084d299e0b48ac0937f0c647654861937e218201cc039198528f61128233006d26fe1b2836b10c5109e213843d10dd01d61e88074936b26d47558129024e24d24dac8310f8a04bc3ee48e586ce0d9447249b3824229da4bbc5990b3630e24b0cd791d5e25824b6c80903d61f0a4afcf6711512576672898c8c4f04740cc41c38386189a4aac40f1e691c0e0e28702928b074c0fc47d980621f62499c5b51fc124be06c8c8888671124219491d833e2472486c069128903be0da80ee91670204615489781e63c0a449c30d14d522461858fba90b3110451e482b8b7a154a3ecc01d1f951f5e00e8dc282cb059457247b59a1a374c21c47238e4609ea3d0c3e71b991e7602a8d2a8f2f00cc0ad462d8c1e18b442c8e088c0b017c0e686048f27014c1be843507611e1606e8af88ed313c46854757827604d453b46458c8a0d52387c70f121a143c0f687d88e33371c1fd470f898a1f62168c48105a11bfe67283588dcb04bc0d3469d8d3a2ac42c88ab28d3b162c2c68aae8ce3025415b465d83163ec2329c5290a5a0a92327c39b00b5193625485ea8c8b02146ba45e38bc61bfc5a1463f8536085231ecc2f17be059c57946359e0e14e2315c3f70759189e0b689768c270c2c1848eca8bff049c095887a8bdf06540cc81d709e917ae02b8f710765178e04886ff17b60abc5f245dd81220aac5b6457b870e0f1a2bac01f0062050a2b3c0bf19f9158e01880351f5a390c1d9455f8dca157c094812f0fad157e4158127125d152e0298de08a93112420d45138376013c0dc405180aa01440de4179810e05e2284c111032d03be07784d9809e02aa1a2c3451a5d0fb61c383ca807300e458683ed0ada159c55243ed961a2ab429a8b0d0ed10f2601a8b5d05450dd614a82c686e30e2c210423d827208f21b7cf5706490cce1188df2847b08f40054331806600840a0432d865a04a4095885c865b225c093893285bb023c2288e8a82c72fac5dc8163160906061838fe682e3060416e8b9102e22b4216ec16b02ca2b1a16dc5b10b720cea16ccee709be16fc19d42cf9c96327c2c0400d80d20032144cd910e31096e18281331cad093618381e084930a6c765420187e612aa0feca99059107867238c6511a5053e00e81331f61046e14a858681c700dc298829b01c5040609f80590015038e209858681370e4c01b406f8b6e16bc19c4061828a386201fc4d906ce0dac3f840398ac6157c77e8a54804b014c41f400f881a190a000c2d90001002e1808324800b020c0d5400186622c8c00780d703fa2ad40e68001165e03ec593816700c22b0c000c00f01ae07f455a805d06622c8c0e680010c0218b430786690c3e179c060800516560cac3098d4305ba038c2a1806f049a371c5994005800a0cc459181cd03fa2ad40058039007e2ca4101800f017e02ec05c81fd156a009412e8543006e20fc1bd8b351666354459e400b800a0cc459181cd03fa2ad402e800f01ae000433485e7004a18f46a7896d164e053c73e4001801e02ec0128085010e2cb459a80011db22ca2000c2d303fa085c13b800f000a026c5938e7d03fa2ad40428b2d00020cc459180d719ca150c005816b167a167c1f180750bde189c2e58574801707f455a800b06622c8c0e6800f01ae355408d85ef0c7e0d9c732409b83fa2ad40418b25010e2cd40008331164600940b38d7f033a2f4c59d400586622c8c0e6800f01ae02ec0fe8ab5004a0ca40028b2b01360214043800b165a2cd410586311652040473e8b2702ce046a080c087166a003c0418b2503fa115455e81010cee2cea0a7c1fd156a003c06b820100e9046e0a98d3f1aa9026e19483311646073400780d703fa2ad402e86690c02187c307809b01c70cc459181cd001e035c0fe8ab500ba009431e8b371cfa03fc5938b2f1a9a0dc41b78b2512aa1c0a04dc331164607340fe8ab5001e035c05d80b9004a2cc41968333001a)) (q (ReplayFast.packedGroup 6 0x366405f8d1105393666688803f19b20c841938d1106062e5c6c881f5175a365e27f876c882b105454c4c07909620ec3fc8843104a301c3e54d9188322f024aac955066a00da619c4191865363651684dd1b1713fc6604d7f8822161a6bac3f704f5207640e84f6853b0a742c14d6f809601f40248326899f19bc25484ce9adb206422d880c9ad721b428a89a89ad313fc4118cd69a9b21342b58842807300e4526c4c11559292e5268a4a96632cc46a6482388b2117c4114d65875a2d741d94d639c7a206a62ac5470a8a31d220ac2550c86105406a4c018b0616140478680963f315458f81671801357e02b83b29aaf0af41af4d5581b203845ad4d53806600840a14d518602002c1ad805716c1297e15c8a5e800300f401d80009a9f09842a94cd9809601f409f83269937326c6a74cab874a11ca559cab31956167466c4d4f961632fc1eb8cb29a172bac1808fd31a1616dc295852d1a9b2e5c19141fb86420c8c02a81fa9a8b34543e04d0b894a16ea5f3cd45064d145622f8514969b2fac2ce8be682ef122c685837d09f50226046808902ee0b12480cb4d1202398406a4d4b937e016a502c48114092ebe01a82e7147a2eba685c48b1f9239e267ece1f0d952f7668581488bff1eec2ff87fe96f320fc6c047db97ba050a11fc23f198d0cb63ed832d105d096e166825c847f320411f825b137d22163ad82911dd91ef616082c919ca2de23bfc1ed110919ee3de81eb0efd026e09e809a820319ec0804563805a158a618c67b19f92ce62538c30963703f44a247d980661f6257dc08315f51b0e74d86c282f3018c0bc474985fe1d22449c02d1125092604682488bbb0b4c2ee4563803e158a47ec0e711f921fe7d28b38880b3e9420242439f4a2c6a09cc243027115ee5d6857a8f7b21fc0f687bc9a8b015c6f2421584a208526a1c2c9058e0b7c1524bc797821074068814b178d35066dd8d3f80ae0ed23c2c0810f091e1e3c3898e9a7b089c11b831f16a134ee12b83389a572dec6884ab38b322aca4e8c2511a551e1e1b589d0857f0afc3c34d3982b62eb424784aa9a570a4410a4803801216c4539875a8fd31fa41b388029a43170c67c41db83ea076a68bce19007d34261c780369a0f33941604d0181463a6259ac3fb07860ed23a1c2e7166a1d0a640c39b182d2cd66728231190106460c88b3509f216e417a4b35832213ea4f8c9f104722cd248cc19312312af61878abc99fb04f41918cef87420e3c5984ce9827208dc1138ce899cf15544ef8ce682730c841938139166133a605d8b310645339e49984f4999f0c046888e2506b115d61818574998f1d0c11882e719ca3f3260bc2e7046a305c1644ca79782397264fc39706062e5a64ec0f30589326e7d48b0507ba32b2649c2830da132365558c38980b14fc6024c8981820bb2640ce1104ed31be57284f498af356461cc9d7047600da618c1151fd111e605f80d308f1305e44b8c16985728b42e54c179c2a03c42d24c1187d6098c7794c0d83d62fda602c4a30b752f967e1814897c7225c2d24be1872a00da568c39515a111be237846701a92f766908cf897b722bc13b4bd385ce2ada5e7cac315192f261c78b32978f39e42288bc09227244c2c24bc18916320a5dac48b0b7511a6234847101a92ebe14882c08d732e7c35c4bab8b6a14ac2558b97827e2e5a5d3c50703ae13ea5d2c5b50eae12aa5d1cbeb02ce2c125d0c3070e2a0d6a2a5c54b08712e7e02b84aa973b16946798276973701647d54b8d89162e325cbc137006d2e461bb8af0971f0c1c6e4835a971b01646e2433d821e0cf25c2cb2f0b752dee11b8b6386b63f4c5b0c11102852d7e22d879e96b33ecc48f4aa5883216024b2c13d0cf625924d5c0a70375259655284aa8da31b444b286d106d626aa5aacedd089e190a151c21105452d4e0a88bf096a31d6c25546e79ca21b9a5a2c12116870e9c01b4b419cba12ac24781ff83fe06f2115caa91299026e05381bd030e3ab411e800b0456026a59fc13d1fa524267738908967b2aa471d4b3b84f22cec13a46b784f21adc13a4b3b81ee01f2591cee7179d15ee71a8bce86230c442bd45758aea0c9200cc01916452c4e00c8b1295db00645764ae580322b924d9c01913651e7600c879c954b00645524a3d803228f24dfc019137d1d5e00c8756915f0064457424980320922309c0190c250dbe00c836e85bb006416e45638032158a53bc01914ed009600c8024916b006445a4631803218c204dc01901352ce600c8f32966f006471f4b1b80322c6a24dc01909352cd600c8f78907f006441f42438032090a599c0191ba12cc600c8f56965f00647a94465803211924d2c0191349298e00c8a62965b00647d34ad18032390a35cc0190d7126de00c89b694b70064765490180323662408c0191aa51e9600c8daa81ab006406a4037803200da3adc01919cd1c7e0f183728e2b3b9c19d46ab9b723abc10b81230d47399c75c874c8d43029c16340e3874e038a32ec90111a5040600c81010916062c09e8ad116e61972328c01915ca194401b40e380320ec45b9819301c51a0600c8db48bf7006435045e39a1a190a141c0191c8107fe7f781be8193073c0d781f0812f03bc0da83990289010e02182ad03fe025c2fd82828177006409c8f6880d70a545cd811a80d3006405382c71cce) (ReplayFast.packedGroup 6 0x202c69888868a930c04575826b04c216942aa846b08d20f0c2a482f51d4626923e9c0bb18120a6c575800b09a2008c1a48c2a81772a1c01183490b92190c78f826518120a6c1308a7909c228b42d2844900161a2418083870fa602ec6328b5d1b6e3f3c4ee4a8780460d243218f1f18120a6c1308c2b14f3002c767813f107d26b65298a31080229024b3c2911e8525661b38980928329e451240bb86022bac4a080ba92af0c04714494185360d62499c30115d604dc1abc13f0d020d6414d835691a30d9c4d143578eb60d5a431cf550aa91e5e03c82768567025415947878a72210a3bcc4a104b51db625483868e671e9c2c0471d81a60972386c98906ce280a361c0ff1f8a0bb235fca250d0f0d9c4d3468381a639c2181c3030f8918ae49984aa8b93008c1a485da8a570fdc06643f1831e13da1c3cd531abd0dfe1bf836b06ce26b21bfc95706ca259a191ce05179d0c86340808d18010a8e1c38d0f1249011e2ec85c28047008c0238aeb19d20c04363856f004d076e0c58491083213ea07bcfbf0fc9011e01183f10546011c07b8395071a1cac39781db0ac21b4218eca89150d076e3978f090e5503de71e8ec70a560dec7c3404786f600d402385c905c603dc36382310b6603341fb88d081ef011c01182e3186203dc46885b30646048c0af803f097e076a07bc033006a011c0178a5b00461724171837f18620df431580cd01ee0c742e78dba863b0c743848321033606fc27a8ac31d2917261c08e3d1f0e3b1a15fc2d10e45011e71e804714b23b1a023c02306fa0e042e4837f004200cc1d6813d1ca63b243848321037e011c74a82bf017e1c8a2e4cf870bb515be297856d86fa160229cced50931105667483c98a5e0f246bf43f19f3a33a2190cedf1fde36cc27a42df84c6326a168c0ff05d9096e7278a0c83b712840afcd2506ca0d9c4ac40cd84fa096c13c402382be105411b81db007e105411b815f03b6008c06684150472085c0af85d905a20b7c25f8786860b0d9c50b42df8e5e1b6439542d190c21cbc39585190a7215741904023819a008c20a823703ea057c68282df063a2d841ad82d085bf0c8c182815b1c32098c1f8870c85a312dc6988860819b0334180815f16f61052066c03f082a08c411c81f502be0b7c4a08289145a09b41318d33019a25a41688862882b057c5f3432185a21e1a16fc15f09b90a962da8abf0eb5057e16f822700460c8420a83230a0a008c16f815f0642089c2ec841506460a9426844158b720c742554321864212a47e94321804612a419183f70641057e0fa82df0472089c011815f04c61054191850500460b7c118823903ea057c1318415064609b4314822709a2022c00488610e4e3a7c57c873305aa1c7220ac21706020c7467780090a7a1b0a0afc2df044e008c20a832302be141657584d082bf057c268c38f172d1056180832182be33ba181c1eb10150b7e0118321082a34442d988d119de0a9600485c91d8d057e35f815e83b70c045b1419996c20d6a024c0491a9903de0678dab0e4501262b7856d1081008e0fa804901722bac6b780f70046057e74d80c7018607d4282876d0d060dac34340f79d36345a024ce3d00921b1c2d9830101ee175c76340f789b6012436382310602076c26883031d9206640fa813f172e03dc64f839302be1de468287bd05be3c7415282c68ef30e4c2398d6882bf2aa45e040f7809212a4764404981ee01241808d2a809303dc0af8049064616cc2eb82e39c7a3b1a024c2e3009237940a1823900660eca171c1f5175a36d20afc4db01ef066471e81f501ee1de41808fd306b6333c0918da702ea02fc66c815f0bb20a243e28f751015057e1808ccf017e3364171815f0dfe09ea3bcc0f7054738f42ec8ec681ef066407b83011a223f4c6678227047204dc5cb80cf01a6065c15183930a0e2cf2151c2a31052173c2ed42a38a0e38ea0afc3271a1503de07b8217044e08e411b8b3100660a8c6b78263017a057c3cb87791c7a3414368803f149a03346b54797854603dc1318239042e12a41918a990ef31cbc3688d910a790a8e07b8227046e2cc415181f50f2e36d2151c0f7044e08dc0fa82a30952345a193c5bd09bd0a8e3cb8b3081ef066471e81f5064e0c8409f85b90b660c0c1518415007e1de46b780f7017e366c7718d05149a2d9c69988c88ef32eb4144441589520c9a172c0d3191106663bc823103322f9a0edcd6f1dc603dc16441998ef21b1c18283010b720c0c764813f166230cc0cc823102b613fc59d81db05ca3e8c13e42e586060b7c172841504b9364639585610e5d1de66cc823704721de46b249418fae056a3bccd991b221de46b7826d01f216923bccd910bb2366411b822716620e4c29780330eb608e46cb83010b76137c2e1864315520e0c4a08779032d365e6c885d91b32089c11b8b31006607d40ad8dc09b2336641138237166214bc019875b1b220c042dd8d971ade02f45618651032d365e2978aa5006607d40cb80cf157636ac6b485bd0e4535a6019815b149a137c1448d63072635a26c8c2271b2235bc05f852f05393646019815b03ea364468b4c33806630ca6c8c03302b607d46c88d97007d370626f8db5851200fa6d5c0cf017a0bb20cbc19706b5369e71a835a9b4730344024d999b322f9a6cdc25d1675366619083030b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x89e1cf805a8427131469841f3817a09620ccc0d10839063641d8401104901460288fb0829f06240a7413786f22bc208ac5b71365008e25c88988017008c109800b05fe170469d4023822a008c00585bf0692344411383011fa62bac1ad81111169008e08a8349004604dc0058333139a17642df81f3024608c42eb84b7093a0c7209bc00b026e063408a8349054a0b3a0c6c1150b7e0d2425485d68287135c4504137822a0d140054115826e002c1a1833315d6008c08a8ce916ba009a08ac00b068604dc19980231be608dc1138d2f06022bac08a83c506b629e457281110bf6103c1ab411580160d0c01181371be6089c697818d145a08dc0a184dd16c204545b98d8a826f04dc71e800b03e6048c516831e826f008c0cc81371c7a14240918a2d04720d944ee423f8776206a09bc02304b6089c11b8509026e2554011839900160d0c52684df1b1508e639489d283f70b4c4a1413f89a61452011c213027e07ec1808d111fa62cfc11c823f0ade008a11fc21303f60c04363813f004e084c09f81fb167e08fc6c6449f8dea1c6218fc49d1f790a2e05c807c83f7084c71e81fb00460bfc35781f31be6085c091856f093d07ee09f8213148e002a09fc13f04263444180835b046e3f4c5b08213027e34440fd83010d8e08e43758fd3024638f46d781f50516176418f84d11596137c1448e3b15863362145c13f0426344457583010046089c7e985db0b7e0a2a0fdc213027e34442508fd3044e08dc18086c7078a133c01185bf03f5133e57581370eb61a0443a800a894338f4109813f06021b1c7e9812303ea134427f84a103da3112152c02305fe16fc45084d703f707ec19d413f8a1204fc109802305fe0a942a484e104b608e426745498a1204fc2d88c83054a0df4641841d1f8603440a584f68a7b13dc0ec881c899f08dc3ed42a395160eec51c413f8426008c15285090a7a29642df813f0fb600743a4413f854a084c011853d0bb216fc28482ff026e04fc19c824f04b6098c45084d7054611cc2678a4a8a7b38f4152821300460ccc284812304b608e429e8c06854b084c01182ff0d120a9428485490adf16fc6a045499c7a1a2415285090246096c10b849f893e1ce2167c4db11410a9671e821300460ccc17f8509027e04dc1678681054a16fc09184d10a7b2844250450984261422152c3390b76093c1524533849e094c14e45099a5e008a282cfbf1515127e29d85a70a32127c54544e1978e20a45e044d190161f2c41288950f89128646488871406085476d444584ca0b2220ac8231ad90d5e19184f4863f089c28242cf81862afc0ac8fea851704dc09f8dbb006d096e6f9800a847f2bac0ed8ce884633e7420a42138686002a0ccc87712c906365758393172d002e011834900160b8a05dc1ed0429002e2e480bb031a08fc0c685c904620b9c164800b06020a2c0c685c901761d0c0cc8399031a172405d8cc683330634118800b0b920b9c164804f12ce255c05d80230692354c0a185331a4106361808aeb031a27c40c68027031a0c0457581991c6e089c11b856f050506660118349145a172c011834904b63ce425081230016065e10b8538831b06340cb8239073e35420cbc0bb00460d240cb8e3d128223442c88686832f063405d802315d617241a48197042e0c7c113823704d616940cc875b0401066671e825b1e7214e46f68df6832f0634180800b0426065c03c8198842702ec01183491265065e005812300460d240cb84b70b961de20cbc00b01760c0437f82771e9a354c0c685c91a7e11ac7688718831b02ec1808aeb0b92008c167818d047238ac4eb8356831b008c1a48e3d0b920b3c05d83011b4e2bac0c68217063e065c69e84b704260e1e4ac89fa842738f479c87d30a7a1584468419783ea28b4270825b15921e1a0c6c023069206342e482cf01760c0457583570aea0d6410980350062007c0cb85c317690d5e37f868314f22f6a167c26f1e761b74005418d8b92008c1808da715d60d5c18f8227046e09ac2d283871aca1d6c67885810b0a0b3c297868105322d140c6846e870f08dc5758abd134a1a04552435780460d2405d830115d6002c1c38ecf06ad0e1e1c3800a832f065c068842308890f161ad8a790a11085640581e5110d02ee18085c9042a02ec11882e700160b24145c1b306b502ee10a80bb004d08562e4830115d6152410a823105ce259c00582c9009e13440cc4215851615242e4830101763cbc2aa83c300462bac1a48215063e09ac1ad89a50b4a047c22a8201145a143210ac023069202ec71e85490b920c0479785551e720f141e18a3515d6002c3cb8ecf172e04fc53b8215112609fc17a8399083a38ec71e86bf0e1a28cc7af479780160c04575857506b629e45b088af0f2d15262e4854904620b9c5f182c894f3033c7384549860202ec7978aeb00460d242a484df1a7a008c1a48f1f0b9215541808aeb00163b3c09f84451c760bd422988af1739111626f8a4d03ea369c0cb84ff017a33546298c6b17fe01f4043844519c22c723e9ce3d13b9152601181f506920c0405d8f2f0aaa38f46d38a2d09c2152410b831f04de2b2441882390f0d1526180800b0aea354c34183c68177172457580231812190c14d82990176152400584d1004617243218c09053202ec2a487d3069228b468d825a93bb) (q (ReplayFast.packedGroup 6 0x31046218d050b3208542d2894e846f15dc67287330a0630bc1e88c410a8e166422085950ae2198c33542159c9638ac10a8c3f089e097c6e38e4b0a463c7c415839f07d228b4621422b889e34345bf839b0b822bb430e42159c9638ac2bb8535002b111c623801515be098c617826d186e3774335865b07a20f5462080f90892091a00ac54507ba00542b8859b0b3230dc620825f0ea630bc6aa8de6802b1514223865f0cca191c2f883c1000e0054617826304be2b7c39a8c3682cb2b24388821502ca05bc56642158e22299c562406580ca1c9a0ffc1bf112a06f20b8cedf0f81015605f8dea80870f341e580c115e900e671e8039008601546828a4d1b1605c46828a4d1b1639745dd861113690156021803900aa07fc5268d8b02e305c42f541ff8086228202ac8a1149a362c0ff8385195d010e021803909be1adc02580bd0e51010e01c80430c9a2c8c19b40438072137c2df84db02e2010c198805504f228f458b833c80ab16fc2e485d900aa09cc6d5872882e308dc19b40438072137c2df85c90bb2136c16c8393074e332c01b40399c7a00e410a82e70afe176426f8a4d05ce328c6c5825702e2010c68085eb049e2b9412689b70fb63a745774043949a137c0218331079632ba0b8cd8b1cba2eec0b889b4842b00e42ec8a4d09be095c10a826704c63b8c6618fd70dba236a10ac0390bb2293426f8d8b04ae093c10a823f070a32bc0ff805518ce234c1d684df09162b2c11b822b09f6381c14441ff9cba2eec0ff82a2847f137c5268043195e376c6604215949a137c1c28caf00861b9c15181ff0bd62eea0ffcb59077639aa021ca4d09be07d4621821503da08fc60640398086182c12b8039114207fc316864d04ae00e445084db08e62c8c31383851936306c3ed86f504fa28f45528a4a8deb136c5918627091612dc37a8e19101a3adc40c46f59dbe37f46d98fc08c5b00e445084db096e1db40fa82d9046e386420a850c8c4f13fc785892c85b307d427f892d16122ef40b68c4483ff095c01c824f11420b640ff860b84ce15fe1318fa285b3193405384db037e06f41c9857f039e060416c41ff84ae00e4450876d04ae00e445084db07260f2c0fa8497084a093c2bf84ff188a19ec0ff8c9b0c4e08cc3058a3c8c4f095c1e58c9b03ea093c01c88a109b615fc27f8c4504fa2ac41e58c9b0cf613fc0fa84db092e10941d387150c172cbc21b81030c160b645de873d02da2fdc2b08b0a83ff07d40ff457f807216fc37a848b12262d0a0ffc4ff188a2c245de816d03fd010e12b8039049e010c450862d1dc615fc26d876d03ea3b8c01c85bf009a306c1d8807d107e36ec1c08ac30b0238ec183862714963114662873d0cf615845fb462d84ae00e4450870d0c9a093c5a3862c8e1b1c3419886cc8e1b095c12781f508e6212460d8b47193609f46d581591c3207fe38688148087095c01c88a103fe3b8c021857f8c9a094e0df81bd039e2e52021c257007222843b682570072228426d839303fe3b8c13182670b7e093c0268cf3094600dc5978439161a244c2dd85770afe07d416c873d126619ec5fb80430aba1584445404398d22e0c64c8043183d07fe12b80391142136c129864d0b7e18b45d081fe82e32c8c5f681cd02e100e626f803884a722843b6839303ea093c5a38425092e094c127827d05da03c456183a7006e040c5848bbd188a05b43054933985a30d46de8b5a8c172ef45c0860b188924b627f8473082a32f2489c30b1a4523be5848c4518fa32c40708de691a73ad43e5417197da2c1c194817117762d2c0828e968b3b25dc628859d187922be4fd8d1d1419226618c803704822b4244ac1cf1bf9224e1b2874b13cd0e166ed8b7f07960e1427a40af8f9620940a289b5015e2bfc3e2489193ae0ea45f0487788de10e2416cb2f180920a61568c8e9047148c786481d8b7e356429082571de622441bd8c388fb708dc7f541ff8b7e2e342e482451e8207fa3e9c5bf0756128c1cb8b848f2f2a2c09788a48f0f087447747798a5e061c3408a3d01460dd231fc257001618fc7348bcd04f11d2644880368e87137c5268cdc8d130c24344472999961bba38ac393074e343a29ec2570e2a3b9c29e85bf0b720ce2308c7151dce002c591863f0c22245a11bcee7046e1a0a38ac257066d1c362c688188deb122c7868b730b6e1c52375c3a705051b9e1c983a7166518fe185810f0c7d1b76466856111bd1b1e1838e288d7f3d3c49a46af86de00da344c22510591a1e51e88848d07122c40e4651860e3e5a31fc2571259015602a8244881b1034489462d84f209f412985fb85da33ec73145a38b4610e22e5c29110ad01a610b812300d11726184824f0671169e7d284dc8b0f01341d94575830e0d7a2a4c5490b6a3c32199caab066515be5ae8583053600da2a4c41311a5137626e82828a630d6c18789168a2b104c653450985de38a2270c5191e79137614d824280d7104c03544d1842e0eda1bcc30d06f1133e1fe827f0b0d12c610e82b0894312ac5cf8c9486f314c431f436f805a2eba1a2c52d06890d5e195862c8693002c6e24345861a27421a1c52d17550cce75e8650863f072425842ff8dce3972099c03302660dba152c1e50359096e41f8c6e84b3064c0bb423983aa0d6a0ffc01d027607fa11bc1d91cf108c61d183910505) (ReplayFast.packedGroup 6 0xf7463f43858bb2193a0bdc0a7070a104c7868ac10b0a16d42db85af051e2dcc0bd88b505910fe60c58b2687470d1c29e43858312124c5b943018a92009a17cc52914ad0a26144896c85430a846d1417b9b021e9427a4101820226ac045874d022208d45684101973205ec76f8101072a0be2080cd8101fa040217cc17b07f2226476f84231dbe36cc55541019b020e6c23d40dd9442113c4f38101114a037454581eb0016252c3cb82f883f707ac1b981fb1f150be675786e50ca2268a06eca21020222940f5844f13ce0be41808425054e1e8c1b3836913460dcc774870502ea2abc7ba8e1d008203742c9886e86030be41538a210202229422789e70f4629b40f58301154e0d9c1b489a31dd20c1c363817506b22abc70e827f0126386c21385108603288408088a503d629b41cf8a4f08b2144217cca2111be002c4a58101114a0be4606820685f304041d14207840e06b20cbc27f05f104062ed83850202111c22789e70f520c0446f819704fe0a1c1268e2b154e08742588db905a6268c2d2830708d2060c1ad41978602237c0cb8a9d088e2634553821d0b0a0c541fe8812832f111c22789e70316065c59388de832f111c22789e70a92062c1538197154e38ac10b8f2300a1065e5108f371126268a080c447089e279c02d8aa7032e2a2c23288df08e22a740808f6f129511c61c2846511be016c5538a4f043a0c6c09184c109791196223844f13ce255c4a58301888e113c4f38bd30d8e085c6dc89a2832f016c5538a4f088e113c4f384c900160c040cb8bd28603230c29c4133847a0c040c38c5f1aae04ca223c505155e11945368227154e11c470d827f155e29b4238844f13ce128c2238a9c8947113c2e389e688e3113c4f383fd0802253454e4465889e279c013864f154e1194545809b12960b9c2688e6688cb113c4f384470f062a7204ec09d1dfe1d3a227c3651441111e510874b11a10b1614682c4883711941ce8b7887e311946c042a5824e0a921d1c3a311490ea63b28f7a8747049c42343858016252a1a5c86d025e264219ec00b0e1d0cce2788a28824316d42db8120866312a47f4420d841a0d62193c1831dd10c9600f8d8e85ff0ee417f826704da315463484e518fd0bfe2a28b0a85b309342a04273875209ca15cc69f14a508be1178e3d14a909ce1ca828284930d1c145422f845e27141248273051716fc5d04273868e09264bf836713f1090629085bd1a9d08be1b289f8845b3a145274203868e156a0f8c5290bc63e1a0c7cb251f2900061eb8000801b156424785b90b6a16c40fa84a3168206f40c18dfd001a122c2da8f870b06190c1398a68801b009c415800d0591053e2d885b50aa6123c2dc800d1ab1015600d828a808f011c1be805514d21084514841b1c5626342d282b904da053c12f8d1504d6326c4774055808e01542d241178e7627ea02ac18f1e8e080c02a825f19ce3f646048f1f1d46092202ac203031e3d1c1be808f191a0152057c241045a00da02ac2e7022e080c0c7837d011e07c402a822f015e1e9a117c14b1c1e0df402380af1a3e107471e85d91a2a08ba057ce0f0296002c2ec8a3504da09ac0fb8e19015d07c6101818f1e8e0df404781f08003000403941178406063c7a3837d011e045c0f8cea31871045e101822906fa080c744818f131a107406880c113be176402c84f31e8e011c04780371f8e07c47288117073e38f4117c26d04d6386464d881a8407063c169837d011e15046ac8e3d1c56149c2ec822f0756089c59b887f022e080c4a0837303d62182117c54106fa38ac20e80d10bb2149c2db818f1e8e08bc68c805b069606541928148845f38f41d1887f145a346c7de42038b5e16dc7fe8fea831f080c0c785408047130c01142038a4628aa0c7c37d011e063c22884f7092630e20c7c41d0a46160c02c8b2d1d1101560c78c38808f2a4c71584490c3a0b640478055008e080c17f86311ca238ac02c8333001616fc2d884f708e20e7c1f983f5031e045c2348ed31e9208ba17fc691152508be0b280af9c7a02ba101ce2b00b2023c291861315da08144c6404795260b64224861d008e148c7158059011e08a4572831109ed011e02a8471152638ac224861d05b216c410183e70aaa011a101c20312ba18c460483f1121901565498e2b0892187416c8523011e1ab42458e790622015410186b9045e0c9c4ae422f8fa6137a02aca930a4638ac224861d0d5a122c16c8e79062201542df805b1cf2122c26f86b9045e0bfa02aca9306fa11242918e2b0c3a1ab424582d91cf20c441e3855508ea03fc07c80550b8608a439185d30d710c462dd8209023a18c216cce050892187427880cf1c5601641be85230b062cb43be8e868547018c04384430c010a860f28bf6851307943bf4281804e0a82139c6e704160e6478f424d84e6053c02c839b047d053e0a7824c848f05a40b58ae8829f0a047188273011a08141238a5b00b20e7c7258cf10666053c58d8fec850309cc102808d04623a242d242738bb2016c126c20500162d1a123c0271fa908fe102800b048908ae10e822a846f0c441e3422b801623d210ac7cb05021fe200ace2b0aee14d47258215002a30fa10ace4b06fa38ac4c6820500b2148c6238009042a2cbc11542159c96113c1be898d0a4614d46238237078e311c1cf83e707d2))) (q (q (ReplayFast.packedGroup 6 0x338a147c28f053212dc173851f0a190a6671c84d7073e210c00580ab1ede1f2a147ce3909ae0e64412884d04db12dc75b425b814a2f7211fcf8716ba0f1a055c23f0fba1f44055836704921f3211fc5c5047d09563478e1c847f38f43ee422b9b4a1c3a0c6c18d1095088e005891e837301642a04191869623d2078c82518b61f12071c8c106ca2322052c0a5066a03c41c9848b074a0e6407183a714c60c040058ab504560bd419140f1814a0c0407884131656088c6df8bce81e317640528301066a0a3c0c880f1073a014c21c85a308de2e6c12a8e3d037103c6078823f006a090a11fc0a5051e0c0412d8a8d066a24640608ae5047d096e1478335123222442358467076600d4248823f8262096a078c28f066a029448c8891060211f414c823f01e211ac2b1826d04b503c621c8a8d0c5203c413b429988fa007c02c804d1e510a3e00580a5081e19041158149003e1da4462835c84470cd42098223032210e414c846e84db064405283010645091662a84028457052419a8413081e1da4531835a8447104c2c241c3845626720dcc0dd0b22229c5478a250cf23df2052c223066a070c0dc869b014e02941228e0d0261091627d85b918e62b92111c2e70446103c0478a3d05920b040528291006d088e2078031003a21fa0dcc1b91d463af427a84910386029435741c3832210e42d182c508dd06e6035800b029106ce146841a834b120425c850f093a14340e380e908821be4259413987ea1c8a06fc129024e23a2027c04f022206cc0a040ab8fa20d943e74099806a008412240739c6a2e2c06f403d96023372000c139015631dc63e8001088610f463a892318f100060e3807318f631f40558c77010e02645d984c9007a2da402080db034a00040dc805d124631d4031837715e2385c17f861f09ca31c202ec05d044506e601e8b69000201cc63d8c7d1246141463a403d80e631f4232803d07a206e463c844d1ae100f60e3807318f602ac63b808701322ecc0e18af300ba00f407082239a6a199a0e1c07318f631f4232850b18f2113421b83f508e906e663d83d107a6375c63a41a38c5e23f431c407398fa11940398f2518ea09b42238af280e731f47928c75099202645d9857f15e600f407080730bce071c0558c770886018c0438668800302645d981a5000104c65d384fe81cb138c21140af88a236ca055c099176602ac5b480af000206940d18527185d02be2a381c281570df40e1809917661324232843500a602ac0ce828f15e600f405783d107e631e407280730bd218240dc83b5092e113c09841b98372114463e41b9838602bc23284351d2a0c6401284c901322ecc1478af3007a0f441f98c7901ca01cc2f3805301560df46bd841d155606240dc40af88ca10d40578c79089211d2057c465086a3a5402980ab06fa0ebc3c98535092e02645d9828f15e600f40ce81c30ae231d4153808f09920f5c07280730bd218242f0813102060044057822318b10a3e232826d038731f40e18b69086a0b2a0dcc577033a303c04c846503720b741478de918d90b2e22882cb03862da404c84651c2a36cc0dc433394c60d7a165c1c316d231f422884f11af5070e63e84c3059630bc04c8bb3034a070c00042cb98f602645d984c90a7a2bcc1658c7507b624bc2518c0f0346156c2818000859714f463e8af309860e0c04c8bb303460b2c199453d813214f404c8bb30002068c293cc0f094719dc63e40df8d2613da000c0991766113c63c80010a4e31ea000cc7901be02645d98041099215fc579800118ee17dc73d40018afe2bcc25b8c7901be02645d98041012213242b88c750002179c2f486150c1204c46ce8099176631f47a38d95123a303a227c105020e113a199c09917660104264892f09461094534833309c6156c607457f88ca09b22b8c3e91a19151e21885468ab702645d981a3020e179c30a81cb02f9151e22484650bf9070e04c8c7b03862bcc29ec37d009a0fd458741c381322ecc2858c7918fa248c6788c7509c60f6c0e1450389c633c2272c0e71b3d130e7a38c0e894724bc06c8d7c8393130c35f40998132151c1f983e718f631d427284af17bd026604c853d18f504e66178c7d03a611940fc409998f2026461781390392128c5ef41c98a8e0fdc57980e907a2132463e85ed09fe138c0e2819d0992186c6b08c0f0222075c0c586ef007d04e628184bc8133151c1e8846507ee0fa404c8cf518f9026663f800918f22bcc07284c9033a06d40d78b69181e00ec49785e70bd218542fa80991cf6109463b837d0faa04e4198847102062f7c0e4817d196e31f22a3c5470a06203c63d454789b6140e2548c7b0a0614f663c852788ca142c617894518f9140e281846509521e8463d8c75095e2f7c63e81d91c0914161ec8c7e8a0711942548c7b19e60e64579850318ea112c605450388ca0f6c63e8cff0bb22ab2279c5d9045d13262648c2f09e6074c63e44f389e613246fe8c2e89e7119413d87b109e62f7c2648c2f1a0631ec1f584af18e913ce23284c91ace30ba264c46509922bcc2818bdf02d213ca281c4c915e611942728bb302de13ce63d826d87ee013459d826d0f6113960878d8518f9132603681dd02e631ec0b68bb3094618f225ec00b0289128e0058471821e0cc2234c1191e8911965618c7c889f303c7738bde888f) (ReplayFast.packedGroup 6 0x2045ab85cb030e0aec0bd81bb06e22de402c805703fe399a1b8c5d908620c8603f80870102021421c8b7115f60a340c183f119ee2e1a0ddc1bb057605ec043808109fe2e1a0ddc17b057606ec1b88421071221d42ec84f1095906ee03f82951c5a1de4459417b857605ec0c583f90642062c57d81bb001639540c58afb1ee23f0c43941bb831606ec2058db310e505ee005841f086601fc0bd44338866020c042872d1c4e1c3a219c5d90b16130a20fc5d9099212d471184d8864306ec73c81d30d050aee2ec82bb09e60c8415d8433014e2c9c20f44338106021c275878885770c84053843305761d541b383650e263ba439842bb814e131c26480a70576116c26c42bb8106021460982bb182a166c6144433886607cc7f244c98106021438d8e2700161ba2263c3f9083d128e711873e883f388c25143218bb2107c26481890642062c05384c709590c8605183210b01132626484f3899e1d1c1b28724899f020c04384ea8993107c051818709920c8408d44c98bb2029c2568083010e021471187ab09da1e2220fc5d9014e132425684cf06e2107c21080d100660e240cd887509e3388c3aa84e586ce1c4a267c4ad0316131a264c0a7099e132439f84d986ca1c82267cac1030e0092264c087010210b2263ce2309871d5425ac3650e6112b63ba84a38b161dca094c12901551276796849780161bea240ce270e6d11d600588f6881b034c206408d811a023c2c2426d84da247a203c88f03d6280a1f7c37b0d990f16681807d01da06fa1d9cd8305910d5601b8f9d02810c0e6bb80aa848f3d2c2ed40bb81760c0a024c049088d08fe58f8247047d0d3e2e58026863f0514004867f177d0bf671e869c85f72f145ff816118a50b0e6bb8434857b02fc6c3428589821314223423f95b605cc5ec41ef8766014c16441e9815635e421a40df8f72037c433812b10a10686424866e832b0f2c1e680350e39063e1618f5504ed05e6018813502260f1209bc51103ba06fc048842e821b0dcc4908510821715a406e405d80b20d22008c597031e116c2c5858d0b1e3adc3b1836b0a221314260836d06ca07a47118195002205d41a781a1063e04dc215847f090e0ff420384fd0cae1d143034011831e116c217818f08b6162c2c78eb706d61444262836d03d2388c2cb858d098206540858365033a0d34049809503de0174008810d02f204dc256823f1c1e2b741f78c22847f2fd41f78ad8826f12d409b85ac82f316ac17d84b502f219b2086c48905fa0432085c19d069a10bc04a81a1184e383c5fd80118c0a17e431b801102160a141aa4195884a06741a68e93158608fc283845108a606540d0842e832b065415e8e0f184a2e4461042bd97f22e445f94195895e17e46108103032908fe21281d703b208fc5e5805f0df217e40d5801102160254322423f833a067c0d0831f172613645a4418f831e0d942c58213100d063e2c68475031e08fc1b283991f7e281a11fc36508ea29ac3b1823f098a200211fcd311001063e240818f057a11d40078529047d0af62c682130ec620d20c7c48108ea063c2cb819d069a104c5358f0d0b6a16dc2d78e4916e62b0c67f8e0f151a10e42a58585057a1b1428a85d51fd61ef2240c4750b1a38f406e8a6b04261d8c41d418f88ea0e6c7d083651c7a0d342c6858b022e27dc0c789f488eb0d9410987fc886b11943f8847508fa12dc34284350a1a1fd422f828f088d11f63f8846506ce22843ef44758bb21fda232ce3d0ff1113e14784de88930d1c00581430071111e71e881b09e61fec1b384490f8e002c05587e3088e205c136821d0db2195440a44498fc61fec22483650fe5112622386c7102d111e223858b045d111e2ec8d62887b104c0988e48886b0d9c0d2425b84b62f92211c1c709c904ce0158132880730446ac436f80620dba1a2c22506890ebe2638950859f0abc7c5426d84da0d2c16783af080610d421183a51c7a22347b68a38886b0b3c1d78403084604040134423886a38f452980270996108a21ace3d086a0c1c466888d1462294c7cc89ad1eda28e42458633084510d62658e3d14a6108e2c880dc883b27ec16a88cc88070ebc2018e3d074a28c42ed852300b638ac3be888d042e0b8446644039c7a27ec51c898310350ebe16783070b7e22841d78e2b180a136a1d7c347060e1d8440e85d914950b3e1d78403059d103e4eb83470b7e148c7958b99037214cc725837d0e91100e45085bf072e100c2918f2b1c5606e44164403880608bc207858b1385103e117858b06ca27da201c5d9075f38f408b439586ca27ea1afc9d7046a0b9c5f18d4284db09b411785d9080509b61a5870706be09b44ba8395112200c400e8c9284db0d2c1af840f04da0ebc01386d084db1c1c715823b04520e5c1368b32881f0d2c212858b1a3e25f21afc40f1c560d7a207c865042e0c6c09387e2880738f44c043af89962e644bd858912f90d7e2c5897c86970d2c2ec835e86970d2c4f9435f9c7a29221a5c34b06ce25e21a5c35f060e0d2c0f588890e960d6c7d78a3a869708bc1838071119638a45228e3d0b120d2c524435f86ca27021a5c20314850cd61a3881c85c30ad42678f98858b0b841624323843a2a12180c95f06e6289a17fc5ff10a508ae115893e85971b8418a422b845624a20e1c1c311790a662bb883b031a)) (q (ReplayFast.packedGroup 6 0x3dbc1364327864229041c3800b123e045c1838327119a016c4f6834a864f0e1c08b86c706420e1c08b876f065e0ff44d680a7058a0c9c43b432f8642338c5204321822e0c84183838686430d6c5048175111a002c4fd81eb123e1b947ba8f7d11da28e20edc0eb03b50c661868b2885d3278c10e88fe82f705ec725407f96da01fc57e8b7483df36840f742cf859e0c6a16cc2d913190b8676f8da885872c445fa816718950abe050835e851b14842de8aec81430abc05082f511360b9c11a828d059216942268901112d0abe2db877c81431df41708c8105c216dc2ec8c1705ce08d41d282c30142137c1578e3d1f9e22ba170c5b70ec2149418c8d0105050b0e1d28a2c8577029412d814908120bd428042af8ace3454589835a81430ba405042ad95a60a661568a0703460a6450588a1096e0d1c1d184ff0be63312156c2990b1a282a0d1c00b055a1ffc4b48905098a0dac7588151034626bc43d80730316282432e8bff061e11446d98916855b25a448284b70ffe3ac40d1836b10f626bc0c58a090cba0d742dc830f050e391c48b8ac305b90a662ec8ad28347054450284b2816f071c2118625016d001600281a2834b00140d24295800a2782126c0050bbd09260028858842b00142fc41e5800a196205bc005016d005e002801683b7001469b41bb9af20636093804882af048c04881be81e307940f5880081773ddc50a4085869e0a0a041c2ab055e317203fcb6d0bba0ab4630406b865e04640ab40499016002c05586a70106212c024884d00fe021403580a70d561fbc1b2859108ca0374162834f1dd20c1c0dd8183030e085c20d8fd0810b002c05580830f8a01ac0428399149a3df2042c00b0156020c3e280bb06e601ac2128049106226d475f864b1f1501fe041807f0f960214412818d01e23e643e240f181e2020c01340f1810601fc042818d1096002c0558435042a03c46bb8f271086085c6ac80dc810b020c0428027010d021600580ab03b6210c3e28f6d0109076e041884b0f96002c45680aa81e31f2c00580ab043a0b0a024c0831096002c05580f11086076c02487cb11a60b541918f0f0f8a009c23241db8106002c03580aa8093020c42580f11086165c00580ab03b6048c12484351aee085c35180488493076c0058083109603c44218597049201264da839900923b5a124c0f11086002c05580831096162406e834503b6048c2cb86a70d563b5c35187ef009208cc441828283b7002c0558083109607a475787ef0b1203740c0c5c104ae2e3a078c0f10106212c040c589010103c6041884b01e210d41b187ef0b123e6c06e411b842e35642c480dc81e31f2c041884b0b120374455800b03b602aa041c00b01560d9423280f1109a020c08d8e2b042e0c541778e290f961e6c66f411b81ba21347c98842810701fc041836508ca03c44268249108606042948a691c56376408d821704fe337c3e542498a52002c055807f010603c4426836508ca14d40c08a6902361f2c46981db832e337a0c0c52906ce295c3f740f186ca119403f8083001602ac07886430d3e29a43e5818110863cdc32a87ee830333c454040f181ba0d94232800b015603c45e982170a120c52078c08301e21f2c00580ab0cfa210a078c7cb104a148c7158217131a0b8412687c48107020c043c3650869020e0058083010e21341c280f1052a234c0c08307037701fc41d800b0af202aa0c0c3670fdd03c6041807f06ce0d741ac87ef03060602043c5970bb502161d288308107020c418800b01561c143e583a51ede210a041c7c500163db4055407f80fe176a040c4cb01b901fe1b2846500161a9c052882500fe02043e580830f8a03c405d890b035a05d44da848b008e13ea041c18b004e076c29181b905b20cca040c36508ca029403f86a7146e02043ec8d4a8103029460b407f86ca1194052800b0156210c03f87cb076e1b8c035407f9086002c7b780aa80d701ac7df883080d70c4c425844f0532122c72e8177173e048c0888141031607a202cc92910be025445840059c7a01ac345800b0dd2020402c8127000901ae70f805980b21ad403586a900fe176472c86ca80d701ac02c8083010e021427586c0810b387c0358083010e13ac3a3406b80b202140dd86b504921d5415d806b00221c6a15dc1bb0492128c3aa41bb9c3e021402c8087010206ec03586bb049210ac36542498bb201fa0ddc0590d620d9435a408580fe176404287510b161d52042c07f00b21764042858b1c3e1b22042c05919f901fe3ae80590d9e020c04081a903c61a9202cc0590492016403f8717010a1d2c39b408580b2127203fc059092e01640dd86df00b201fc0418087010a0aec3d98e1b0f3204043bd84ed0f22388c3ec8d4b0f6d0aee02c8f2d0e6e0fe4124c4cf0f2106ee02c8083010a1204153802700b236e479b82171c561e6202cc2bb00b206ec26783670e1506ee12481ba80b306ec3a581bb00b2009c2a482bb0bb20c8436b8e230db50c862ec8081010a38cc27242bb80b206ec01384cf0e8e152439f85d91c461d520ddc05900160c8415d81ba86431c6c79686e8857717641b2873105aa3bd434241bb8daa0d94369417b96fe091202cc05902f613ca02cc17b057606ec2ec832106e211b402c43718bb20c840418081010a03440c18b4f052a3e0202cc2bb0106) (ReplayFast.packedGroup 6 0xd4e71e8990869738f446a43459c7a238a199ce3d11910cbe71e88e0864f38f44f443239c7a2302190ce3d12c50c5671e89d2860738f445e42df9c7a26a216cce3d110d0b3e71e8878859738f445842b99c7a217a15bce3d10d90ac671e8780853b1584014420384060eba14cc90906c10a565558010851b122c00840e7860e16ea05bc0e7016d09ce1ce838d09b909b67d7801083c3122c0f0424987261baa0d9c183030e029c76683b3036508e627a8010845f39e4008420786d20922093c1e3024e081a05dc0490016251c11c88a3024e08bc02482391e72002c4a388a3024e02ec50d4255923600a211cca1b0e720d9c4ce83070e961352117cd7913c508b674182ac834736ec366417b99161caa08fc59f1949032e777886280e71ed42258476808f004441180730a46160402385da80e705ec03985230372275c5cc800b1c56085c1c8887f081e032c14e895d1fb635d4181847c8197148c0dc89d71e56341414683e9139d01ce79585230372275c5728b991c5605ec1cd849b072221fc20780730196392c2de8403062233e408f40cb8a4606e44eb817b072221fc20780cb0e5505ee29181b913ae2e642ec802902f63c342c0873308e620fc64d807d017e2b0c751829c82f73cac29181b913ae2b942ec85bd1a0a2d540148e2b087a3e3c310847305bd047e70c870903e9032e2918f2b0372275c5728b990a86148c0bd858312ba21d46754011823e032c2ec8a13045e002c11684ff023e032c008890712d6200426281511de2068c26b857b17fd08b608f8801023e032c4838ef102860a6208fc00b06ce047c47580cb0bb224f42c6858b1272195438742038b161c3a0f2c34702863e7401c418d8aca00a208fca11023d04fe2698028823f06343e48011027e15dc08f821d1aee009c21a411f823e0d9c3f3413f827e06343e4821d0196079441c8db90b9a1f9c01481431142209c25b8538827f047c09f8f910fcd063600882a7031a207c0538365086a080c41b8375042e36e436387e68407032c00882a7031a207c1b284350bb220e408088331dae157441a836704061f9a0c6c7c9019617640c688370b1620e20c6c0110d2e032c560822d0bb220e422d8eb7026e3e7c25b813b031908b6413822386ce069208fc0cb0446047c2ec8a94823f088c06585d9023e00a41cf88391de229ea08fc0110446047c06585d911ae040448d8a60823f047c111c22301962284116822f9f4200a2116c0cb09ae20cc7788a7484473e6c1b280cb0b7e0d1c5d0858d13a9047e0f28a950f160a9c06583351536275c08f840f0b222a7a08fca950f16032c2df8011060e009c2918e2b10ea22d408f835a83cb176406541d58732137c00580890d121b9a0c6cbc90051032e71e80ca825b148c16c40f18a2e14da05dc65106a5004605d85d9002102ee05d8e3d142902ee71e889f03d602ec5e18a7c817702ec71e839f0052227c0f58a508177002c71e889f01e22a5c55080bb05a60d944ed893f025a23640c682ce825b002c44f893f03d61e3415381e504fe386c7af83691dd214440ba8f751c3a04b421340f19c7a2a5c1b289db01e223643638367132d03c671e800b1ede24fa008c0f1002227641b28a12802303c40ea89b1002221f20eac0f10016075442a801111f1075607881d506ca21c20eac1eb03aa0d9c1b2895b044600a40a189cb1de210d2111c45f0a2107561b28e3d13b504fe4198e2b106d03c609f80f103aa002c1b3890683ab0d9c7578127100103c609f80f1132a07542c5899283cb0d641ae82ef02ea095418a41d5801623ac4b5899503d6216c45c8e2906e60bbc16982ca827f03c4434836710f903c61838e3d01e2227c2df81e503a903c671e822301e20c1c1168e29027e162c550422d827e23620eac239067504fe2df830706b607541a3833a81e3002c078885b120d03c609f822d01e104fe42d8a1481e304fc11780f100e108be7b68298827f03c40388a0f10020e7c09f422d8e0223c4191856b055a28540a180288447284c44e81eb1c7a2a8c0bb800b127a227441c812703ea284c0f584ff176213140a284d718a507961a3889e827f04fc0144197842602aa085c55d0215055e2c6899a8053055c014819713e906ee19481179de20692014c1970052045c117858b03e227da0cbc44703da05de142850e82af045c2c6822e822f1764014408181d60792014ce3d044627ec014808106ce2604363811681030a54116822e80530a5411780290696233420e821d032d00a608b8295045e00a451b808114a5046e0c5817680530a5411789fb119a00a44668295045e10740cb82171c56294c0ab811b138d055e14a822f119a055c20e826d0246065c10b8e2b037622345188efb037e26b4048842c832f35dc1588197138d09b629a831304d9055e14a822f037622344fd83130ede0e544e381570a6a0404466807103ba09cc091826d9d5e09b2139c1bf012238cc13f885704e5055e14a89fb045e06ec446834b0572233420e821d00e20c6c15b81dd02ad0ae614a822f037622344fd8395138e1aac4c086c7045b162c52941bb8376271c19088cd052a08bc2c582b904590c8614a89fb10b608ba08dc11b1aed0a561c389fb022e0c1c1908a410ed60c9c44681eb065e38a45298ee90a2205d41b484eb06e6100414a432f919a0e1c005891f0652)))) (q (q (q (ReplayFast.packedGroup 6 0x20e3d683dd010507a610181e90b75080e1c7839308e507a601b8b33023a33e426b8171183610dc0db418f80b2055c2de80090eb6324453940658386016410183e71006080c02c815703860fcc1f38d050b7a17641cc847903e6225c67980090402048c6d78edd1f0e15544e7852d14ee0d0c1308111114209941ad854f031e01940f44203840611340ab85d91576141a101cc9103ea089c1018224844f33cc57383dd1895089633d83ff0511080e2ec81568387055c1d083a7034f1764239415788aa080a02dc05b08520962048c2510aa9016e1db841d05961e7c15c405982ae01640488447074a115c0d3844708160ccc02d84550f3e0b62048c05902ae0e7c04880dd001602ec28c83890b420cca048c00b02ae0e7c05d80dd0a32042c1d083f30012024444b81c308c614ea0e1c2d305ce0c02048cbc9044a024402282931ee5024656082fc80b3055c06e845500120d9c005822707ea0fcc1d0839f0176042c28c8059049e10bc29d8091042e0c145e482df03861a2417e42df85be0dbc17543059f0a113c288424f873211540048a65084e070c203851083872f24344804480b302ec28c839908aa002402c8bc90176146429d81c3049e1dc41698ef50091016605d853b04b210bc02c821d065e1442113c4550149069e5cc822682af17640ab8457060a11641b381a688b3287c14e8a18860b069c0ab839907e60ca40f98e0502ba0d9c40484c51909069e0ab85d9034e0c143f64457873e32aa182c157034e176422a897103da14420d3c0091142135c2ec8473074a11220abc30508ae055c1ff855d07420e3c450839912de26142c5899f034e1cac2d3886a82af115c182859708be0e7c22c88a102ad117e22b83050b2e063423983a508b322844cc4457860a165c00484d7031a0ffc23983a508922662182c59708ae06341ff8473074a0c1222bc3a1073e0e3c22c845688bb0a3425544598aba165c19483990b160d9c4ff8a1d0e56169c382888116be231a22bc3670b1a285a223c0dd053a02ea21ec3d7197d10860e98dfe88370a147be43d18392143a03bc3d100ed10661e8843c87830f441e043d587a21d7a014c3d50051105e23080288827115c01443d387a600a21ebc3d700510f6e1ed802887c70f8c01443dd87ba00a21efc3df00510f661ec80288813117c01443e187c200a21f2c3e500510eee1dd802887ff15ac014439589c610820cdc4e30335004627b8010871713e4008438789f600421c1c41300210dc620b8010830b06140084363883200420c9c1930021062e0c5801086c31244008435f892600420d9c08b03650b866fd82e082f324640bc420d84160832155cabf0add080e4938048834f07ac3c740db834e036c10341a784060ebc1c48577034e0782101c2ab040607ea155c58d01b902b60568ed68407165c10140db81b60e22101c69f04050aa62c8820683f70e1c1b2838883bf0e246698f7c83573e6c22341a7834e0ae41c4810d83d604320d3c389034e0d9c1c241a7834e1974008838901120dd47dc8ee8834f081c12d814907160e0c7a3859106b603742d9855081b70d941b383870d8e0e12056c39900520e942b580ba81270c5c18d82f7015a16a4177821706b60d6471481fb02ea09fc1038433034e06ac2be81df01b6024c2c983ff0499020e155808316de0aa45bb4083810620a219ec365059d0cbe1d181eb06650c9e1a589311b2906860d08028855731745b282ab18c50c8660480dc84b3107410e841e8457002c03441fd88b200a208dc30f0ae902967cf8028811301140348089005213040524089840e089c05d80690112146c11581fd023508ae25b892b051d07f62458b9f071e096435740818812101c205850f06e6164c1b484c10102144208dc22b0022081c2428da51e7a3edc21340a58a1e24dc2034069844e081c05d8045014a13fc0a48069112e3d2a034c5a303f901161138089008a029c03480a509fe05242d183b3049101a6022811b00d106260c4801082370e6401484c112560122034c389085a35dc0348d78808b011408d82e285d70d9c1b28320855f0d9c213411b82362844024411b808a081c11380bb0a360e241af82f102361af400841e186ca0e1a022c207044e02ec0f08045021a07b402440458a3610cc2058389085a35e41798d770b26048c02285ad04360db409b8489090e117412641e1860e07847db8010844f089c157426d85d60122103c37108ee081c1ca837106ce0d8c774874b04d90a967908010840f0dc415282a706c207ac288820706e50a96236847d054a0e643b342a5867a0c9c1ca832f08360254152804888fb0c9c1ca8f7d06e10c9e23e8027064d11f61b2837088ef0d94193446d86e211b41b3836288db0ca4005870f022e3e0a05dce3d01750ba671e82e880b338f402c41919c7a0642024ce3d0091101e71e8406838738f40e1422b9c7a08aa180ce3d0601038e71e80e281bb38f406e44659c7a27aa227ce3d12bd112e71e86fc888f38f4748443d9c7a15ca219ce3d0eb110b671e89ba885738f452e44279c7a262220fce3d119d107671e8928883738f4538440b9c7a280a204ce3d0eed100e71e888e87f338f445443a39c7a213a1cace3d114d0e2671e8910870f38f447f43859c7a23d21bace3d12690dc671e8a2486c738f44d343619c7a1eba1afce3d12e5) (ReplayFast.packedGroup 6 0x3e04d800f002f002c0fd400f8136008c1cc8045002e0f24031805b0796003c6e54063881a04b202dc0051c06137c5268ccc808b016c189809b004602ec1038063008a02b423240638176026c189836506460ba4740405b813610b405d80171d520cca00bc09b05c6008c18985db03aa0112002c0bb000a005c06e85451e110016002809b05c5005e1dc82570aa9001600280170392008419e401780420b64216826d0385001605d8005002e016c0058f6f0711016e00580bb00b60fe415c836505aa1c040c782cf0962042c183827f0531016e02481e300e2049c1d74017800a02ec19980e3068a0e8c1b483670606002c165818100c6037408583bf077a0202002c0db01760014199836900160e8c199859705960edc0f0841f00c6005c217805b08861e1200bc063087e076a002c0bb0202036c05d80050016052a002c59700c602ec00b81c70f3e10fc0748005056609fc45f8663012a3b5c7848321040d0256014854507a9005e05d809500c61e7c7cc843f06ee06a40d681cb020e060c10f8219043a005c0758373029d03ae07582a283071e7c15a86710a763a04075851d1ae504060058f6f0571036e06d8023073202ec0cc8ed7040e060c199836707760404181418381763b5c1038f0901ba1c0400586550305078638f80488333008c1cc83d90052143206dc023073202ec0108199088e0ffc171800b01b611942688fd0810318d410d822101020bdc126419980420ee405d819901ba0b8c17c8ed7040d06ee13682d88333008c1cc83ba8323137c22e418781f60b720bace031979052e20e8259076d04b614683830262045e1c1810d851a08e2069c28d01a503ee0678d2c81030b5c0f383728047176c005812d0046045c15c81eb07a1008e0968365025a008c07d80810629008e096810d03323db40118d1a821b04b40dd810d1efd04b60058389025a0ab208bc0fb03c1040632a80dc81a7052c03440a183d60b3a049cb0907ae32c2039c07308e5022604483dd00522c12044c43d161501a61c38fc30021008600585db0082008406d806905b23dfc040c367022d01a606d8069021a2b52034cf7d1eca0ab2020c5db00821c14103859700420a3400580db00d2022404082d90126084c09184ab096e0a3c0fe850c808301042ed80a10e0a08aa020c0a10042034c0ba8425054e08b40c38f7f0562040470e81eb06d2010465c8510830f3ee406940a18bb60284183835904fe034c0ba8705040e00847a8840b0016036c04481871f1a10aa050c00b014104067bf8f750559028606981750042036c050819114dd028606d80a101761c14103851b0bb601a408040d38e0a081c2ed80a101762bdc774835d01b609fc0f2806901a507960108af71dd2036c1ad82ef062e06460c883670895072610980488387002c06d419986ce0d4a099c483026616b20c7c2b706ce0b620c3c42b025e100a0a5c1110bde06640a5415797d632ec0b58169160a344c620413b861a08141ac412d9de2012208ec5db01f70084096809b804202ec08e81570136002c07d813b1daa13a40ba86f6827704ec05d8259026e0e840fe40fb804203ea0abc021004e3e940c38031006a055a0c3c0211f4a009c141852f0042026c013858107fa338a08ec11d0136380c0c383990e85061e1cc80211f4a009c2238c090c860a6c20886ea811f023c1c34183870a0d9c1c44157806e0a6c600414f80160e220a4c18b06b504ce28b83a8825b04b4013411d8042009c2ed812d01f702ec08e80fb013604cc1938021004e176c010812d01761e1c024413380420d2c4fe82ef06b5047607d8021004e026c0ba85db025a02ec08e8a2f06950476741809b8316026a07dc00b06ea03ec08dc1751d06062a07dc00b06ea026c241800b06ea072424c409b9f4a008401380fb01360dc4737838681f70a1c1ae409b8042009c08d83190136144c141409b8bb603ec6d9809a81f7047407d80fd0b49047616e8f610021046e1b08363070d04062428ced1e7a109a069c51b1c3610043a084268043028405d80d3040e146c010818b06b616e41c383fd189d034e010818b164d00860108b2701a6008405080bb040e3ba40808401055e102a080c51b189d00862ed817500420404382811b1d0610aa08dc00b008904060808705040d040620084ea81a700842ed40a18142176a04dc18b0715008605382c51f4a1c141a78021026608f457b8b79030611ba010c705069e3e9404d80a7058a034c15d814904b60c3c7a3802116f220444d540d39f4a029c162810110ee10e40c1846b0bd606f204dc5d90e0a026c0344083977e21245db83dd00522b1c5dc80f90d6501960328c4918a20f74571406580ca0f5c0148ae880cb2b841f18c4c80a32fac0b08c408033002419a80190012053c29085bd072e0eac0fa8f8f04a200dc2dd8cf914c604646ac824104c6345a00cc4cb0012053c29085bd0b7614842de83a5072e00246ac8c5700320474028405d82ae01742ec845680bb055c032805d139a079202ec15700ca070c0c780590b7a33cc0048c910106034c06080d11f0e057453b8757022a080460d8187086e119c0fc86530e9a0bb402e408382ae01940e1818f00b200240f48a770eae080460d84370bb21f040df405d8402046c02e80830e4d07a60ab80650386063c02c85bd0012155c10785d903d1)) (q (ReplayFast.packedGroup 6 0x10e407280f304de0244070826906f205ea079c0c1006a008407c8b6b01da10e407283c7003e00b40188681018202f46ff80d700ea160c05982ab041605ea010c9d7021e008406080bd0d1a2dac0d080ff01e610c4283810d076600d400f802d14c602f405f803106b60d64654829b0501008608781a1021202f4018815902421a3402c80e1004104860d08121020e01640104121806a00b400f80b3165e2c541a0410f818200d41e380908047008c0878b1107a62c72087c3e107ae3332084c0fd01ea030401a83c701220682083c2290ac5041666b816917f500162078004801b003400240ef84820012075c33500090386450800481b33e5400240d79a0a001205bc5d1000902d62e78004816716fc00240858b7a001203bc4d7000901d62eb800480db1754002405f89ba0d3a009c4dd010900264728a90800f07c40024003800e05d4009807b00123b7c6fd8bd7162636cc00885b905b60d6c001803e801332f46208009002605d400580030156141c0e081d703b230645f5810900be00fc1a6817f0c32185430783570c3e054c00082f104ce3284211819f062d017e002800700be004a004c0050026001c004805f87ee2282004c005000e004c03c8175197e0024001803f00ee017c60c818b197a114c6568545054229dc7c3405f800600fc1a6806d177203440ae8beb020a017c0e3843b002605d40bf819f0c3202dc1ab8ca104ce0002036c007002601e40ba8003001601d401f80770282051c0c5828d00da0a9203bc03303262cb203ac00502862f3425e818906be0a54036c451070d004e0098cbc80a3002c1984013802636c46204013800a01b40038051065205d400784d7160a32fc001800b01c201dc2f386470c1a01d431f8f711b12377c5f58cad038a054c009824a80eb0ca45dc8b230ce62faa036c005000e17640ba800f09ae12dc0058cbf0be602b2028c005000e05d400784d70016000c0558cbd007e00ec0a28bb901be0d9c2ff403b9586062c0838530801f001468285d707f6127c2d88b7f0471001e0038cbb001e32b41ec8cbe801f21240028d05000f136c0078007195a02243598ac31979003e0028d930bb232fc0ba8019001e32b40448ee31a06094c1128c40800f376c65e400380a22c1400180071a1a018a003c0071882000c01d805102c6055c26d81f51dbe129465e81af08420e1a01dc007188207440288b05000605640198edf078e018a003c00b00a22c140b9816d1746001c65d400380a22c1465f8009000600ec0368beb02d60fa465d406d800a37ec76f863b157216fc3248469124900ee002800b00a22c14620816d174601b45dc8ee70286043c48b8144800f11c45dc4003995a32fc2a2800500a20fec26b80d9195a32fc0048b05007614d41cd84190cbe199432385f100060f0400380eb00ea2df406b80e11d2a31044df877d05c203bc0d881208007001465f805107f6135c06c803b0a6a106433285f10cc2185c1cd819d195a2c1405a80b3088601d465e8cb50006380c694817d183103660058051160a07d40a28c4102da2ee201dc05107f6002c582803b17d611c45dc816d18823b7c6d98cbc807700140ce805107f6135c0058b05029a059c0b18c41036a3dc43ea8b7d084a036401d8d7d01d501460a583f7029604dc0a780511b262ee20a7c14b07ee053c26d814a829f0014773800b0296053c09b8c4109ae01547718b89089206dc2ec833505120a840c68cbe829f00140878bcd09ae36bc05e84ba8297001409b8c41197605a40b78beb177222845d64137972a074c65e406d80da05b45d18bad177104b6531829106b1003e6eb800e825303d40d041278016065a092c125055a0d9c10987e4824b001415688a1096e3df208ec347000902b619680ac822f1764002410b843a237427088ba820f061c701818b06b616e41c341019c062c246228bef01c201dc311870281d7036403a40e9908a3adc41040e38f7e16343e140dd83160e1a06dc08900c62c0a05dc0bb00c702240318cb281772c2c581805d011102b600581f5051205145d440a1847630e45318d5a81370d9c4c74095921e0d9c479408f9506260c50c401980320012045c005143e0d941b389e505162682040c0050b7a3e3a031c3e31959016e15682ff0f7604a2022c4c518a50106002839f034d008e6648cd707b62c62010c23f007d005e1dd82c2800b002c0028017008a008420540178082016c00b82550839005e00b805b0046064400281230636085c6ac80dd1c560aa202dc023073e0012024c08b011d005e00b8005023a01040118045080e0e7c0bb4045800a008c1cf825480830014010c3a50045005e0028365090a139c1fe82e31c9606aa002c04914220012007cd0d021900160078021085a002c1c481bb000a102c0078021085a002c1c48d79024604dc22a8246801f002c19980810711001600280230732005c020805b001e018c1d1800b008a02067b780ba80b7003c010805b067a016c031c0230732106a02dc023002e0e6400280418cea380200bc00b00460e640bb80bb0046003c00b8041008a3dbc1974045801e008c1cc81df0571005e00b800f00460e64022842d014205da022c00f00460a341cc80bb06ca0db421982d9008a081c1c18117070e137c277404585e6146c0528d771af216b420b84130436088409284870499) (ReplayFast.packedGroup 6 0x64056808b000a00a40d2882e8053045c0144005802a000403b800b129238ac1c880a1000900a604885911445006608b8019005202442c58a1c8053045c00a800100ee0c7419481a48033005400b80b300023cac71580470c260fcc70183390006331412f811e802f000400b8077022e00642c6808f1081005e00b8699002a002c01c401780320054059800b0b92007401c801b005600bc05c80c3018a031c02a8ee11aba07e400b401d802a002c5ea803880330054000800b0f2a285c41e898314fe01dc01c4015822e00640ae80d1000200ec775801902b600cc00e803102ba033c00084050232034434980b50b7600ec329857b0a42005405e80290a9a010c0588034808700640ad803300021a4c00e8031080a2e2c71a8011096e01dc6ca815e802b00cc00e80190062033c20280bd0d2636ac0548d470fae005201dc01902b600cc00e803102ba033c0008405016a034408c825d124a09143954029800200641fb8b88803300ec03f80190052000403b8217022e002c1fb804303ea018405580e3063604bc0924043807601fc000801900ee14fc1c880430736012c05a8cf8809708d411d8001016a349c7d84043801630e47f48ead063d00a600083e901b1006601d81170002006422b84da803300ec01480010086375c26d80191989010e01d802900fe020413180da805300ec03f8235022e00a4021804b006a0af415f404b807601fc11a8117032a0f34172827a806b02240318034808700a400084db007601fc11a8117017e030439183cd05a202ea014c00109b601fc01d81171e2a010c02580f915860e94001805f005232c203fc03b1ab2020c4eb80cd00fe1ada041c03b1ab200044eb852a80ff097405f86b280eb0a845d4403b80fe002c0418075014a0ab40a8836b1de23b0423a8bef10a6380c01d40a586ce01d608b8075012225c42c6896e810701fc03a80f7022e020c2c683671011020e1b3880480ff045c03f807501060d9c3f6858d0fd5020e402858d101101fe0008077001601fc32680011b62340c785407f80fe33cc03a800100ee01fc0218003014a00a6000807700522fc462381610952020a052c00117d230fc2548161176d01fe005800100ee193470c407580fe01d4048c1ed1b3a000203ac07f000201d403b811700160ab404880a51de2239a052cb530b32249a048cef1012901fe000807500ee12dc03e8d1b055901f61b380f680eb045c03a8473000607f42048a0106ce261a03ac085022e000437880a500fe01f405387b5012201d46c082490952032c0ff8ecc80eb01fc052807500fb000408b83a701be01f406b82e505da0b3477540df874e000408b80bf09520f142fd80d7801609ec13e8251168d029608b80a5081207d41448c4700520f8c61f8adf1dc61ed203cc079143102c65588c9d08f501fe26d800080f30d9c4cd4075822e000400581710c9a1d3202fc00100ee11cc20a800280b7037c1b3805a8003017c070800100060f9c03a8e0502ba3c5a03ac001000601d42d8811701a207cc2188131198212e407080d7022e01e44c582ad0b1a026a03cc05f0002000c08b83991d260174662405f8002000c08b8abb1c0a0a14660400f824e2172000c001001e380c660850b1889003e03f80750b66038422a80d7001e0fac02f807901620d6401f84c5198102c6672824480f3038422a807f00ea16c400783eb00be004411c837d00f601e402485b3022e000406b872b007a022c1ac81490326167c150883f18760a5c09682ec80bf045c06b80b1195e017c66140b181c22e2c000850b187e12bc5e8407f81ae212403f83df07a632ca03fc0d7109232bc0148cc2806b1acc581402d891e123434380268003035c08b800b01c2000401681f51bf63b7c6d9803501fa1f0424a8b130732029c0de89151ee2097403f403581ae00d404cc1a1012f03d4359403581ae3b7c6d980e1005a000438c803507d605ea01ac26304ce341a016c0e100ea16cc00080d706b60d640e78ce5172a3e22000cedf01ae37ec070811719f6002c0008db300ea16cc0fa872301ea2c4c1ad809904ea097401a83cf041616c42f2807d002a025c255802c81330264567807f879e05ea00ac07f0e4d000603a85b30b5e275c0dc80ed0ec203fc1c88001050607d2000c0e100ea16cc07680ff022e035c2d7877d073603cc6d389d70ec2296c08186ff00020e441cf81b90a82002c118835906b602c405681931c0633040728b7f072a0914150801481cb000c7258a5f161a2d3456b844102d2073407240ff81ae01d42d980ed022e0d6c0838abb05ea073c07f410781ae01d42d980ed0ec216bc0dc877d13ae045c08381091a8a04a40fb4109804e15b4141410781c201d42d980ed01ae1bfc2d7877d022e041c06082e50f61041e07080750b6603b406b86ff0b5e1df408b850701fe1b0c4f7847a81ff212400180ff005200f207fc285199903ce23c86ed027103b6070811701da0e7c1d28457000607f41bf40ed81c23efc0af405f8b321514045402d8e56057c25c8caf0a8a330a00fc035005a007c02f40e586560852010c0e5004200d4083858681cb002c072845d064a039401080f90212038401a80c1078e024405e8507054a0434076872f0e560a7401e40ed806a00c40168c391c5628fa072c9d716d6030401080f9017a37fc01a83c701da))) (q (q (ReplayFast.packedGroup 6 0x341f58025003600641c783a10016007400b8011002612ac23f85b50b72155c3b08885005a00860038001002e0054005839f000a045c00f8079001e042c1db401f8b3a0a847c9867a8027007459c835502820844160802680230004006807b003600641d08399002e00c40158b51179205e470a82c8801b00041c783a10016045c00b8fa500262cb47b184ab16a204ec4e4812d041a36ac13b400780020e3c1d08017002a001469c8399003a045c0f98cf300ba08fc01f8fa500262cb412189c9042212ac0888d088003001c0008cf3001900060038ee3004a005c42487b500020fbc315400d800e006400d8ee3059201540128005002e1acc02680bf158600843ad855502f6004400683971c560a7c1214011802e0e4c21c86b91659003600b80070d66008402a804d0eb6006400d8ee30592002c1d884a107020422003c005002e34e4003801d001a0004008801f0052008c0b289cf0345008e01480170046002c00280171c060a3422e803f094223ec06e4029800a005c69c8117005210546eb801719b6335c1f28b188053001c00b83ef02c9007e0088005001a000400b8007022e0e4c00f8dd5007a00a409f8b1d07c6335a014c7e907fe20241b387ec803f00441d381170de2005c1c9800d0002001c00e806514e61b9c01b8b510cf608940788cf88023045c00b8abb1c0a01cc008400d802e045c42481a11576381402c800c800f045c00b800702e20262000c0011ab1005600a83a1071e007c22e8edf03ea3ab41cc8117092a004c2108007000a1c64012817a803f0e3c003801e802b0e3c0038015003f3b7c1e74015871e129c1d08007002a009407a80050016032401481f5026a380c1aa801f02f500a611780af070d00060778000804b09a4000401d816e000200dc271000100661378000802f01b40004015802a0e641c7839f0faa045c24a4015800e344c0d08d1300ba2c6c006401180ba003666e8b2107b63342003c00100da02140fa8f9d000e00445d280150956003424680a3002e2cca00ac08503ea00440da8f9d174a001c2a8837b0035004600384cb0016006400880151ee234fa00dc001010a33e42a98a3d088900566fd8edf03ea001c002863b0032004400a809d1626132c0de80a31f3a04541da808506f6154200ac001099609bc1198b35075900462658dfb03ea02140538d8106fa00440ff81bd1cce3b340f781cf03662ff432983108023002c7ce8057002a0044350401983ea3e7476f8dfb000e045c0b8849501fa0e640538b13037a002c7b880150d420e74008cf711f3a02140088146802b0004042826b046628f476680118026194c67c40078002047400881f5002a04f4003401580223b7c6d981f5095600541c9800d07320f1c7718dbf0045001e00c8085022e07d476f8db302e2025c00d8007004d006e11b802280330044042855903ea2e941d08bc9002f09442a94011822e07740028011055a006400b88b68033026c156401780e20ab2008c1dd0022088c266850e8023001400581f5002e02ac3f0803f05e2009c0998eaf0292062c09185b9190e004200bc4cd002e300c47340179dbe07d400b893b0011005e00084cd02360d6c0358db319090056255870903620032001c0031205001608e80008007116c48740018006005412b8337002a000c12b800104f219240028117002a002c06181551b5603ac7f88a3d078600e2002c01501660cdc0378066800300041fb8003002a002c02a80eb0071000e00b8117000201dc002800b000611c459180ad1f2607d4005855f00e9000e00a82db002a005c00083f7022e01dc002800b000600646fd80fb198a006c177830906160c1c1988e1901560074056855d0abe0c5a00ec917033606fc012823880370054059833a80330054000801707ee01dc00285350166002c00c801d1292006c1be802f073a00a2017c3b50de6014c0ff827c803b005c00083f700ee045c00284b7001607d40568061003a000400b8077002a02cc005831f073a0e34014cb2f0675006e00c8003002a000400b83f70166045c03b80050a6a002c4a4833f00363b7c70c81bf00a600a41f883490bf609f2014c0150002005c059811700ee001429a84b7076a0e04073843501d20d94784855d1011006e000801700ee002c00a894907e602cc00285350a0e035411c809f1b5a2e840cd4019802a000400b80b300ee002c7f481130675000e00a80b300060c2c19d4003802a02cc00b811700020fdc2e480cf01a202f406183f300ee014400d827d116a18c42db8307026208e42c08d490006067400c401b8002005c03b80150166045c1fb85c900a2001425b800b003620fc012839d03fe07d40568e19003b3e4c074401b817a00540598017022e033c176800107ee03441f98077026208e4001819d1b0207fc0298e8f1742006600c8b131e1610d460e8351192d006600083f71c32021c08040038006002c05685991989005e08b80170006001429a80150166002c2e4801d0072006c015802f00aa3b840494017800a14d400a800b08e61bc401c40058002005c08b800509b60064204845700050066002811700320eec04540198032000400284db002e045c00a80b3074a010400181fd14020d940f689bd060e0fb46588db1187d0066000800509b6005c08b83a500bd001600b8117002a0ca4000800b00ee) (ReplayFast.packedGroup 3 0xe7c00e803f0e5e00242628f6f1a621c9c4308b33041e082472286948023380c01f837f008a04140f6845b0c05003e002800d000e000400b80151a72002c1cc800f1c060044091803f098a0bea008ce03022e005c01f837f001201146bc810503da254c22d89b8801f045c0008399001a001c1c783a1002e002c002801d051a117402480690246034c088804f1666061401f879d04220b1c00782e50a0e3cfc086400f8016045c00b800f12c20252007c4c5156500360068025003600640038001071e0e8400b801500160e7c00e81170022023455b837914c62d445e4875b0b76048c294801f00423d6400740118002)) (q (ReplayFast.packedGroup 2 0x1c000812b14220ab2001c007000a0004262812300b6002404a800d1d5a0d9c493858b0812000c139870e801b24ac4734007801600040038ea50559001e0008007000a0d9c75288e8800f284400082ad097e3d6a000c017022e001400083991a720054003800d00221174091828d001e02341c783a10016) (ReplayFast.packedGroup 0 0x22e00040018007000a01f2003c0011f7e0ab2001c00b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26508 : (runProg 6 (evenMask 217) (s26508,get4 s26508 0) p26508).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h31 h43 h46 h48 h54 h58 h61 h63 h64 h76 h84 h96 h98 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u34 := (R u98 Z1712 98)
  have u47 := (R u63 (R u48 (R u43 Z2407 43) 48) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u55 := (R (R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64) u191 191)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u23 := (R u55 (R u31 (R u7 Z1149 7) 31) 55)
  have u119 := (R u55 Z2825 55)
  have good : Claims4 f s26508 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4830 u76 76) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z823 1),(R Z5605 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R Z7288 u116 116),Z1879,Z1879⟩,Z3385⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4986 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5775,Z1032,Z1032⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7612,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R Z3990 u76 76)⟩,⟨⟨Z386,(R Z5340 u96 96),Z386,Z386⟩,⟨(R u121 Z1268 121),(R Z6826 u47 47),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2449 u107 107) u112 112),(R Z4318 u96 96)⟩,⟨⟨Z626,Z5452,Z626,Z626⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z6998 u28 28) u47 47),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R (R (R Z2766 u118 118) u119 119) u125 125),Z4581⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4854 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,(R Z5645 u96 96),Z884,Z884⟩,⟨Z1922,Z7378,Z1922,Z1922⟩,Z3470⟩,⟨⟨Z289,Z5043,Z289,Z289⟩,⟨Z1073,Z5833,Z1073,Z1073⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z7692 u28 28),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,(R Z4036 u76 76)⟩,⟨⟨Z436,Z5363,Z436,Z436⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z6881 u47 47) u116 116),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u121 Z2535 121),Z4379⟩,⟨⟨Z654,Z5500,Z654,Z654⟩,⟨(R u98 Z1753 98),Z7062,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z4700⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4891 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,Z5685,Z909,Z909⟩,⟨(R u55 (R u7 Z1987 7) 55),(R Z7448 u28 28),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,Z3551⟩,⟨⟨(R u71 Z322 71),Z5233,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z6731,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u48 (R u43 Z2247 43) 48),(R (R Z7763 u28 28) u47 47),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,Z4091⟩,⟨⟨(R Z487 u76 76),Z5403,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1393 u95 95),Z6903,(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4430 u96 96)⟩,⟨⟨Z705,Z5526,Z705,Z705⟩,⟨Z1788,(R Z7155 u47 47),Z1788,Z1788⟩,(R u121 Z3059 121),(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4952,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z998 84),Z5729,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u48 Z2048 48),(R Z7512 u28 28),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3794⟩,⟨⟨(R u7 Z339 7),Z5308,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1212,Z6786,Z1212,Z1212⟩,(R (R Z2294 u76 76) u112 112),Z4248⟩,⟨⟨Z547,Z5428,Z547,Z547⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z6943 u47 47),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,Z2669,Z4470⟩,⟨⟨(R u48 Z768 48),Z5574,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨Z1836,(R Z7224 u47 47),Z1836,Z1836⟩,Z3321,(R (R Z4800 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4835 u76 76) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R Z5613 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1898,(R Z7297 u28 28),Z1898,Z1898⟩,Z3413⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4996,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u23 23),Z5780,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7627 u47 47),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R u1 Z398 1),(R Z5346 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z6845 u28 28) u47 47),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2453 u107 107) u127 127),Z4338⟩,⟨⟨Z632,Z5462,Z632,Z632⟩,⟨(R u65 Z1703 65),(R Z7031 u47 47),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u55 Z2826 55),Z4639⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4862 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),Z5653,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R Z7390 u116 116),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,Z3498⟩,⟨⟨Z294,Z5054,Z294,Z294⟩,⟨Z1077,Z5857,Z1077,Z1077⟩,⟨(R u98 Z2177 98),(R Z7727 u47 47),(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z4055⟩,⟨⟨Z453,Z5371,Z453,Z453⟩,⟨Z1341,Z6887,Z1341,Z1341⟩,(R u121 Z2544 121),Z4403⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5506,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1757 98),(R Z7072 u28 28),(R u98 Z1757 98),(R u98 Z1757 98)⟩,(R u57 Z2946 57),Z4704⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4898 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z940 u20 20) u23 23),Z5696,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u71 Z2007 71),Z7469,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3644⟩,⟨⟨(R u71 Z327 71),(R Z5245 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z6744,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u48 Z2253 48),(R Z7824 u47 47),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z4107⟩,⟨⟨Z491,Z5409,Z491,Z491⟩,⟨(R u84 Z1435 84),Z6912,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2623,(R Z4448 u96 96)⟩,⟨⟨(R u7 Z716 7),Z5539,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1814,Z7173,Z1814,Z1814⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4958,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1004 84),Z5741,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2062,(R (R Z7529 u28 28) u116 116),Z2062,Z2062⟩,Z3818⟩,⟨⟨(R u7 Z343 7),Z5317,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1224,(R Z6791 u116 116),Z1224,Z1224⟩,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R Z4263 u96 96)⟩,⟨⟨Z553,(R Z5433 u96 96),Z553,Z553⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z6961 u28 28),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,Z2677,Z4498⟩,⟨⟨(R u48 Z773 48),Z5582,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u98 Z1846 98),(R Z7250 u28 28),(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z3352,(R Z4807 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4841 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z5628 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1903,Z7325,Z1903,Z1903⟩,Z3427⟩,⟨⟨Z247,Z5015,Z247,Z247⟩,⟨Z1054,Z5786,Z1054,Z1054⟩,⟨(R u121 Z2126 121),Z7639,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z4004 u76 76)⟩,⟨⟨(R u65 Z418 65),(R Z5350 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1282,(R Z6866 u47 47),Z1282,Z1282⟩,(R (R (R u48 (R (R Z2478 u46 46) u47 47) 48) u64 64) u176 176),Z4352⟩,⟨⟨Z641,Z5471,Z641,Z641⟩,⟨(R u98 Z1741 98),(R Z7043 u28 28),(R u98 Z1741 98),(R u98 Z1741 98)⟩,(R u63 (R u55 Z2836 55) 63),Z4643⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4866 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),Z5661,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u98 Z1951 98),Z7416,(R u98 Z1951 98),(R u98 Z1951 98)⟩,Z3517⟩,⟨⟨Z298,Z5206,Z298,Z298⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5866,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R u43 Z2210 43) u47 47) u59 59) u171 171),(R (R Z7751 u28 28) u47 47),(R (R (R (R u43 Z2210 43) u47 47) u59 59) u171 171),(R (R (R (R u43 Z2210 43) u47 47) u59 59) u171 171)⟩,Z4067⟩,⟨⟨Z462,Z5378,Z462,Z462⟩,⟨Z1375,(R Z6891 u28 28),Z1375,Z1375⟩,(R u121 Z2551 121),Z4411⟩,⟨⟨Z680,(R Z5513 u96 96),Z680,Z680⟩,⟨(R u98 Z1761 98),(R Z7079 u47 47),(R u98 Z1761 98),(R u98 Z1761 98)⟩,(R u121 Z2956 121),Z4714⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4937,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z947 84),Z5702,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2018 71),(R Z7481 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3661⟩,⟨⟨(R u71 Z331 71),Z5272,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z6754 u28 28),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u48 Z2259 48),(R (R Z7830 u47 47) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z4116⟩,⟨⟨(R u43 Z503 43),Z5415,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u31 Z1461 31),(R Z6922 u28 28),(R u31 Z1461 31),(R u31 Z1461 31)⟩,(R (R Z2660 u116 116) u119 119),(R Z4455 u96 96)⟩,⟨⟨(R u71 Z736 71),Z5548,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,(R Z7192 u28 28),Z1818,Z1818⟩,(R u128 Z3104 128),(R (R Z4786 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4971,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1013 84),Z5748,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2075,(R Z7578 u28 28),Z2075,Z2075⟩,Z3825⟩,⟨⟨(R u71 Z363 71),Z5323,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z6806,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2336,Z4274⟩,⟨⟨Z561,(R Z5440 u96 96),Z561,Z561⟩,⟨(R u31 Z1614 31),Z6976,(R u31 Z1614 31),(R u31 Z1614 31)⟩,(R Z2689 u20 20),Z4535⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z5590 u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1853,(R (R Z7255 u28 28) u116 116),Z1853,Z1853⟩,Z3359,(R (R Z4813 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4846 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z871,(R Z5640 u96 96),Z871,Z871⟩,⟨Z1914,(R Z7357 u28 28),Z1914,Z1914⟩,Z3445⟩,⟨⟨Z269,Z5019,Z269,Z269⟩,⟨Z1064,Z5828,Z1064,Z1064⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R Z7650 u28 28) u116 116),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,(R Z4028 u76 76)⟩,⟨⟨(R u65 Z427 65),Z5357,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6875 u47 47),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R u57 Z2509 57),Z4364⟩,⟨⟨Z650,Z5494,Z650,Z650⟩,⟨(R u98 Z1749 98),Z7055,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u55 Z2884 55),Z4687⟩⟩,⟨⟨⟨Z35,(R Z4880 u76 76),Z35,Z35⟩,⟨(R u84 Z905 84),Z5670,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z7439,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3545⟩,⟨⟨(R u71 Z318 71),Z5214,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1103,Z6717,Z1103,Z1103⟩,⟨(R u48 (R u43 Z2243 43) 48),(R (R Z7756 u28 28) u47 47),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,Z4074⟩,⟨⟨Z483,Z5392,Z483,Z483⟩,⟨(R Z1389 u95 95),Z6897,(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4416⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5518 u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1765,(R Z7132 u28 28),Z1765,Z1765⟩,(R u121 Z2963 121),(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4947,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z958,Z5712,Z958,Z958⟩,⟨(R u48 Z2041 48),(R Z7491 u28 28),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3689⟩,⟨⟨(R u7 Z335 7),Z5290,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1203 u20 20) u23 23),(R Z6761 u47 47),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7844 u116 116),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z4235⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5421,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z6934,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R (R Z2664 u116 116) u119 119),(R Z4461 u96 96)⟩,⟨⟨(R u71 Z749 71),Z5563,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1826,(R Z7200 u116 116),Z1826,Z1826⟩,(R u128 (R u126 Z3301 126) 128),(R Z4795 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4977,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5764,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z2080 u112 112),(R Z7592 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u71 Z367 71),Z5332,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),(R Z6816 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2345 u110 110) u125 125),Z4306⟩,⟨⟨Z615,Z5448,Z615,Z615⟩,⟨(R u1 Z1675 1),Z6988,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u55 Z2731 55),Z4546⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z5595 u96 96),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1862,Z7278,Z1862,Z1862⟩,Z3376,(R Z4824 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4832 u76 76) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5606 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,(R (R Z7290 u47 47) u116 116),Z1894,Z1894⟩,Z3386⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4987 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u23 23),Z5776,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u57 Z2089 57),Z7613,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R Z3992 u76 76)⟩,⟨⟨Z387,(R Z5341 u96 96),Z387,Z387⟩,⟨(R u121 Z1270 121),(R Z6841 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z4320 u96 96)⟩,⟨⟨Z628,Z5454,Z628,Z628⟩,⟨(R u65 Z1698 65),(R (R Z6999 u28 28) u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R (R Z2767 u118 118) u119 119) u125 125),Z4582⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4856 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z887 u20 20),(R Z5647 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1923,(R Z7380 u47 47),Z1923,Z1923⟩,Z3471⟩,⟨⟨Z290,Z5045,Z290,Z290⟩,⟨Z1074,Z5835,Z1074,Z1074⟩,⟨(R u98 Z2164 98),(R Z7693 u28 28),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R Z4042 u76 76)⟩,⟨⟨Z440,Z5365,Z440,Z440⟩,⟨(R (R Z1337 u94 94) u122 122),Z6884,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u121 Z2538 121),Z4384⟩,⟨⟨Z657,Z5501,Z657,Z657⟩,⟨(R u98 Z1754 98),Z7064,(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u128 Z2924 128),Z4701⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4892 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z910,Z5693,Z910,Z910⟩,⟨(R u7 Z1990 7),(R Z7449 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3611⟩,⟨⟨(R u71 Z324 71),(R Z5237 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1125 u118 118),Z6732,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u48 (R u43 Z2248 43) 48),(R (R Z7764 u28 28) u116 116),(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,Z4100⟩,⟨⟨(R Z488 u76 76),Z5404,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1422 84),Z6905,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2613,(R Z4432 u96 96)⟩,⟨⟨(R u7 Z707 7),Z5528,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,(R Z7164 u47 47),Z1794,Z1794⟩,(R (R Z3069 u107 107) u127 127),(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4953 u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),Z5730,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2053,Z7515,Z2053,Z2053⟩,Z3795⟩,⟨⟨(R u7 Z340 7),Z5310,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1215 84),Z6788,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2295,Z4256⟩,⟨⟨Z548,Z5429,Z548,Z548⟩,⟨(R u31 Z1554 31),(R Z6949 u28 28),(R u31 Z1554 31),(R u31 Z1554 31)⟩,Z2671,Z4474⟩,⟨⟨Z770,Z5575,Z770,Z770⟩,⟨Z1837,(R Z7225 u116 116),Z1837,Z1837⟩,Z3322,(R Z4801 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4836 u76 76) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z5614 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z7300,Z1899,Z1899⟩,Z3415⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4999,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1050,Z5781,Z1050,Z1050⟩,⟨(R u121 Z2115 121),(R (R Z7630 u47 47) u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3999 u76 76) u96 96)⟩,⟨⟨(R u1 Z401 1),(R Z5347 u96 96),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 Z1277 121),(R (R Z6846 u28 28) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u48 Z2472 48),Z4339⟩,⟨⟨Z635,Z5468,Z635,Z635⟩,⟨(R u65 Z1704 65),Z7037,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u63 (R u55 Z2827 55) 63),Z4640⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4863 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z895,Z5655,Z895,Z895⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7392 u47 47),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,Z3500⟩,⟨⟨Z295,(R Z5195 u96 96),Z295,Z295⟩,⟨Z1079,Z5858,Z1079,Z1079⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7728 u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z4058⟩,⟨⟨Z456,Z5374,Z456,Z456⟩,⟨(R u31 Z1358 31),Z6888,(R u31 Z1358 31),(R u31 Z1358 31)⟩,(R u121 Z2547 121),Z4404⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5509 u96 96),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1758 98),Z7075,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u57 Z2947 57),Z4711⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4899 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z942 u20 20) u23 23),Z5698,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u71 Z2010 71),(R Z7471 u47 47),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3645⟩,⟨⟨(R u71 Z328 71),Z5252,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),(R Z6745 u47 47),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2254 48),(R Z7825 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z4111⟩,⟨⟨(R Z492 u76 76),Z5410,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z6915 u116 116),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u55 Z2632 55),(R Z4450 u96 96)⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z5543,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1815 u107 107),Z7183,(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4961,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1007 84),Z5744,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2068,(R Z7561 u47 47),Z2068,Z2068⟩,Z3821⟩,⟨⟨(R u7 Z344 7),Z5319,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1227 84),Z6794,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),(R Z4264 u96 96)⟩,⟨⟨Z555,(R Z5435 u96 96),Z555,Z555⟩,⟨(R u63 (R u31 Z1566 31) 63),Z6964,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,Z2678,Z4505⟩,⟨⟨(R u48 Z774 48),Z5584,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u98 Z1848 98),(R Z7252 u28 28),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3353,(R Z4808 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4843 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z5629 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1905,Z7338,Z1905,Z1905⟩,Z3428⟩,⟨⟨Z265,Z5016,Z265,Z265⟩,⟨Z1056,Z5824,Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R Z7645 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z4010 u76 76)⟩,⟨⟨(R u65 Z421 65),Z5352,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1288,(R Z6867 u116 116),Z1288,Z1288⟩,(R (R (R u48 (R Z2479 u47 47) 48) u64 64) u176 176),Z4359⟩,⟨⟨Z644,Z5484,Z644,Z644⟩,⟨(R u98 Z1743 98),Z7048,(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R u63 (R u55 Z2839 55) 63),Z4644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4877 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),Z5664,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1954,(R Z7420 u47 47),Z1954,Z1954⟩,Z3519⟩,⟨⟨(R u7 Z306 7),Z5208,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5869,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R u43 Z2212 43) u47 47) u59 59) u171 171),(R (R Z7752 u28 28) u116 116),(R (R (R (R u43 Z2212 43) u47 47) u59 59) u171 171),(R (R (R (R u43 Z2212 43) u47 47) u59 59) u171 171)⟩,Z4068⟩,⟨⟨Z472,Z5379,Z472,Z472⟩,⟨Z1376,Z6894,Z1376,Z1376⟩,Z2556,Z4412⟩,⟨⟨Z683,(R Z5515 u96 96),Z683,Z683⟩,⟨(R u98 Z1762 98),(R Z7097 u28 28),(R u98 Z1762 98),(R u98 Z1762 98)⟩,(R u121 Z2957 121),Z4715⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4939 u96 96),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u84 Z948 84),Z5703,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2021 71),(R Z7483 u47 47),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3663⟩,⟨⟨(R u71 Z332 71),Z5273,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1182,Z6757,Z1182,Z1182⟩,⟨(R u48 Z2260 48),(R Z7834 u47 47),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z4199⟩,⟨⟨Z514,(R Z5418 u96 96),Z514,Z514⟩,⟨Z1464,Z6925,Z1464,Z1464⟩,(R (R Z2661 u116 116) u119 119),(R Z4456 u96 96)⟩,⟨⟨(R u71 Z740 71),Z5549,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1823,Z7195,Z1823,Z1823⟩,Z3107,(R Z4787 u76 76)⟩⟩,⟨⟨⟨Z163,Z4973,Z163,Z163⟩,⟨(R u84 Z1017 84),Z5750,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2077 u112 112),Z7581,(R Z2077 u112 112),(R Z2077 u112 112)⟩,Z3854⟩,⟨⟨(R u71 Z364 71),Z5324,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z6808 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2339,Z4276⟩,⟨⟨Z564,(R Z5441 u96 96),Z564,Z564⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6978,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2690 u20 20),Z4539⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5592 u96 96),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u98 Z1855 98),Z7273,(R u98 Z1855 98),(R u98 Z1855 98)⟩,Z3372,(R Z4814 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4847 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z873,(R Z5641 u96 96),Z873,Z873⟩,⟨Z1919,(R Z7358 u28 28),Z1919,Z1919⟩,Z3446⟩,⟨⟨Z270,Z5032,Z270,Z270⟩,⟨Z1067,Z5829,Z1067,Z1067⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7667,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z428 65),Z5359,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6876 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u57 Z2512 57),(R Z4371 u96 96)⟩,⟨⟨Z651,Z5496,Z651,Z651⟩,⟨(R u98 Z1750 98),Z7056,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u55 Z2885 55),Z4695⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4881 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z5681,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1977,(R Z7441 u47 47),Z1977,Z1977⟩,Z3546⟩,⟨⟨(R u71 Z319 71),Z5219,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,Z6719,Z1105,Z1105⟩,⟨(R u43 Z2244 43),(R Z7759 u28 28),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z4079⟩,⟨⟨Z484,Z5393,Z484,Z484⟩,⟨(R Z1390 u95 95),(R Z6898 u47 47),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z4422 u96 96)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5519 u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u43 Z1773 43),(R Z7133 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4738 u76 76) u96 96)⟩⟩,⟨⟨⟨Z88,Z4948,Z88,Z88⟩,⟨Z961,Z5713,Z961,Z961⟩,⟨(R u48 Z2044 48),(R Z7502 u28 28),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3696⟩,⟨⟨(R u7 Z336 7),Z5301,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1205 u20 20) u23 23),(R Z6762 u116 116),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z7846 u47 47) u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z4243⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z5423,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z6936 u28 28),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,(R Z2665 u119 119),(R Z4462 u96 96)⟩,⟨⟨(R Z754 u95 95),Z5564,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1827,Z7203,Z1827,Z1827⟩,(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R Z4796 u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4981 u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5765,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z2081 u112 112),(R Z7593 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u71 Z368 71),Z5334,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1253 57),Z6818,(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2346 u110 110) u125 125),Z4307⟩,⟨⟨Z620,Z5449,Z620,Z620⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6990 u116 116),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,(R u55 Z2735 55),Z4547⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5596 u96 96),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1869 u116 116),(R Z7284 u47 47),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3378,(R (R Z4826 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4833 u76 76) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5609 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,Z7294,Z1895,Z1895⟩,Z3388⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4988 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u23 23),Z5777,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7615 u47 47),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R Z3995 u76 76)⟩,⟨⟨(R u1 Z389 1),(R Z5342 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z6843 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2451 u112 112) u127 127),Z4322⟩,⟨⟨Z629,Z5459,Z629,Z629⟩,⟨(R u65 Z1700 65),Z7016,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R (R Z2769 u118 118) u119 119) u125 125),Z4584⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4857 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R Z5648 u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1924,Z7383,Z1924,Z1924⟩,Z3472⟩,⟨⟨Z292,Z5049,Z292,Z292⟩,⟨Z1075,Z5854,Z1075,Z1075⟩,⟨Z2166,(R (R Z7694 u28 28) u47 47),Z2166,Z2166⟩,(R Z4043 u76 76)⟩,⟨⟨Z446,Z5369,Z446,Z446⟩,⟨(R (R Z1339 u94 94) u122 122),Z6885,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u121 Z2541 121),Z4391⟩,⟨⟨Z663,Z5503,Z663,Z663⟩,⟨(R u98 Z1755 98),Z7069,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R (R (R Z2927 u116 116) u118 118) u119 119),Z4702⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4895 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,Z5694,Z915,Z915⟩,⟨(R u55 (R u7 Z1993 7) 55),(R (R Z7450 u28 28) u47 47),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,Z3613⟩,⟨⟨(R u71 Z325 71),(R Z5239 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1126 u94 94) u118 118),Z6733,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u48 (R u43 Z2249 43) 48),(R (R (R Z7766 u28 28) u47 47) u116 116),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,Z4102⟩,⟨⟨(R Z489 u76 76),Z5405,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1424,Z6906,Z1424,Z1424⟩,(R u55 Z2619 55),(R Z4437 u96 96)⟩,⟨⟨(R u7 Z710 7),Z5529,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1797,(R Z7167 u47 47),Z1797,Z1797⟩,Z3071,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4954,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1001 84),Z5738,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2057,Z7518,Z2057,Z2057⟩,Z3799⟩,⟨⟨(R u7 Z341 7),Z5313,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1220 84),Z6789,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2313,Z4260⟩,⟨⟨Z550,(R Z5431 u96 96),Z550,Z550⟩,⟨(R u63 (R u31 Z1557 31) 63),Z6952,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,Z2672,Z4482⟩,⟨⟨(R u48 Z771 48),Z5578,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1838,Z7227,Z1838,Z1838⟩,Z3326,(R Z4803 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4838 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5615 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1900,(R Z7304 u47 47),Z1900,Z1900⟩,Z3422⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5000,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,Z5783,Z1051,Z1051⟩,⟨(R u121 Z2117 121),(R Z7633 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R Z4000 u76 76) u96 96)⟩,⟨⟨(R Z410 u137 137),(R Z5348 u96 96),(R Z410 u137 137),(R Z410 u137 137)⟩,⟨(R u121 Z1279 121),Z6864,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R (R u48 (R (R Z2475 u46 46) u47 47) 48) u64 64) u176 176),Z4348⟩,⟨⟨Z637,Z5469,Z637,Z637⟩,⟨(R u98 Z1739 98),Z7038,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u63 (R u55 Z2830 55) 63),Z4641⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4864 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,Z5659,Z897,Z897⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R Z7401 u28 28),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,Z3501⟩,⟨⟨Z296,Z5198,Z296,Z296⟩,⟨Z1082,Z5860,Z1082,Z1082⟩,⟨(R u43 Z2191 43),(R Z7749 u28 28),(R u43 Z2191 43),(R u43 Z2191 43)⟩,Z4060⟩,⟨⟨Z457,Z5376,Z457,Z457⟩,⟨Z1369,Z6889,Z1369,Z1369⟩,(R u121 Z2548 121),Z4407⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5510 u96 96),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1759 98),Z7076,(R u98 Z1759 98),(R u98 Z1759 98)⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z4712⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z4901 u76 76),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z943 u23 23),Z5699,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u71 Z2012 71),(R Z7472 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3649⟩,⟨⟨(R u71 Z329 71),Z5256,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z6749,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2255 48),(R Z7827 u47 47),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z4114⟩,⟨⟨Z493,Z5412,Z493,Z493⟩,⟨Z1447,Z6919,Z1447,Z1447⟩,Z2655,(R Z4451 u96 96)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5545,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1816 u107 107),(R Z7185 u47 47),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z4784 u76 76)⟩⟩,⟨⟨⟨Z141,Z4964,Z141,Z141⟩,⟨(R u84 Z1008 84),Z5745,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2069,(R Z7568 u28 28),Z2069,Z2069⟩,Z3823⟩,⟨⟨(R u71 Z361 71),Z5321,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1232 u96 96),Z6795,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4266⟩,⟨⟨Z557,(R Z5437 u96 96),Z557,Z557⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z6972 u28 28),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,Z2680,Z4506⟩,⟨⟨(R u48 Z777 48),(R Z5587 u96 96),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1849,(R Z7253 u28 28),Z1849,Z1849⟩,Z3355,(R Z4810 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4844 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,(R Z5630 u96 96),Z859,Z859⟩,⟨Z1909,Z7348,Z1909,Z1909⟩,Z3441⟩,⟨⟨Z267,Z5017,Z267,Z267⟩,⟨Z1058,Z5825,Z1058,Z1058⟩,⟨(R Z2131 u107 107),(R Z7648 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z4012 u76 76)⟩,⟨⟨(R u65 Z422 65),Z5353,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6871 u47 47),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),Z4362⟩,⟨⟨Z646,Z5485,Z646,Z646⟩,⟨(R u98 Z1744 98),Z7049,(R u98 Z1744 98),(R u98 Z1744 98)⟩,(R u55 (R Z2848 u23 23) 55),Z4676⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4878 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),Z5668,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u98 Z1957 98),(R Z7424 u28 28),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3522⟩,⟨⟨(R u7 Z315 7),(R Z5209 u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6713,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R (R u43 Z2215 43) u47 47) u59 59) u171 171),(R Z7754 u28 28),(R (R (R (R u43 Z2215 43) u47 47) u59 59) u171 171),(R (R (R (R u43 Z2215 43) u47 47) u59 59) u171 171)⟩,(R Z4071 u96 96)⟩,⟨⟨Z473,Z5380,Z473,Z473⟩,⟨Z1377,Z6895,Z1377,Z1377⟩,Z2560,Z4414⟩,⟨⟨Z689,(R Z5516 u96 96),Z689,Z689⟩,⟨(R u98 Z1763 98),(R Z7108 u28 28),(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R u121 Z2961 121),Z4716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4944,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z5705,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2030,(R Z7484 u116 116),Z2030,Z2030⟩,Z3668⟩,⟨⟨(R u71 Z333 71),Z5275,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1197,Z6759,Z1197,Z1197⟩,⟨(R u48 Z2261 48),(R Z7837 u47 47),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z4203 u96 96)⟩,⟨⟨Z531,Z5419,Z531,Z531⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6926,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R Z2662 u116 116) u119 119),(R Z4459 u96 96)⟩,⟨⟨(R u71 Z742 71),Z5561,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1824,Z7198,Z1824,Z1824⟩,(R u128 Z3116 128),(R Z4793 u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4975,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5762,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z2078 u112 112),(R Z7590 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3866⟩,⟨⟨(R u71 Z365 71),Z5325,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1244 57),Z6812,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R Z2342 u110 110) u125 125),Z4282⟩,⟨⟨Z599,Z5443,Z599,Z599⟩,⟨Z1659,(R Z6982 u28 28),Z1659,Z1659⟩,(R Z2691 u20 20),Z4543⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5593 u96 96),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨(R u98 Z1857 98),(R Z7275 u47 47),(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z3373,(R Z4816 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4849 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z5643 u96 96),Z882,Z882⟩,⟨Z1920,(R (R Z7359 u28 28) u47 47),Z1920,Z1920⟩,Z3447⟩,⟨⟨Z287,Z5033,Z287,Z287⟩,⟨Z1070,Z5830,Z1070,Z1070⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),Z7668,(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,(R Z4031 u76 76)⟩,⟨⟨(R u65 Z430 65),Z5360,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z6878 u47 47),Z1322,Z1322⟩,(R u57 Z2516 57),(R Z4372 u96 96)⟩,⟨⟨Z652,Z5497,Z652,Z652⟩,⟨(R u98 Z1751 98),(R Z7058 u28 28),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u55 Z2888 55),Z4696⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4889 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z907,Z5683,Z907,Z907⟩,⟨(R u7 Z1981 7),(R Z7442 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3547⟩,⟨⟨(R u71 Z320 71),Z5220,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,Z6720,Z1108,Z1108⟩,⟨(R u43 Z2245 43),(R (R Z7760 u28 28) u47 47),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z4082⟩,⟨⟨Z485,Z5394,Z485,Z485⟩,⟨Z1391,(R Z6899 u116 116),Z1391,Z1391⟩,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R Z4424 u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5521,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u43 Z1779 43),(R (R Z7134 u28 28) u47 47),(R u43 Z1779 43),(R u43 Z1779 43)⟩,(R u121 Z3046 121),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4949,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5715,Z969,Z969⟩,⟨(R u48 Z2045 48),Z7505,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3756⟩,⟨⟨(R u7 Z337 7),Z5304,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1207 u20 20) u23 23),(R Z6776 u47 47),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z7849 u47 47) u116 116),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z4244⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5425,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z6939,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,Z2667,(R Z4463 u96 96)⟩,⟨⟨Z758,Z5572,Z758,Z758⟩,⟨Z1828,Z7204,Z1828,Z1828⟩,Z3318,(R Z4797 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4983 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5766,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z2082 u112 112),(R (R Z7594 u28 28) u47 47),(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R Z3986 u76 76)⟩,⟨⟨(R u71 Z369 71),Z5336,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1254 57),(R Z6819 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2347 u125 125),Z4308⟩,⟨⟨Z621,Z5450,Z621,Z621⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6996 u28 28),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4566⟩,⟨⟨(R u1 Z814 1),(R Z5598 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,(R Z7285 u116 116),Z1871,Z1871⟩,Z3382,(R (R Z4827 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4834 u76 76) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z5612 u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z7295,Z1897,Z1897⟩,Z3390⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4989 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1047 u23 23),Z5779,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z7616 u116 116),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,(R Z3996 u76 76)⟩,⟨⟨(R u1 Z392 1),(R Z5344 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z6844 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2452 u107 107) u112 112) u127 127),Z4324⟩,⟨⟨Z631,Z5461,Z631,Z631⟩,⟨(R u65 Z1701 65),(R Z7024 u47 47),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2770 u118 118) u125 125),Z4631⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4860 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R Z5650 u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,(R Z7389 u47 47),Z1928,Z1928⟩,Z3489⟩,⟨⟨Z293,Z5052,Z293,Z293⟩,⟨Z1076,Z5855,Z1076,Z1076⟩,⟨(R u98 Z2171 98),Z7723,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R Z4044 u76 76)⟩,⟨⟨Z452,Z5370,Z452,Z452⟩,⟨(R (R Z1340 u94 94) u122 122),Z6886,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u121 Z2542 121),Z4400⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5504,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1756 98),Z7070,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u57 Z2945 57),Z4703⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4896 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z938 u20 20) u23 23),Z5695,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R (R Z7451 u28 28) u116 116),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,Z3642⟩,⟨⟨(R u71 Z326 71),(R Z5242 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z6738 u28 28),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u43 Z2252 43),Z7823,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z4103⟩,⟨⟨(R Z490 u76 76),Z5406,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1429 84),Z6910,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u55 Z2620 55),(R Z4439 u96 96)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5530,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨(R Z1813 u107 107),(R (R Z7170 u47 47) u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4956,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1002 84),Z5740,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2059,(R Z7527 u28 28),Z2059,Z2059⟩,Z3800⟩,⟨⟨(R u7 Z342 7),(R Z5314 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1221 84),(R Z6790 u47 47),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R Z4262 u96 96)⟩,⟨⟨Z551,(R Z5432 u96 96),Z551,Z551⟩,⟨(R u63 (R u31 Z1560 31) 63),Z6955,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,Z2674,Z4490⟩,⟨⟨Z772,Z5579,Z772,Z772⟩,⟨(R u98 Z1845 98),(R Z7238 u28 28),(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z3351,(R Z4805 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4839 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R Z5626 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1902,(R Z7322 u28 28),Z1902,Z1902⟩,Z3425⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5010,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,Z5784,Z1053,Z1053⟩,⟨(R u121 Z2119 121),Z7636,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u65 Z415 65),(R Z5349 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),Z6865,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R (R u48 (R (R Z2477 u46 46) u47 47) 48) u64 64) u176 176),Z4350⟩,⟨⟨Z638,Z5470,Z638,Z638⟩,⟨(R u98 Z1740 98),Z7041,(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R u63 (R u55 Z2833 55) 63),Z4642⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4865 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z899,Z5660,Z899,Z899⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R Z7413 u28 28),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,Z3505⟩,⟨⟨Z297,Z5204,Z297,Z297⟩,⟨Z1088,Z5864,Z1088,Z1088⟩,⟨(R u43 Z2198 43),(R Z7750 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z4064⟩,⟨⟨Z459,Z5377,Z459,Z459⟩,⟨Z1370,Z6890,Z1370,Z1370⟩,(R u121 Z2550 121),Z4408⟩,⟨⟨Z679,(R Z5511 u96 96),Z679,Z679⟩,⟨(R u98 Z1760 98),Z7078,(R u98 Z1760 98),(R u98 Z1760 98)⟩,(R u121 Z2955 121),Z4713⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4935,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z945 84),Z5700,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2016 71),(R Z7480 u47 47),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3651⟩,⟨⟨(R u71 Z330 71),Z5266,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),Z6751,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,(R Z7828 u116 116),Z2258,Z2258⟩,Z4115⟩,⟨⟨(R u43 Z500 43),Z5413,(R u43 Z500 43),(R u43 Z500 43)⟩,⟨(R u31 Z1459 31),Z6920,(R u31 Z1459 31),(R u31 Z1459 31)⟩,Z2659,(R Z4452 u96 96)⟩,⟨⟨(R u71 Z733 71),Z5547,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u107 107),Z7189,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u128 Z3103 128),(R Z4785 u76 76)⟩⟩,⟨⟨⟨Z156,(R Z4966 u96 96),Z156,Z156⟩,⟨(R u84 Z1010 84),Z5747,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2072,Z7571,Z2072,Z2072⟩,Z3824⟩,⟨⟨(R u71 Z362 71),Z5322,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1235,(R Z6803 u47 47),Z1235,Z1235⟩,Z2334,Z4270⟩,⟨⟨Z559,(R Z5438 u96 96),Z559,Z559⟩,⟨(R u31 (R Z1574 u23 23) 31),Z6975,(R u31 (R Z1574 u23 23) 31),(R u31 (R Z1574 u23 23) 31)⟩,Z2683,Z4508⟩,⟨⟨Z779,(R Z5588 u96 96),Z779,Z779⟩,⟨Z1851,(R (R Z7254 u28 28) u47 47),Z1851,Z1851⟩,Z3357,(R Z4811 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4845 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,(R Z5638 u96 96),Z864,Z864⟩,⟨Z1911,(R Z7351 u116 116),Z1911,Z1911⟩,Z3443⟩,⟨⟨Z268,Z5018,Z268,Z268⟩,⟨Z1060,Z5826,Z1060,Z1060⟩,⟨Z2136,(R (R Z7649 u28 28) u47 47),Z2136,Z2136⟩,(R Z4020 u76 76)⟩,⟨⟨(R u65 Z424 65),Z5355,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6874,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2507,Z4363⟩,⟨⟨Z647,Z5486,Z647,Z647⟩,⟨(R u98 Z1746 98),Z7053,(R u98 Z1746 98),(R u98 Z1746 98)⟩,Z2878,Z4680⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4879 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z904 84),Z5669,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u98 Z1963 98),(R Z7434 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3524⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5212,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6714,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2242,(R Z7755 u28 28),Z2242,Z2242⟩,(R Z4072 u96 96)⟩,⟨⟨Z476,Z5391,Z476,Z476⟩,⟨(R Z1388 u95 95),Z6896,(R Z1388 u95 95),(R Z1388 u95 95)⟩,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z4415⟩,⟨⟨(R Z700 u110 110),(R Z5517 u96 96),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1764 98),(R Z7130 u28 28),(R u98 Z1764 98),(R u98 Z1764 98)⟩,(R u121 Z2962 121),Z4723⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4946,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u84 Z952 84),Z5711,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u48 Z2035 48),(R (R Z7486 u47 47) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3670⟩,⟨⟨Z334,Z5289,Z334,Z334⟩,⟨Z1202,Z6760,Z1202,Z1202⟩,⟨Z2282,(R Z7843 u47 47),Z2282,Z2282⟩,Z4211⟩,⟨⟨(R Z540 u76 76),Z5420,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1490,(R Z6929 u47 47),Z1490,Z1490⟩,(R Z2663 u116 116),(R Z4460 u96 96)⟩,⟨⟨(R u71 Z746 71),Z5562,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R Z7199 u47 47),Z1825,Z1825⟩,(R (R Z3121 u116 116) u122 122),(R Z4794 u76 76)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4976,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5763,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2079,(R Z7591 u28 28),Z2079,Z2079⟩,Z3868⟩,⟨⟨(R u71 Z366 71),(R Z5327 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1245 57),(R Z6815 u47 47),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R Z2344 u110 110) u125 125),Z4298⟩,⟨⟨Z609,Z5444,Z609,Z609⟩,⟨(R u1 Z1672 1),Z6985,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2719,Z4545⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5594 u96 96),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u98 Z1859 98),(R Z7276 u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z3375,(R Z4823 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4851 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z883,(R Z5644 u96 96),Z883,Z883⟩,⟨Z1921,(R (R Z7360 u28 28) u116 116),Z1921,Z1921⟩,Z3469⟩,⟨⟨Z288,Z5034,Z288,Z288⟩,⟨Z1072,Z5832,Z1072,Z1072⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R Z7682 u47 47),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,(R Z4034 u76 76)⟩,⟨⟨(R u65 Z431 65),Z5361,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,(R Z6879 u116 116),Z1328,Z1328⟩,(R u57 Z2518 57),Z4374⟩,⟨⟨Z653,Z5499,Z653,Z653⟩,⟨(R u98 Z1752 98),Z7061,(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2897,Z4699⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4890 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z908,Z5684,Z908,Z908⟩,⟨(R u7 Z1984 7),(R Z7446 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3550⟩,⟨⟨(R u71 Z321 71),(R Z5222 u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R Z6728 u47 47),Z1114,Z1114⟩,⟨(R u43 Z2246 43),(R (R Z7761 u28 28) u116 116),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z4084⟩,⟨⟨Z486,Z5395,Z486,Z486⟩,⟨(R Z1392 u95 95),Z6901,(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u98 Z2596 98),(R Z4427 u96 96)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5522,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u43 Z1782 43),(R (R Z7135 u28 28) u116 116),(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R u121 Z3048 121),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4950,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z997 84),Z5728,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u48 Z2047 48),Z7508,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3793⟩,⟨⟨(R u7 Z338 7),Z5305,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1209 84),(R Z6783 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2293 u76 76) u107 107) u112 112),Z4247⟩,⟨⟨(R Z545 u107 107),Z5426,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6940,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2668,(R Z4464 u96 96)⟩,⟨⟨(R u48 Z762 48),Z5573,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1835,(R Z7217 u28 28),Z1835,Z1835⟩,Z3319,(R Z4799 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4985 u96 96),Z194,Z194⟩,⟨Z1023,Z5774,Z1023,Z1023⟩,⟨Z2083,(R (R Z7595 u28 28) u116 116),Z2083,Z2083⟩,(R Z3988 u76 76)⟩,⟨⟨(R u71 Z370 71),Z5338,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),Z6822,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R (R (R Z2448 u107 107) u112 112) u127 127),Z4316⟩,⟨⟨Z625,Z5451,Z625,Z625⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6997 u28 28),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,Z2764,Z4574⟩,⟨⟨(R u1 Z817 1),(R Z5603 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1877,(R Z7287 u47 47),Z1877,Z1877⟩,Z3384,(R (R Z4828 u76 76) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26508 ok26508)
