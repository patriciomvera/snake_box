import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s35531 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260711) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 810742496564248620) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 1026938369496236116) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 138004682702958) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3375461) (lf 1269899) (lf 1269899)) (node (lf 10994736874783114616842) (lf 136351522422836) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12175256455500754599946) (lf 9150666049822886068324) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1630363545428901930) (lf 6493920523659648335884) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10403111059) (lf 14630469643) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 8855401025763917086774) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085524113) (lf 1130496974890811412) (lf 123709085524113) (lf 123709085524113)) (node (lf 679987) (lf 7453340372176197894166) (lf 679987) (lf 679987))) (node (node (lf 1269787) (lf 8043600154838469885976) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 131956831289446) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441666201) (lf 1130517866685792292) (lf 119311441666201) (lf 119311441666201)) (node (lf 17249018097) (lf 8191327239711350259754) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1204363) (lf 3309873) (lf 1204363) (lf 1204363)) (node (lf 99517413499043) (lf 119858310889516) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543875) (lf 1035953265466703956) (lf 15369543875) (lf 15369543875)) (node (lf 15772442787) (lf 1130517869235929162) (lf 15772442787) (lf 15772442787))) (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (node (lf 1351106279510458380) (lf 1080962874132299828) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 13624713357) (lf 1103475376321282056) (lf 13624713357) (lf 13624713357)) (node (lf 15906726061) (lf 7969759128750899150860) (lf 15906726061) (lf 15906726061))) (node (node (lf 12147957909) (lf 125353654517844) (lf 12147957909) (lf 12147957909)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 5973385237) (lf 1130493676490096662) (lf 5973385237) (lf 5973385237)) (node (lf 1728691) (lf 7453340374375221149722) (lf 1728691) (lf 1728691))) (node (node (lf 1548429) (lf 131951596797976) (lf 1548429) (lf 1548429)) (node (lf 16711622809) (lf 1053947873035190336) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066907) (lf 1103492970520854566) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 999903583229689918) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 10847144907794593103878) (lf 1026915279752036396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 126458200178888) (lf 8486511197877514797142) (lf 126458200178888) (lf 126458200178888)) (node (lf 1892579) (lf 5460866824533992112136) (lf 1892579) (lf 1892579))) (node (node (lf 1433759) (lf 3539321) (lf 1433759) (lf 1433759)) (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 1130525561388253192) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833839) (lf 7453178241490100633620) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 118209782161559) (lf 1080989264223535204) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740181) (lf 128656283091016) (lf 101716973740181) (lf 101716973740181)) (node (lf 14967038163) (lf 1103512760656707606) (lf 14967038163) (lf 14967038163)) (node (lf 16712130775) (lf 8781505953182282924068) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819095703) (lf 981868287690965016) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 9150593972437638709312) (lf 106115691372703) (lf 106115691372703)) (node (lf 6376087639) (lf 1103500667370799146) (lf 6376087639) (lf 6376087639)) (node (lf 3293453) (lf 8781532989073698357310) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1122313) (lf 3277139) (lf 1122313) (lf 1122313)) (node (lf 1515687) (lf 9150638997438796218412) (lf 1515687) (lf 1515687)) (node (lf 1777865) (lf 8855473103149164445786) (lf 1777865) (lf 1777865)) (node (lf 1974503) (lf 936849886690279432) (lf 1974503) (lf 1974503))) (node (node (lf 11879456905) (lf 1080947482781679640) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 7896107283534492270646) (lf 12819226795) (lf 12819226795)) (node (lf 12396644407632502259728) (lf 138001058463756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 62129856716849) (lf 7010456384819777716246) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893333) (lf 8633850929201975492632) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091751) (lf 123159932829786) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882073) (lf 1130525562596212762) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056427) (lf 7969849215037097885734) (lf 2056427) (lf 2056427))) (node (node (lf 15101075609) (lf 8412724187497681911832) (lf 15101075609) (lf 15101075609)) (node (lf 12953575601) (lf 1117002666804412488) (lf 12953575601) (lf 12953575601)) (node (lf 1004422578034032798) (lf 1103503966308384816) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3277079)))) (node (node (node (node (lf 286727) (lf 3195179) (lf 286727) (lf 286727)) (node (lf 29140078338083) (lf 100067101294636) (lf 29140078338083) (lf 29140078338083)) (node (lf 14161633475) (lf 1117010363385823316) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1103500668712976446) (lf 7181492323) (lf 7181492323))) (node (node (lf 9887652990688889487364) (lf 3506533) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204227498147) (lf 8265006135112823734324) (lf 129204227498147) (lf 129204227498147)) (node (lf 13893198019) (lf 1103458883646619656) (lf 13893198019) (lf 13893198019)) (node (lf 130307900137643) (lf 7453151215494289850380) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14161240211) (lf 15435874315) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 8412724203990356328502) (lf 106114751783085) (lf 106114751783085)) (node (lf 5704933443) (lf 138001058529300) (lf 5704933443) (lf 5704933443)) (node (lf 2007267) (lf 7969903249436533407766) (lf 2007267) (lf 2007267))) (node (node (lf 10404368998033136959498) (lf 8633895965198249279512) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526455) (lf 136355548954736) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867454570696) (lf 1103512761596231716) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17248952513) (lf 972878686393663536) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1597587) (lf 3473717) (lf 1597587) (lf 1597587)) (node (lf 11611185285) (lf 128654404042796) (lf 11611185285) (lf 11611185285)) (node (lf 1026930679425286276) (lf 1053968763756265556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 195719848542276) (lf 1130534361910591562) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 253959) (lf 3457393) (lf 253959) (lf 253959)) (node (lf 130304007577771) (lf 8855401024664405458996) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906513037) (lf 134702523547656) (lf 15906513037) (lf 15906513037)) (node (lf 1941733) (lf 909828289194442764) (lf 1941733) (lf 1941733))) (node (node (lf 47830433718291) (lf 136347495596043) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282405043) (lf 123158187999296) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 1130500273559961622) (lf 1761367) (lf 1761367)) (node (lf 2007221) (lf 8191264180520473935898) (lf 2007221) (lf 2007221))) (node (node (lf 4228112411) (lf 8043645190834743672856) (lf 4228112411) (lf 4228112411)) (node (lf 1581245) (lf 8412679173491640680512) (lf 1581245) (lf 1581245)) (node (lf 1126021967331868826) (lf 1103500667102363686) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3514795) (lf 972885284000301124) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 11074084997) (lf 11074084997)) (node (lf 12282290339) (lf 1116987273641623596) (lf 12282290339) (lf 12282290339)) (node (lf 44535120437257) (lf 8634103164865969160278) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892519) (lf 828744803935240200) (lf 1892519) (lf 1892519))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 128655075131446) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 1130484879725854732) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090831) (lf 7453250299084138692628) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 963857191877664914) (lf 1117021359777448042) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9002857885867424759956) (lf 14630469716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16577650839) (lf 1103473178505953306) (lf 16577650839) (lf 16577650839)) (node (lf 16577650871) (lf 828755801064947750) (lf 16577650871) (lf 16577650871))) (node (node (lf 1581215) (lf 1053925882802634776) (lf 1581215) (lf 1581215)) (node (lf 105565935485086) (lf 9150611986836148224064) (lf 105565935485086) (lf 105565935485086)) (node (lf 6376054815) (lf 134702523875376) (lf 6376054815) (lf 6376054815)) (node (lf 3244303) (lf 8781560010671462629438) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205138888510980100) (lf 3539285) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1450149) (lf 8412535051706494795828) (lf 1450149) (lf 1450149)) (node (lf 14027399365) (lf 9150666044325327929434) (lf 14027399365) (lf 14027399365)) (node (lf 1974501) (lf 7969849198544423469064) (lf 1974501) (lf 1974501))) (node (node (lf 14027202705) (lf 1053936880133685292) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 9150485880549023481910) (lf 16040583343) (lf 16040583343)) (node (lf 12396716473473078722576) (lf 1130514566540247052) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194321) (lf 7969732112650693017622) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393367) (lf 98966247473176) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669463) (lf 131956025983066) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865737) (lf 1103475378200330276) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056381) (lf 7969903258232626429990) (lf 2056381) (lf 2056381))) (node (node (lf 2617548835) (lf 8486529178191163850776) (lf 2617548835) (lf 2617548835)) (node (lf 12953526449) (lf 8412697192288196706376) (lf 12953526449) (lf 12953526449)) (node (lf 53332690018385) (lf 134702926594110) (lf 53332690018385) (lf 53332690018385)) (lf 3195163)))) (node (node (node (node (lf 286739) (lf 3375405) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 8412535047308448284716) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530236715075) (lf 1053962166686400596) (lf 55530236715075) (lf 55530236715075)) (node (lf 15504023779) (lf 1130534361105285182) (lf 15504023779) (lf 15504023779))) (node (node (lf 11611021453) (lf 3424615) (lf 11611021453) (lf 11611021453)) (node (lf 1053936882281627786) (lf 900818887158333492) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 15772246211) (lf 1103464381204840456) (lf 15772246211) (lf 15772246211)) (node (lf 9224444023324234498250) (lf 8781316788803793485836) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 29138736029701) (lf 16107044871) (lf 29138736029701) (lf 29138736029701)) (node (lf 11879686289) (lf 8486529194683838267446) (lf 11879686289) (lf 11879686289)) (node (lf 14698602707) (lf 1130514567077117972) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 7453232287984164061210) (lf 2023651) (lf 2023651))) (node (node (lf 981871590588432522) (lf 109961363914776) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 136901614297241) (lf 8486403099391829803072) (lf 136901614297241) (lf 136901614297241)) (node (lf 9150593986187843141784) (lf 1103478676869480486) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3187075) (lf 7674755358550294872112) (lf 3187075) (lf 3187075)))) (node (node (node (lf 872488965) (lf 3211583) (lf 872488965) (lf 872488965)) (node (lf 15369281669) (lf 8486367059599694495788) (lf 15369281669) (lf 15369281669)) (node (lf 14430101705) (lf 1117021358502264916) (lf 14430101705) (lf 14430101705)) (node (lf 15369789637) (lf 1103512764549021776) (lf 15369789637) (lf 15369789637))) (node (node (lf 81605370723245044590002182) (lf 3391859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 9150593965840568942644) (lf 103915728511117) (lf 103915728511117)) (node (lf 129756332376204) (lf 1103489669972656136) (lf 129756332376204) (lf 129756332376204)) (node (lf 62129856929895) (lf 7969849200743446724620) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 30238650327059) (lf 1008926172627337306) (lf 30238650327059) (lf 30238650327059)) (node (lf 12282388627) (lf 131954281152576) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419557713788950) (lf 1103489670912180246) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 7969759141945038684196) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375858207) (lf 8633941001194523066392) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 9150548936441364922432) (lf 1564735) (lf 1564735)) (node (lf 745557) (lf 1103512761730449446) (lf 745557) (lf 745557)) (node (lf 3227913) (lf 999910180299456586) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221601413) (lf 3244363) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981531652258) (lf 8265123224305089069100) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1477229061188648968) (lf 9150666042126304673878) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16040911015) (lf 7453178234893030866952) (lf 16040911015) (lf 16040911015))) (node (node (lf 3288473609) (lf 3473791) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 864791189650931766) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 1103472078054785036) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994799) (lf 909828289731313684) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1253401) (lf 7084324427007554584600) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 15704342612) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 134702523695130) (lf 48934106603593) (lf 48934106603593)) (node (lf 25233924214) (lf 855785095410728998) (lf 25233924214) (lf 25233924214))) (node (node (lf 15101075615) (lf 8265105198911463276568) (lf 15101075615) (lf 15101075615)) (node (lf 175926223028272) (lf 8855491103254022799424) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025162959) (lf 1103489672657010736) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178773) (lf 8191327257303536304202) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10268844169) (lf 3211609) (lf 10268844169) (lf 10268844169)) (node (lf 12416589961) (lf 12080283700) (lf 12416589961) (lf 12416589961)) (node (lf 13490495625) (lf 8855473106447699329120) (lf 13490495625) (lf 13490495625)) (node (lf 1974473) (lf 7969903241739952013320) (lf 1974473) (lf 1974473))) (node (node (lf 5570207763) (lf 12214255623) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688749) (lf 1026920777310175286) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573321) (lf 1130525561656688652) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177937) (lf 7453250300183650320406) (lf 16175177937) (lf 16175177937))) (node (node (lf 10268876937) (lf 8264952076524132401176) (lf 10268876937) (lf 10268876937)) (node (lf 105015642742935) (lf 128657893703776) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287234073) (lf 134702523777060) (lf 53332287234073) (lf 53332287234073)) (node (lf 2007277) (lf 972878685991010346) (lf 2007277) (lf 2007277))) (node (node (lf 6644097059) (lf 8634112137980363456536) (lf 6644097059) (lf 6644097059)) (node (lf 1597507) (lf 9150593976835685220424) (lf 1597507) (lf 1597507)) (node (lf 141302345490641) (lf 138002266783818) (lf 141302345490641) (lf 141302345490641)) (lf 3326235)))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 1138821) (lf 1138821)) (node (lf 10773348923200854310916) (lf 105564659515436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953868501719538221060) (lf 1035951066443415636) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15772475619) (lf 1103503967650562116) (lf 15772475619) (lf 15772475619))) (node (node (lf 1155205) (lf 3441003) (lf 1155205) (lf 1155205)) (node (lf 26941055131661) (lf 981883680853753908) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 1103472077786349576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224444022773874507946) (lf 7969732107153134878732) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 10182981059645083369476) (lf 16644137080) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953460881) (lf 8855473083357955145782) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 1103512760522489876) (lf 14698569875) (lf 14698569875)) (node (lf 2056403) (lf 882806692369694746) (lf 2056403) (lf 2056403))) (node (node (lf 10403094669) (lf 123155503644696) (lf 10403094669) (lf 10403094669)) (node (lf 16711622837) (lf 981890277923520576) (lf 16711622837) (lf 16711622837)) (node (lf 6376087579) (lf 1103486373450989606) (lf 6376087579) (lf 6376087579)) (node (lf 3252619) (lf 8781623053369664536624) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 9150485875051465343020) (lf 1368103) (lf 1368103)) (node (lf 15503909071) (lf 8634058128869695373398) (lf 15503909071) (lf 15503909071)) (node (lf 61029808365607) (lf 1103512765085892696) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695889) (lf 3424633) (lf 1695889) (lf 1695889)) (node (lf 8707655931444491223180) (lf 105565330604086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465227) (lf 1130517864806744072) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897103) (lf 8191264172823892541452) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84023517546408279848181766) (lf 1026943869671735392) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 169328347856932) (lf 119860189937736) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967054551) (lf 1130517865746268182) (lf 14967054551) (lf 14967054551)) (node (lf 7986798679) (lf 936849888569327652) (lf 7986798679) (lf 7986798679))) (node (node (lf 1826975) (lf 8265042148516679974936) (lf 1826975) (lf 1826975)) (node (lf 4362592287) (lf 8634058116775067467840) (lf 4362592287) (lf 4362592287)) (node (lf 6510338139) (lf 138001058709546) (lf 6510338139) (lf 6510338139)) (node (lf 3178765) (lf 999917876880851032) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7231862348606289805445) (lf 3211601) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589991) (lf 9150593961442522431532) (lf 12416589991) (lf 12416589991)) (node (lf 13490495625) (lf 8855446081551400173658) (lf 13490495625) (lf 13490495625)) (node (lf 15504023753) (lf 7453250292487068925960) (lf 15504023753) (lf 15504023753))) (node (node (lf 1187981) (lf 981868290979348504) (lf 1187981) (lf 1187981)) (node (lf 11879702695) (lf 8486367065097252634678) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 1130496974353940492) (lf 1712209) (lf 1712209)) (node (lf 1080995317913600174) (lf 7453367392674450538516) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 48929945329673) (lf 8043555118842196099096) (lf 48929945329673) (lf 48929945329673)) (node (lf 11437512784544503578646) (lf 125358687682646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769431) (lf 1103492969715548186) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130745) (lf 972878685722574886) (lf 16712130745) (lf 16712130745))) (node (node (lf 1581201) (lf 9150548914451132366872) (lf 1581201) (lf 1581201)) (node (lf 21475369008) (lf 1026930672914825288) (lf 21475369008) (lf 21475369008)) (node (lf 8265145767599913156766) (lf 1103496269726875696) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326229))) (node (node (node (lf 221195) (lf 3277151) (lf 221195) (lf 221195)) (node (lf 828759099600830600) (lf 125356405981236) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14564270217) (lf 9150666047623862812768) (lf 14564270217) (lf 14564270217)) (node (lf 61030076604459) (lf 5682263784414951669772) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 12885426183) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672337) (lf 1116992771199762486) (lf 62125695672337) (lf 62125695672337)) (node (lf 16175079633) (lf 1130485979774369812) (lf 16175079633) (lf 16175079633)) (node (lf 974947) (lf 909828289865531414) (lf 974947) (lf 974947))) (node (node (lf 12416393353) (lf 7084369463003828371480) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925142) (lf 128658162139236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103971162662587912732344344) (lf 1103489671851704356) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7449862207) (lf 7674755355251759988778) (lf 7449862207) (lf 7449862207))) (node (node (lf 15235063971) (lf 9150638986443679940632) (lf 15235063971) (lf 15235063971)) (node (lf 6644392003) (lf 8855491107652069310536) (lf 6644392003) (lf 6644392003)) (node (lf 17248821465) (lf 138003206307928) (lf 17248821465) (lf 17248821465)) (lf 3309861))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 7896017206044386557996) (lf 15235113123) (lf 15235113123)) (node (lf 1663171) (lf 1035945568885194836) (lf 1663171) (lf 1663171)) (node (lf 7181475939) (lf 1130511271360757822) (lf 7181475939) (lf 7181475939))) (node (node (lf 1400971) (lf 3391845) (lf 1400971) (lf 1400971)) (node (lf 10994736874783047434250) (lf 7379562419573154644020) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12175328513094792527882) (lf 9150639029324633423974) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1630361895557480490) (lf 828743704692031500) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 12013723795) (lf 14630871130) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 9150548930943806783542) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855446076609906933904) (lf 1103478675661520916) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1666396739890462770) (lf 8191210135125922136086) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1270031589404983306) (lf 8264961083723387158552) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 12416639157) (lf 136354877866086) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043033) (lf 1103500666968145956) (lf 136903762043033) (lf 136903762043033)) (node (lf 17249018081) (lf 855785096081817648) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 1335435) (lf 3375413) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 123156845821996) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369576645) (lf 1053967664244621396) (lf 15369576645) (lf 15369576645)) (node (lf 8634112179769926238370) (lf 1103500669518282826) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 385041) (lf 3375473) (lf 385041) (lf 385041)) (node (lf 1351104630041640972) (lf 1116991671688134708) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906463885) (lf 1130496974085505032) (lf 15906463885) (lf 15906463885)) (node (lf 16175177957) (lf 7453277316283856453644) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147925125) (lf 126453166162004) (lf 12147925125) (lf 12147925125)) (node (lf 3691421747) (lf 12885590080) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1130494776001740822) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 8191210137324945391642) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 103364428988556) (lf 136349643374616) (lf 103364428988556) (lf 103364428988556)) (node (lf 9150449853405433594008) (lf 1080969471202066496) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610245001371) (lf 1130514568285077542) (lf 122610245001371) (lf 122610245001371)) (node (lf 3350935) (lf 1071961177267748926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 1035922479140995116) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126458200178882) (lf 8855446079352376918102) (lf 126458200178882) (lf 126458200178882)) (node (lf 1958119) (lf 7453115184498247565320) (lf 1958119) (lf 1958119))) (node (node (lf 1695903) (lf 3187075) (lf 1695903) (lf 1695903)) (node (lf 3288719403) (lf 123157516910646) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 1103512759717183496) (lf 7449862223) (lf 7449862223)) (node (lf 7449960527) (lf 7453223277486374420500) (lf 7449960527) (lf 7449960527))) (node (node (lf 118209782145171) (lf 1117018061242564708) (lf 118209782145171) (lf 118209782145171)) (node (lf 99517816152213) (lf 131954818023496) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134423) (lf 1130534358420930582) (lf 14430134423) (lf 14430134423)) (node (lf 16712130743) (lf 7453367401470543560740) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966579351) (lf 1008889885857841176) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 8486529200181396406336) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6376087631) (lf 1130522265135022122) (lf 6376087631) (lf 6376087631)) (node (lf 3326221) (lf 7674755366246876266558) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133852274697) (lf 3391829) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368201) (lf 9150666019036560490540) (lf 1368201) (lf 1368201)) (node (lf 14564270217) (lf 9150621008329054142554) (lf 14564270217) (lf 14564270217)) (node (lf 16711999689) (lf 972878683709308936) (lf 16711999689) (lf 16711999689))) (node (node (lf 14026940553) (lf 11543085063) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 8265042165009354391606) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 1103486371706159116) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 202317723713616) (lf 7453178242589612261398) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84122774184073) (lf 8855211858086892765208) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091735) (lf 125358956118106) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 1130534358689366042) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 8781505954281794551846) (lf 2056411) (lf 2056411))) (node (node (lf 15101075601) (lf 8486511163792654336024) (lf 15101075601) (lf 15101075601)) (node (lf 17248559295) (lf 8265105225299742343240) (lf 17248559295) (lf 17248559295)) (node (lf 1843297) (lf 1130525564072607792) (lf 1843297) (lf 1843297)) (lf 3293463)))) (node (node (node (node (lf 548871) (lf 3244331) (lf 548871) (lf 548871)) (node (lf 55528357404707) (lf 7379517379178834346028) (lf 55528357404707) (lf 55528357404707)) (node (lf 15235375299) (lf 1008926169741606996) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 1130522266477199422) (lf 6913024067) (lf 6913024067))) (node (node (lf 1206973497100812292) (lf 3539301) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 129204361715875) (lf 8412580087702768582708) (lf 129204361715875) (lf 129204361715875)) (node (lf 14698537163) (lf 1130480481410842632) (lf 14698537163) (lf 14698537163)) (node (lf 131407411962059) (lf 7674512144379207122956) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7748434236364146507923) (lf 15704342535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 8486511180285328752694) (lf 12953460911) (lf 12953460911)) (node (lf 5839151171) (lf 1103486372243030036) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 8191264178321450680342) (lf 2007251) (lf 2007251))) (node (node (lf 14698143899) (lf 8855256894083166552088) (lf 14698143899) (lf 14698143899)) (node (lf 136902151184567) (lf 900825484228100160) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008925627905540248) (lf 1130534359360454692) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248821441) (lf 7453340386469849055280) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1597603) (lf 3522869) (lf 1597603) (lf 1597603)) (node (lf 15369347237) (lf 131952938975276) (lf 15369347237) (lf 15369347237)) (node (lf 13893181635) (lf 1080990361923141716) (lf 13893181635) (lf 13893181635)) (node (lf 195719848542244) (lf 1103500669920936016) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 385055) (lf 3482023) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 8265123228703135580212) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906414733) (lf 138001058430984) (lf 15906414733) (lf 15906414733)) (node (lf 15906676909) (lf 936849886958714892) (lf 15906676909) (lf 15906676909))) (node (node (lf 30238650343447) (lf 136348770959444) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 125357211287616) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 134702523662358) (lf 52232775720983) (lf 52232775720983)) (node (lf 991351) (lf 828753601907441700) (lf 991351) (lf 991351))) (node (node (lf 6375596059) (lf 8265006119719660945432) (lf 6375596059) (lf 6375596059)) (node (lf 12685058221) (lf 8486466149786613104704) (lf 12685058221) (lf 12685058221)) (node (lf 1126021967331803290) (lf 1130522264866586662) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3383707) (lf 999906881764573252) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 8265105209906579554348) (lf 12282355879) (lf 12282355879)) (node (lf 48933166948361) (lf 8855464093750886432854) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911075) (lf 7453160220494521352200) (lf 16040911075) (lf 16040911075))) (node (node (lf 1140957193) (lf 3383707) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 131953610063926) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 1103464381473275916) (lf 16040730831) (lf 16040730831)) (node (lf 132507192090799) (lf 7453277320681902964756) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870386017198226) (lf 6641602569237720039448) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9002839869819446395028) (lf 15033172052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798002144061571222) (lf 1130494776270176282) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117028512710705334) (lf 7453250308979743342630) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1843359) (lf 1080947480969510936) (lf 1843359) (lf 1843359)) (node (lf 864796144030826654) (lf 8634112159970596012096) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 138001058758704) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3260687) (lf 7969930293024530235454) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205143286557491204) (lf 3359063) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12416491657) (lf 8855256909476329340980) (lf 12416491657) (lf 12416491657)) (node (lf 114912455598217) (lf 8486529217773582450784) (lf 114912455598217) (lf 114912455598217)) (node (lf 2040037) (lf 8781505937789120135176) (lf 2040037) (lf 2040037))) (node (node (lf 1204243) (lf 12080021515) (lf 1204243) (lf 1204243)) (node (lf 8781505959783715651750) (lf 963870381587464246) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448521) (lf 1103496267310956556) (lf 14027448521) (lf 14027448521)) (node (lf 16175194289) (lf 828753600967917590) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563877015) (lf 7379508360984463310872) (lf 14563877015) (lf 14563877015)) (node (lf 105015642841255) (lf 136354072559706) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972287513) (lf 1130496975964553252) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105589) (lf 7453277332776530870314) (lf 2105589) (lf 2105589))) (node (node (lf 2885984291) (lf 8634103130781108699160) (lf 2885984291) (lf 2885984291)) (node (lf 17248559289) (lf 8634058121173113978952) (lf 17248559289) (lf 17248559289)) (node (lf 6510288977) (lf 138001461477438) (lf 6510288977) (lf 6510288977)) (lf 3244315)))) (node (node (node (node (lf 548883) (lf 3391789) (lf 548883) (lf 548883)) (node (lf 55528357404677) (lf 8486322023603420708908) (lf 55528357404677) (lf 55528357404677)) (node (lf 55531042021443) (lf 1080983764853276756) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772459235) (lf 1130514570298343492) (lf 15772459235) (lf 15772459235))) (node (node (lf 1187981) (lf 3457383) (lf 1187981) (lf 1187981)) (node (lf 1053937981793255562) (lf 8265042163909842763828) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15772377291) (lf 1130485978969063432) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234498218) (lf 7453160222693544607756) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 46732801155093) (lf 16107044875) (lf 46732801155093) (lf 46732801155093)) (node (lf 16174686381) (lf 8634103147273783115830) (lf 16174686381) (lf 16174686381)) (node (lf 14430134467) (lf 1103496267847827476) (lf 14430134467) (lf 14430134467)) (node (lf 2023635) (lf 7453250302382673575962) (lf 2023635) (lf 2023635))) (node (node (lf 1269909) (lf 10201235480) (lf 1269909) (lf 1269909)) (node (lf 12953526453) (lf 8633977051981774651456) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454455960) (lf 1130500274633703462) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3195139) (lf 8191264192615101841456) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409359877) (lf 3244351) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 8855301941074556616748) (lf 125905692565637) (lf 125905692565637)) (node (lf 15503909065) (lf 1117024657037197396) (lf 15503909065) (lf 15503909065)) (node (lf 15369543845) (lf 1130534362313244752) (lf 15369543845) (lf 15369543845))) (node (node (lf 1187979) (lf 3252619) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 8855464075059188760628) (lf 130303739076749) (lf 130303739076749)) (node (lf 129755929673868) (lf 1103492968507588616) (lf 129755929673868) (lf 129755929673868)) (node (lf 7584211051) (lf 7453367388276404027404) (lf 7584211051) (lf 7584211051))) (node (node (lf 84022336846697872777953286) (lf 1053962166686400519) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 819754100241744018) (lf 136352327729216) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12618104422856315822102) (lf 1103492969447112726) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 974951) (lf 7453277329477995986980) (lf 974951) (lf 974951))) (node (node (lf 1302683) (lf 9150449835259330035736) (lf 1302683) (lf 1302683)) (node (lf 35738356211759) (lf 8265123235300205346880) (lf 35738356211759) (lf 35738356211759)) (node (lf 794709) (lf 1130534359494672422) (lf 794709) (lf 794709)) (node (lf 3260681) (lf 972891881070067792) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3260747) (lf 11074183301) (lf 11074183301)) (node (lf 12416508069) (lf 8634058105779951190060) (lf 12416508069) (lf 12416508069)) (node (lf 14027399365) (lf 8412724223781565628506) (lf 14027399365) (lf 14027399365)) (node (lf 16577781927) (lf 7453223270889304653832) (lf 16577781927) (lf 16577781927))) (node (node (lf 5435957257) (lf 3539327) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 7896071254737473241142) (lf 7449468967) (lf 7449468967)) (node (lf 1827023) (lf 1130493675819008012) (lf 1827023) (lf 1827023)) (node (lf 1080995317913796814) (lf 936849887495585812) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13745439023113) (lf 7379472332187444281368) (lf 13745439023113) (lf 13745439023113)) (node (lf 30239992635415) (lf 16107044948) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 138001058578458) (lf 66526426882133) (lf 66526426882133)) (node (lf 206716307161176) (lf 882806693175001126) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1253521) (lf 8412679151501408124952) (lf 1253521) (lf 1253521)) (node (lf 175926223028272) (lf 9150639008433912496192) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245099727) (lf 1130511270421233712) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195157) (lf 8781650089261079969866) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13490135177) (lf 3277145) (lf 13490135177) (lf 13490135177)) (node (lf 1515697) (lf 117659824472116) (lf 1515697) (lf 1515697)) (node (lf 14564335817) (lf 9150621011627589025888) (lf 14564335817) (lf 14564335817)) (node (lf 2040009) (lf 8191264170624869285896) (lf 2040009) (lf 2040009))) (node (node (lf 1812127763) (lf 100061195714567) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 1035927976699134006) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101206729) (lf 1103512759985618956) (lf 15101206729) (lf 15101206729)) (node (lf 17248952529) (lf 7453277321781414592534) (lf 17248952529) (lf 17248952529))) (node (node (lf 12416393365) (lf 8486313005409049673752) (lf 12416393365) (lf 12416393365)) (node (lf 135802505322647) (lf 131956428636256) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 138001058660388) (lf 66526963769369) (lf 66526963769369)) (node (lf 2007229) (lf 7453340383171314171946) (lf 2007229) (lf 2007229))) (node (node (lf 11208532131) (lf 8855473066865280729112) (lf 11208532131) (lf 11208532131)) (node (lf 5033730115) (lf 9150611991234194735176) (lf 5033730115) (lf 5033730115)) (node (lf 15101321425) (lf 134704134553680) (lf 15101321425) (lf 15101321425)) (lf 3178789)))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1204357) (lf 1204357)) (node (lf 11611185315) (lf 109962706092076) (lf 11611185315) (lf 11611185315)) (node (lf 11953940559313576148996) (lf 1053965465221333076) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007363) (lf 1130525565414785092) (lf 15504007363) (lf 15504007363))) (node (node (lf 11610988677) (lf 3457387) (lf 11610988677) (lf 11610988677)) (node (lf 24741897609229) (lf 1008905279020630068) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415749) (lf 1130493675550572552) (lf 14027415749) (lf 14027415749)) (node (lf 16175177963) (lf 828753600296828940) (lf 16175177963) (lf 16175177963))) (node (node (lf 10268876947) (lf 105558753935367) (lf 10268876947) (lf 10268876947)) (node (lf 16174817457) (lf 9150620988537844842550) (lf 16174817457) (lf 16174817457)) (node (lf 5704933445) (lf 1130534358286712852) (lf 5704933445) (lf 5704933445)) (node (lf 2056371) (lf 909828290133966874) (lf 2056371) (lf 2056371))) (node (node (lf 12684845197) (lf 125354526933016) (lf 12684845197) (lf 12684845197)) (node (lf 12953526425) (lf 1008911876090396736) (lf 12953526425) (lf 12953526425)) (node (lf 6107586635) (lf 1130507971215212582) (lf 6107586635) (lf 6107586635)) (node (lf 3260675) (lf 909831590682116158) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 56628540137507) (lf 963864884029325356) (lf 56628540137507) (lf 56628540137507)) (node (lf 117661570236610) (lf 8855419057754612645974) (lf 117661570236610) (lf 117661570236610)) (node (lf 1612353545167495266) (lf 1130534362850115672) (lf 1612353545167495266) (lf 1612353545167495266))) (node (node (lf 1302667) (lf 3449251) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486540) (lf 109963377180726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376005711) (lf 1103500665089097736) (lf 6376005711) (lf 6376005711)) (node (lf 7584211023) (lf 8191327223218675843084) (lf 7584211023) (lf 7584211023))) (node (node (lf 84023517546408279781031942) (lf 1035951068926492768) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856916) (lf 123158724870216) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610110881943) (lf 1103500666028621846) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986798647) (lf 972878685588357156) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671579287) (lf 8633977029991542095896) (lf 10671579287) (lf 10671579287)) (node (lf 4228309023) (lf 8855419045659984740416) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 1130507971483648042) (lf 6510338135) (lf 6510338135)) (node (lf 3195149) (lf 1071975470918910040) (lf 3195149) (lf 3195149)))) (node (node (node (lf 73735) (lf 3244369) (lf 73735) (lf 73735)) (node (lf 11879637129) (lf 8855473077860397006892) (lf 11879637129) (lf 11879637129)) (node (lf 14564335817) (lf 9150593986731289870426) (lf 14564335817) (lf 14564335817)) (node (lf 1892581) (lf 7453277314084833198088) (lf 1892581) (lf 1892581))) (node (node (lf 11879456909) (lf 1026904287253135384) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 8633941017687197483062) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 1103478675124649996) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317645164718) (lf 7674755343157132083220) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1261056275853262868) (lf 8264916047727113371672) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11437512780695877238806) (lf 126458199326806) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287348761) (lf 1130514567479771162) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018073) (lf 999900283486847014) (lf 17249018073) (lf 17249018073))) (node (node (lf 1843345) (lf 8265123213309972791320) (lf 1843345) (lf 1843345)) (node (lf 12953575613) (lf 1035937872303784008) (lf 12953575613) (lf 12953575613)) (node (lf 1008928926708973726) (lf 1130517867491098672) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3162391))) (node (node (node (lf 352267) (lf 3293535) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 8634112179761805312100) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 6051198665889813790732) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10403094675) (lf 12885426187) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446929) (lf 8265105215404137693238) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101206673) (lf 1103472078591655956) (lf 15101206673) (lf 15101206673)) (node (lf 974899) (lf 936849887629803542) (lf 974899) (lf 974899))) (node (node (lf 14563877001) (lf 7379517368183718068248) (lf 14563877001) (lf 14563877001)) (node (lf 9076626847213796245654) (lf 131956697071716) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103972048106303450790821912) (lf 1103492970386636836) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 210014640652382) (lf 7969903260431649685546) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11476983971) (lf 9150666008041444212760) (lf 11476983971) (lf 11476983971)) (node (lf 1614019) (lf 9150639012831959007304) (lf 1614019) (lf 1614019)) (node (lf 17248821457) (lf 134705074077790) (lf 17248821457) (lf 17248821457)) (lf 3162407))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 8486313016404165951532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1728707) (lf 1053959967663112276) (lf 1728707) (lf 1728707)) (node (lf 6778806339) (lf 1130514569895690302) (lf 6778806339) (lf 6778806339))) (node (node (lf 1663115) (lf 3424613) (lf 1663115) (lf 1663115)) (node (lf 96218878664867) (lf 864790090139303988) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175328519692063694858) (lf 9150666050922397696102) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407546245347) (lf 7010429357724455305228) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14161207443) (lf 15033524320) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333661712) (lf 8265123229802647207990) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728595) (lf 1130500273425743892) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 7453367393773962166294) (lf 2023669) (lf 2023669))) (node (node (lf 10404368998033136959498) (lf 8412535036313332006936) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 101717107974297) (lf 131957099724906) (lf 101717107974297) (lf 101717107974297)) (node (lf 136904298930377) (lf 1103503965503078436) (lf 136904298930377) (lf 136904298930377)) (node (lf 17249018049) (lf 909828291610361904) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597579) (lf 3391797) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 125355869110316) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495621) (lf 1080989262411497556) (lf 13490495621) (lf 13490495621)) (node (lf 1876069) (lf 1130522267282505802) (lf 1876069) (lf 1876069))) (node (node (lf 647185) (lf 3408241) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 8043744285419708792884) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513093) (lf 1103478674856214536) (lf 15906513093) (lf 15906513093)) (node (lf 1974509) (lf 7969786150348663422988) (lf 1974509) (lf 1974509))) (node (node (lf 810731505810817156) (lf 131950724382804) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3557187619) (lf 117660629778496) (lf 3557187619) (lf 3557187619)) (node (lf 5704818709) (lf 1130496975025029142) (lf 5704818709) (lf 5704818709)) (node (lf 2040053) (lf 7674755346455666966554) (lf 2040053) (lf 2040053))) (node (node (lf 1302559) (lf 864774696976515096) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 1116998268757901376) (lf 12953559221) (lf 12953559221)) (node (lf 120410684874907) (lf 1103496269055787046) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 9463472261) (lf 9463472261)) (node (lf 10847144912193109417990) (lf 1053936877918912556) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1646665) (lf 9150593984532266614870) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 828743704423596040) (lf 16040911015) (lf 16040911015))) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 125356540198966) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 1130534357481406472) (lf 14027448523) (lf 14027448523)) (node (lf 7449927759) (lf 828753600833699860) (lf 7449927759) (lf 7449927759))) (node (node (lf 118209782210711) (lf 1053968763756265479) (lf 118209782210711) (lf 118209782210711)) (node (lf 101716973625493) (lf 136352864600136) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577716439) (lf 1103472078994309146) (lf 16577716439) (lf 16577716439)) (node (lf 16577781975) (lf 7674755351953225105444) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966841503) (lf 1026904284635758616) (lf 14966841503) (lf 14966841503)) (node (lf 105565935550638) (lf 8634103152771341254720) (lf 105565935550638) (lf 105565935550638)) (node (lf 6376087583) (lf 1130525563669954602) (lf 6376087583) (lf 6376087583)) (node (lf 3162383) (lf 7969903271426765963326) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9739988966106397196292) (lf 3473749) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 100067638165556) (lf 12416589989) (lf 12416589989)) (node (lf 1646729) (lf 8855491117547673960538) (lf 1646729) (lf 1646729)) (node (lf 2040039) (lf 999900281473581064) (lf 2040039) (lf 2040039))) (node (node (lf 1450129) (lf 11543085067) (lf 1450129) (lf 1450129)) (node (lf 12819226791) (lf 8486403093894271664182) (lf 12819226791) (lf 12819226791)) (node (lf 12396716473473078771728) (lf 1130507969470382092) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 202317723713584) (lf 8191048005539336503318) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 101715094462613) (lf 9150359763266782461976) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 126458467762266) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 1103473179177041956) (lf 66526963769429) (lf 66526963769429)) (node (lf 2105595) (lf 7453367402570055188518) (lf 2105595) (lf 2105595))) (node (node (lf 1008911880251703440) (lf 8855446045267516456984) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12953559225) (lf 8634040106774604464200) (lf 12953559225) (lf 12953559225)) (node (lf 6510338137) (lf 1103512762401538096) (lf 6510338137) (lf 6510338137)) (lf 3490073)))) (node (node (node (node (lf 155659) (lf 3260715) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 819749695819005996) (lf 55528894275619) (lf 55528894275619)) (node (lf 1613893) (lf 1026940568519524436) (lf 1613893) (lf 1613893)) (node (lf 7181459523) (lf 1130525565012131902) (lf 7181459523) (lf 7181459523))) (node (node (lf 9887652990688889487364) (lf 3359079) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 783720904639398026) (lf 8486367063997741006900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15772278987) (lf 1103463281693196296) (lf 15772278987) (lf 15772278987)) (node (lf 131407411962027) (lf 7969660049559096819724) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1220629) (lf 15704342539) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 8634085132875273601078) (lf 16174686383) (lf 16174686383)) (node (lf 5839151123) (lf 1130507970007253012) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 7453223280784909303834) (lf 2007219) (lf 2007219))) (node (node (lf 14698111123) (lf 9150404799263056248856) (lf 14698111123) (lf 14698111123)) (node (lf 12416639129) (lf 7896107289032050409536) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570648) (lf 1103475378334548006) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1157561459784024256) (lf 7969849220534656024624) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 873787397950750852) (lf 3359031) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12148056197) (lf 136350985551916) (lf 12148056197) (lf 12148056197)) (node (lf 14430052547) (lf 1117019159478976596) (lf 14430052547) (lf 14430052547)) (node (lf 1603336999258325028) (lf 1130522267685158992) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 647199) (lf 3539313) (lf 647199) (lf 647199)) (node (lf 103915460059277) (lf 8855419039062914973748) (lf 103915460059277) (lf 103915460059277)) (node (lf 129756332376260) (lf 1103486371437723656) (lf 129756332376260) (lf 129756332376260)) (node (lf 1941677) (lf 972878683977744396) (lf 1941677) (lf 1941677))) (node (node (lf 47830836387863) (lf 1026938372113596502) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170899) (lf 126456722931776) (lf 12148170899) (lf 12148170899)) (node (lf 52232641470487) (lf 138001058545686) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147495) (lf 7453232293481722200100) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112407) (lf 8412580072309605793816) (lf 4228112407) (lf 4228112407)) (node (lf 1548469) (lf 8634040102376557953088) (lf 1548469) (lf 1548469)) (node (lf 1126020317460381850) (lf 1103503965637296166) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178761) (lf 936859785516154954) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000375941) (lf 3162443) (lf 10000375941) (lf 10000375941)) (node (lf 15503581351) (lf 8412679162496524402732) (lf 15503581351) (lf 15503581351)) (node (lf 48933703852041) (lf 8634112172065223917654) (lf 48933703852041) (lf 48933703852041)) (node (lf 15504007335) (lf 7969669054559328321544) (lf 15504007335) (lf 15504007335))) (node (node (lf 3288473613) (lf 3408255) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (node (lf 1695947) (lf 1130485979237498892) (lf 1695947) (lf 1695947)) (node (lf 132507192058031) (lf 7969786154746709934100) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963870386419859607) (lf 6715389545532692463640) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 9002857884217955877012) (lf 15301640276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 1130496975293464602) (lf 1777753) (lf 1777753)) (node (lf 2039929) (lf 828759099599880230) (lf 2039929) (lf 2039929))) (node (node (lf 12953313433) (lf 1116976278525345816) (lf 12953313433) (lf 12953313433)) (node (lf 105015575691422) (lf 8855473088855513284672) (lf 105015575691422) (lf 105015575691422)) (node (lf 123710025195735) (lf 1103486374122078256) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293455) (lf 8191327250706466537534) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205143287027277830) (lf 3424599) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1515685) (lf 105565196386356) (lf 1515685) (lf 1515685)) (node (lf 14564270277) (lf 9150612004428334268512) (lf 14564270277) (lf 14564270277)) (node (lf 1876169) (lf 7453367386077380771848) (lf 1876169) (lf 1876169))) (node (node (lf 1543675923) (lf 98961684070411) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 981884780365381686) (lf 1450033) (lf 1450033)) (node (lf 15101206735) (lf 1130517865075179532) (lf 15101206735) (lf 15101206735)) (node (lf 141303419363537) (lf 7453232285785140805654) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 119307280507017) (lf 810731501447970840) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841239) (lf 125359358771296) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526426865689) (lf 1103478676735262756) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105581) (lf 7969786166841337839658) (lf 2105581) (lf 2105581))) (node (node (lf 2886000675) (lf 8855464059666025971736) (lf 2886000675) (lf 2886000675)) (node (lf 17248559281) (lf 8412724213885960978504) (lf 17248559281) (lf 17248559281)) (node (lf 123710025179345) (lf 134703329247300) (lf 123710025179345) (lf 123710025179345)) (lf 3277083)))) (node (node (node (node (lf 548899) (lf 3440941) (lf 548899) (lf 548899)) (node (lf 55528894275589) (lf 8633895976193365557292) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042054213) (lf 1117012562409111636) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 1103496271069052996) (lf 15369789635) (lf 15369789635))) (node (node (lf 11611021453) (lf 3359083) (lf 11611021453) (lf 11611021453)) (node (lf 1417261) (lf 9150485879449511854132) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 1103466580228128776) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224444023324234301610) (lf 7453178237092054122508) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10182981044251920580612) (lf 16107266160) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106114751766673) (lf 8855464076158700388406) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134419) (lf 1130517865612050452) (lf 14430134419) (lf 14430134419)) (node (lf 2023603) (lf 7453277323980437848090) (lf 2023603) (lf 2023603))) (node (node (lf 1269901) (lf 117657945423896) (lf 1269901) (lf 1269901)) (node (lf 136902151184565) (lf 9150485886046581620800) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794139) (lf 134702523793446) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 8781560002974881234992) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483101701) (lf 3309887) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 900814489111822380) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503843523) (lf 8412697199984778100822) (lf 15503843523) (lf 15503843523)) (node (lf 9003074083391570215076) (lf 1103503968992739416) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1302673) (lf 3375481) (lf 1302673) (lf 1302673)) (node (lf 6936768500368374268044) (lf 8855473082258443518004) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756332327052) (lf 1130514566271811592) (lf 129756332327052) (lf 129756332327052)) (node (lf 62129856929871) (lf 7674755338759085572108) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84023517438318590189256710) (lf 1053962168901124186) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 13422461000) (lf 1482805) (lf 1482805)) (node (lf 14564384979) (lf 1130514567211335702) (lf 14564384979) (lf 14564384979)) (node (lf 974935) (lf 7969786163542802956324) (lf 974935) (lf 974935))) (node (node (lf 1302679) (lf 900803493995544600) (lf 1302679) (lf 1302679)) (node (lf 35738356211743) (lf 8412697187890150195264) (lf 35738356211743) (lf 35738356211743)) (node (lf 1826911) (lf 1130500274902138922) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 999913478834339920) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3342667) (lf 13221666949) (lf 13221666949)) (node (lf 11208532105) (lf 8855419034664868462636) (lf 11208532105) (lf 11208532105)) (node (lf 14564270277) (lf 8486511200076538052698) (lf 14564270277) (lf 14564270277)) (node (lf 16175128805) (lf 828753600028393480) (lf 16175128805) (lf 16175128805))) (node (node (lf 5436219409) (lf 10200743943) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 8265006136212335362102) (lf 7449600047) (lf 7449600047)) (node (lf 1958095) (lf 1103473177566429196) (lf 1958095) (lf 1958095)) (node (lf 1080995317913796782) (lf 972878684514615316) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 48929945346069) (lf 774702704428941336) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307581975) (lf 16643981396) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 1130507970409906202) (lf 48934106603545) (lf 48934106603545)) (node (lf 25233924184) (lf 909828290939273254) (lf 25233924184) (lf 25233924184))) (node (node (lf 1581209) (lf 8634040080386325397528) (lf 1581209) (lf 1581209)) (node (lf 21475369022) (lf 963880277192114248) (lf 21475369022) (lf 21475369022)) (node (lf 122610245099679) (lf 1103492971191943216) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 8781650096957661364312) (lf 3227925) (lf 3227925)))) (node (node (node (lf 900803498022609028) (lf 3342681) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1450121) (lf 119858847760436) (lf 1450121) (lf 1450121)) (node (lf 119311039013001) (lf 8855491120846208843872) (lf 119311039013001) (lf 119311039013001)) (node (lf 1117024664420122824) (lf 8781559980984648679432) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 3422773267) (lf 100061195714571) (lf 3422773267) (lf 3422773267)) (node (lf 35737416605713) (lf 1053942375477051446) (lf 35737416605713) (lf 35737416605713)) (node (lf 16174948553) (lf 1130534357749841932) (lf 16174948553) (lf 16174948553)) (node (lf 16174948529) (lf 7969786155846221561878) (lf 16174948529) (lf 16174948529))) (node (node (lf 14563877013) (lf 8855247886883911794712) (lf 14563877013) (lf 14563877013)) (node (lf 7010591510958326464662) (lf 136354475212896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426767385) (lf 1103486373316771876) (lf 66526426767385) (lf 66526426767385)) (node (lf 1941693) (lf 7969849217236121141290) (lf 1941693) (lf 1941693))) (node (node (lf 11476967587) (lf 9150620972045170425880) (lf 11476967587) (lf 11476967587)) (node (lf 5570601027) (lf 8634112164368642523208) (lf 5570601027) (lf 5570601027)) (node (lf 17248821471) (lf 138002669437008) (lf 17248821471) (lf 17248821471)) (lf 3195173)))) (node (node (node (node (lf 1335429) (lf 3244337) (lf 1335429) (lf 1335429)) (node (lf 12148056227) (lf 11543412780) (lf 12148056227) (lf 12148056227)) (node (lf 11953940565910645915652) (lf 1080987063388209236) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504007331) (lf 1103512763743715396) (lf 15504007331) (lf 15504007331))) (node (node (lf 1417357) (lf 3244399) (lf 1417357) (lf 1417357)) (node (lf 26941055082509) (lf 1026919677798547508) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906513099) (lf 1103473177297993736) (lf 15906513099) (lf 15906513099)) (node (lf 15906726117) (lf 7453232280287582666764) (lf 15906726117) (lf 15906726117))) (node (node (lf 12147925139) (lf 1026930675532202056) (lf 12147925139) (lf 12147925139)) (node (lf 16174686353) (lf 8855491097756464660534) (lf 16174686353) (lf 16174686353)) (node (lf 5704933397) (lf 1130488178931875862) (lf 5704933397) (lf 5704933397)) (node (lf 1859795) (lf 936849887898239002) (lf 1859795) (lf 1859795))) (node (node (lf 1220749) (lf 126454038577176) (lf 1220749) (lf 1220749)) (node (lf 16711688377) (lf 1026926274868314176) (lf 16711688377) (lf 16711688377)) (node (lf 6107521051) (lf 1103489671985922086) (lf 6107521051) (lf 6107521051)) (node (lf 3285391) (lf 936853188446388286) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 981879282807242796) (lf 56628540203047) (lf 56628540203047)) (node (lf 126457663258818) (lf 9150566962934502342742) (lf 126457663258818) (lf 126457663258818)) (node (lf 13208400242012121219110) (lf 1103512765488545886) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1433739) (lf 3473785) (lf 1433739) (lf 1433739)) (node (lf 8707709974640019669132) (lf 12214501430) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747535) (lf 1130522262853320712) (lf 7449747535) (lf 7449747535)) (node (lf 7449960551) (lf 828744804740546580) (lf 7449960551) (lf 7449960551))) (node (node (lf 118207768879251) (lf 1080987065200279648) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387137825643986964) (lf 125357748158536) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577667287) (lf 1130522263792844822) (lf 16577667287) (lf 16577667287)) (node (lf 7986667575) (lf 7453340379872779288612) (lf 7986667575) (lf 7986667575))) (node (node (lf 12819095707) (lf 9150485864056349065240) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893667069982) (lf 8634085138372831739968) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510338127) (lf 1130514568553513002) (lf 6510338127) (lf 6510338127)) (node (lf 3244301) (lf 7453367415764194721854) (lf 3244301) (lf 3244301)))) (node (node (node (lf 188423) (lf 3342673) (lf 188423) (lf 188423)) (node (lf 1450151) (lf 9150620983040286703660) (lf 1450151) (lf 1450151)) (node (lf 1712329) (lf 8634103167064992415834) (lf 1712329) (lf 1712329)) (node (lf 16712081639) (lf 855785093397463048) (lf 16712081639) (lf 16712081639))) (node (node (lf 14026940557) (lf 1035911486507892760) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 8855301946572114755638) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192777) (lf 1130500272888872972) (lf 62128917192777) (lf 62128917192777)) (node (lf 1076488969238724782) (lf 7969903248337021779988) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1261056275853262856) (lf 8412490000317058220056) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101717107957927) (lf 128657222615126) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 1130517866014703642) (lf 66526426882121) (lf 66526426882121)) (node (lf 16711884985) (lf 1071957877524906022) (lf 16711884985) (lf 16711884985))) (node (node (lf 1843393) (lf 8412697165899917639704) (lf 1843393) (lf 1843393)) (node (lf 106115691389105) (lf 1053952271081701448) (lf 106115691389105) (lf 106115691389105)) (node (lf 1008928926708908190) (lf 1103500667773452336) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211543))) (node (node (node (lf 614411) (lf 3318163) (lf 614411) (lf 614411)) (node (lf 10994466657705893576714) (lf 128654940913716) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 58829979639883) (lf 8855473108646722584676) (lf 58829979639883) (lf 58829979639883)) (node (lf 1630363545429098570) (lf 6124985642184786214924) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12013707411) (lf 688139) (lf 12013707411) (lf 12013707411)) (node (lf 11215908654132681342992) (lf 8412679167994082541622) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174948497) (lf 1103473178103300116) (lf 16174948497) (lf 16174948497)) (node (lf 811091) (lf 972878684648833046) (lf 811091) (lf 811091))) (node (node (lf 14564139161) (lf 819738700702728216) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651826838) (lf 136354743648356) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 1130514568150859812) (lf 123709622509769) (lf 123709622509769)) (node (lf 210014640652350) (lf 8191264189316566958122) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 12013854883) (lf 6715425585324827770924) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 981902372551442516) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564909264) (lf 138003608961118) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3211559))))) (node (node (node (node (node (lf 548869) (lf 3162411) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 8855247897879028072492) (lf 1351717) (lf 1351717)) (node (lf 1859779) (lf 1080981565829988436) (lf 1859779) (lf 1859779)) (node (lf 6778806307) (lf 1130517868430622782) (lf 6778806307) (lf 6778806307))) (node (node (lf 1155085) (lf 3457381) (lf 1155085) (lf 1155085)) (node (lf 129204361732267) (lf 8043645206227906461748) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385788735498) (lf 9150666053121420951658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245291) (lf 7231790286609372577804) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 12013756563) (lf 15301640203) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 8634058111277509328950) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 134702523645972) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 7674755344256643710998) (lf 2056437) (lf 2056437))) (node (node (lf 1270064574955216906) (lf 8486322012608304431128) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 136901614297269) (lf 136355146301546) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930329) (lf 1130525563267301412) (lf 136904298930329) (lf 136904298930329)) (node (lf 17248952545) (lf 936849889374634032) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335443) (lf 3424565) (lf 1335443) (lf 1335443)) (node (lf 12148121765) (lf 126455380754476) (lf 12148121765) (lf 12148121765)) (node (lf 15369543813) (lf 1117018059967332436) (lf 15369543813) (lf 15369543813)) (node (lf 55531981545509) (lf 1130525565817438282) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253963) (lf 3441009) (lf 253963) (lf 253963)) (node (lf 97318390292621) (lf 8265105214304626065460) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027366541) (lf 1130500272620437512) (lf 14027366541) (lf 14027366541)) (node (lf 16175177901) (lf 855785093665898508) (lf 16175177901) (lf 16175177901))) (node (node (lf 1237015) (lf 136347495596039) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 119859653066816) (lf 3557187603) (lf 3557187603)) (node (lf 12544182333624451366932) (lf 1103478675795738646) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007269) (lf 7969903251635556663322) (lf 2007269) (lf 2007269))) (node (node (lf 2080595991) (lf 7896071238244798824472) (lf 2080595991) (lf 2080595991)) (node (lf 12953559213) (lf 8265105220901695832128) (lf 12953559213) (lf 12953559213)) (node (lf 1126021967331868874) (lf 1130517866820010022) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3482023) (lf 936856486981271620) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 1080958476085788716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852101) (lf 8486529212276024311894) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023655) (lf 7453151213295266594824) (lf 2023655) (lf 2023655))) (node (node (lf 927837191354318986) (lf 3416479) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 4228259887) (lf 126456051843126) (lf 4228259887) (lf 4228259887)) (node (lf 1712335) (lf 1103463281961631756) (lf 1712335) (lf 1712335)) (node (lf 110620845065368920025317422) (lf 7453232284685629177876) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 819742003801809042) (lf 1080992560946429959) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 9002857885867424759972) (lf 14362001492) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14967038103) (lf 1130493676758532122) (lf 14967038103) (lf 14967038103)) (node (lf 16577781943) (lf 7969903257133114802212) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302681) (lf 1035911484024717336) (lf 1302681) (lf 1302681)) (node (lf 105565935550622) (lf 8855464081656258527296) (lf 105565935550622) (lf 105565935550622)) (node (lf 6376054863) (lf 1130534359763107882) (lf 6376054863) (lf 6376054863)) (node (lf 3211535) (lf 8191264200311683235902) (lf 3211535) (lf 3211535)))) (node (node (node (lf 79791760533807327459983364) (lf 3490133) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 819754093865517108) (lf 11879620745) (lf 11879620745)) (node (lf 119311039013061) (lf 9150639022727563657306) (lf 119311039013061) (lf 119311039013061)) (node (lf 1892553) (lf 7453340364479616499720) (lf 1892553) (lf 1892553))) (node (node (lf 1712273) (lf 1035922481624170540) (lf 1712273) (lf 1712273)) (node (lf 16040452263) (lf 8855337975369133785142) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298454544) (lf 1103489670241091596) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 202317723467824) (lf 7453223278585886048278) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 10268893321) (lf 6715425574329711493144) (lf 10268893321) (lf 10268893321)) (node (lf 135802102669479) (lf 128657491050586) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287332377) (lf 1130494776941264932) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056429) (lf 7674755353052736733222) (lf 2056429) (lf 2056429))) (node (node (lf 1335331) (lf 9150593950447406153752) (lf 1335331) (lf 1335331)) (node (lf 12953559217) (lf 9150548940839411433544) (lf 12953559217) (lf 12953559217)) (node (lf 6510338129) (lf 1130534360165761072) (lf 6510338129) (lf 6510338129)) (lf 3162395)))) (node (node (node (node (lf 286731) (lf 3309867) (lf 286731) (lf 286731)) (node (lf 29140078338053) (lf 7896026213243641315372) (lf 29140078338053) (lf 29140078338053)) (node (lf 46734143692867) (lf 1035947767908483156) (lf 46734143692867) (lf 46734143692867)) (node (lf 7181459491) (lf 1103512763341062206) (lf 7181459491) (lf 7181459491))) (node (node (lf 1206988890263601156) (lf 3408231) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1053937981860438154) (lf 8855301945472603127860) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 14698504387) (lf 1130484879457419272) (lf 14698504387) (lf 14698504387)) (node (lf 131407411765419) (lf 8191020978444014092300) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 29138736029715) (lf 15704612970) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460909) (lf 9150593966940080570422) (lf 12953460909) (lf 12953460909)) (node (lf 102157552558725185994768402) (lf 1103492969312894996) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056439) (lf 828753601236353050) (lf 2056439) (lf 2056439))) (node (node (lf 120407194820755) (lf 105563317338136) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622839) (lf 8265042170506912530496) (lf 16711622839) (lf 16711622839)) (node (lf 1117012018962432152) (lf 1130496976098770982) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3162371) (lf 8781505959779352690736) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 15369412773) (lf 864785692092792876) (lf 15369412773) (lf 15369412773)) (node (lf 15503794371) (lf 1080992560946430036) (lf 15503794371) (lf 15503794371)) (node (lf 195719848296484) (lf 1130525566220091472) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 647215) (lf 3359091) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 8486511179185817124916) (lf 97318390243469) (lf 97318390243469)) (node (lf 114362766885004) (lf 1130507969201946632) (lf 114362766885004) (lf 114362766885004)) (node (lf 1957999) (lf 7453340366678639755276) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 1035945571368353878) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 128655746220096) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856315822162) (lf 1130507970141470742) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8121147479) (lf 7453250307880231714852) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375596055) (lf 8486367048604578218008) (lf 6375596055) (lf 6375596055)) (node (lf 1548461) (lf 8855401031261475225664) (lf 1548461) (lf 1548461)) (node (lf 794715) (lf 1130525563401519142) (lf 794715) (lf 794715)) (node (lf 3211529) (lf 972888582535184458) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11074117765) (lf 3195211) (lf 11074117765) (lf 11074117765)) (node (lf 15503646887) (lf 9150548925446248644652) (lf 15503646887) (lf 15503646887)) (node (lf 1477229061658452036) (lf 8855491115348650704982) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 16577847527) (lf 828747002958528520) (lf 16577847527) (lf 16577847527))) (node (node (lf 5435957261) (lf 3441023) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 7379562420672666271798) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 1130488178260787212) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994831) (lf 855785094202769428) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 963870386419851410) (lf 94568200896536) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9002857885867424645268) (lf 15435874388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 1130500273828397082) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307161176) (lf 7453277330577507614758) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 15100797081) (lf 8043744270026546003992) (lf 15100797081) (lf 15100797081)) (node (lf 1581121) (lf 9150620994035402981440) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 1130507971886301232) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 8781623061066245931070) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10268778629) (lf 3178841) (lf 10268778629) (lf 10268778629)) (node (lf 1351817) (lf 109963242962996) (lf 1351817) (lf 1351817)) (node (lf 119310502109321) (lf 8634112177562782056544) (lf 119310502109321) (lf 119310502109321)) (node (lf 2040049) (lf 7674755336560062316552) (lf 2040049) (lf 2040049))) (node (node (lf 1812111379) (lf 981883680853491723) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 1008906378532257846) (lf 35737416622125) (lf 35737416622125)) (node (lf 16174948559) (lf 1103500665357533196) (lf 16174948559) (lf 16174948559)) (node (lf 132507191877809) (lf 7969741119849947774998) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119309428007063) (lf 7896017195049270280216) (lf 119309428007063) (lf 119309428007063)) (node (lf 100617327796375) (lf 126458870415456) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769417) (lf 1130500274499485732) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105533) (lf 909828291207708714) (lf 2105533) (lf 2105533))) (node (node (lf 3422871587) (lf 9150611964845915668504) (lf 3422871587) (lf 3422871587)) (node (lf 9445602264933595545776) (lf 8634085142770878251080) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321433) (lf 134703731900490) (lf 15101321433) (lf 15101321433)) (lf 3293467)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 8855256905078282829868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042021381) (lf 1026943867054456916) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789603) (lf 1103500669115629636) (lf 15369789603) (lf 15369789603))) (node (node (lf 11610988677) (lf 3391851) (lf 11610988677) (lf 11610988677)) (node (lf 26941055131685) (lf 963869282075836468) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 1130488177992351752) (lf 129207314768067) (lf 129207314768067)) (node (lf 9224435015574619766954) (lf 7453223273088327909388) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 83418980840614172431630340) (lf 16643981323) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132504104607917) (lf 8634112154473037873206) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569923) (lf 1130525562193559572) (lf 14698569923) (lf 14698569923)) (node (lf 2056419) (lf 855785094605422618) (lf 2056419) (lf 2056419))) (node (node (lf 1548443) (lf 119856968712216) (lf 1548443) (lf 1548443)) (node (lf 12416622745) (lf 963875879145603136) (lf 12416622745) (lf 12416622745)) (node (lf 6376087627) (lf 138001058676774) (lf 6376087627) (lf 6376087627)) (node (lf 3227907) (lf 8191327243009885143088) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 8265042159511796252716) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909059) (lf 8486484176279750525014) (lf 15503909059) (lf 15503909059)) (node (lf 1892455) (lf 1130525566756962392) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 3408249) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488486564) (lf 9150666023434607001652) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 1103496267042521096) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 7969903243938975268876) (lf 7584211047) (lf 7584211047))) (node (node (lf 84023517546404981246148614) (lf 1117012563684425818) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 29140480991253) (lf 117661166649416) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311441748119) (lf 1103496267982045206) (lf 119311441748119) (lf 119311441748119)) (node (lf 974903) (lf 909828290805055524) (lf 974903) (lf 974903))) (node (node (lf 1564831) (lf 7896107267041817853976) (lf 1564831) (lf 1564831)) (node (lf 4362592311) (lf 8486484164185122619456) (lf 4362592311) (lf 4362592311)) (node (lf 53332690034775) (lf 134702523826218) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326217) (lf 1071971072872398928) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 13221798021) (lf 13221798021)) (node (lf 1368229) (lf 9150566939844758159404) (lf 1368229) (lf 1368229)) (node (lf 1646789) (lf 8634085152666482901082) (lf 1646789) (lf 1646789)) (node (lf 16711999717) (lf 7453232278088559411208) (lf 16711999717) (lf 16711999717))) (node (node (lf 9731940489) (lf 10200743947) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 8412580088802280210486) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 1130494775330652172) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 7453340371076686266388) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 48929945346057) (lf 7895981166252251250712) (lf 48929945346057) (lf 48929945346057)) (node (lf 65424633159703) (lf 119861129461846) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348809) (lf 1130511268944838682) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130777) (lf 936849888703545382) (lf 16712130777) (lf 16712130777))) (node (node (lf 1843353) (lf 8855401009271242670104) (lf 1843353) (lf 1843353)) (node (lf 175926223028272) (lf 1008916274136907848) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708973774) (lf 1130514568956166192) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3277077))) (node (node (node (lf 106507) (lf 3211615) (lf 106507) (lf 106507)) (node (lf 1515657) (lf 123157382692916) (lf 1515657) (lf 1515657)) (node (lf 14027399305) (lf 9150639026026098540640) (lf 14027399305) (lf 14027399305)) (node (lf 1925227) (lf 5534689831825006821388) (lf 1925227) (lf 1925227))) (node (node (lf 5570256915) (lf 1080963973643681803) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446957) (lf 1080963973643927606) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027399313) (lf 1103464382010146836) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464107209818288) (lf 855785094336987158) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 119307280490633) (lf 100065759117336) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653869361651925158) (lf 126459138850916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103972048137830297584173128) (lf 1130507971080994852) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1153058959936815292) (lf 7453367404769078444074) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 12013838499) (lf 8855491081263790243864) (lf 12013838499) (lf 12013838499)) (node (lf 5570650179) (lf 8855473093253559795784) (lf 5570650179) (lf 5570650179)) (node (lf 15101272273) (lf 134704671424600) (lf 15101272273) (lf 15101272273)) (lf 3227941)))) (node (node (node (node (lf 1597573) (lf 3260721) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 117659287601196) (lf 15369281699) (lf 15369281699)) (node (lf 13490495683) (lf 1117015860944044116) (lf 13490495683) (lf 13490495683)) (node (lf 15772442819) (lf 1130534361507938372) (lf 15772442819) (lf 15772442819))) (node (node (lf 139275) (lf 3285391) (lf 139275) (lf 139275)) (node (lf 1351106279510458404) (lf 1035926877187506228) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14027415693) (lf 1130494775062216712) (lf 14027415693) (lf 14027415693)) (node (lf 1941739) (lf 7453250294686092181516) (lf 1941739) (lf 1941739))) (node (node (lf 10268876933) (lf 1053952273296474184) (lf 10268876933) (lf 10268876933)) (node (lf 8855301943827497320592) (lf 9150666024534118629430) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 5973385285) (lf 1103472078725873686) (lf 5973385285) (lf 5973385285)) (node (lf 1859763) (lf 972878684917268506) (lf 1859763) (lf 1859763))) (node (node (lf 1548437) (lf 128653061865496) (lf 1548437) (lf 1548437)) (node (lf 136902151184537) (lf 1035933474257272896) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232909840411) (lf 1130511269750145062) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 972881985465417790) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 2483200005) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 1008900880974118956) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 126458200129730) (lf 8412724221582542372950) (lf 126458200129730) (lf 126458200129730)) (node (lf 1612353544697692198) (lf 1130534363252768862) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 1695883) (lf 3506553) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488437388) (lf 117659958689846) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 1103503963624030216) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833871) (lf 7453160227091591118868) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 118208171548823) (lf 1080989262411497483) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347742228) (lf 126457259802696) (lf 169328347742228) (lf 169328347742228)) (node (lf 14564384919) (lf 1130525562327777302) (lf 14564384919) (lf 14564384919)) (node (lf 16712130791) (lf 7969849213937586257956) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966579355) (lf 963853888913047576) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372719) (lf 8855446067257749012544) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510338079) (lf 1130517867088445482) (lf 6510338079) (lf 6510338079)) (node (lf 3260685) (lf 7969876249829001691198) (lf 3260685) (lf 3260685)))) (node (node (node (lf 319495) (lf 3195219) (lf 319495) (lf 319495)) (node (lf 12416508041) (lf 8855491092258906521644) (lf 12416508041) (lf 12416508041)) (node (lf 14027399305) (lf 8634112174264247173210) (lf 14027399305) (lf 14027399305)) (node (lf 16175128777) (lf 909828288926007304) (lf 16175128777) (lf 16175128777))) (node (node (lf 1187977) (lf 1053925885017407512) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 900819986669961270) (lf 11745452199) (lf 11745452199)) (node (lf 62127843385361) (lf 134702523580428) (lf 62127843385361) (lf 62127843385361)) (node (lf 1974385) (lf 8191264177221939052564) (lf 1974385) (lf 1974385))) (node (node (lf 1261056275853246472) (lf 8486276976612030644248) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 101717107957911) (lf 131955757547606) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106505241) (lf 1130522264061280282) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445854497302812229816) (lf 7453340380972290916390) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 15100747921) (lf 8486484142194890063896) (lf 15100747921) (lf 15100747921)) (node (lf 12953575609) (lf 1080973869248577608) (lf 12953575609) (lf 12953575609)) (node (lf 1008928926440472734) (lf 1130522265537675312) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3227927))) (node (node (node (lf 1155211) (lf 3514795) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 131953475846196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 8855491123045232099428) (lf 58829979607107) (lf 58829979607107)) (node (lf 1630363545429098538) (lf 6272559594774731063308) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14161191059) (lf 1138772) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678124) (lf 8486466144289054965814) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 132506252353737) (lf 1130494775867523092) (lf 132506252353737) (lf 132506252353737)) (node (lf 811059) (lf 999900282413105174) (lf 811059) (lf 811059))) (node (node (lf 7969822186296669536392) (lf 7896026202248525037592) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653868811560468630) (lf 128658296356966) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 1103496268921569316) (lf 136904298930391) (lf 136904298930391)) (node (lf 210014640521278) (lf 8781559999676346351658) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 15235080355) (lf 98967589650476) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 1008923970718318676) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 134706147819630) (lf 1859683) (lf 1859683)) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p35531 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35840d78d1ca193069c0d58d3e80130b243b1876105fa419c40c800900ba1e446928807204e09fc33c8d34a18f01e403d8d4ca18b03540688cb8a17f0b9403f90b3015206dc1e483cd079e0d841b880d9018e065485f8db91a5a372c6a982cf034e01e425b805d20ce03542638df4a187353c0d38d28a18335340d38d24a17f372c6b982971b7142f64278482a177230c3ed50b980ca418605890610f5942de1308db8a16b227c3f650b38ec207ec14942af86a20f3c85640a9815242646f340a9855e02a43b4876705da0adc17090931c0142c6162805f0162419c3e483cf0f320f143ff8351047d0abe0db82aea15f41ac1e790a986a20f124acc9590ff5422e0d38132855f42c41a890a901520abc6f390af198a034402d82ab1b8e0b0c84583c905ca06746d98d1b20d600cc3fd87910f5a0194700815306c6350a858d08b078942be1358e00a15b0bf4812823ea157230c3fd50a98152429e84c90a2a14b23143f450a38ed21d9c3b090a185760afc04182e103ea0a4a83fc1b70ec6178483f85d6a13f061484ec0b121371fa4429c8c50f8d002e0c287e90fda1e543ce87c710a602c40058480a13306dc84bc2db07c20f22054ce010152424a84ac7910f5a0192849c1b721230f7c1e45079837a414a054c0a920e13f8e07c8146815341ec6e380a905b6379c14b8d8b053233d41728db306a20d8c6a18195033a3f8a82ac7e1113e20027f1cd6301e6069c02f8d1b04d633140a9803301a23f7e099806514af1f6c4acc8c30f590f1e46287d28153422c1e283c70ec641e40db908b07920b941e280a920f6371c38d870f0762350c1bd9055071e0e3439a8a5712b21df47f18fdea11f117c03a508b87be380283cd07b20f2371a843c8cb115d41ee3b09077810641da83cd07b079e41e40db80a90ec601ec8438e3f21160b0417282db1b66379c02f908ea11701ec1e780a9079a0d441b88db300be07b4165823f0ff61e4440c83e11bce422c17e508780f641ec1e79079036e02a482d9087079a0d441b88db300be07b4165823f0ffe1e643e480b107c2422e06483cf1bce417c06680d11c6633d4662807f008a059c03a84eb018d421e82d80bd05820b9416d90691b66379c6b1805f20ce167c82f80cd210e38a283dd07b20f1421e719849f19e941e60db80a90ec6350c83c8e3f21160f2406282e10bc2371c2949055a10e03ac0799054a11741e471f8d4300ba02a43b183cf21160b0416d82e11bce371c03d908fa0be42367fc8e32a11706dc84650799a8601740db80a90ec6416c2e0908100fa167c6b18081032241e40758dc7210e0f3c845908d879a0e24700508b81520b0416d8de720ce0334844c19519e9421e02e83c507920d4416082e5027636cc842c7e303da08fc841c7a1100542063b1876120b141fe06281dd0791225e4638896a0fb200c05887a10f9941ee1e383c4a0d31d8c83450798ec241de170828ea0eb3fe471f40a98152358c0d38d431c0241ce1b1907187be0f12054c0a70142064c0ca8d1b19ea00e404487bb0f2a206c0d280ab014202a41e483cf07c20bf46f3506f810241a2835c1ed047d02a60d280ab01521d8c05e80c505ca0b848358db31b8e38fc0f685e10bba14a40ee83c506a208fc400879d0fc241bc6b1819101d6040407d8d431a3604dc0aa85ef1c7541be0d383c71a8541b60ee85dca0d71d8c0d781ab1a86358c834c1010321419e17e90658162418e40c906191861f1282fc7630ec2035417e88190f221f1405884b920b141760db83cca0b71d8c3b084bf20b3409c71448a991a21b943d3c7a71151415e39587ab0ef941566b190538ec6414604081909fcb1cac7f243c786c638021e2c3c701820f12827c76105d21b7406183c883ff07f40ff87228f571eac464504d82820dea825c40d09694126396874ea08f1cac3bf50458ea60cec821c8b7104b231c412503f8e5240fa3d5c7ab116a1d4a820c3ad0eed14be39c852ea07f0ca41a4503d8e861c943c2838b0ebd40ee3958752905b1cdc3bf4827919620b23d2c82707aa1e9441d50399192232c411503786460cea81ac12f06b11f963c28725073a1d7a3d4c7a90fc921ae465886aa06722ec4135031804e00a4311502f85c20a32816c69f092612b2815c8c91196228a814c5470a82042a813c085099a100c24c50258ff6408e4618818a04310f43a2843aa03f037c0b88074a03b227c3f0501b887a406632086470e4507e605f802c83ef07dc0fc8722a02f1d14266843ca02b133421d50138eba05f42c9501181ce05ec23a8074a01f135c063500d8e221c742a5500b899206e42ec446f81be05ec237807482eb05d42c950098be6401e2648502a00b039418f500385ba1b6a7fec70f0a963ff2800c5fb0eed3ffe65a859f19813ff63b08b5c9ff7131c22985db87f610f22ebc5db0186175a7f9c4c71fe53fe60dc85f3099217727fbc0e308d601d27fac4c708be10ea7f9c45f0a05089611a822500593fc639885730ea53fbe35687190e163fb61d787769fd71c643858fe987521dda7f3c7510c56220e45b8501918e220a278c4f10a02031a7f2c7510efa3f8e45a8fe1919623227efc72f0ac21d4a7eecfdd183a154c6214fdd8ab215946034fdb8e621d4a7ecc2f70dcd3f5e0fd82df04a12b867eb8ae10ade2bea7ebc5590aba2b8a14fc2f7053d) (ReplayFast.packedGroup 6 0x1e741d8863921c643d414b859d18cd4406403828298cf1d8c3b086b718ca19bc3348c6718ba18ac82390ff9fc2220287eca5f1c5d43d60f6805f0cf20bfe164827f100e20243c8879510321ff48358351078a0f3c35b82fea10f1c0c8438880a1c702a486f86790ec61d842cf8b66a1bf070483490c70b7e02a43ce82c903c61d8c3b08d8f1a9a017c8138a5f21be36f46e284c10356167c05887c50f8e1f243c887950f32206442787ff21c608fc878c351078a0f3c35b8302a1c71d843b190271b7a130485145bf838241a4054879d0592078c3b18761204e297c2df89331b1e37146a68dbd0986438a86fc0c901aa03440668dbf1946437c66c50e38382297c6e2859f035601f402f906921c602c406480d501a236fc651845f21e9438e03e805f0f8e1f243ca8799109e1ffc12090a3802a1202499c76101060b8414790e308ca428c02290f08b7f070452f906901521e7416481e30b7e296c33c90eb1a9624cc6d750eb80f6017c0f68821217f09fc85ec7fd1c37231440449338152078c3ce81c10b7e296c33c84c104f601ec16487690ece1d8c3b081ab0b3e24cc52982b704da09bc70d80b10f921e646cb87ff1041386e0688caa94b701ec0e08a5f0ec21d8c81390691ab6368c71381ab03da130c85880c901aa03440668e21196a437c6744945808a423a2dfc07b14be1d843b1902720d20b2414c89450dbe1b8417b82f90b7e356c6d18e270356017c41084c320f9171685f87fe8b7f1d8c3b084c10cf2296c2df805f21fa24ca2dfc4c10cf2296c03d87630ec243ac2df87990ffe20846d38d4b01ba131c2cf845d1c36140a2dfc7630ec21f2405885bf0b8a315c70dc1dd1771296e03d8cf11b5e38bc02f8821094e1ff470d879507e642f24a2ca5f20d20b2452d84c10cf21b1c44e87990ffe25146d7894780be20824a2c7630ec2251c330894521fe317a4a3c7630ec2251c63290ff904243f62cf8d4a94b70a6403d8a5f0ec21d8c8139069059233a46ad8da31c4e017c41084c303561ff43ff87950f321fa43e480b101aa38843b08763204e41a46ad84c714b6389c0d590fb830603bc0ce8d10a1d701ec66b8ccf19e243ac41050f98162022c87bc7c511861ee2871c76101060b8414790e3214543c606b90f0a1eb43bc878c16700e943be3b48045008e068a876c0b10f461f3a875c7ff03561e64873c7c90161438e03f81c10ec20b8414783cd05560d8c13c50e18ff6208286bc4cf0bc1430e0f38292904307b4120479d83c602a441090c301921e7486b804521d5437e0228167211d435e6c981c121da36d40f690691a9e027c03f82d300be1d8c3b08ca701a6376c7fc8de321ae1e543fe90e104820d4431b83cd018a409c22e8ffb1bae11046e986790b3e14fc5f5844b1bbd435e86f884f093e375c6c0c6790b3e12123ced0c30142208405481e31b260b4c02f8d29036e43b46da81ed21ae329c0ca8d811a9e08fc07988010f3a1f840998153033a341286bc2771b95430e0db882100fe078c6c980a921ce43b46da90ef018a435c86190e2a1af07b486f82d300be1d8c3b090691a9e43c41208637204e435c6eb80b10cf21f1c3ca884f14b6378c2cf84870d6e0fc463290f38ce210f2878d0691a9e437c169805f0ffe1e643e480b10356296c6f150ef83c6364c054882121da36d40f6807f21ce437c169805f0e361c3c1e483cd07120d4406c837b047e031c83487ff1a9e1e643e480b10356134c6f150ed80fe1d8438d870f05c20a3c15583c9079a0a4c1c4801d01b20dec13c90eb82ce43a62328074a1cf1d8403c807b1a9e36d482982e121cb009c14950e3a1be0b4c02f80b10f921e643ff8d8121c3017c3b0823f20d6079c6da82e1052536061a88d80a187065486150d78ec641a46a781ab11ce378a410c8211b030f141ef8dca9043078c05481b71b02376c6c990a320f636d40f682d300be0d4411f88010f3a1f843ff87990f92337403b90df0e361c3c41080b10196329c86b827706f5437e3b18761098243768138dd6a1af337403b87631ff2378c26180b10196329c8348769034641fe023845f203d20863b1882120d2353c0d58ff91bc536066c990a320f636d40f682d300be0d4411f88010f3a1f843ff87990f92337403b80cf097a02c40d2882120d2353c0d58d811bc541a604090689b03017c03b84bd05a61ffc3cc87c9019e02c40d28a5f89a6296e3b188e78a8e1782410c1a506a2364c02f871b0e1e0dec69490c3071a0e240d790530792378c07580fb20fe02dc682852903ca04dc2f781551bbd078e05482e51042428c86e81e3034a0f241e6838906e2093c6e583cf034a0284167807b0ec6338414c88e705fa206440d87910f2a201c3dd8a5b1ff2039c86480c7032613140448005007209fc33c8d1094b71d9c3b286f714b61b8412b90d71b01296e3b08a5b0d7a297a0f1c0a921ba2084851907b05ca06dc84983c9079a0dc41278dcb19c20f3c3b18299001212dc25e84c311ce031c07381e30bba38ba473c76111d21af4473400980f60a640668008a1bb2084851907b216d41e607580f320f2353286dd0271ab5436603280030265435e066803b21ab022417e90d38f764346462881aa19f021426280c6a19b22cc3ef4bcd8ec22f4435e8bcca1971f7c85fc8b30f91208612b90be8f431e8441050c9a192)) (q (ReplayFast.packedGroup 6 0x41a46948dcf22961d841c48ac9225e0d541298d9285df452c14a91370ec20bbc5978389073a0e4c1cd8ac9170e29f44cf8323032a07748368b71040e3fc4895d04306710bbe8a590690e361c3c3b082ef12170edc8958ac885df0bd41778295226e41a43b0890d121634bc6dd9141052e0a646cd8d7719ca07b41358199050632bc686880b224e054c45987b100c9452e83487690e361c3c3b2876107de0de459791499592450e1db8deaa27b354c6a791211aaa1d843b191430182031489e8d47052e35341718d630ef235842ee9149170a0bdc0ee8b2ea2931d943b3914789f21bda89ed1211a9e450c3b0890f052a094c1358c9701a244f46a580c51aaa353c1638761121a242c6a682eb03da0a0c4058809116623143ff881b20d620841db8637228b0c0c36f86d2a2871d844878295051e353414b826d1a8d448689191212126354a890d123052a41ec0de91212122372a3bfc7350b761dfa8a0c25304b235dc14b8dcea27f38142608e10a26f02043b09136a27b07d4148513ba24644e60de83cca26f0a4414780270182414a89ac1e7052144ce3958750a26309cc6a9512f84f60fa40ca906d19ba0a6c6b7512d8ada2bd2895c26106fd44a63008fe6a0d306ec8345127806200cc67281991a1944960db83c8a2470ba416d8008a24306f4834871b0e1e0bb400482e921220f341bd819504ae41b288fc76105d2132c37486d89193232c4649046a23b1f4c46287aea237353433c8d5a9fff3ffc64b511985da002488bc2e90ec2135488551158ec2442a889c4cb018d4446176800905d21d840db83cd049e135436e510f897e1e42886c0c322171b7433086d8a21307041b18146a20f02c44298808a1bf230c403506da0da437c66c51058ec61d848138dbca163020c1708761051e0a4c14a81e7216143d61e78302a1e322cc3ff50e39a4a340465190c182a604ca857c0d1019a322a61ccc391af941b614e82991ad5419645987b09acf017c8324cd38cf2368a3cec7630ec213043c842ff80ba02c4865813a8013078c3b1876100120bfc3c8d0271b450bfe3b18761204e0bfa31cc0d501610bfe17f80091be10bfe13690e300be18e400482ff01521e7416487630ec209dc8138d351afa32d40f480d1006a30e46698d6706020bf435883cf04821fec3c887ad00ca055c71281b717a1359e02f88190f221fec11f8d5786a241c2669c0d100be0b2471086e1060220643c887fb0d7a090261cc295052e41ec6de4bd181ce2f362fb81e4978b0ff425a479980ee0a74046463980120bfc3b187610c721e568138d348c73078c3ce82ff001218e43cc870f0e360f141bd835101521d8c3b0805d204e01ec1648da303da41ac3fe8795101209fc14b826d1af91e663b18761204e1e6244ec0c307991e666ab8dbc8c7300241ef8a5b1be1002600483df179a359c83681ed015219e4004805f098201f43ce82c90ec20f141a8838f20d61ff43ff87950f32202444e827f052e0bd417c8bd317a21b1c39586690c723f9c5e24bcd815241b433c8c390012359c260807d0f3a0b2486081a7215e0a5c14c826d1a8e06546694bcb8ec22f2c35b8bcca15f07b402f827f100e20243c8879510321ff485782fca1c70e6c1c683c4a183017c16480b10f8a1f243c8879910321ffc41090f120d541e68218750a0db02a43ce82ff00fa13046b38009187241b488290e320f641e402f82c9036e424c1ef80c5078a0d44860819519b20a7487a50c180fa1d8c8608d4d01621f1c3e487950f321fa43ef81850276167c29485e11b89441683d80c901aa03440668dbf194633640db83df02f20114881c07509e60792871d07b2206438c8605103a16207a487ac26d1ad5438e83d81bd20a603ec680805f05920f7c0ca83c519b20d4401c80890f721eec3c887950ff6206c12286b7060141b600487690ece41b484fc26d056d41b617f81e31aad30e60048d6701520bfc3ce81e31872355c6924c3980fa0b2433c81ed04ee09b46498d2101a20a5c875827f0d6e1e8e40490d10601002617f8d2d03c60bfc49980c5036e1c3c38d837b078a00240d7876320da37f2004c1e305fe24cc170870f0e360dec1e283cf1ace02a4260807d0f3a0b243b187610e3236e433c800919c206546a980f30f463fe46fe859f213e03446558045202237e42a5852b1871427e02f909e8f4702a40f182ff12660b846dc86790f3a1d9c3b286f71bea1b843d150df852e334a80fc047203d359e0f18d671b2d419601980649acf02a40f1879d05fe355c6c786790ed21d9c3b0826d056e359c14b8a289aaf0b84499c71b0e1e06dc849837b07990bfe0f1893305fd319e46287ba97d741941804a5b8ec21d8c81342ff8152078c17f90df0f3a1d8c3b0902714b60a5c6be826d1be11e8e3b08b848b7f0d4483542ffa1be070483490c70b7e18dc3ce81e301521d9c3b287630ec2130433c8beb1a96017c52f8d6105fe0a5c6a3826f192e034435b87a30dee31942e085b9189e31d429f85fc8f4711742638ffb087a11046ab83f10a7e00dc6af84830896215403487a30f6d0bfe0f6805f05fd2fae05490df038216fc0f18c6717d5367e3b180d51ff2369a5f5c67917d6297c6d74beb8c6e1d9c3b287630ec2167c35b8c650dee19a43388c5d17d63fec6cf84151821319e05490df0cf2070483490c70b7e) (ReplayFast.packedGroup 6 0x1fec46188190ef2358c36c86df22da353c068830287ef06cc8de8d550f2242cc093871b0e1e0dfc06081b9236e0d5c02d91bf03920fe4708916d22fe03441fb516d81861d84060916c87f337ac0d98d5500f242cc09381a509860fe4139917e979719e46dd43f985a6016c06880b10f8a1f2446188b310321ffc18182410dbe1ac431b8bca87ef0b1406180c10ec21b7436c86370dbe0904812830287a31abc0044357824e06cc06091b303720d5c4998d5486af030409391b3236e1e4406180bb0e361c3c3b091bd06fe46fc1ab82c505960b4c8dd917e86af42cc03c81a50186016c3b1876106ae381c06984bb01621f143e387c91186231445987ad109e1ffc1208637204e38142cf848107e2001c21e844500d10d5e8df8deb06ae0d4c85980f3024e016c1fb8241100621f452d8e05097e0f421fbc0c30e1e1c6431b845d0882152c2fb901287a301e40d2805b0f9a1e7c05880d123460f4400b883907ee0fe48e0c8c7116322c438151bfa16603cc03c81a500b61d8c3b091bf047e200c43e87cd0fc6457409d81571c16409c70284bf0b3e02c406985bb1c0e17dc58251bf8186030405d8761058a0b2c1698dcf237736ec70891bb051d46f609380c1126546ee18986d8a36f24cc70651b38f22049c0d9805b0e361c3c1d882d106aa0dfc7f891b3236a01e40dc91b71bc603448dcc1a5018603048dc8245100621f43e680b10d86445471f51b9818603043b086370d7a1b7471f51b784e637f28a1c0892286200a8dac1b91ac146ce1aa82d10366030c060876123561de48858d62a357461407980790b6a049c0d2870f0e32170c2dc85c105fe2b0c55f81cf0a9615f44bb806315751e4609381b301821d8c38d870f0ec2352c49981b906fe366c6d791ab0f2246ba8d8c3b7157d46be1db9184a35b1d8c59351ab837236bc0d98d4b0ec61d840e48b270f23167c3c8519f80b6467a8d4d0651039469e830806ca34700c401b91a319c942ce06080bb0ec2079c0f690b2a34b0fec21d51a3894e380a8d0c05b00d9467e01a8064a33b00c4044519b9b8e0a946c5519980b642e28cbc2cd0586373a84ac05b2129465633c8e2699af00c40198cd7033233fa887c7630ec2443a8c9c2d51b8d46463b18761231f409c702518d818603048c5c7612313191436e4fdf80b6436443e8803047e00440028fdea1b3016c3da87e321b1461e261905a8b8b171412251858ec62b0284ad0950f89460e1538ccc8f2b1d8c3b084bf0f29460614a808919c945fe6e783551a5144e616d9138a2fb03cc0d3807b06aa060c8ae917ba19a1faa429c0170162214c3c951798f9a09f48bbc87d101d0a960fa82a4a2eb070c29d8148a2e722cc422517181f24422153c07f0ec20a9c147516f85ba45b637586d8a2d721f43f75169a1ee02c28b3c7c70161426e058909b03054596041909ea2c744441ec42a58ec2020c1528290a2c3016c065808900ce457e83287bca2bb03cc099515b837a456616d83c8a2af01ec13e515582b2055c67c515385ae0a4a84fc761213d454644f880ca29f09fc8a6c0892293203c8a1c87d0f81450684c8d4ea22322e441d50eda1da217284fc1fb05be0a4a848c87d0f3d35de37786d8917322ec45c490f8f9a02c2485cd5520d234ba431d0691aa5201e463886285df0bbc4859091100e243a474c277195d201e474909f20d234bc02e8dcf0ec61d840d98191032a009c01480fb19ca343403b80cd007202243dd87b9118a230c3e3881b100e35dc14980c505820b8c24c83011c22381437084c11c0e02c47fc81af1c1935de67280771b9e36ec161827f03da07ac6cd8d7704a637aa859c2931b75427e83487690eca1d9c84f914322960fbc0ca826d057d427e47487690e361c3c3b391431fe20dfc1bc824b216644427f8c7611fe1243e84887611aaa427c7f882ef212235548a1890b1a9e0b1c3b487650ece452c1f7890f1a9a431c8a482b71a9609ac0f68c9704fe0344811c80720460bf2487c90b212235548a0890ea2971d84597509f921e242c6a790911aaa0b1c17783510496352c84f914185c6358c6a787630eca1d9c3b087791ac23fe46ae86f7217f1b845c2509f80be353486381ed217e41aa487d0911aaa242c17787690eca452c6a5890f213e0fbc1c49140a29723a485991498ed21d9c8a182b704a6354a8a1c7611451427e177890b11d242443b487650472243c1f783890736427a474c7690ece1d84041807f057623a28a0c7630ec206d40dc81d11a3a35841aa8b070b722c3289ec7791ac1427e48590911aaa0bbc3b487670ec228a456483551a3a051c0138293213d243e6a5890b1a9e42446aa82c705de1da43b387611452243c4868b2f076e430c3ff88b310160a046a6829303ea44ee04e82bea187017c3b0906b047e430c6a650919216424488c8d4ea223094c15b5091a2461c6c3879069227606f4848837b2222372a898c3dd1aa5242e177890aa25f09cc1bb5121960e16c457a490b8e361c3c3b08a29061e2cbc84c913120d209cc1bc914885df242c84c82ee92170bbc48591309fe30edc564490b8e361c3c3b0906904e60de4564890b22862cba485c761121e1d8c5b3876706160c640d98195018e07745b885b91bfa132426784b085df1c6c3878761224244f4834914b05de373c7f8890b165d3fc614a91371b6a))) (q (q (ReplayFast.packedGroup 6 0x33b403f84d323f2296c7fc84d3076216d438d870f0ec2388487e91ed1b4e0dfc1aa916f159219e471951f985b2031a676c7631ff233b28fbc7631ff2376a8fac7631ff247ce67682a71b7d33d66e382a719e9370e52d8dc2a3af1d8425e91d7210138b622484e09b8706a42cc807900c6016c3b18dc3096e17842948e2d14be14e469a8e2501e6055c09a91f18fbe22cc3f581829c5b16646e18763096e130425c847d1c5a47bc8464e2d8ec6018c25b85dd0bc20ec42da80630ec61c6c387876114be14e41bf8ff1165e07847fc899f23da055c7164dc39b860b340d4859900f2018c02d876301621f2445987df0b3a297c2698d350bc203cc2948539026a055c71251ef8ec2475a8f4c76300c6134c2f0852900b647a429c80f3026a055c71d51eda1fa34e28f5c05b07f147a652f8d42a2d306a403c9168a3cf1b8427151db80b6001c034509f8992135c7194dc38ec61d8481385990ec6427c6e184bd09823fe47104dc3a13e0b540d4859900f2018c02d876301621f2445987df23b6459452f84d31a4a178407985290a7204d40ab8dc2a3b7427c16a80790352016c05887c911661f7c2cc80630ec636ac2ce8a5f09a6476c69a4dab80c6016c3b18a5f09a6348c2f080f30a5214e409a81571b55479602d917f1bbe34a40ab8138a3c7134c8f0c0e5018d477e16a80790352018c3b18d8f14be134c8ed8d24a3bb13242f0509f8b32471c3b18e29213e12e4846509f9b8e020c84f8db307621e540d4807900c61d8c52f84d31a86476e2f080f306aa14a417f519b8f9222cc3ff87c511861eb46e38083213e36cc1d8879500c6016c3b0919b05ae07a48cf8293047e0544013835106aa051c6a151c78ec2135c8e391d785ce46228e3c76300c6135c2f081a9232646ec52f85392366363c6e18d25237f055c8dec3551fbd46ee16382d11b2546ce3b082e32215464e26b916f8ec245ba8b4c0f306aa0bfa153c2d7054d430e1a883cc9c230214708502587fa036c25a4e11898a03a406340a9815238422ccc7630ec2409c2cc4ffda0ca202a2ccc5990b3a389a6c3c303204a41aa1abc05b0ec2427c1498daf03ea0b441ab8d869b0303440658cdc96731da43b3876101060a3c14980c703ea2ce25abd16901112ce606e82be87f318dc3e64357816200d48d940638ec2030406181b31b02034406580d300c6353c6678d5d093e35dc8c9406386ae030c06087630ec206e452d83f923163ff40318e2707ee38fa031cffd07f2296c0db87630ec22d9c03187792375018e1fc87630182030c1ab8d8101a6462c0da8d431c66018c5ab852b0b7638ec2fb8b6080c706940d9835722ca431c1fc81b50182030c6c080d3231647543f588b30fbe350c0798e330372016c3b1870f0e3214a42a5813508b6018c59c4ffd8182030c1ab918b037206dc8b290c287f3030c52d81b9036e0d5c06091bf2316471c8ec81b90182030c1ab8d810196034c8c591c722ca46f40db91bf036a475c38d870f0ec21c642cf867907f238dc7fe8157133e07340e78b2f16e23fc42ac837907222e1a1fccd8101a606e471780d11bc6030c05a845b0bee0fe2861cdbb218637128ecc7791c4d475e8e48ccd093e34e28eacd4301e606228e9cd2f1a6a474623f8486a39f409c70291cd8cf212128cac7792329472e3e780b0a39334fc2cf8d34a38f38fc2cf9080a38b350c2608d34a387470c16682cf231638428e1d1651b76462c8c651b9a31a46e28dfc7630ec23834813859f1c0946f6882859f1b8946ee33c8e04a37336ec1678e10a36f02c48d9c7c511861eb40344d8186ae09746c0519386ae45940d9919185de446c6b144878cf2121a8c6c2cd2325416e461885709c54166832885a88ff0b340098015031211fc1414d819b020d5c1308dca9b030d5c8c6835722ca078c8c181b3218e069402d87630ec236046b181b50372350c71f80f320b602c43e388c50fd206242cf90589b03016c0d9835703c645948c18d81232246cc33c8779037246d63b187610f2146468c882eea36706e48d5c7791b8946463b187610ef246440dc8790a3231d8c3b0859d16cd36068b290c7034a06e46aa8e111b76383483e80b10f8e23144278d812321468e3e280b0a307465c1638dba86af06d41ab50b38ec61d8425f90daa0c7418c181507d8ec61d8425f918e8f2b1e5416982d51b351e566d982d11c211e468138e2687f31bd428143f78cf22d9a1abc1b906ae06cc0d280c10176016c3b08d1d1a4634fc03c83f70f2a0fe4692829300561e446a182d320fa1f3406880cb230634a283ec0c30e1e1c6431b87fb888610f4230854a8f230d5c0d98d1d037234fc05d80c30ec203041fc8d251a460a3c3ca83f700f2069402d86dd0db218dc3c887cd058a0c4c69447cda0fa09021fcc357037234fc3ca8d2307ee06cc68e8079034a030c060805b0ec20b2c1fc8d430dba1b6431b8241100621f43e680b10f2303440698d290dde34e21fcc357037234fc0608779126634ba1fbc0c101761d840f381ed052634921abc71b0e1e049c3c8835707ee0ec41aa837f07f21fec0dc835521660d5416891aaa1871de46e350b39bfa378c1f48ab88ff71e441ab83f706aa049c38d870f07620dfc1fc805b01a21fec0dc807905a21d848dc8ac88ff70b441aa91ab07f30b440d980c3018202ec3b091b52186) (ReplayFast.packedGroup 6 0x4766458879500f2016c05887c511861eb41fb90811b6646240348445089a112471d8e1f07f610ec8e2c5290a7e45a46a1518980f2016c05887c7118a213c1e8800709010fde85684d906ae1d943b388b10dee0f448c49165237244fc0d483f6a27f1d8c3b080a91b761b84813913e87ef01e402d80b10f8e231442788090fd2459445883d109a60fda8c4c4d30b8a1d843b183d1116213641ab87650ece1bdc85690270f2a031405f807900b646240548e050dc231945f58679052a0a3c6dd51899162134c06280bf0ec24714149828f03ce0a548e69188a39f1de46d751cd80f2016c05887c911661ffc1e89067047e0d448d751c580f2016c05887c7118a213c40487e911620f441fbc3f70ef2462e84083f91b8d42b626c83570eca1d9c45886f707a242b2473d18b00c61d8c2f085470a5214e48f248b1a22e03d426a91ee81eb018c3b184d501ea03de0d481a711cd03d633d83d100f2016c07a8d9b058a02c43e388c50fd2061a07ac67b0d5e0f4403c805b0ec61d8416380b10f8e23143f48b67031203dc07a864316ca1824399863b2382223a33dc6af06ae0f4403c805b0ec61d846e781a9204e13548d98dd723de36d46c991bb03da2d9c8f580b10cf62d943e38733118a18ec3f4888f0312231c07b80f51161469e3708d76a32b373c6f3918b8ef2378a89fce050cf23192856c7630ec2379c5b386b316d135de3b1876118ca1af46304b07818a02fc3b08293051e079c14a90ac86af0d5c8b282d9160e12dc8c591871aed382e3bc83f691cf17144738d2e9aef0f44031876307ee240c8f143f78ec61d846e28e3f204e0fdc7134b07960e0d5c16c83d100c61d8c0728903018d2f2e03f808509612c1e84c8b0709a61712583c35722ca13548dc83d100f2016c3b1876101621f1c462884f160e36ec8e780a8960f0d5c8b284d5237201e402d80b107a21d8c3b091a716ce1af43248b648b8b06a40d58e0c86af42641ab45998b8a02c223fc2cb20d50d5e3b1876106ae11fc7038599096e1e7489f459986ae11fc2cc8791a40638322ccc35708fe381c07483d100f2018c02d87630ec206ac3c8879d0f2a02a405887c7118a213c8138e05160e031c16b8598960f1d8c3b08083179624d23cec76105ba35da3c8c35708fe131c703447f86ae0f4403187630e361c3c3b0847f096e1e448b7902714be0dfc8e28e0b0f3a0d543618b069c171d8c84647918ec61d8470591871c7e13043c84e0b896e45ba23fc1a900f2016c23f84d322de1e5405887c911661f7c6d5847f06ae134c031916f0f2a1d8c2f085290b6a45a47fc91ec88ff0d5c23f916f0f2a0f443b18761204e382c8e6919516cd4736031919b8ef238bc6e280e92301382e0d4807900b602c43e388c5109e20243f483d123360fe4840447f86ae13542638e2f0ef238ca1fcc47f09010d5e8e683f906ae01e4031805b0ec6134c2f0916f0a521e5470551d3918a213a1fcc3f9239b12dc25e84b922de42021fcc1a906ae0f4403c806300b61d8c3b083f90bc214a48b7879501621f1c3e488c511661fa4404884f0fbe47a46d5902714be45a48e991df01ca460604182d7018d0fe6269835787a201e402d87630ec20d5c8e191811c1a366c0d590271c0a45bc3ca80b10f8a1f1c46188c50f5a213c24083f1002a476c22283f8a3871d8c3b084bb09721e428c0c35722de1e5403c81a900b6460405843f987f210f28c0c7c7118a1fa40d483d119db01e40c3448780b602c43e288c30f5a01a400287cc86af0f4403c805b0ec61d8405f80c5096e0d5c70681ab204e13547028795015202c43e287c7118623143dc884f0902001c2438599a39a36ea243c761054e46041474357896e0f4403c805b0ec61d840d484d50f2a02c43e388c5109e409c8d383570b32121c8ec459989b21d9c2408ced22090d5e02d83d109aa12dc03c81a90f2a02c48d380630f8e23143f4918906ae113422287c911661ffc1f880150b3214a421f86370481166625b91690ef234fc71b853f0b31469e3e388c510121fa40d480792102466c23f91a6a31336bc3bc8db286af1d843b190270f8e23144279189234e1de40d484b7018a02fc1e8807906ad469e3e388c5109e12dc1e88079090242021abc3571c4e121c6e251898f8a230c3d691da9b8733941538dba99db0a9c25845998e361c3c2cc814f029205bc1bb4599835201e4075818487a3166467683d101a2034c901909923ed0f463b08dc307a2469c8e182e52312078a1e8d21324220f448d3d1a70b3233b48ff5211a4261abc67687630ec2484489fd027227d484e6e18ced0152482c8e1520f8ec63fe28e1c59919da480c8d3cdc319da469c8f780a9097a470c0f18dcf0592483a8e1d1a705b242646768dc3234e47bc05484bd2386483a8d3cced234e02a425e921121320022908c795241f16643b180631b8617842948ced00f2016c705ca5f0a7234bc70580f3034e055c906c0b1219604d28d3cdc30ec2469c160910aa34f33b46e187630ec2482c8d3902709723812905c76124130ba488551a78b321d8c0318dc30bc233b403c805b14be14e46978e0b034e055c22691a6a40f478c902c07f0961480e3b18ff91c0d48061b883cca3ff1d8c7fc90991c0d47f63b1876123f7021424c4dc389a61662676c59900c61d8c6e180c901a2032c06991f723ea)) (q (ReplayFast.packedGroup 6 0x351c2f085291b86373c33c8da31a6a34440f6853906aa00cc0a98e25026e1f6c3f088c3113e1f444008115048e148c31b8e131bb7115c21e4dcfa0d236f469281ad1b7d370e02d8d431b8e36cc0d68355210a0f426a3c2d701ea061c6a38dbf0ef246d26dfc7630102018c0c880fb01d641a407a82ef00b601f426086791b1e3404692815306aa04cc3f0889f0f9602c4065819519b1351e07a81870ec60204031819101f603ac834805b1b8e38fc1e8807b230e1f8444f87cb1a8e02c26d5c0630ec2333c04182d7051e361e18880c69a8f032c8444ccf81ea4642030c25d00c10a9607a82ef00c635746b18e112235018607a82a5199e061c06280bf1162018c3b187610f2a351c8348191004e03ac07d8293204e018426380f69a8f131c6ae4ccf818a02fc07a82ef00c61d8c3b084c9213e133c6ae8e21032219e401382931b7d0a9612e80f509a6061c458879501a6031405f80630ec61d8415290690322009c07580fb0526409c030c4b701ea0bbc02d806100f602c43e488b30fbe0f4433c8da31a6a2c1c68843d180b6350c68d8b071b65018625b80c5017e016c03083d11b1e349403e83550162432c87142a581a612dc06280bf01ea0bbc02d87630ec2358c813911b1ab60a94153828f00fa351c6678295016200d487b808c99eb06b46a18d35177319e46924b0786aa4302529c2d11b1d240e04091e0916313548b748ad8162416c3e2479d80661e460a980648cf7132c3ce435781ea018c3b187611aaa36ec040835687a303d403187630ec2356c6de8357a1ca06420c3c1ad036234fc8348d6081eb018c07a80c901a2034c0c383571b02376c03f800905d2444a1abd099030f03d406980d1030e22c412e867b00c60f4407a80d10196034c0c3835701921d8c3b0879119ca02a403f849f1c0a19e426380c7060e0c341858a5318ca2ee41ebc3d7107a20fc4568fd891cf22b441f883d07b11e4603180f501921d8c1e8890301a6061c06880cb06ae131c063871b0e1e1e4233dc0f501a2034c0c3867b116347dc8ca467b81ea032c6e180f50196034c8fa818719ea018c33d919a8f230c2c8978d768cf70f4407a80d10196034c0c384c706af1d8c3b08ddb1c6647cc5b3867911cd061e07a80d101920f4403187690ec61d941ab84cb0f3a36046e7807f018e0b9c6c981871aee2b041f7917f073605344cb81470a7e03e46ef81591a09061e031835709961e7407a80d301a219ec1e880c91b0201fc06382e71b260284051818686af03d407bc0d301a2376c1398df481eb0d5c07b80f5001116f602d8d8681eb03d407b8761096e482207bc0f507a21d8c3b080f7230e2c1c5b386c320e903de07a84b723de03d407b85bd20fa1e422decdab0ec63fe42de876307a222c407a835700c61da43b28daf1c162b046bb835507de34fc1cd814d132e051c29f80f91c6e056468b4e0b87a2382c6d745bd91620f443b180f50b7a2d848878e1f03ba35da70fc3d11c1702b4057818780f2016c1a8906b100621f43f781869c0f0a645104dab81ea12dc07b83d100c61d8c38d870f0ec2381c8f78da7204e388425f91ed21fa0d541bf8ac09aef46bc8d648b181ea1d8c4589187160e334c2608ff92369334e3b1907496730e341bb4b0781ea03dc3b187611c661304473d0271c4122c607a88b11b76441425f91c71b8922c625b91b28cf7376c6da82e3167103d61ab80f5116200221fbc05b160d03d607b88e700f2016c1fb835701ea45948c1911e81eb03dc473807900b603d43ca80b10f8a1f1c3e488c3118a22cc3d687e90ffe19ec1e887950ec61d845b38a5b1aee334c6d94d7781ee239c03c83d10312000c075806300b641ac410806506a238ec0a8814723a919ee07b88e700f2016c07a879501621f1c462884f07a21d8c3b0867b1c0e366c8138e051aee3fec70183f3090135de05887c7118a213c31b90a30f9919ee07b88e700f2016c07a879501621f2445987df0cf636cc6d591ce8cf703dc473807900b603d43ca83f706ae0f446bb8e0b0cf644fc06286371c3e38ee3b187610d7a2d9a70fc07900b602c43e288c30f5a42048c48ffb00d2387c222844b0882471471d4e0b81ea0f446e391df1c1535de3b287671b7e1bdc719913f0c6e1adc6bb513f810602c43e288c310321d842cc87cd06a2079c8d78291052a0bf233dc08307ee1d8433d513585220a545f5467b852619ec147511f81621f1c46287e907a2061a86ec05b01621f2445987ff0f8a230c40c876120d647ac1db914491cf06a490185c48cf7079c14a91cc87ef0d5c1fb800907ee03dc1ab911f1bb50fde07b83571bb60f4403c805b1b9e06a433d8de705aa02c43e387c9118a22cc3f48809109e1f7c1fb88e722ca47446da48e7898e373c6f381a911ce364a07bc3d100c61d8c38d870f0ec203dc25b84bd0972470c84091d72416409c52f8e051b460dfc69a90ad86aa2b021fbc7630ec2437207bc3571162002426c83570eca1d9c45886f707a21d8c85691db116203dc8b291b900f2016c1e884d906ae1d943b386f7215a44fc0d480b10f8e231442788090fd2462a07bc3f700c61d8c07b88b10f2a42b426c83570eca1d9c37b83d100f2016c3b091d90152366c89f86e1234e020c31b8beb0f9a0a5489a51d9916242b426c83570eca1d9c37b83d10ec647648edc6e116d1) (q (ReplayFast.packedGroup 6 0x69c2e28a5f1a5d03860708d552326061a070d1930b890236863806101ea03848c880fb00c61c6c387837f011a1d8c3b083571b4634d4714805f03da03cc1aa8ac90ef21af4713824709a61784401852910fa1f8c09d43578e361c3c1bf87630ec20d5c2ce8b670fb619e41aa8db286e3167c8e483551b5d0d5e3b1876111e22b04564859f0fb619e40798e3f09a6178429491f1027503ee070919101ea02340308763194636ec6c78d251b8e017c07983552356134c2f0852902761f8444f880104ce35ac0f4823e81c319ec16e80f50ece1354903867b05ba1d9c18680e101f50c3638d870f06fe01843b18c9f192632bc7ff90ac81f7481406340f581ea22c407d42af8616031a0f1c30d018d03ee13a80610ec61d8465a8cc50cf22d9c52f8ffe81ef213c40487e90b3e01841fc8cae81eb018465182711b71023604682cd0596366a046ca531b75018e13a8cae80c3018484c8063011a03dc030406380c24464046806106ae078c03180f501020b941e483cd03b2031c26b837101f634a40d78de281eb0184046806305ca0f341b8916501f643243ce8cce811b018403187630ec20abc042808d20d206440148499018a24ca046c2af010a023407d80a10156018407a80630ec61d846a58d4f07a2353417083c9079a0a4c1e7835100560fdc24c43d1811a03d46a78d4b055e018400480fb014202ac03080630ec20ba426883c9079a1b641e783510dbe16f2157c2af011a01841e880088f2b227c3eb42af811a03ec05080ab00c203d4031805b0ec2352c6a78795010641ec1708293052a0f241e681e7055d1e5607a80fb014202ac03080630ec2333c6a682e907920f341e783510b7a1b7c26a86d881ef03dc0f140fb94b6018407d835703c6445c0304357a132018207dc0610e361c3c07d879520d20d5c8ad913907ba0dea3cac0d100c203d48a040fb80c203ec160879520d224ca3cac06100c60b041e480f51a960b148988d4e87a3018483482e9126503ee03080fb224641a4499806081f7023407a8d4f1ab6352c07d84bf097235849078d5c81f703d46ad807d00c2018c02d80b121621f246678d4d11660ba43ff85bf0799023603080f500c61c6c38782db07920f341ee886306f501863b18761011a463c07a808d121635543b1808100c6064407d8d0d02a601841ab912705de01f41e88d9b22ca36ec152867901521e548cc81af1c1a1e7626b91ee8f2b12dc8f743d180fa03d4046890b1aaa1d8c0408063032203ec686815300c20d5c8938d670f5e23143dd819501163392046c7630ec2409c04640f789a247ba046c0f505de03dc0469165199e41a467a80f7011a459466787630102018c0c880fb00c20d5c834918d00b60f4469a8d111b7a00cc0a9807b212a02c425b91d7230e38847fc8e2687a303dc0469165199e1d8c0408063032203ec030835720d2463402d807d07a202c425f84c10972423471f43d181ea0bbc8b287db00b61f1446187ad07a219e43ce8d0087a31f1446187ad00b61e7468d408d81ee018407a87630ece1e543fd808d030e3fe4155c1950961023603080f70f2a1fec3b1808100c6064407d835720d234e407b879500c21fec481808d097e130425c8cd31c65023689b807d0ec60204031819101f603ac1ab906900b602c43e287c9118622cc3d687df07a22c1c0468cd71a461e4467f408d80fa016c05887c911661ffc3e288c310321ee414a80f505de0c0435887cd048a00140f48355011a34841558ccc960f016c6948d05160e364a481c7630102018c0c880fb01d641a46df8dc28ff703d40318d63199e353c6ad8d4b00fa13043fd81ad030e297c68e47fb81a2020c07a82ef00b61d8405887c911661ffc3fd8d1d06aa166411f86b103ce44d23fdc0f500c6297c89e47db9772350a07bc4d523de135403080f500c61d8c6a3808120d2064407d911505c603dc05381ad0362061c6948cf91a4a178429c8033032a3fe469e8ccd23da455414c844d22c103de03084d51a8e0204834806306ae1d8c0c880fb222a0b8c07591bb00b61fec2f085291206363c6918cff1b4601ec0a981350fb61f84461889f0f5a1f2c07b80b0920713543b1806300c2351c040819100521d8448190f30da5240e26a876300c61fec2f0852900c2351c040906906ae064407d911505c603ac8dd805b0c6e240c410807b03da200c8f5887d0f6a1f8c07b8d3506aa04ea07bc76309723fe407b47fb80c213546a3808120d2018c1ab8763032203ec88a82e32376016c3fd8d8f19ae348c67f8daf00f6054c88790b88ff7018426a8d47010241a403183570ec6064407d911505c600a48dd89030ff634fc68a47fb8e1e1c643fd4d3f83da01ec02d863723d6208425f88031a7e345c43e835502a64362481cd01120634926a3d1bb01ea018c3b18d4f1ab6352c0688d470bc2151c29c8d1d1abe06b48df4d4781ea46cc6a681ed00fa353c06881871ac242cc86e4d399b46345669a8d1112070d540a98fde86af06546c042a5a32e460c6da40f781ee369c69c8d1502a6359a030c0f505de1d8c3b088b100c202a41528679231d0a96030835705ae36ea030c8b100c61d8c3b3876100c2351c8b282d912060a9466784d9010a126481291f89a8f1d8c3b0902711621e5403080f505de018c02d87631b5602048348191120600a407580fb05ae) (ReplayFast.packedGroup 6 0xef40c8906a84b741ac0c4916b100506463ff88b3106506067aa83551df103ee41b885481eb230c3f3408d84be37c4046825f1bd502360468193032a01f40c0871b0e1e41a412f837905de1d9407a876907de0c346bb847d01f645941528d2d00ba06b40c8825520da35cc6848ce1007e03345ab419181ea097c6e54187899612c207dc08d03021c6c387906904be0de4177876501ea1da41f78d7708fa0c343b1808103660644075801b032a01f438387670e3203ec12d91bb096212cc7fc901104fa11ac0c3875f0a9605440eb8d2d02661f8444f87cb01620f440668ce087a3378c6ef852b15c22c0a12fc0f5011a41a403083d1196a38146eb8d3504be09ac8dd805d1b4635f41aa81e9047e200c43e87c1032a33a42dfc077019a0a7401d808887a309dc1e8459d802e424440143d180c232bc186c07d0326065483480610ec6329c64990af1916323c163805d035a00e418680890f7623143e38639016232e425f8ff919810c360308295053244dc65142a7810206fc1e840f5811a02043b181b30322009c186819503020bbc07a8275054d03d613880f4861b1d848a9425b84b634b2153c061195503d60308767196a328c33c80f51989096e1aa8d9681f7017402f8d22811b0234030859d011a098c2df825b011a459403080fb054e0c341298caa861b018465387690ec61d9c64d82b706191e760da867b86ca051a153c0610f3a3ffa07dc061194e32d43b187650ece331407d8ff90dee0a9a2dfc08d22ca42da12dc08d04b616fa2e2c1b5018d16fe030825919551676657825f1bd50dc61fd842886af441c141408d811a354c0308277192d09f60258ff6811b0234120cdeb01c30184474408d80f202340308763035246ec070827d03723fe41208cb51b46375c7148e2100be12f406a86e101621f14461881910ae16741b880df03ca43bc2f183568b3b43d46eb4241811a09042ce85c484830234070827d03721d8c7fc82410cf616fc26087650ece1bdc8dd81a900f201843e48c9f1b3e369c06f81790dc2079487785e300ea1114273885d106e1f3c48886388f930234070876304fa3fe43b287670dee19ec2df82770ec63fe4030871b0e1e32e437087c906fe324c1aa8aca8f9306e452f45bf8b7e372a33dc67b1c010d5e03a844509cd09063b287631ff246ec0d480790ed20f3c1f78241098216fc13b8061193e431465c805f01621b8483142a780c21d846518cb90cf242fa120c3cf0ec63fe40dc8061198a379c6d98e3304d612e406a8d8b054e0a5c6e381dd0482177213ec06104fa0d5c070808d00c21f243bc8cc104ee37f23e4d1bb035201e4030871b0e1e33146d98e3f01be017c8c3859f0b8a35dc0bc826b06a20dfc6c581b503d2079411f85e3100621f43f7887b030a172c0758529029103ee03080fa8cf7018413b8cc48b7f018413b8ca686af1d94046876907de038413b8356861b0a5c51042a79b66017c833424180be020c3b080c5213e0a3c14a905e81ef017c12040e181c203da13eccb504ee37c2070c76101c20b8c88640f78ece1da4046876101c2020c171828f052607d415f80d909aa031a070c0e101861d84060910a81c302348dd81a900f201843b180e1196a368c6de805f03da03dc13e84d70bba3fe43eb427d80c232d40228da300be375c8dd81a900f2389c13e88c50f8e0a9c710830d06e305e46f8430d81be423a153c0d5097602c213ec0790fd243ea07bcdbd1bae1da43b18767057633a414c80cd144209f440488c50f8e02c42e18e271ff212c2070c08d0ec603847fc80e70f921f6c33d80f7008a0a9c18685c4854f01143b18ff9237606a42cf8daf00be0a9c46287fd106216fc1b883b720d50dc607387631ff206a41de837102ce440a2dfc0e70ed21d941f7830d82f2423a153c079054d03de3b18ff9011a46ec0d4807900c2327c1868fff1982017c0f685c5097e03dc0b488c50ffa20c442785bf1aed213e0d4807900c20f3c1de8351028e03ac0c487ed113e203413e829704da326a33dc08d237606a403c87690ec61d9c3b082bb109e19ec14c80cd1442238c514859f08fa36bc05881ed22f1213e03087631ffe381c64547db8ec63fe403087690ece329c6f1859f0b8a05e413582b71ade288414d8cdd008a06747fb90111a0a374c6ef852316911f2607387631ff246ec0d48061194636d46c78dc500be12fc2cf85c502f225140308ca300f2336406680b10f8a1f1c46188c50f721fa40668079030a09ac001906d011112663e580b081c302343b184990f9203843ed8dae8f93023424c87630f92038626b85dd0fae038231cc4b90c711f5e02280df0ece075c3eb47fb88e201d23e4c05f237606a407087db1c5e12e43e447db81c2011406f87670b3e17140bc87d780ea116425647c980f2378c06a80b10f8e2314153c7e9033a0a9c68b467b8ed21d9c15d876319ba33c42cf8a2120da09ac2e2c7690e361c3c3b2837707de35da24cd1bb035201e40308c9f1972328c653805f01aa12e40f680b10f8e23143f4880904fa0a64645819d191e0a9e0778182811b018c04681b9054d0fe602f917c854f0a9c13a8356854f45b4046406380c2018a046c08d01060b5c15380e107ef03a426380c687a303a426480c686af018466280fb8ef2330207ac67b096103863b384b0811b023407091910352))))) (q (q (q (ReplayFast.packedGroup 6 0x17409a413780ba04da09cc05d027104ce02e8132890301f4240448580fa1212045c07701150a0e03d8282850301ec140479d82d21e72442c8bb112121b645d886c905f22ec417487f91762212409c8c710251e5e45987968fef22cc3fb47d591661f52426c8c323451e3e461878e907f230c426483d907e20f2415c83f1055219e43f8866911b22ac44d48879156224a425c8ab109521f645588868e07232c38148799196225243ac8cb111920de41b887490bb20dc42e4849906e2122439c87d11411fe643e87f88a1f227c2874861913e21e242fc89f10e51e7e462879e8f2723143c94843918a210a3fac8c50fe91c0e45787028a1f2184287479f90be143a00bc79f002d1e6e3cd80168f2f1e5c00b47938f26005a3c7c78f002d294e0d482cd077911fe02f847e928b03cc02e908a92673fc48a54911810640ba485c0e31fe5240e073900886971ca41a5434d8e520d32349c7610d250a4e0418292851b020c146428f81060a3a148c083052116a63b185a88d2f1d8434b45ab8ec616aa2d6c7630b59169e3b185a68c6b1c9c31a46958ec21a5234cc7610d311a463b0869086931ca41a4434f8e520d3a1a3c729068d1d7e392875e91e305948b848e988064052237c04b08dd22c60308cbc906b018465a425b80c2329a0c2c061195d005612d8015030a3d7a3edd02304fd06160c281691f3506163e98ed71e4220d47338f8b01a206d47b981ed00f20b140a6818503563f1c29d8fc502b21f6a0c2c18502b214fc7e2418580660344077818490f71aa43bb4821868a208242ac1b502d2051a410c053102f03e4092480f83d23cbc1368f6e9013056429f8f7a8fa706d40b08fe2802b096c00a8f151e9e3dac16881ed1f0a02c60da8169101e051a00ac01504b602c478987d31cb11f9e30f802c8fa71f4c0b48f6e8fa73d2c0da814701f23b24075814d0a7e3dec0ac803301a206a40c2c0791ace1eb43d788c3118a1f9c3e981850b6204523d8c8291156205a058c07b058e005412d885503da02c40a8816902c21ec4459880b05051ec63d88e5f1da21ffe0688d66816307b40da82c7028e053401480eb01f21eec76087ff01623c6a3ffc1b10a8e3ca2058ce51006603440f6807b058e02c413f829704da3c323e3c4a9200102c602f807b1016202445988c50f621ffc3e38069104202c42228637096e10f242ac01504b6395c788885510c705a47aa4855835206d40a3814d01d603e476387df8066034402d807b03061fac45987b100ca056429f8f68802b00543ef484f836a059c0a347df84ee3e1200ac25b002a1f7c3f0484587561ab415b480f81d61eea3f6c07b0506203c43e87c10f76000c04447e985320a5c74b47df82ce06d40a380eb03da0b1c3dd82771e351eee03d81a90fd100561638f4b1e2206a400a441ba1a2202200ac07b036a059c0a38027003603ac08180f91d8e005474e80cd053200e43dd401582ce037c03a844500f636840d081830fd61fb4459889f108a20341418281002a00140f582951e5a09ac1a482370c4a108c20d8f6484b7096c3ef883584ee3e6a3efc7df1e2a3d3c7b58ef300f206a407982d103da1fa63f4828290673cbc1358f6e9007033402f81e9053a00ec8a1823e8fd3203c43e87ef03051f7e23587df0fc309dc7b747df83da01ec1638283101622cc3ff805f058e41ac13b81808faf17cc805479184d63d52235c2771ea9096e12d846b1ebe3e2c7908f731cce3c043eb879101a207b403c82c50fb7359c3d688c3220101b602f806d08861eb431b88c321c101b6032806d006e11148d28fbc8faf054c3c8c19d1dad0f4603c83d088d7096c2358f4f1e96395c7888eed00f606a4079818301a201ec16387eb0fda22cc44f87b1101a0a0c002805b033a1e4476347cb81e606a403d87cb03051f3e2e085c305fd1f2e02d87eb11661f7c8ae81530f930674763446b84b60b4423583551dc63bc403c81ed0506203c43e87ef035201e40ce818301de3afa3e2c6e90e3317dc281446b85a211ac7288f151dc603440d68fdf02a611f60ce8ec088d70b4402f80790e3206a41688f6b1de23964068830d9fbe054c177c19d1d91096e177825b061a3d3c7a58e571d3a0b1c03d87c4861b0d541868ee284b70bbc23582ef04b601e423e8f4f1e96395c74e82c70f8b034401882990f774534140447d835201e402f82d108fa396c7b58ef31d4607b407980cb00620a0c4058809116623143cb87df0ffe1f1c00b813b048e02c43b4c3f10a5218dc25b844288fb0b4402f807908fa1c660f68283101622cc3ff906a8c7306e42f0447d85a206a47788e5901a23f7c0ab8f7b08fa3df4269871888fb0b442e185c122d10bbe7af8f8b1e423dcc7338eaf058a01e4177425b88fa096c235cf111e2a3a54789805f05a201dc31c425b88fa01e40d4846b035201e4168825b1ed63bcc0f680f307a306241e882828e3317bc0dc85dc84b706a403c871901e6096c72c8e9f01a200c40c287e711861ee404545dd8bba177c28885ac84b70b4402f81a900f2096a38cc2d100be01e47788e930c7341ac14c90bd050111f623e8f1106aa3b8a23ec07903520c34235cf4f1e963bb474e82c701e60a640c4828107a345443f6430d80f20b441aa8ef31c963bc474982ef81a207b4152c0310532453a12fc87d10690646168805f0352) (ReplayFast.packedGroup 6 0x35473780a1019207b4161889304fe18dc40590cd1cbe32cc41a81b707be067472380ef199e05a40be8e4b1ce204d4294852b1ce613243eb82810885333e0d082b32002079265ec1ed00be394c14b8893197a33060ce8e46997b0b0c729829704fe202c866863701aa39bc6598835014201ec077803f1cbe1e5c1f88cbd02d2392c09a8529098e110a65ec3df036e032465cc1e503421f1a64fc0c5078522460ce80d5002a32e414b82f505f222441358c9e9123068402288911d8635ec7a290110952129c7a387771e860f8c2918ba317421bb434a4cb98f2209bc0f682c304fe202c86688930c6e0354050805f00f632e40b3817b02f23b4477c8fad1e6e3ebc077803f026a14ac3cb85291f620fc426484429973011406a80c900ea328e13b84771f59142635082b685731e4400a850903da017c161807b1946390c14c889304fe18dc4059177219a43c43e0823f06a20ae43e98e4b034e03cc09a890f0a5212dc22183f107f6005c01e8e6c8573390c15c8e469947328c1378171203e07b416182b50fd2224c13f880b21e208fc39d82770cda19cc754895d12ca2ee48944ca3997232f41358ea9053207b41618ca2997b07b41618cbd079e1fa413f87a3101643c411f8351199a05e46604ccd836e25840d18775198b208434a4cc183da32f416182f7194709fc8bb87c1194532f603d880f0fb60a6474b4cb983da0b0c14a827f22ee1f0415a826b19473b4475482b98072022215ac2b90eea0ad2284c19d0a111e8e16187a304fd14263c880151946142472f4cb585d20f22657c3fb08ae10a2284ce470a120a5c1368e528d731a7c3bb450987be03bc0db81ed00be0b0c03d889304fe202c70d917721e2206c11f830106a214240b48e4b034e243c35c88211ce914260f682c304fe202c878823f06a2386c40d8301112632cc41a80d9036e07940d085091ca60acc80088211cde1b8473a450983da0b0c40590f1047e1cec3fb87d522ee017c03d8508994732bc6514c9f852e327a657c29704ee327a655c02702060d2411b4ca788fe41544a24ca38f2207b402f82c300f6224c13f880b22ee1f543fb90f1047e1cec13b8ed101de142464fc26f1e6d142601f8017042e086408a860b066e104c3148509210d326e1e783c2992f07ac01a8c8b84fe3ff403248ab85320b0c03d88ab000a1f6a61cc6a10575203e03d829703d61f6a3c8c015101e3a740668299036e30e47968c8b1d8e00e404487bd20ca1e4472b806502a2054c0ac8f551dda3da41b1853f0299322e7aa8e9d18723cb40668299036e0b0c03d83df11e205cc1358eed1cae01740d380311916039c7b380890f7a1ee43e09065109a1e8403484db0601324e52b8064991f3ff40344c8b806201740668299058601ec0f280890f7a1ee43e09065109a1e8403280690602055c26d8f690bee3d9a61cc0cd05320b0c5dcc03b03d62d5e13f91770f82022252fc83d07a9203e407801514be3d52570c40107fe1c8a159c2b315c21a7c4b082f713612c1e0d5884c95c31a9434f89f694bf0d441b1819d1dda3b1c13b8e5701a2054c0198a5b80ca295c4a2480f901e3d52465c6e1097a138a410c2e90795203e8388014861b209c41142818a2e16b200ac08d002a0a041868f6b1f1607b416687c986a21f223efc2c506fb033401d829d11550c36046801505021f7c789830d1d3e0df47b98351101e39644108f6e915f41843ff4833915e0522410c031019a208443187fc904305a40d482c506a208fc12281e91e5e20cc4108ec8918f0d14462c053024920ce01880cd00f20b1402f90f90062033441988bb8f5e218e633808a906701a403288bb02b23dea407c8330f970334162803b03d20a7411f87fd18ce02221becf7306ea3bc41a880cd058a06a403c80f306fa396401887cb03d2200e1368f2e8f97017c11f8801210640743da890f027612dc2948069002e11141f8843a86fb0b1413588031e5d0c36140808d002a0d441be87cb0502023400a87df1e26396416280d1061a3dcc0d4807906a2067476480ef101e218a461c5ef0bee3df425d8f78917712dc31b84450a7e1102459c7c70a05218e0ce8ec900660344162805f047e1ff484187b5121e12dc459815900d21e4c7bd844507e2218a459c7ff05dd0c367b981a906a20c3477848318506386c41848af8e920dda431c53f08751f8607787ba8f970a04046801506a21f841becf8b1ed60b343e5437586ea1c541be47e18fc21f7e14082c5011a00541a887cb83da1f2623f846b8ffa386c14142819ebe3d2c7a782cd08d63a7414c80cd050245dc3e08f550f92225472b47c99d3a03347a582991e2209ac79681eb0fd911ae7af8f4b1e9e023400a835108d6395c78887cb1dda218c3e480331e2203bc3e58eed036a034402d81a9059a01e40c187eb214a1f7c8329167029201a425b8029088a10ea3e7c1b10f9d002e03e800a8fb70b0c3ed47ed859a1fb2455c07721a91f3602f87cc8b33017c2cc45bd858a16f2450d0170a951eee16687ba913f034c716489b80ee458244ac0772339224e16590ea912330e4046406980b601a2032c05b00c901ae02d806a80cf016c033418380f2060a11fc05f047d023e03b808e84ff01ec13f418980f20622044c0770111120e03e84828487017c121424780be091a122c05f048904ee02e813a826b)) (q (ReplayFast.packedGroup 6 0x1ee4045426785961e4413382711e6d213e13a801487f333c40f683f91cce390c3dd80ef19810fe667882cb03da345475787bb07f20a0c0758e931016213c8788b569a2b00541388cf1033a34467cd81ed0f7603bc7684d0f8352069c7804d0d806214da682c6010c593406065803100c9294e1e783e914a60d443e9818099ff33e43d68065000600143dd4cf9859a03d486f8cf500220a0a67ac1a9030533c67aa8ce184e6005266ec6a50eed230e0e288c2993f1b6c36c86c98c321a5a0b9c6c9018d005600a81731f092ee60a4802908752d5e1a8847e82e700540b98f6e94b72b8421448f189ae322a461c2e9201d203e309869690131a6c34b4173802a05cc78d4803a0b21382177c633195d023e269843a802b0bbc00a808f1e9d1e4614d8bb8811f3dac0f682cb1d46023c72d87910536203a3c8c03101962d5a047cf6b03da0b2c751826b1e6600ec14d827f22ee1f0404745379176019200ac537058a0bbc00a8f131d2a07b414c80cd04fe45dc3e08791112a39423c8c26b17723c3200ac537058a017c177801502e63a7c06681b704ee39643c8815110063bc41b188f1029a2024764480382a20f7c0db8079034e054c0ab8ec91ef62f4474f80311ef2200c42687ad00d211142248f7700aa0fec41ac4290d5212c2401c1b71b7a12dc46184bb0bba3df23c8c2771cb200c406680650f5e319c044829d100514de78887911e950bbe00a8277106a0bbc7a785371cb522ce263843a915f0ce4412883907a5203e1368f328a6f3c547b59073033a3bcc7658153006601e40d3853701e60f7c0db82cb03da017c6538351101e01ac3d690bb2156182c3c78135128e03141f8836c901f0f7c0db8dd5088a068464f87ff8de2036445946f18de61bc43bb453781b201fc7c880d30596017c03287ad19ba2132177c277002a203c7a58e590a6e0bba3ebc5ad0bc114de4578f7900663c4c07780d100f20b1402f81b707be41cc77881a702a6296c3ff83510f5a42ec07a884d026a14a44108f7f09863df429b87d699af02dc05a83c8915f03447898079058a017c03f80d919ae41cc77881a702a622ba448c44d2341203e67081ed058609dc00a81731ca20f7c0ce8ec1101e3b8c0a9889099cb42ec3e84ce18f223c4266ec4bb19ba07147c94cdd896e12f406382e91f29335e25d8cd7038a3df266bc4b7097a031c1748f7e99a7009c11b4cc5823a08740164cbd8a460452645c2e90db5254609a917b03110a9608a87950f350a0634b86130c4208da0bcc3fb088505ce14081790f2200540b980b701a207b41619093054a3aa23edc0d105322252305c1ed215608fc159c351078505ce140817901a21e440f682c3002a1f6c159815102e63aa414c803119150ace06881ed0586182c1598ea9036e07b402f807b07be23c40f28e93034e055c75b85f70bde3ad475c84bb121e420c4a842b383da182c1598e9704da3aa23edc015050205e43c881ed0c163a243ed835108fe420c3da87ff1d52054c1b18e928fb71e440f68179002a182c14090711d51182e06882c3054b01ec15245378b2a06221b6c5290c6e110a140c1790f2200541408cc5033a054406c81b701a201840f6805f058601ec1d88ed101de054c0ac8ef91bde3ebc3058f3703420db40f285e30bee17bc2fc8fad1f621ddc0d584bb095621346518fa486db06dc02781a100f60f3c1f187db0eee0a5435484a9197a32ac1b9836d02920d2429b8ccf83ee08da662c15101b206dc068805f058601ec1ef81e5033a06844078cc500c200cc0a981591a663c242fb85ef0bf23c1c7858777035612ec2558f0521ce1124666d06500d1331675f81571dba17dc76d8d0f0bc601840d381571dba17bc2fc8edf0eee12ec255884d1db2328e42b889e992f13542ed4281833a0a046518c969197034422688ca992f07b41618c96994703440b9817d1946420c3da87ff2342331476e844d094e3b6a651c1ed0586251c31b87e901a21ffc8d08cc51dba11347fd8eda85030a046514cc581a21ffc03280371db132f60a38cab0d5218cc2564ca383da0b0c0ce8c9791223b42159c0d105860a5c64b4281836e07b416183df033a0a0415987ad21562546854823e8567036415981a1033a079406880610ffe46846878ccf0eee3b6c2fc844d1db90a060f682c305020a5c76188918ffe1fa63d690df05050a0606881ed0586325c13f8ec3101641943ff417982f20a040668e4304ee3aa2140c2c30502390c14c8bb911210a0613b826f05861fa47548bb91e6d05e60bc8015050203544a88e6f033a391c72f80d9036e05441ef81e50bee39c40aa880f1c95254606c8151008a01d406a8ca2850300540bc879107620a040ce8e4701de182c448ce5304da397a407c3630789182e0f6805f058601ec14b880f007e224c13f880b0fee43c43cb8219042e08fc30583230e760f5441c850123820fd431442f5879e079215cc02702910a0606c8151008a43a20bcc791002a0ae406682811c8605e41358ea882f3033406a8eb503da0b0c15a87e904fe202c878823f06a23aa40db80c907be05e40f28951199a0bec80f84ff12c50a0615c80d501921e4400a81b7112220d46598e6f197a068414082f5033a12a4253877707c6333c72f83e31cda391c0db816902fa392c7388ca70a460d446628ba0850300543c88891197a) (q (ReplayFast.packedGroup 6 0x368e88e81149b3f01943d78c671129366e02e920c9b27015c0164d8f81be05ec03a4d8b8c361d1c39146d9817202dc36c441b85860bf420d915684ff0b0c0f5829704fd360614e8d7d8112434c1804d73837604040a74d6f8a7235ae26984409a7f133469f4d6786520eb41a44d63837a0b841e14d618e860e1c3af4d5fa06620ea6aec2db0799356e300862a9ab318f46aac8751101354e09083489a9f089c1a34d4d8f0a1dda6a5c5110b51351e359877c99bb1c943c08cdc9a871a6c3bb4d3f880610f269ec62910fe226269cc33d0dfe18b269ac82b067134be38f86349a5b124c0584d29916e44ca692c6ff0c51348e206902c9a3b01dc03d87e69a231cac30984930b4e34443484d1b8f0e1dda688c6af0b6a1dea686c323076e0d6267fc3a50eed0d2e194834a99f30e941a44cf1892616b2340c6b30d0133b604a84b099c3184c3484bcd8926169a5e2c4230969294e17083c8909f1e243bb48318c2e1854016480f80fa01ec340480da2220f523f6c1db0396031a3f3c2f705411f8603e807b0f751f3e45c88988f930c3c1f747bb8c061a0a3d1c07d098221323c8c3fb08aa10ea377cbc523f5176637781a70bb11bbe3778ee1035e3c8a377c1ad035206c477245d9835606a478145a189a606cc2a085a103b61762362d0bb0f71174e30c869087bb174c1e8c5110b4d09c635684b2830306b41aa8132816314442e685a6811f0fec2a3808e813f1a744074061852e07ac3d14015802a027c030801519e20604064827101a6032c1e880b11e3602c41ee819d1d51193e0da83e103c90f760588d2d1a2206d484b40b182a20fa40588e95033a3b040a981591dc62f3479340b187d20b2c0f680b1033a193c1ee8e928c9f054407981571d6e17dc0f281b70f763aba058c1ed02a2193c0da81e50bee0b2c83980b11dae05647e2464f82a234e42fb81e5036e348c75f87e11e010f4675a8fad07a23c1c0a9819d1db50f4679282cb20e602c47e14271909e33c416581ed002a347413883d107bb1f243e943d1802a33c413883dd0c9d09c61e88181019233c40f68061002a0fa4138907f1c96099407981ed0f76399a138c3e902a21bbc13885f703ca06dc670427184e2294c36243d187a206043c8801487a30604678801519fe028436286ef01de1f3c0db81b904e20b2c0f68e671ce60d5414183d1101643342e0813a8f9f0fa48ac864e8f2333fc1388e6f019e067472146ef84e2392a362c2711c8d193e0f68ce08c9700d403445c38c421f9a1fcc64b0c9e1c8a0c0c01507f200546788d2f0f220604132c2db2249060600a806119e23434697879104ca09cc2e181a5036a06e47cd82cb03da01ec0c08fb10f9e3be22e1c0e503da05440f2819d0bee17cc4188ef90fa60d447cd85c31d520b7437787ed052a0c7a2e1c2cb03da017c0d483570506202c40690f1216a091c67685c30d8a3f4a418c0f302ae34d23c8c2cb03da0f844184265802a01846788d2f2132099467c81a5036a06e43c88f9a99f305447cd81ed00be06a41ab87bb01d603cc7d68ef9097605242a38fb08f230b2c0f6805f06ae0a0c40590f11a4a34a2132c2cb033a346c16581ed0f760a0c079880b21e233e4749879104ca3b9a418c3e910623e6a69ccd3902a605647844d399d7e055c76e47cf81e61f3a69ac7bb1f8934be84c8d2e9a670f848924d2d9a5a3be2697c2731a2134b60a98ed09a37099468d4d299e0e12ec7854d2586aa11fa691c0f302a61eec76b4d2185b60c7a3e7c7cf07a1294e0aa8e70906320c4529484f909e397a68ec2711ca1346e75787911e79345e20384050e452f360da8bcc997301ec166909a88fb0eb41a3435780f60b341ab4061802a018404fc2731edd01b64ac80f680c301b405080c919e2005468680d30196027c7928e9508fa01fc03082db036e0fda030cf2100c2345c7718f1b036a35641f481691971345e1aa80ed08fe4154099409f80da34340658015013e343e1398ea8813f067404f40a383023e6a04fc06d1a1a005404f80d304e63eb416d81b700fe0fda04fc06d1a1a034c04f80a319e2005468782731da203bc0198d1687cf0fb41f387769a2f07b402f828310164194878879700d6251c1f884450c6e3452058c1ed0f9202c268ac4c70879343e0f68fc30fc23b6a686c01504ea09cc72f4cff84ea397a67cc47f06a21f4a670c2711cce1f84723406d80da33847b74cc186520d1a653c46300e901b600a909900d91fa626984428f1f00c4045406d80da00541fcc2731e3501b600a80e500d9099e01884491176019a036c26719e201b40d4878f03520b2c0f6819d1dae00cc3f4806480db33c413382cb03da01b41fc82828f1f343475743f9859601ec02f880b1c364194878916700ca46844a384b7006e00c422286370bb63aca036c01519e2099c1fc8cff00d91da634f869680db01fc16581ed00f6017c0da819d1dae03bc01980650f5a21343c784b707e2031c16e806d1f92151c2618fc687f30fe467f8f0087f30b2c6878fdf06aa3e6c07983f904ca3cf21fcc2cb03da01ec02f8035233e1eb485d90ab109a1e3c09a8769128d099e678801504ce0fe413a8ca71c96397c1eec1c105b60f741b183c2994f06dc1f082db07860d446534267802a099c1fcce5104e23c6a133ccf103da00541fc82671cce1eec67c800316af) (ReplayFast.packedGroup 6 0x40ce819833e97ef1acc35e8bf698e31acc35e8c70a18b1acc35e8c2a97fb16e42dd8bfca113159c84450c186261bda85fc5590ade2f527e1cfc307b142f67a288b6a16f145439150b38b823102858c0d5115942be88887509c3f387c73150ad8226267a6a6c7251a9942a606081e48f571acc3d54bf9861e0afa5facbf517f1428e7f09094a13f1acc82b509b80ae12d284bc88d11a21df245cc8b92265425635b8e26a12706cc0635091884e12d25f9c5630aca2fca847c4151c0d42363e7868083f707ec16f8292a117158c2b2854f17cd42262b1854f136d42162ac89bea1030c4415f507f8ac6159454a4ccd81a63332001c2c7000534e62b98d389a231a7c6884cc5845a331265cc1a919710d5e0d48356995703e46554f7b8e663dea781c3f31e0538be02f8e2e9157033445545bd81a216f2812c72f2049193e072864e9f1703bc7c54f9180be3e42779c1ab1de538b601a8e2ca0fb033c0454e2585b63892133c0cf04cd41ee1669156913700c444d4fff89723ffa6a9c3ad1aa505860da81608fdf07043f74f0782023c1a83ac2e71b8d41b61db882ca0d707144104eaf80f21d843b1807d21b5338634e8ce09c971e0c757438582420e121cfc39f1c95013e0278236a0d31984879506389ae418617180c6a0bf134c29c8790a0b7084415148ef91721d42476c8ef0b6223b2820c01b005210a26f3c6e71bce1d5281ac95900c940be26882e30d1e1b5a771c1ed1dc540962a985070a612fd635b86b317e9367e0188d9ea047415409c501783d20b4411f50158c3a00b23d5c72b0f55402e1fd88b2a0131e2437b4fff87e612027fec6431df1367e0658d9e9fef04048844f698d3e187c24886909b570ebc3c38f688dab00cc6d541f383e60942369c6d3018a1b526acc6011ab61adc6ac4ff38fea1ff27f8c5550ab6158460f47fb80961fea434c72d0c0221a43a84f4b9e961d427f1c5a923f51eae3d5877a9fa71ff411f4fc9a2ae45dc71f4fc786a2358a3ffc1a10ffd3f0e88887549f7b032c29b4799853a07a4162837d0f320f3c3de87f721e238b411f833506a20e8a7d8c1af02653ebe1ef83c29f2b0bdc1ec4f9383421dda7c8c07b03da1e4a7c5c03902291fae3ea87ea9f0b379c3714f7f917a1d52272d0ed09c93df60f4823e9ef71adc31d4f798d6e0edc7134895852a22521f2c50307ca1bc27bbc1ed0f993dce108833f1edf3a4c31749478596251a464c8c922653dae3fa881a9ed31a9c3bb4f678e6241e481b4f6591921d3a7afc65b08513d3e3a78f4b8e0622d27a3c2d123793d16412833e9e8700c485c4f3d8e561dea79bc4930d213cce356809d09693cbe0f48f089c77069c71d4f2d8c0218a2794c2110c5d3c9e35587769e4b467c3d6823d109922be19188ae9e4724146ad4f21a3520c0278dc84308313c56123905502753c4e1d481e49e230f4c786c83d11a53c2e412833a9a5f34bc1a34f09858a1f32783c1bb0a7e05b40a44f0583d20b4c07b4ccd89c2035e666885a808b011406b80749e0712e4240841922e62142780c1f908793be626a843c9b9f186434c47ef85ca48020c1c0ef0311000e14c87ef0306000c0088dce8fdf1fbc85a91770f7e455c00280889de7167c0c44dcf8586373a778c1a701e604ea776c05d035e243a773c5131dcb102c391416182c20522771c2cb048d3b860d6813a9dbf122c1ee4d39901a1d52278c57d09e217f2434c8b70a0218a2432c7490e451bf620a88650a4e1bf4380862d1d260cea432c86510d221f44158d389dbb1bfc19e4edb882a3b663018628870b0e146b34ed7836e36d2768c49309653496819887f1a4a0cea765c76d091a12c269ec6b30c0634f433e4ec98d62182433e4ec7875e1ab404e82ba9d870edc1ea46c9810a020c3644ec187de0bb43724ebf9e923d5433c8f5c9d7321fc4534d358c0618ac482cd35111523fe47f81dd120901b6036806891ff16cc47f4eb7810a01fc0128019106a12ba75ac3a5068d3ace04280810b5524c62e085bb12613abe2bf8e509d533f843be4e9d810a020c04f807f004a006434f8e9c9d471a5c34c869b0db53a7e2c0854a9ce31a947384e9d896612c427984289d2f1cc47f34e958c563a4e43e88289ceb01fc04081a29ce702fc05d80850102396c2ef85aa9ce3021403f84f9096139be39e903487430e847284e6d8c0618aa67fc72919fd399e28184b09cb702140408e598a2216b272bc7292081394e01080bb028e23fc0eb85b3120939463a0875e9c971d042c187850ebd391e52b81329c87080410187229c7f01ec161890e9bb70fec6ed4e3b81e6366a71bcd4b23f538ce03e84bf109938be16881b121cd38b60f482169c53055c09c4e278e661df2712c0e51c4306dc0634e1f9f5211247d94e1389aa1102706c1f50519382e024807498d316c463448c9919222d2703c62f1c0b220c3a84dfd80ae296a6f8c7cf0cfd37ae3728de78f4e22f26f1c80d1fb5377e74681571ced375e332843c9bab039c06c8e8a80c319e40304dd38b3e12026e7c299011245248ab4dcb917601a26e3c65104a1371616d83ca9b8719e42414dbf87f612ba6dec7bf011536ee0d380f30305360606786e1007636026dcd15f011132f60208cbc9b6b020c17080c69b67409c6d7c69f0d2536ae06880649b47112c2918da300cd369e07680f31cf1)))) (q (q (ReplayFast.packedGroup 6 0x48e60dc85dea0070c8c56146eb8c261a8434b84d1075e08ac15b86eb20050d5e0f68356a46f14642d45003875e0adc32d9002917322e479e4bb1876e415a4d9c9b31749269e5d88553176215b44d3522d83ae489e91685530ada27525f3c56113952ec65cb8561134926f691389bd0ad615545f349b3976215544d9520da41a12c291ac3b71fc948ce4b68575152148c6395922f8a3e43ca4a9d22f0ad215b44a9522f946a15d44aa49bf8ad215d44df52138042484a4abd22f0aa615b44ab522f947615844aa522d980a15844e4522ba45615a42a98be4a4572f742ae8c04a45312743bb5227981227342af8be0937b26f42a889d8949f2924527855512c92b6e56d89b1025e2eb2341c27b0d05489614e8d9e8d0711ec341522387f610fa910c6030cf9487e0978efca43b0bdc90a4a558b622952556c5b11559486e8ff8346a4330edc1e952178e561d3c8ea88c0a42b1acc6f5903aa42700640928e74a4231ac431d4a6394c6084455b50cb8a02432a88ac5b52229483e17b877ca41b133c377520b876e234c8714859a3a62162904d0871ab5481e27d84ed018d48163a28723202b186c80a5203917245ba7b2c72b1ec93dfe7bf862aa26f1e2489b52018ab2159451d51ff843a08b4016519d8e9246728fbc6a50969362e2898d8aa3eb1af461651f398da16cc61351f181aa106a8f7c83f0f713dfe43e8f7ea3d747ac3aa4fc985863f227a7c7311e9d47b63a791eb910639b2754c56d0aa62742451cea9114544c61db86b3226147a63328c6e90c3126443085caa3cb479462c46fd82261bf28f2c5b118393c4617b8f1094a329442d88a3ea3c7095c1bd51df8646044c19d4cd380a6334a8edd0ff1cd90e862c183a0a3b3081c1a351d7881a18b28eac83d1f2947462dc85bb1875473e2d785b3147947362dc85bb139d425e84b8c578c0619fa151c21118ae0a8a5f4cbe90b622f62606c5b31819464e2d991929a6b084469a48e791ce1b9a1ebc2f707ad357e1ea8d5f067546262d99188a39347ec2574c0d8b5e3032877c4eb21dd46d641383588ab7345c221404d809a04922abc55717aa156c4da4be3a36a2f8c2aa89b8a17f1cbc85f51c78172177a8e2c57117c1470e1cb8d52a37f144c39151bb8d6645aa8dcc47b081a12b28dac5510ad627422abc5570ae226fa8d9c051034546be35990e2a35b0bdc37251ab82260cfa8d3c6b305ee45aa8d1c27b0cfd46761c6904c8f2f07ac3cb880b22ad466e35986e2961f2c3c8c7514d8aca15a42b689b89be337c43a84b058b6216cc5824c15a29a30528cbc7310e5a2bca848c6a90132424283fc6a9003e0264213910097e3182435e867e961f159c2b58bf095632c3c2b18ae8952b465c5cd4a9395262a54558856315452a4e549907f0ade2a42549ca930ad22a6a8cbc56f17154656577856915c52ece2d985b11765463e4f389bd0ac627328c6c4cf0bbd399e03f8085016602fc733514ba31e452c8c4c5af153142fe30486b12289422e8c6908b217e46228c9c5af182546468c6908b22fa27347f88c08a31b464c8c8918ca3272ffc60f855d17ad46462a9856917c5463e8a58a9aa31b2fc42a88c44a3170c8c7a551899812155c5f05187832a12ca8c1c617043e18d28bfc6090d6219fa552c5bb0b722a928bec5730ab215bc4db517b816602ec0f25179a2f215842ba8be2a2f326e42ae89d0a2e71cc43978ad2a2e3068c06c81e4a203440425950458e5641128b7c6b31e793e167c2903aa24b1d1c892477d9e221df28b6c5c11e7945ae6f59132a2d31adc371516589aa10ea8b1d0e3076e3c42819c5c10ef5315e81988149823315c2d985af1821315e62b8c1aa2c3084489cc72b227122be17b8211115d44e689c9132986b16e461a461d8e8e1874391515f8b8216e46224c3f8b8230fa8aec8830e9d456e193833a905b0edc87c85e507aa3c344164aed95da16bc57750f39c0a3b625ccd0f31731305660a85af183d455608990bc98af16c42d98c56a2a7015c21451519132445a8a7c6bd0e661dea7a7c3231e9d45362d985b118b5452e2d885b315551bf62b586fca28b15743a988bd110e18ea8a1c2110c023a5674a8ee4a28318043968fe6a27f1594557513d8c121af431d5139916e209419c86ff1fcd44de18d83eea26b3a4c19f51319e22438a895c74706f544368868fdaa2531d240a0854aa0130c6c8044e9f8e92050474f512789f217f20f1c31d03c544961278b38920b08443008323120a18b288fc72d0ea144761088ee586460ce2204c4091dc9446e108833ea22f182435e867c8817102c311511589b217f252fc4c509a21bda469ca5f11a5443e1db8aeca21b0c8c895510b85d21bda883c4c50a05441619d832315892fe61d38bf8a2071d5445b882506760c8c56450bda17a1d4a880d1fb098a12d287ec0c3079530d62dd8c34a1f70e241ba50f9876e378a87bc02700520a4c06291faa1b7030406190daa1eb00a400f8124a1e716bc5cd50ef89ee031a876c7250f061dda875c2ed07b143968b1874ea1c71cdc1db877ca1c31cc43a850c189f21e1c8604f4b8c121cb47a550dd90ce222286dc293005647ea467d0c9117322e446750d98aca15a45f750d58d6e415a869c0e70a0523be895875491331cac4778898a1a3225c865c8a50dc5432639986b70ef5431e61786b71851) (ReplayFast.packedGroup 6 0x11140a887050e16152c0b4880d195237ec22e803300d637cc3d985e910be15e2406c52308ae37b22f2c52103ae05043928c51101a30243338c03223e22d47f085e5219120362908bfe861b034c942414183ae153438287250e1619c484586610282152c92a8d3f07f60c322eec73110190c362a687252116174426987070bba1dc48c341418e4a422c3b587710e52049c0a09309236a131c26a86f706260c6c983830ca36b1c94845814115621ca454981270ee646d41d883b725522a52984c6611bb634fc392908b02822ac4093872915261dc425981d5152a0c341db91b5013a4c1e394872515261c9c51c821117e7309c5f98c6ca60b15a498252e5871a4b925f6cbed17e62f62982c56f182d4c0e39383708ba31c1438581b9036a152a278c5d109e14c0660c8573138d4bfe3928729074637b297ec5650ada278a97dc5650ada27922c0c38d0b014be608687731ce9274e2b689d29fbb044c4fd4c518e4a3f7462851dba3b6351a97bc6a125eb18643494df18c121ac46f847c9873a1f22048c091057d2236176888ca5e714e447452f1875a3302977c0d1233d46fe8df802ca5db135c26785d2a5d700c48db4f6b81a20b0c0f58035052e0bf47b58216a58b4b148cf52e98ec61dda973cedb0ad24572972c14102fd4b8e359867ea5c3001c06980690f6e217496fc4bd23cd4b763fe8c670b7d4b6e1c18cc0a5b313e425652d781060b8c7f652d585a209125c7c713171d4b4e0658068a5a30b8c14952cf898e1102436c82f10da0d64966c7010a613c367868ec2a59700d403352c981e604d2963c85d09c14b168d482fca587114c80552c18062019a95fc47b0b4d4af60e1814c883707ac14b841a915719e4455506780f60b0c14b9066a5770b0c18152b983d203da95bc8490f854ad61d786a121d94ace06f81b503c945c60da9170a4cf040493352b181be0792957c4cd0806110a949c69d25254ab602e805f06b54aae0228278a5530e6c89b52a781f2052a785c1131e153c860688f2100d14a9625c84e2949f015c11b495b949e256c2b2895494b3292452c856712c9293e2b9856d147d21de4ab8a4e8b97172c0c490a510ed4a8e3b0869f1a993b0635b8d5b207e14041d888a51d814a863718eb90c514a1e7f2928722d54a7e6a3928787624a1a94ec3b104720dda944c3a525114a6e1d2822f2511125e24b85a6a07f425487f8d5a87030e0481f528987023302446c60310fa2234944862aa1a3434433e473780ae3a92186cab1152a2a4c39b830ca3cf03548f351b780b646da94cc6491bb54a5e04182df018d080e147828d04061a426d1c0331b454a560d3813487b70f8c1ed8776a527184c34952919eb20d547cf528f81a201a2946c7b300cd08f611e863ca51719dc36b528998ae081c13d82b6a50f0bb41f750d981aa3f222cec1e90b3a405a6acc7331ab109c604e8270972b0eb45ca4ed18d3e3b420b0c0f902c10e463a18783072243623ccc0cb0f313c9602f8f248c170b2c3055285889200dc033528390021ecc032800501ed38ee03c8e3a862b0c5418480c6a503163c6fb527f808e01d26a7c3ab1a9d49f66fb8776a4570eac3bb50d98b0e1d7a7f6c0e72225306e3568fec901b20343a84bdda45617345ee458180e605042c0817e97bb43645ee856f183549ee76a8e6302a63bf23efcf891e763ab43ef8f58a4f301fc04284b2a4eb020404285aca4bf0de4129837ea37f30f49214003819a000a30bc617043e09241978204a32b1c7c388837887bb169c2d683dd037e031a558d195156142a605b90a8a2bf06cc828511980aa049262dc18d0236068a5fed15f17fa316a11ac749237d089611a8224a16f065c7b6c5cd1a95096e88c825a9e6b1d1485b4f319ee23e2414c8eac9d4b021492f4ea18ec649d274cce991eda3a9414d8f349d333a6414b829d1d413a6674c82991e6149de1db8a08a4eb30f4432527384b6446404652719cb216ac937c4c90bbd48de0c6923690cb1444432526d85ae0b74349526b85ae0a32934cf3b1d5a0a747c452678376052283ec03d20f949960fa8290a4c706ec0808146a4c306f4828525f87fa00b2925c565249549760768134862f0c5c15f525b8aca264a92cc2e1052546d63959133232a22d419191b4a4af47f4046524d86f60ddc0e081488dd7184c3755195a32a15bc92647a58f4a0ce2112c3ad044946368c685ac8dbb0ba436e525589a610f2929c7371a1920ce1c283291065494624784ac906720cc1ba430d9dca0c34686524f831616a2926cadf15c615945744225844a463c926523fa47e2cca926c11d069145f61fd918ea2f345f48bc524b8ade2cd2924cf8d1e7e0a5c7ba524786f649160828722a4871d2485b52418d2e1b2c14651cd823a00b28e2ca370aca28d28c7c32b065a00b261ec32f187928e651c8a590ac62922375c6eb0d2530f6198802c937326e44da857317ad26e62b6856513712ff62dd8c3c93b72ff44ed4b0f961e463c8e28c1e936706342d649a7934e26ca844c7490a2a0cc4391504d8b6a22e2605c74920992f0604e84b0972b04841a74b8f8e420dda558cab115f12a5654a8b95174a158c5e04a95952a15a42b28b8e93b72ffc2e08c0a93a347344ed85c113a1155e8448556a47f0edc56640ff831616b207ec0fd01fe1c8a91ec0b90186079291dc33106ed)) (q (ReplayFast.packedGroup 6 0x3a8a465cd3f1a2a12c2199c02b00520cca447c2bd23020afa43ad15d1db121c625a84b1081a11ec69e486f8916173c2d3485f8ec62d9a04fc083010a027a40fc3ab044e0ada406c7250e522adc7ee8c328f3f037c70546279106356a2c0ca57026d15ee07681af026915de1ef906a876b034c0688dd883df07a40f7833886b31cc483c8ee482231bfc19c40918a42024439387250e5204444b68aa3153a15d454886710cce2a8419b8a9e82230ed408880910e4e1dcc39287710aee27144e6856f136a199c4e3916122820d644aa45778e4a04440ac85710ae62f842bb8465195115de3928727184e0ed408885e301221dcc3b8827704da3264108913b14b10ed608885e301221c9c392877105da0ed42bb85710ae62f846138c330cce30b4300857b14b20c3c5d283d911ce20e426c85010c520274825457b8422356c28088a50bd61b9a2bbc09102221c9c39289c5139a15bc4da8667138e0bb48b0911f12aa2304187883d07b226921dac7270e4a0c4c1da89c5139a45844aa43b58e4a15c42b9867117c104465a580910222264c3928b5502b20554048810d0aea1cac89988b5104e15dc0ee83b51a1a2e2a2bbc72717b2458404e8a34876b1dcc0d183b504ee3244644826104da09cc7fb8c9d1932329465692dd202d0ed66548cdf04ea09bc1318dc91ae21f2c6ca4359840e44ea088c0910e4e1c943388111138a27344e58667138e0cde30083b52265044608883370cce300a19bc0910e4a30243938c0122c2255c88f88c1107a0cdc176830f07b2269a19bc72718021c946049141040e02448b089570ee61dc489d43258ba2076c0a041118ce21c943338111021e1114393857b1252309c6198577185a249c35b88710e6618041928793066e18a444088750c750cde300873307ea3dec447850123820cdc6ad43258e4a1c9c613832506b115ee2a686670ce21c9c3b59133116a3f842bd8c21184a43242da845d0bf915ee97c86710cce45845a79133117a221c39587090ee218041da8a47086218ec35790c5185e1a4c278c2870fd90ed645e88871ef50ece843862882831dac27880c6822f0844791409183aa024408b806f2606024413b8725022e050404883b30e4e19d4137826304ea35c41da8ded0e4e1dcc3b887290a46300454b8211227628ea1dac03f0c6e37b42238df31b2a3724485805f03d20b140e780f70ffa420c63385bf19be127c6f780b100fa0fcc00b80ed01de34ac8378d50876702441d982771bd90ece048811702820544393870d0e4a1ca42918bd517c22a445ec9139041a189c19b82770cea098c13a86371b2a302c6e48adf058a1cc407b87510ffa200445b885f238215e42d780f107ea1e7a048c1510af6050408b83b50766160404881f100d61ecc42f87ad21561c9c392867504c209b4139880d0a462f849258578901b18dc6ce8d790c86203495c41f18896113470a4091822e15ec1d985810282054439387250122112c33a86490c8609b413986371b3a38746bc8dd11e0a256436a409182a215ec0a08117076a01ac3d9885f0f5a42ac26383b30b021c9c3b987250ee219d4324864304da09cc31b81f11b3a36442918bdf171615e417b85e3012107c63938725101a03dc12281f103d235e42918be11d2e2f62406c2d3058a37923fac1e90bcb0b1407b458182821534382870b0b0205a4481854b201517760eb908a8b030ed43b8930300a2015c2588d3f02a205a42c0844d00d61eb43d787b7217642ac633885d0bba347c92e864304e602b46c491e71ad9177632486370c8609cc2ee8d911e0a37922eec5bf119633ca2c0c6371afe33ac324864304e636947188dd925ba3c121d9c57b0282045c1da815107661c9c3928ded0cea18dc98186430c92014402b8dff1b2a337c6b88f05019640d21d9c10d0a9a15ec0a08117076a054439387250e52148c2258bd517c22a445c58bd900d64b943d6867515be44e485586370bba08341d980f70c9236522bdc117078e15ec6548cb10a4632640a087270e4a19d431b83b502a209841398c9d194a017c16281e901ee1ff44008c6710be16042238cb70bca16fc64445e5893e32cc03e83f30f2603b40b48c908b031c9c39286750c86330c65287730ee21ca45ef8bd517c22a445ec85790dc210e48b085e3196e024651a80910a0515ee1e38c990282045c39387250cea18dc654826104e6327465282c503d203dc3fe8c670b7e32240288cae878f09b465443b58e4e00bc0198041195e32c21acc20d1e45085e1288278822f148440f8033103e04342f284330b02050422281510e4e1ca403587af0f660f1c3fa885f0af6465c3a888b71182140441e8359153e2a845428117153a356c7ca8011042d0d66039810d0bca20342a384330b0211140a8881f00d61ecc42f857b232e075c3a888b5104e1ebc1e387ad21760ed460c80ed026e21bc1ac4c1988ba17ac69b486f835a49721acc32306b203b408a481f80e604342a685e5101a151c0bf8581028211140a88c9108ba0984136827301da32dc64e8c99194a035440f901d10be060494a81370af632b464a85dd1ac6106c650481f81aa07a416287270e52200440f823f06aa32b48358cc30dc23094550821106010ed6392872715de307c60c8c17173615e42ee886910de217c1da804121761ecc92e806b192120362f2854d00e6) (q (ReplayFast.packedGroup 6 0xf321abc3651cfa12642428e7f096e017c0808e7900f231dc26984cd09aa3a3c7448e910356167c33c91cb01f60d5a24cce151c8203445fd448583be3a142428e8306c638c2242c4cd020239e41b28e7d004e0a4c74484b700f231dc02f91cb01f619dc1ab859f09a63a3a1abc4b70909077e0ef84d503be04140818cc9198e0fe401481df0d32077c32981011cf20d9473e8029020604143f48499216a03ac74783571de63a221abce791fc6017c33b868f06ae39fa3f4ccc9198e1a6474784bf1d1215266d38e370a911a662a38da68933077c32981011cf206a41b28e7d00be01e4082810318ee00840dd8cc9198e126425b80c70d323a3c3f484b91d12151c1fc92ae8fd3077c0808e79035201e463b83651cfa017c3298499004206ec25b8dd5018d1a6625d8dd48ca700840dd80c9128a031c2658e8a83bf00840dd8e9103be03244a280c71d16132469e41df9d22077c6e78d3d00521fa2267c1030202130c2608e8f1d1240a495741df9d2206ec31b88b30e221d143a3814d0ca63a4401387791d1e077c26792ed0d321a8414641df804206ec06381df0bbd194e0808e7903520d9473e8c77004e194a459c6371d22040473c81a906ca39f4082810318ee009c6648cc70e461864329c2931cfe3c8c0818101005200840dd84c3097a3a3c74590ef205222ca1b2c365020a040c0138cc9198e0944326c64d0ca61c8a63bc2c118ee3a440138d331b8e34cc12c8e81058e3dda345c029004e41d4328868b0662490a63bcc771a65490e9218da6a4ef1a7c2e9431d863a1b5a699ce7d058a3a041688e85058234ca71bc4d10d1638da922c1b11c620d8c7425113888a17a425d8945258d328e02d85e9097625144268ca2999b00dc6664e11897a13047458e111d1142c625e82d521cd408e16e91129e8f05ac5e847c586aa408c96a41bba36a06ec3e28e8b018611247438ddb0c8642c474841bb8f8a3a2c0dd84bb03723a3a6dfc01f00e906ee3e28e8b128a06ec7338e7d034a38540d981b71c8239e4742807905a2121a4a2c0d3236906ee31b81bb1c8211943e280c3087a34fc6df41bb8c6e06940618945037610f469f83fb1d123a1c03e8f46928b399c73e82d1128906ee31b80c308c206ec8cbcddb1d0d06ee01b81ba9e8f00dc8db4a5786aa405a3e2d1b50f8a25160db8e848f8b1f140da8e768f8b030c05a89452162465c74884730f8925167338e7d06aa25143f190831cce39f41aa81a51e8e405c0688e7b04d23a020deca57234106ee8cb8e671cfa017c0d290b900f239e40dd81bd2489492e7218292a48b3a8c74251bd81a246d24a2c1b5036639dc4a28e789eef3ddc74251b59c2a39028cbc1b51bbd42c60dc81b71d1e1de47424f158a7e163a6f7c4c3097a13047478e8b1d12116c9794db388e61c6263bc2c918ed096612c8e829b4f135422145c581ca171263bc25d1d012fee74086c384e63a0a272ce910dc212f406a86370582031429484330d8639dc02e81ad17ba39f416f864d1cfe38fc43986c70cf21de47448e8f1b6614e42724bdd835a01741aa895121ce0bfc8788011048d2546006800f1e291b0e21b8dee8ae301ec0f68f0889cb09ec2b18e910a52151c2e68e770c6e168c73c85711d02069c6d385951d1a01ec16080b709ca3a2c803865d137205444a8457185820b6416d8e7d1d0a07b41aa8bdc89cb069c02e86e101aa1b0c27285711c752f7612390551de11b0e37090b08ac73a4405b84bd098613047458e8f1d1214e474685630c3236ba2b1c433204e1734803865d0d862f745fd8c770ac630c2449ce77035e3a3c0d38e790c6e14a40f68e8d236a3a1416d8e8105d23a443a280c5017a33246638437232e3c347448679112639ec0fb802d020e406a8dac2c1016e06b41aa82471002407409c8e2902a201d472051978c6e09ec05e8cc9198e19dc368861925ee224c94987231cf6463c66742cb8c6e3a34160804b00ae390473d8ddf01a6113496587ad21560b2c73f82df257239f2165ce7b0c6e0b2c1268e7ca30f040c92242cb83d60b2c07b51759992331c25c84bb1d123a3c0ff92aea2bb051c73b4c9b85860a5c64d92c4a29b151c747513b8dc20c02843ce8304a639ea135c26b1cf505a60b48e8292b325641225079897212f47448e910c864aba837c45d116541ae11f89592341412e0b591749b272b846c95035802208fa7fbc0d300d13f7614b830086cb0d947414f7786c23a0a791c07b1eed224e14b88929e1b168c8134ecf858a017c3e68beb03ce07b414a89111cfd09ae1358e8280db0004007806c9d4739dc6ef91bc9d2f094c7414e6784c23a0a718c855020239e40d490711d09385613b8e829bdf10ec6e7c5471a7b1de47474b0f88ae3ff24dccb0f137245342ba856f1385305e2b68573182d343659583b715892b1e59683b7158d14f629e85350e45151693b8a1883ff15042a281fe94b3256c52c45498a921c8a679c5111799327e42e84e281af034c06b92a4992b06d40a44c5180a24c0a613c3fd0851307e1db8ac281c7038c93f4c19876e2aea40bc055102d302e0908e74924723742b689229243236c2b6892097b3035420d4ab79e1a41b2551c0850106373a548cc9f0d29255e0a98ece925f24bc2dd893a926f1aa4733842324f124ae3c48cfe925324dc2d8892a924f02fc05e80850106) (ReplayFast.packedGroup 6 0x3a1417483df0c150d5e0dd92d6859b06ec322929704ae1b5c73f8e7b0cee09fa123c3fb161d07ce02d8fd703e639fc73d807b059a00d485c41df8d420afa09ac00100460064012864308ba3c02099c5a31ff102967338e7c81430f841e1400180020d5c70a8e41000218dc099835103be39dc0148cc9198e0d540528e851d0602840d781a702563a3c73c84d307be041c0848d631cfe251c85587ad090e4682052cc77014a000431b81df1cee04cc1aa8e85026a04cc1a881bb079904d616d82e11d0239fc8de8f22814b46d4099835103be39dc01381bb014a377c6f78e831d2241d473e83551d0a0ba47d740a5848e029405684b7000218dc0ef8e7718ee03ac01491a1088a10ec29483650269091e05681df1cee03ac3d690bb026a14a412390791d15091e01484b701d602b40ef8e770f5a42ec09a852908ba10ea0dece851b6a39fa09bd01d0f6601aa000c029026e10f42c08029026e10f4222844303be39dc010894500023a3c29c82471c82377c0de80ad035a3a147128e8108ae3a1c94287b710ba138c18ec6df0dc223c474842ff928a138a0dec029026e110c0008e8f0a72077c1238e411bbe251421e84450a5239dc07581bd0269091e01481370b8900064a28029026e10f40ef8e77035e12ec00084651c8100060148137087a1114221852903be39dc63b80eb048e04d46cd901d00024a32123c029026e10f40ef8498826f04cc1a881df1cee009c06282511cfa0d5474290711d0504ce0ef8e7718ee03ac0148133096e134c26684c71d1e3a2474581af00fa251417f85290a563a3409b8461087d04de09984d31d1e077c73b84b7035e131c745894518ee1334744807d00ba243c84186370c92091473e4133a36a0c7474082471d1600a4099843b0a2a14a421e81df1cee03ac0dd8cc9198e04dc29c8e8f035e04ec80e836d02a23a0c6ea85f707ca2f421b6d1bd0c6e077c73b8c771992331c9418e7d0c9a19440838e911cf2130c71d4137863a3a048de8029026610f431b843b0a2a40840ef8c770a96377c09b8365a03a4a0c1abc6491cf90c761238e8b005204cc21e843b004206ec1ab80e907ee408c8c08562848f00a4099843d0c6e10ec0ef8c77128a0d9474785391d1a3854720836d026e377c2268e810fc6407418e90830f6639f40338005048d0db6014813308760d9474785391d1a077c09b901d1bbe11343d9854886cb25140148133087a18dc21d85150a52077c73b8c7701d6332466381af09760bfc03c89511cf239f4083864c8267077c2228133203a1ecc70a8e4106ca39f418e8e8106da15268de91a0863b00840dd8cc9198e0d5c16c91f907ee384418e8e8a86cb38547208133203a1ecc3f19083088a31dc26783651d0202941ab4365888a31dc1b28068899f4a3c1b2c005047d04ce22281df1cee133c7428133014202b40d781a71d1e39e470a8107021239041b28e7d026e15242c0c45d1d1504de0ef8e7701d614a429c8ddf026d15261ab8e8118ee00a40dd8cc9198e110c31b83f9048a3a4440286e110ba139c2f185de86cb028417283648267077c73b80eb0265133e0ef8e7701d606b4099c13309333854720836d88c2377a1abc1df1cee017463b80eb00520db416c82db05ae39f47428e7f035a01ec1ab90e7128a3a2c22e843b087a14a431b8ee120aa3b8a1b6c021037647821b2c0210376031c0ef8e7701d600a46648cc7035e069c7478e791c2a16840838e410c9a110c21e85290a7211146ef858123410c7625c8e911d121944345831c86af4334878813b06da3b8a135c25108860d442948ef0849b0d5411f41df98ee03ac0148cc9198e040408181051cf201e40ef8357049a3a4416e82e71d0239f48de805f04d61a6474785491d123bcc25f909c84d7093436e8e90849b077c1268e8105ae0b6473f8e7d04d61ff41b28637128d0d960ef824d1d020b6473e805f06ae040473c807918ee09ac2679167128a3a2c062802908ba10f2135c1011cf2077c1268e8105ae39fc16c8e7d03da0d5c0628c7701d600a470d90a50506062433b86790b2a47ec744424d84d639f470a8e4100b6040473c81df05ca3a1416f8e7f237a03ac12684cf197109ae8de835703be03140808e7900f200a41b28e8f09861264720826b0c6e1716232843c84d746f4797826a89330d5c0808e7900f231dc0ef80c5020a040c0148cc9198e1214243c4452035121624391b70c6e00dc8cb436580520d9425e8e8b0a8e41ba1b2d1bd236a0d5c0808e7900f231dc0ef80c50052151c221843b0c6e1114243435783be03140808e79020a040c01481ab1d1e3324663836483bf040473c8105020600a46648cc706ae077c0d58e8f06cb151c80c844283bf00840dd8357018e37542428e910b8a3a0437084bd0192077c74283651cfa040473c80791d9e12647448357020239e403c810318ee00a431b92af087a14fc8148ddb08ba11947468e8f1d0e3a2c6518e40893306ec0ef8e850932050c1e64499890a3a44260847b004206ec1ab80c70192077c74283651cfa040473c810518ee00a422186370ca61f5c74744858376077c7428105020600a46648cc70d1e121439183cd02861262242c1bb03be121474246dd998e3324081810507f11a3e1ab81df1d0a04140818cc9198e0fe436e465380f206ac8618598893318646d3448586e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39e404081af1d1e230c74881471d161b846da8e7f058a46f40de87b50f423f74741826d1cf5035e09881471d1604d45fd8e671cfa0b1470a8e41000206ec0a7814906a205440de87ad215611fc11f82451cfe001431b8083255e05e40638e891d0e0b8c06b8e90837b04c40a38e8b1c2a39045fd91bd02d246847438445234904c60a38e8b1c2a39045fd8e671cfa46f40dd81bd1d0a36d473f81310c6e251c85587ad03da14fc746831d112107b670a8e411cce39f40a38e8b037606f47428db51cfe04c431b894721561eb40b48e87086601b473b81a7035e39e474780810a8214e406382cb112504c60de8e8500da051c7458e151c822fec7338e7d237a07b473b81af1d1e14e47468ddf089a46846ed813083db051c74581351cce39f45fd91bd1c2a390429f85471d1a3a3c22685e905fe216c27041bd80da06b40d881fe80db051c745813517f6399c73e82c51c2a39048de8001037607b473f806d1d0e00dc2248169236e1eb403e800f21563a2411f84cd06a236d474283551d06215473b406d83da39fc04181471d1604d45fd8e671cfa0b1470a8e41237a016c0dd83fb037a439c03e8e89099a36d40638e8505c60a0c31b84e500da0ace22288e8850701f474484cd1bb506f60f68e7f0106051c7458bfb037606f4141843d1b6a031c21d8e8505c61392141ce151c82016c5fd91bd1cce39f416284cd1d12134c7478e331032051c74584d51d221b8418183cf03da39fc0dd828314a63a12141c4d31d1e13543bc8e9083db051c745813517f6399c73e82c51c2a39048de805b00f607b47918e3f21ce18dc8bb906502d23a1c1fd81bd1a7e3be47448e910cf20a0a0dece151c822fec7338e7d028e3a2c83281691d0e111422a82fe82d300dc2248ff6828f0b342638e151c822fec7338e7d237a06ec0a382b31b6a39fc0de86371ff63a1c01b816910a241948788065025611fa0b4c45d098e06f431b843d07e205a47448e910376051c1598db51cfe19e409a8482837b05a47448e91098e06ec0a382b31b6a39fc33c8e671cfa07b45fd82c508d6251a0a3c1691d1201f4263813517f6399c73e82c5237a06ec16f8f23028e06f216fcbfb1cce39f416291bd02d23a2403e8e151c82016c09a91cb01f63a443d18819098e121422e81bb0c6e3fec21e835f1d0e0fc474680372172054416f4147826a2fec7338e7d058a385472091bd00b600040dd87cd0b3200141a883552172051c73b42b39d0a131c0dd81ad036239dc74785470be6177a0b4c2b30c6e117474881691d0a23a409a8bfb237a399c73e82c50a522f746e78e7682d3100c26381351c2a39045fd8e671cfa46f40dd8db51cfe11748378d3f0c6e126c4a385711d0e42ac01b87ad251e112c746853f25e639dc0d78e8e826b05a4745813506ce3a442608e890567117469f416986ca3a3c5fd8e671cfa0b148de8e151c8205a415983691d0a12f425c8e911d1202144614367837604d474884c11d12433c25b8bfb1cce39f416291bd1c2a39040b482b306d23a146da856308ba23a209ac3651d1e2fec7338e7d058a46f470a8e4102d20acc1b48e85026a230a1b2cbfb1cce39f416291bd1c2a39040b482b306d23a140dd84bb098612fc7458e911d120ba486742b3896e06ec6f78e9105663a3c25d84bf1d163a2422d90cf1a7e1b3438c42b39bde3a4482f85391d0e0acc745845b05cf190c70942b39c2a390401b80ad17f6399c73e84b908923fdc74487ad05664aba0b4c001037605a40a485471d1e12ec26182e71d150d860b4814882570d4400081bb02a204ac8ae435d82d60522173c2cd1d210b7e1648bd1079e0c0c358848284d73a0c92281af1ced035e22480d707e63fdc35887ad107e120a12cc7f90f69094e06380250879051e0a8814683ff453473b41f384b2094c746844d09a6016c0dd8cc9198e3a041ae84430a8e07fc73b8ddf0a921eb483290bb05be09ac73c808103e6031a16fc94505ca0b7c1738e851cfe3a440d6807b21610d761fd8e87006e100c74482531d1a1134269894500d2035c3708e9105ce0d92129c4611add07ce1b6854d000206ec7408e8303e6054433d8dde83e700040f9879d1ced07ce3d682531d0a42ec05c8cc9198e06b40f9835106ce0d7409c85290ab507ce06480b703e609448ba8dd484a702dc1298e7b019206ec1b08fd7193639fa1b6d087006a032403441fd83fa0dbc128431d8a9a00040a88ddf22123a0a17fc2c5237a00040dd906521e2468426781511bbe0d440a342b3858a46f402d863700da213425e86431d2104c67438037089a0c7406b8e890f6e21743da87a10f5a42ec226854d058a46f40dd84cd1a7e4abc6ed85291d0e444c74785471cee0da4742831d06060f3c09882ff056638a217fc0ad05fd04c601b87ad21561ebc22682c5237a016c17082e91cfe3a4403d847f097a213497081311f210da673b81ad1d450d963db885d0f5a20fc25c8ddb1d0e00dc06b83f323ce120c36f928b1d210d7e2258ffb1d0d0d5e3098634859b1b0c7408e8306d23a3407391bd0dd2132c1ab835f1cfe1eb486f83651cfa0b9c166436981ce1ba42658db286bf385472084cb00023324663854d06da46840348ddf005e00dc01a88551d0e39ec1b4835f08d218cc52d436d88963a1c3218dda86cb00040dd90ab08fe0d4442a8e7706aa) (ReplayFast.packedGroup 6 0x25fa581c5550ada2c0a57cc97d15d6158457c45cf8b9e16aa655c41f24a1329e137834e994703a42814c9b8706359a643c09d0d5a44020ffc22b03fd3216249927699071abc2684c7787920b6c8854c5987aa444489945d38da2174a177c05705dd315603c859f097e2182622c21b045200b2532c3b714c91f160d687c4986f3e747c186e11f45302663c856718652f161c78e508fe31c54386871b0e42492a3e4c7330fe10936168824c8e2f0e9c3e441a98d522f12001c1a9000505de3848716815b05dc0564bff836a3d1a1aec1b506b92fee35292d897d71d8495a4be381964b025ebc03125a52f560b392b2862f1a9c18b449988ea126242fc76110bd0f7628883dc86630cc49234bd18d3649025e0c72f22892e5600d8caa90cb1d8c4324317874e0c5a4dec79d13791876197861c961f23a480584b08fd71a4434b84d520c1060e0c187eb1f15294e0d392c893b31db425649c3a19a43c481a8180937f01740d6890e936f03346be47178e221c7c38b851492ef1aa42798423095925463c391268d171e14345447188ee11c4799494785da13643734945833612c20adc12f02b5230e2308ffc916713cc25648a99bd61d42451c24f21f51ece35b87330f6504b6096812910a5224e3938f269123158490f485b8c0218ea428c2f70d6e22a4864484f8852014425848099012321435e8c8690131acc35b8c82900b1aa4247842109651fe603b805b01963d0a3f8c6090d7a18f22eac5d5249d1fa62c684ff0b1d1f8e35990cb1db11f5e34b86910f7f0b8c36d47b391461b8a16fc6b705bd1e763ce87b18aba26fa3cec79d0ac215b45ea479d936a154c4db45578aae2f8c5eb89c30abe2ffa38cc05508511b7607281e486670ccc68b46d7a5a6032c6dc46cda26a356a361c8d321291a661728250870f0e1c660468f83ba162a345c3a5072a0d1c38a875e8cf7428c44046538d6e45aa1abc69d06ad194601e8419256e022a088c2110a022094088862a8c9b06ec38e8cf08c17160c72845c58b8620222d0cb550b662dd22c0c53b257901b6260806c8aef015487a84288ae3345c21d45638246047480a455b80a2296a2a7c6b318ad15260778da28a8312fc6e945159a2e10fa221c78708851396394918f24ae1c8a268c69f1e6d133e015828d05220b8c7b4449982ee038a243c3971729121628088251dba18aa235c6a51a35110e3b08d4287cb3b9481c90e282e71b2c0b94381874a4a24029838082b71d540ad87a9117d0f0e1d5822725b50da67f883690ada15cc5ff4379a5fa4c021b7c76d0eea0fba1b4cff106d231121b6c4f309690da67f8856718110d9e77d8ed302a639821b2cc370b7631521b0d1d118b10c7618e89e7139a153c4ec435fa4f60d7c75e81591c910d7e0ab81551c890c7618e8ea913850c762b2908485ff1c4c390837885eb0b241be42e9a26e19d214cc07705860a645f542df8c024a82166c7b106710b2e394922a85071ac4371426ba2460f220ffc6ab0c6907ce206847b04e107b63018f4e837b07142ef41bb89261da20bcc6ad1781051e25d81b1109904d61748e2082570ea442740d792ee0edc4c740ad808e329a053c4bb019e167c0c487f1216a03ec3df8481000e022a052c3a5070101b61f98dc280231b4c36d84d10d2d00362469276800302947418001058a09cc740400181ae01b40648e151c8200040088dd520f212ec25e800d1d1e3a4473e853906d23a0c2bb8e84802300041a880111cfa051c25d8e8f015a035c73b806d0192385472090791fbe14e46ef401180da3754006ce151c8212ec25e8e8f1d2219440f94001814a000474183df1c2a39040dd81351cf607a403680c9016e000400887ad215608fc1a880a70d863a0464d8e7f01ee035c73b800d1ac63c940d38e78814f04d473d81e900221eb4855823f1d06000403680c91c2a390402d812b109a0f7c0534011826a39ec0f48e151c8200d400080d71cee01b406480b900ca01a46ef8e831baa03940b48e811d0e00443c88ddb0a5218dc7848d5712a104d61368e82814f01ec03c800f1cfe39e47e3823e802301b406b8e771baa06bc7478e151c8211242268e8720be3a32006c0d71cee01b40648e151c8201ec03c80a71cfe39e47e38fde800301b40648e151c82016c06b8e771d0a06b400090e721e2433442687ad017204d4743800d1cfa0d542cc824d0c6e0044770852902f1003606b8e771d0a06b470a8e4100b601b40648001109a1eb409a81bd1d0d000674280d71cee000403d807d001e39fc744800d1cf607d439b8e87026a1eb4855824d1d2e39f209ac06d1c2a39040b48dd4801b01f4744800d01ae39dc74281ad00da032470a8e411baa399c73e8355202e0da409a88011d0e40742368ee10a5223a20dec06d01724a620a3cdd500d904d601b8169089246dc3d6800f215608fa06bc06d01ca035c29f8e8d1c2a39040368135089a375209ac0d70a8e3a3c29f8e8d1c2a390474081351cfa01b406482ff10b6051c74584bb0bd213820a3c0e700d904d6000879d1d0504c62ac8565172d035e00081bb06c101b603680d709a609ac74740d780da051c7458e671cfa2fec70a8e410376035c73b81ad034e06bc7428e791d1e36d404088c31cfe3a44370813102a204ac6ef85bd0bde0bd2098cbfb1cce39f403680d71cee06b474281bb034e)) (q (ReplayFast.packedGroup 6 0x14ca20dc74d19fe07743d8841b15921ec420d872b0e9e230441e8b2f1d9e28a2227c10b0cce1d3467f91790e561d3c45b88970a02113c1e78c57161a41d490a854f1db647b414b8a0c98af315c722cb510b662dc262bcbd917632d34562c5b316d9113e395874f118220f420d8ac9165e20b47678a228217199c3a68cff0216113c0f08ac50e562286450841b15ea2ec4589441ba07622dc44b872b213e1acc90a8d0d0a8a315c17c91ed05ee106a450d03b116e1cac74288a116a22ec6722908e958b07842b48abd148b1cac5628ba1148a42bc7674ac58d6648d4591444f8216199c3a68cff090e077481d88b70a02113c5628ac91db62c165828a0c889f40ec460883d117a212c45b8e8511422d4420a844f17622cba742cd0d213e2de2450c5011db62d22243c5690aea264a085c10b075a470c0908487065a39d421b91fe8217042c1c988ff086e408a085c6670e9a164c4dc874519fe1ca48bd90870ec6175428888a11d5216d4085832d086e463c8ff809903ca039474c85451191042e3b183ad22f61ca4391861b0ac60d34742810b23fd427628184aea1270eb41b15089845a01541a7508795da2944398874f116e2304280883d181a304476d8f95164530366068b6c96c31d344bf921715712d268318b22960b469c56845af96c22d242d78b4a95db2c145764bd98e621d3c45e87a7116e225c8f686030d6648545ec92e2a10b1acc45288cd253e1b925d8d2190dc22ec2737c12f259a39ba83dcc05025e272283cc6b3235941d658485b315e141c6087860ca0df27ac8d789ac8c1b209c0978e6f06b607a416880f70ffa1e4c306850b0e05418e3598bb0a0c329f48d78a8ca0ab31fc63e90398d7a2ec25f3cbe7180e15b44eb5035a06a15942b9897c95f740e457d8aeea07315942ac8aea954f15942a98aa69f3726141db89ac9cbb3bdc0ab8e5c987f0b147904c35986a30fa753cf9d1f363e8478b80a71d4d2bee2a98afaa0371cb480d5035930615b4577436586ca16e48595031973e15b44d74c17a27e2a7a4f0cb0b0aca2bca351cc1713c104ae35187270255408e814822d043a408a586cb0d0b662bd2814c3ad08fa0d3c091918ea0470eb4714918f0691406e397873115fd405e18990158456374a806c1bf0bbd402e39491c3075a1c6c2354ff1878a34347cf4feb94d226145788fdf82264412746cfdb1d1a44327eec5750ad22712528d1cf14a13f1e3c58fe89f5f08bc96d4f9196a616c45b44c1da5f630742b989ca9e473c8c6154f838462087c0164f778b6a4afa7a3c3ad1a353c267148c9a974f1c9c3b08613211104c60988ba70aa62e6a27ec4fd09de031a781d03101f9274e78489d3180131ae5ce85b1176927864f08565138918b686e862c955f2abc2d98a9e98a73c0c6354c3f987e314a7a1c16106e9175628885d48407080c34a4f3786c60dea793c0b5238d0d8e1948363029203e41a44f258126031a2adc4ad0ab612c25b0c5b10b662d824b5c56d0ad225aa791c5b118c12efe5d185b3177d3c262b085531389042e0c6810a9e0716cc6104f018652029477880f906f50cc6198924c9de347fc9444c2789f2374c0bc8f3300ae309a289c513240935f66be8fb297b32f643714e77876e31626a5c2071ba933fe59a8b4496771a9467f4b359cee2cec2d98b349143352c28888a107a139de0ee8e769dc7209488e48618b62218273bcabb166a3b8c73b48a18b26498c45084371a7d3b8e59090f90ada3b8a571c1dd15c52236359888c9dc7075c4c84ee195be15b44bd4edd844e37ba767c2f724313af636786d1018d306660c8b209d53390c1484d87860e361a751c1b502993a5e8af81a2928f251c7994e919dca3a3e1038e889d1b23041038e8b907a3a268758dd29d0f47ac53e4e41875e3902742d26322e139f62838e7c855f0c641574e83840e37aa740c2690ded39fe78186e29cfb180439c92089cf709ec1768ec69cf3081c5fc4e778b662cea733c1d5137139261d492a29c8b081c2434e418d5a027415e488d8f4e223437240dba4da036c18f484f909e40b271fc8a52359125e6d18497005938de10e91ff0c3e369a718c69f1fd62f3214dc6a10eed022601d829b03d602248a4907a9c53048c8e64e25804e457a710c0f90291386e8c381489c2b1824908415b8ac2056a495c6a51255384635891ac9be342ac3d6928e9bdf09cc6e94ddf8e5a377a6f5c3131ba5377e35888a89bab0bb46e9c3af013a1ab415f4dcfa5223bf26e3c6010a0e1ce420a83b28e7f1cfc3af4dc38c0218a46aa8f7a9b73134438e8bcc9b6710342934cc180aa46ca170c2e10fe10f3606283cc82bf4394068815e8d6b1ad426d86e2949748045258553147d2aae0148c9b198a4b6a040c08121252a965528cc115550da605d83c8846b08d48df431d86d20c726d3c7630e46368e28c8517005935f67dd86e11f11359e356836c89cf12f437084e69ac706e42fe45d38ba61f5a33fc751116e225c45482970cfd355e39686b1223e350c8a088a9117a106c3d380d50dc5350e3968df09a7b115469f495792ae3972699cc7118e91fe60a987f897cf154c5f3410b8a32042a664c08320c52c1e03c8b06998f02d406185029983170455347cfa0921f3c8bf4b03a4aa403251bc5690aca28da57cc5110a95173e24a85ce92ff2be4581898d0aa6) (q (ReplayFast.packedGroup 6 0xda61b489fd242e29aa1b4d16114110d6e3aa88b7112e201c04e85b3047a29a458481131b66359a11ed1ed0c061a0c43a423b8e5e00fc53381190cda2bc208cc755116e225c8f6860310ea4584103840d0c0a283201fc03f02322b4c338906313ad0466569803f02320054338866d1fb622f43d3823b1896311c70d8a4c84773f6c45e87a7116e225c39891ed0c0621d4103840d0c0a2d7c5ad8e11143d056e6038c031c22350c6ef815b1475046601f8fdb116e209408c91df14e5046601f8fdb116e225c4128a971dca04643368c008233081c398860310ea45842068605147500fe569803f002a0464338866d133a266c3048fdb117a1e9c45b88970e6247b443a840d0c1a2684708894e83db271c4e58e111a86377c4aa815b84f60bb442241198ce2046401f84450cda00540f6815b16ed07b6569801502ba41540adc73110ea14940ad411995a600fc00a84450ce219b47ed88bd0f4e08ec08c81ec84770eac50e8b531c222d3a0f6cb4f0e6205747a58c25064247b4103834d021a056a08cc3351fb622d441387310e0214349568119121230848f6836910e904660ae8c250e6204bc7ed88b5104e1c041ad823b255a142c28688b7112e47b443a87e10086056c3cd8795023100fe569803f0a0e19c411e86670cda202c7ed88bd0f4e07b414184d9129507b64b981ed13d1252e7ed88bd0f4e22dc44b86091c223b247a7847b02f2252a405c9f3231625d211ec671007e2b4c3338fdb116e20948ef844514fe057453d403f8cce2b4c7ed88bd110e1cc42228671007e271c70a89ca807f3f6c45a88270e622b740ae8909007e2a7a0aec12f1fb622fc3d488bd0f4e221c3988609047a38446a186b1050618f411d91571016056c0ae906500663fda56ec12f24a62a82569d1730e9e22dc2808b2d17162b445678edb15ae196c56991730e9e22f44438ad919f219a456e4b8b8e9a45cc3a788b7165a163c2808b8b002a0e8c32d8b35171a22445cb8edb17512e364d28edb13592e2e8b9874f116e2cb445e88870a022e2c5c68b9717563b6c3048ba90cd22eba5c5d1730e9e22d443588bd110e2e2c4d289af1aaf141c1a9c6091e9618fc1a99024971745cc3a788b5165a21ac45e8887025e2e2c8128b9f19f22e8a5c5c669025e1d3c45a886b204a2e745cf8b8b0c061af48a24b2d8cce19c43368b2d1662355c5954845844e21125d7d211175d2246751889092bb1ca47a346bf92ba1d3a31dc6090d7e18ea11ec6090d8208f2780c2b515cd3b3e20686049d1b1adc8d64e858e9e22f43d3907894071e9c4438aa91c22280a526ca4d1c22312a73dc8b51fc2418455a4e1b9a8639ec6ef403f916e209445a8ee5007e40da6f1c2b7057e3f5c9554a079d2229f24b7c97519f225ba501ca0319f2281a6a7c3c503090ad63048d430d62377c13d863d05da0ad411c92aa96272c545888b1319f22bf268ec7630d712aae1d68aaa89cf03542734bdd89f247da38bc7850e2d04b602e812c8b3b017c2ce479980621e6214cc0cd053121b639e886c8b9706ac2e5454982b2152251cc2d117b9029e0d580a6864b15f419246eb8d421baa2b7c56f147133e639c8e14844b08948144c57802a198432d8c5706461d5445b8cf916e63a345ce8f0b135933e61918755116e3a3462ecba11e1626c262bc755116e225c2808a7d127e28da5cad16114512dce3aa895d916e225c280893f8c063b64407ce6d0d071034306c2070c09043e58991611429003e31b800f118220f445a8fe1116e204c087860d007e41bc4f6403f807e209c19192ad20e1183668e893e821f3e54625400f92ba293401f88b5104e0c8c95688b7112e043c097860d06b6003c4078f051fe60862302ce410d0609c2208c4110c0a18a2559cf95150d28fe8818a7c946f29a45599063151515be8e28a370ade28fa522d2a702960cb467c4935926a154c2b68994926b264c2b08b46924b1ab404a9080802b005448fc2271bde24761138d4f0656237a450c2bf11420af246fce411ba622861838292911b44cc44688bc802b196c33080148c37109402cc09900b1106e59183b715790f266868de2802b0f2400a81d702150f2600a861b0e8e0ca4127838306ee0dec0e0841b074a0d8c0ee83c9124a16cc49e441b8c360ca43a38383049e0ddc1bd81c12126199c20d461b802a186c4508b530b6607745b948a197ce2b2c3ced0f916611c0e30190f30a361c0a30dc0150e561d345a98b7b086633fc9738b8486d3010c306410b96e616cc5a9401582160e1400a434b817a0da200ac10b06521d1c1c1824f06ee0dec0e083b10cce1ca41a583a525120e041b18b9524ca186c84f8f650f6249841e48085126a165c00a461ba512081c19487470706093c1bb837b03820e941b1872b07620f2430d857511be476c46d461b923e476c48e43c98e8e0e0c12784371e010d2e19487470706093c1bb837b03820ec4394826b0836386c93381490e3a17fc30d80f91d520f241a5879d018a081c81d909f1eca22dc2da85010b523f8c31580150b2e317220dc3290e8e0e0c127837706f60704135915919ae0f2420d80bd089d1ec63b18e5b0a224812227c3290e8e0e0c127837b0e52050c6c591fe88370e0c1a5927f04f1042e333874d19fe042c20d81d50e5622842ae8569148a2baa20dc10b0cce106c22745338ef2) (ReplayFast.packedGroup 6 0x1d3c45a8fe1117a1e9c45b8897104a084c10780b108f62cc47648219958e427a109ca2f1746246c5428b9f242a427c8b783bb05f20c8c19c87cf050612ec83341ed8e621d3c45b882503da2c8a107c5b1150e477c4d441ed8b6607b4544420b8e9a0e8c10480f104561aac32d83af0cda378c17692151661082633480f083db477c4d540f1841203c41058b2b041e00540f6420f8e621d3c45b8825146e477c83189ec8417082410590630f39082e1048bd91661082610483c91655082607887310e9e22dc2808edb0ce22cd20f6d06320a9057e7ed88b50e62057a01fc3a30ce200fa0afc3230e0503c60788015164640e45a7412d9d9e3b6208cc42d231d03c6398874f116e2304412883d01e23b0c08c4017a23a005a08ccb9d145e447454240f18e621d3c460883d116e2094096811902bd005e02187e10c061cc41919037041a3d3c95683f501e2005c3cd91770a1e166c91087bb059e455a0afce91153904b6398874f116e225c280893f1739046639886be807f0c4c3538de2801f00fc08c800f075a005458b901b0e5204b450a9121161a1d8c2358b61163904b61138dd305da0c4c58e86b71151046601f80152036003c3a788b51fc204640af803f0232005480d800f0e9e22d44358fe10412082c0f689f10cd204b20f6d01b03da1d3a105cadb204908265d08c290cd208220afcc4d175a19a40af42099ef230ba08cc03f002a003c5a881190416406c3a78b5d03db22d4435812f20490466007803f002a04645978671203604a63a788c1107a28a47ca8b84823300fc00a800f023207b40948c4d17ca08246244129801e00fc00a811903da04a4105c9bb13e227ac104c41510d104a601f81190e9a163c097812883db406c3a788b510d6209c45e8887184627246028c2920f6216c2998e6e8233003c01f801520361d3c59788b51fc219c408c8c4d02bf3de46274119801e00fc00a901b0e9e2cbc33888b51fc204644f8812d9ef227da08cc03f025e0464094c2271c82374c42282731df904663a6858d0d5a0274087c46d06d900fe0078ac9001e29f401f810f0e9a0e8c39883230e9e22dc460882518ba20f408c86690252477c4fb8f9512c104a63a6858f1392224460241198cda043e0078a7d007e043c53e87310e9e22dc4128b951846477c4f5403f801e29f401f8af51312044c51f403f801e1d54460883d116e29f41918c5d1d1e23ba007cad3007e003c08c801520361d3c45e87a7025204b4334824320361d3c45e87a70c1a057c58c921d1425057e3048368825b04a40f681188253046400a901b0e9e22d443588bd110e22dc280800f0e9a00fc2c7812d047a2cd40948edb15fa2c44283852f0b6a254483a4129a0361d3c45a886b117a221c45b850112fa23cc47a8aeb15e22bcc50691ed0c0610445e0821304161b0431f823f0ffa1e4c28681290a6104b680d8b3516264b9c11d4119801e1d3401f8ad307461d5445e87a70232196c334901b04760864306824302be29ac4c5812d22a9057e3aa88bd110e33e47428a12825b141c3aa88bf0f5222d443588bd110e22dc4038a6b131623dc58c8a170226182431d8bc10412083c0af85270d824094207812c84872b945058e1115cd086632d901b0cd218943aa88bd110e08ac355821916020ad457f42198eaa22f4443901b06a61d342c78f3b052a08641d78de2843309d412e8e631eb200d40f482190fe642ac1218f7d0c121b045e043539e022b9211dcadf15d62bcc85f8af68233003c08c815b0eaa22dc4128501007e057659a8edb1fd5056e5338af122c2283208cc755116e225c280874d007e163c1d1800f166a046476d8a69130a2bf40898f0b0e5e42f476a86ff040e15dc302411995d6299c578872f0231003e569815b02ba003c00a823b20c62d7a11dcfdb116a21ac45e88870476418c5c0423b8a0e1cc41a941ed923a08bc6f7400f8e9a00fc2c78ad3001e196c0ae815b03da08ec3a683a31fb639ec7ed88bd110e25bc4488a0284773f6c45b8825206e477c28e9063101507b6569800f1fb6230441e822b1d11003e3a6803f15a605740ad8fdb116e20943988675166a4b9c0f68a371dca003c81b41ed82ba00fc3a68c570ce90576334815d002a056c7ed88b510d622f44438731007e2cd49738b771aae2d620aec15b0e621d3401f858f074619a467f92e71fe1056e5698fdb118220f445e87a70e9a00fc2c7823b002a1a0c0ad81ed025e2244136827704e6098433a87f702ba207c6158f951485207e30490c5178105765ed815d17bd1fde19a82950d56207c13d87f7108b052c0a6802701820a4a3fbcee91dea3bbc72681e9058a38b406887f30fee42ac40e80f71a860c02341c6690476005401f8b35169a2d3c5a3860306d31af45e0423d844e37aa11dc03f0e9a0e8c11d8b490e9a163c4e58891180d08ee01f86690e9a0e8c11d8fdb116e225c398823d06b728748b08a7084771d342c789c51122300201fc67115a608ec00a803f06b60da2306cb0115fe38445074369a0361d3c45e87a714120da490b8b1886d33844565435b847619c400a901b0e9e22dc44b803f044e19b4720823d04f62c548bf8b10847700fc55f872f007e08ec4b3835b0cda26121adc755116e225c11e9161129908ee336823b0a0e1cbc3388ad30eaa230441e803f06b60da458a8f951421)))) (q (q (ReplayFast.packedGroup 6 0xd0c11283a50e5219cc3a5841f0f2e14bc64580091a2d207e7cb8fd11d763f544558f808f2f0fbc3cb876508111a5e30f86968f2f0dbc0ce84b28d2f1a4434b82e30f2d1fde15b88ff198a10b41124737a31a16a22b3c9f5185a159c6394699981227ea1cac269056d0c666348c32856f0894232822507263ad4339928911fe0cac39083a5069e0c6413c86670d323f5c128836f056e048c06080c50326067408c858d063a177c74c85a914a10c66112839311fe0c2c18c90290856072406343818cce08921a3ca55148d096e7058075008e0d3a112c393044a0e9480f8ca6844b0774112839325120d1c1348765074a096a1a3c92b044a4a6c11283950e920ca41c0872914b61cdc1a347bb8d3e1a0a1a3c22506520e543a483930e52345c811422583ba0e4c112871b074a0d1c3b2826904b50f362c9868e844b23fc1c983cd044a0e941178604879b24ac1d283930f760d24091811d068e1fdc47f83950e52203c3c2874107de296c0e481d9033a0f346628ee7095d203e39486750a26408a3ddc8ff07260e5481187bb0f0a394439084030a72169c2d747f784d21fda405c9571ded1fde1c9839511fe40a4185831908060f742d747bb886e19d239bc07f010a02cc05f909c8d7f192413c46939df63e741aa8f568d1f26e445846419f9611247df453d8c8214f2345c7610c3218fe79a8513005918ee69f8ef919c115c64a98559949215ac4b245578f3e18fa1cac395203e0e4c1ca83a5069e07543cf43958d1e155c1ca83a50f0a358434586bf04d218ec1f745578e6e155c1c981dd0ab218cc21089372051100620080290056133c34945598e6e0e4c1d29089195d0816394811d02460d042b88559018a0a3c10247378e6e0e4c35483a5045e34ba3d4c4c70a051cde0ee81d5137a155c33a83930b2e33fc39b8e1e8aaf155c347c1d50d1d155e3c481d503ba155c4588b3a8f3b3c1407b82c51f311e6e4eb909f13a91e5e706869720ba0dba2cbc24f0b2d1cfe47484ae8e6f131c86946c197ee2fd235fc7850e7d1a9e7ac81571dd51a563508bf88d273a943b4425984b238b2341c0110d2519fe171828c8cbf1a4c34a80850b8518fe80f834e8c7714bc220460d9f423bfc1aa8f5a8c0b1aa42108d2e8b37131c6514597874a0ca43a3837707820ca43a38f368acb191c2accd1703f215c2299c0330062000212dc25b07dd14c60f492dd0bc90d868e88c430b820d82297c0c511390f361e685028a1f31d42d98c2e8a1b1d8c449450b8f0e254427c8bfb1ac6435a27fca210b622872207c501112e3b648dc922087eb2d8c2d88b4c87931cac359867e877713e4906895086db374c72082d724950da688b8f77229d0d4e247818d0059084e6e98ec71e6605e40fa8737246e43da094c2130ae615b45cd400f8252003c0f6c1ed1579005e1039138801f005c00781d71c89005e094801706a61cc43a888b51fc246bc08540178cd2005a090c08300fe0af200bc017075a003c09081d706d22b143988751116a22dc2808e6d040e0d341908702802f003c0eb815106d216cc5b68731245e005a1b4c00f03ae0d4c4168b4a86a704a4167cb230b662ca215ac603101e43ca152cbb3173108ee7f3820721e610343a8823b116d0a0e3f092210f760b3c3cb4243954e2a5c2ac8a9a802f005c0afca710b6629da00bc73123da21d40218751116e225c3f08603116a209c4128323206e08347a7815f255a005c285850d054908ee44b860483c7078c37b41a9816602f418f415b86424762094c1d7001f003c094815b225a26220adc129047639dc4d84129801e090c094815b130a25f42b4897b206a1d344bf85b113023db427981950351056e0948243001e48c44be4129801e15b42ba82430e9a2b444bf90351dc204a40ad865915e5056e89988b51fc222dc44b86bd222e453c7f2847b0b2e02c488741298486003c81a9133116a3f8445b88970a021cac2a68af10c0643cc736820702b63b3c094878709fe17f42da8015229e2bca0add133116e14045788e6d040e1cac879840d0c06225c302815a848708ec0078243132615a433689908487003c11d87310ea222dc28082430a3e3b644cd4243932608ee73b823a847b1d44460883d1d8508ee007856d1645086633689bc842726942b289aa841f197c5a7420992da15944b8415d8d521084928403f9e663a940bc400f801e00fc56440f1928e374a01fc00f01e200fc0ae4129960a2bda01fc91f007d03c6007803f01e22af42d883ad0e52461423540f1801e03c409481ed8b662b0a094c97d15de106c69c403f801e00fc094815d95721d5445e87a7159641e450441298cd2003c01f8755116e1404338882502ba056a01fc74d0746003c1d78755116e225c01f812904561aac32d866d1bc60bb490a8b191c82182435e91a28253003c3aa88b7104a2dcc7f5403f862619a401f8671184d00fe33483af007e41d2078cad50b662b4201fc6030e9a00fc7bf400f83da003c07882090e6204a2104c20903da089c398874f04173a2c460420983da003c398874f118220f445b8825140d03c600780f11c8a0eb4394846b078a24cc12041ed801e2cba078c731001e1d3c45b882514fa267c8ef8b50807f081c330803e801f43e439882090e9e003c00a8b31043222f444387311c29003e10480f1001e082c0f6865b0e62) (ReplayFast.packedGroup 6 0xe920f1c17303c5096e69f839300560e02011c3ad0045085e310808c82b749b418f414b8fee00b205aca5b08521c443fb40a3a20e12ca046c5c30d0a020c32f4023814a10bc394802320161e1c1e280a30d4a11ac73892e9011a408c33783fd0a1619c42c740a3804619c4052842f0e52008c221800f1c9648fc1e2900b0f0e1a942358e7109f24ba404681852046122402286ee8047159405283c50812003c36980230ce610aa011c42f0146408c73a810d0046394c0eb80b30812029400783c50aca096c0a5866b1c9602d437680bd0166008c10b82071d6e19e42fb8698829748fc1e283b081470294204800f014619cc91f83c50aca0ec2051c42f0c0a1e0c051851702960d2438a848f0ebe17bc2d3414b8146145c24781930b5902d6283815b0c89028e21781d7085e1814725866b005202941e28565029602d41a783491d2e081c38d8321008a43b412b8645094611046b580c320a2202c3418f17014618342cf89cf13ba277c73e89c0816b02941e2842f0c0a392c3c185570aca19ac05a810d08fa081c28381850e5235ac68b92cf0eae17f205ac42f0c0a392c3c185570052052c335802b0aca102405283c506421c541a1875f0dda02d482881db042e03142f08645033a17dc2cb83fd0bb1191620d8d0d158e1eec6e38c188bb3176477b8f1701e63a9a302c56508121b4c052800f078a10aa204c42f0ec2102434f90ec8a0f106c6868c19082a141a204c6050aca10bc32286d10e961d843948ae108122112322c42f0c8a1b4674e90228cf3238446e903f11b5191621786450c0a11f41168349023a00943b0822f101d18162b2871f124e408c00f86790aca1c7c4939023003e10bc3028beb051918162b2871f124e408c302842f0aca1c7c49390230c8a19d233cc2270519191620f869f092222ca2b2c64506920474448847d1aa608b410e86650e52199c13789bd0b1e22c42b24645885e029433281d70c8a408c74e887e8c8b224405286650cce0f144de858f0c8a3da400786788c8b199444886670b1e26f4196814b014a0f143228dcf0da2003c36c923f131a096c34c46d1804a10bc36786d10fd9224632180a5085e392c21b9023154621fe00789188c5b031487e455597462e9486a8b9e885f029443f83fb0aaa1a94052842f0ce23da4007862d0cd219bc67f8661078a1ca48f988911126105470186f124a23052449d1f5186122467e0841516a918b6052866f247e3da40074555885e3da42aa862d014a0f147d1823590b616cc6998c710469216e86290c68c5b02942178f69001e48fc3398c190cd634342aa841b080a105431646ed844e237a316c41b1a1a2b1c79688811fc221e42d985af183e0da45de45558cb602942178f69001e0f14332866719fe48fc42d83fb086e09c48458589099e47cc3208fbf082a30c2283c41b0f76035c2aa8506885f02941e2885b011a1dfc81183fb108a10bc3528e570dda12b2217c0a5001e10141e286d3085e10dc332923f0c5921fe811877f981645ea316c62d0efd21ae117835690b702142019022908b1a7c93c8271104f408c40fc61f0fef133c3fb462d8b4e16b426b900c8a0f343420d8ac70f76141c300862d0a4d1a3605b80b90db51a1636985c30d1a1a1405e88268703187c1c047bba3622c923cdcbed260a2fca3cbc6b318651dfe2c4908b0bae2ff47e646b9801e20245e790e3163519fe34f87690cfe1a421d8c6d307611a6672e8f9e8d2f13cc34f84b4816b030405a82168d07262c4c3903f130919e691f8f9e8c833f147ba86791f9d165e81384ae8acf1d8435c442ba47e0ec64048fa2874b190473443958cde164a146d18f099e0a321c9c43d1df234fc062820287031a6c5e88690856f030405a831e842f0c7c10b42918f1a1ae2146c71f0fee463a11ac6b718dd089643f86ff0c5502960ea80a482330a3434140a583ba0894338822507260e9411a83490ce60adc11380a511fe08b48c7871f043a046452282910762244433387f7063a1634137835f0f2e1a642d989cc85230e4c11a80a5023208941d28349056e089c47f822d231e0874333826906de07241c082910da610ac12b82ea8703124434b4119874a0e4c11a8349056e23fc1168119044908d61128671044a0e043398235063a16341c98597023a0adc1178227043a0e5448885670da61dfc1d88207079e01fc04280bf037a3acc134881f126224bc1b0903f12591dfe15b8381023a08d41c98597044a0e541e083bf1de210ae20f90ef255e10ac79284ae8d331cac3a788b51fc21e5c3bf879a8acf089c10e8911077e08b44358227043a24441df87ba872b0e4c12b8f42846b089415b821d0cce08bc4488235085a188a11ac891056e2114112821d045a0e04333885b076219cc1a1822f040e1ca411a839511261a642b3894912861ccc8ed4893983a0de481f86a2872b089410e822d0cce216c3398343045e081c1c9839491230adc4228225043a08b41c0811d077e199c42d822712220d0c394886b10eb249c11a43e38a7e478a1cac3b1074a1ca44328235124e0f8c1ca8c152326427c608486b8d3e209a42dc7610da609a4004484587021d2415b8343072620b612b8376904f187c32f81f90db51fde24887688f2f279c4f290d513c50e5649d89391d8224f21c0c2250ce20e4c3fb82b711fe08747148381072a)) (q (ReplayFast.packedGroup 6 0x198405a414b99ae0dda05ac0e1002a008c05a814b0e921a9419480a50f0e13e423e895d03833a04827882c8297008c05a8749002a1a9419480e10e9a0294394838519360eb408e847d22f6486c33881c11cae1bcc0a541c184de0f320a5cee70ab502d600a874d016a052c0eb8934829719c484540b5802a1a94011832901c21d34052834d0296163c05a878709f2358c63b8c9b023a11f412b8832816b0d3405a8023065203840528c9b08fa048c8bd821d065211f4103872b0e9e22d47f088b7112e0d3c6298c0d1b460da45bc414b8ce200520a1c865081602c205ac3630046038405a812984ae050a046c08d025102d61a68363045a00543b08023065203843a687290ce202d42c7825909f240b42854143845a08743b08329014a1ca43a4887506f60ddc30f8143069647fa094c5c30295023605d834b124e05248ca401580460ca40708729011a1d1c127912b002a1d8430c8723070a150c198408d8046029407081c1069a24d404683290e5211f410e812907263f744909023085a2fa21c9c729014a008c19481c1011a0d34070893508fa08741038129072645047914393804607041a6832901c211f410389350e921d341bc8923204610b433a4379a07e4a746ac412990ca102c1e880b10b6a3074094895b10a20de2046c02301c202321b1c0230652038423e434d870a008a0e0c023065203840528385075a11f41a68747049e44ac00a837703820d8c3b0834b089d0d36011832901c211f41038397011a0d341fa408d865211f410e8c9b0246047412c869f1d3a02341c94397814a008c64d832901c211f410e8123072e0e9481d88b7117a22d444b87a71fc22cac5bb83ab128231fc6d1836887571adc8d68a24874b008c19480e108fa087464d8123023a0e141d287130e2249d41c943a5865202943948e3701760d2c72d814924bd0e5e1038397069f0d3c3a791ed116e14046ad8b7e872f0874103872b0e9e22dc280862b0bfe249c1c9c7f71e110d361a6834f8df23dfa1a6c74f23da22dc2808d5b18be16c461443439d7a36ba196c6010c790cae26b87d68633136481642cb8dc613642074259875a02943bf8826830b1cb439889e081c30e0c0114059a3264792011c0a501c201640c280230732096491f40e18046061405283c500b21a94070895c84b3003c3b0869b12b906160528023073206140078b75014a008c1cc8185001e16cc5aa4227933215b45a5418584b201641898227013a0612146cc1f1651096602c867100b20816330869b04b501660118399014a08140078b89014a016411780230732081412c8def001e48fc19586c3001e2c6c35c8a5d076e3c4212cc65b00b1081602c866d0cb621ac309869d0409094676f84930fad01660528023073209440078b89065a0294128800f00460e6440483c5247e1b4c02c828d044e3d0414a8445066a0b2c139826104ee3e3c7b18e6b05f600d412c806885970e64052833517a62f3c5e48733212e09cc13b8f8f1ed639aa146c00f247e2ccc5c18a2d0d6e425481591ac84a30cb402c80a500460e641288227051a0d3c91f86a10ec20b2c3c68343069a0c621a1d095119a23443d3850106862df21a7cc2d0b6616c46398c63069b124c2798178868703c42068f2c851b1cac128822700460a341a186b71baa22a21a1c0a500460e641cb832d04a2089c3958ac70ea223247f288c10b6a1abc41e83431baa0f4a1a1cdb907250a360528b31072e2d4c4d08acb0ada43e2128c02307320cb40528251247e2e0c5c490950d6e23443d386e516660bdc516425180460e641968059014a0e5c1d68729051a0d0c6868ac710d21034128902c851b0d3c146841b0b622b041db8b26851b1cac3a883ad0e520e942b3878d1d3a3c8c8a08869040e103434b8099051a06741a643a5918220f445a8fe1212a0e4c1d283d305ee284a1d2d21905ee13fa1c9d0310aaa16c45db434f9a1a31646354349816e1a34101434391923f941a0c5b50d5e36e2196c66700b10cae0078b328523265c145c5b1132509463b084f305210166011839900b219d2102cd3f192e1a420efc0c504a10166011827700b106161d581de80b301641138def0045016602c8343075a008c1cb8399014a09cc1368261030a0d3438a871b0e420f1439482051d520cb439083ad1cea45f473a80511d2e072c0ed886f018e190c1754205865a0cac38f83ad1cea19fc2498348830b1ca41a08123023a1c6401283ff07fa49cc289840107f2163c4de800f078a133c91f86412492298202cc0231dba0d0c0c280a50516008c139826d04c21ca41d6834d0e421c6c38a8ea9078a39d432182eb00b2463c21a87ec830b008c052828b001e0e641a1839704e609840c284d919fe0d3c1e2923f072617dc1a28f3f1f1a3d847348799033a3ac20c2c11d02460d041a2800f0e520f1443f923f030a158c32382051a2e10e43d8819d23910a2e145802304da0eb41a68e7500b20a32145c12300460d041a187290516190c474927685171d8430c864308722a8c6d7863f05161fb21c9c5590ad630cc1eb8ba4870327e435989fa869f27e44fd89ef0fc627bc20a89cc8687008c13b834286930eb414680511d2d0d0e0118399014a0e5c139826d04c226e42c988b10f1a1ca41e28cff075a395c2b3800f247e3d847c68f3f1cd21e6475884a90956) (q (ReplayFast.packedGroup 6 0x43c4a991610651043e09a866701b60f5c3958751118220f445a8fe1116e14040878f2d0a3e106c71386b707aa2e8a087d031158e0f5206dc10f01b602741d7801500760f5c007869f0ec21d3474e8135074637dc60d81cb20023b2c070410f81b600ec1eb800f1d3a072c2fb8179091a03863f68d87050e3b1a06dc3d70e9a005409a83a30232003c06d8b35021e186434f8625103e0f147cf841b0a8a10547d4842922a60264070926882330f5c007874d007604d406d810f0c321a7c36480150746163c696872b02321d4c460883d039617dc0ed8ebd02b649dc6d7848d1dae30dc20d85450b624584559410f8c4a19d206dc6670c4a0f5c007869f002a043c249803b09e640b4212814b026a12c4049840d0e9a0e8c3aa88b70a0218a42ff81bb01b63f5c1d8414b846e07d4140410f87ae1d3400a81350746043c1eb83c51f3e106c2a285b122c229d2087c3d7002a00ec279874d026a0e8c2f1800f0d3e1d842fc85ef02963e4c087414b888a37cc6fd84bb08da11e497f8ccd1951050e249869f109d04d60eb803a82330d1c8b08118823f0cac348403b802a047c1eb8135013a1d34007803b09263b440bc817d08d2061201dc03b026a052c0a1403b823e0f5c09a800f0e9a00ec0c2c3a30ec2164c6fb878d183500ee33383d70e9a04d408f83a30076081c1f1403b888a027414a820508e23cec7568e6300761b5a09ac2b1023e0eac0c7411f826a047c0bec3af07ae1d34007814b02861e341a7414b8e9a06120a1c75107ae2bb48a588c1107a22dc4128e911ece14845cc411f826a050c039866707ae1cac1589133116e20940be800f092639640c68e731c0a050c0a58251040e047c2e141858e620e4c0c2417d84862bec88e8a4a826b05441eb800f0ec21d343c6828d052a027460d813507ea05f466f8d9f195201bc6c743f59bee33bc13b8d9f197504d604e829502a21114039820502690a36158818f87ae003c0c7841b0b660a3208fc11f0c350f8e8a09139155d0f5e00a802084ab48dc12a43d38d3e123426584ac879b175476f82ae84a31a7c12843c381aa034473040218c4a00841e181d50d5a02745fc8207226622dc2808e6d14fa3d148568b5087870ea40ea9213070707640e486ad013a0c3c5fc8ec7050e031c246827102f213ac7f68f6922a50d8e87a911922010bae00e88a0840b11b42398f32826b32ec44d8cee804308141e783c300420d8c1c1402183ba075401081d911fe0ea43a686a50f120bac29783df07c204d437b84f50b2637e493e42eb8d4a08141e181c911fe0ea4330872b0e9e22dc17586af0dd2103a175d137063619c4352900909de13f413082eb099e10f21e1cb9514f90ec613c87fb096612b41d6c47700890eae3a68a5922c20826104856d0ae62a6a102c1dd11fe081415886190e3a1a7c2498cf1032a3b447fd84b0840b07640e481dd040a0ac41d2c69f092613440dd8ebd19924b5c3eb8e310b560e660ca8eca870f1a7c24984d106823af43eb43418926062c2d542b1a29645845284227944616cc50e42058ce20812010c021044d0ab63139048831f415c1a08f64812b438c1a0906c80a339c427c87870d3e124c1c3902d0962014404a82b1055a1bdc32685c5031e05ca1cbc6af081d0e4e3338ab0870f1ab42498d1d0e161c242d385ad09a206fc365817309fa33b21c1d133116e14047368603117a1e9c44b8a2b13fe1acc8dd92e3041a47c43714363a26622dc280916114fa180c73683c914fd026e04d84251da10d3e68e870b069b1c242688bcd0d5e41321a5c7af00d50a0e23d8282865325ac919422f86aa08ba135c015199d09660d58c5484ab3acc24b422f85a2270a10ec5f71bed070673f922083333a4c794414b8c5e356c60b9133116e458424285231485050e3a68a9322c215ba094c3af0a1904760f78fc880130c3c0044119955a2a82070d26d200902963bb81d70f1902364188da68047107c80340218ae6496a00ac08d0cca02340108745014a1ca401183830652093c8958377028a09ac00a85110c3a0d2c04683290e5202943a28383049e0ddc895814504d6362c7844015811a008c1948729004202943a28383049e0ddc895814504d6362c00a8929204500860118385011a008c3a3832901c2093c9268021155502360468399014a046472583ad0efe408c3a0872900460ca408e8bc50eca345a08ec08d073204643a083ad00460ca41f18386823302341cc83ad00460ca43a1838519360e1c08e8118824710a493c408d814a1ca41d6808d00460e0c194838519364b6c3a48123043a04a40a1877f1e1219c42c9814b0d1e345a0a1c6a5075a4b6c1948383014a257427c8787038104a61d6802325b6081c7d7808d0e920ca41c1801516aa04a42d98c7918da0de46394129802a04a41d6802325b63ebc5aa821d06520234394814304a904a60118383025202361d68015014a008c1e18383070a326c7d792db02460474103821d011a08bc35282590efe408c60a8da3091e16b42d380ff033249bc25842598d4a326c08e83ad25b60e14194838312ba095c387924c845f2e245998809145a08bc75c91ac84ab16c45b5412982524bc2117cb831ab62df2116c4270c69052e12a814b00e902ce05980748233095c92640b58492092c08c4015802a0f0c0114015802a08bc1b14015802a) (ReplayFast.packedGroup 6 0x27c1d78f3302f241041fe848b188a10a47208dd3124a33040d99180807f027c739809b0ec61c942ea85111dbe1d046c38ec71ba6390c9258229016e140c7999041007d026e332809b030e025c114821b04a9025e35083af057e142404b8204830f39cc18881870e3a124c6dc8387099605e20c3c5a7249e12546c3409b8d42124c0bc811f09921c740df809b21a504a6246818719c1046e0bc82a70b4d027e1d7811b013e19a43938567015619ac3c6409f8236027c39383af0ace1d8404e86ab20021bac76584f082371aac09481c703a6076c08d822b075e02740d184b11c82374c8c0848b1c4a228208dc12903a6027435581db09623ccc2108bcb0236088c72081c71ba613348c041db8252075c334893703b6071c0fc8e411ba60b5c1fb41f9813a0ebc319822318b6321a0edc4210c2a07fa094c09d075e00540948029003e20142274129802a04a404e83af0d561c9c0ed84ed2002429c92b41db8456076c013809d0d560ebc45041db813a1aac258812921222f2c0ed848b075e07e41b18e250345076e0ed81cb075e1aac39386ef25d217d491b8223111d04a680b80ab247a108c04e83af0e4e19ac00a878d183604a48fe907f0052113e0928e96884705e407384228887436c829442382f209c42118502886b170c1444433a1de05e21f1c72707c510c639a86b3206510be91f803b1a1910b63648ebc88570fcc2a091ef0115008658f80211629109e2ca85d6876302ac336809f002a1d840ea815b174e0ec432d802b0c751096077859f0b95082610486a322c22962207c82f081320ec1ea40b18ec602c42e690b7245217f2119c323076e357a087c727021d02ce0888e3e8033006405942238466088c016440181da3ec21ffc53300c90f061628f7c813312c4256809908510e5e89c8e8686fb0f5c00743739cbe39942cf8e4e86cb2ff41eb8c3485370a6c864435f89f21e1c35283970ded0cbe1088d04863b0c5c42c8ffe862f12e444f42e982b23402161c83f1ffd0af64c183b713550ae614382bc855b48f48694249888210fc05c8dbe848b0d44022827504de3ab47c487cb1e75080e0da8216837b1dbc0d181b32561064626586da82b701e433680790d52196c1fa410f875221ea055c30f202901e60ee815b08ca056c333815b0ce60e2403c830f01560c742c683cf07c23d641a883751f3e499c78f81911ee249ac0da82b88157097403cc15b0ce611141c48203077e0f040de8279063a16347c48e63015638844628efd004e01e2055c3891cc63e241df83cf01563b541b98033021e4a3c8d482e8846f1c4c19741bd84060f041df815b0ce611141c483cf04921fbc18e858d1f12398c77e80ab00f303446fb8445032606740ec8f1f1d5a031c1ed8079034e00c425b91b705920b0c7dd8f710d0e4b42055ce631f12034477e823706be02ac0d791a11f721ed40de84c909ae1e846be83028407056c339838904062e3c1ba827924ce05840da82070e6e175c18e858d1f723b545fe89d106ca2a9408982ad1699080e1c4815b0ce611141258203063a16347cf8f891cc63bf406882c7035a08dc0ec81931e3e0724063819d00f212dc9758eac846f3bf4731835106be3b5436a80ed1c8d080e1c4867324ce05840da8149020a1cdc2eb831d0b1a3ee476a89d1154a044c4ed415b83ba056a0b9c027003608da0adc203071216448c883a902b605cc33a86370e8e093c08783891eb20efc1e7835107c23e24162824521e2207417480450f3e1f7a174cf591f120b14731827901a20bf414a8e0d009e3cc20b9c3c1077e0e241e7831b03b23e2406382e91cc601143cf8ead1e760c5c1be817305863dc2174c4b71f121e2436f8df7079e0ba47b88c1b02e71e240b9907685d3034402d835100f616f416192bb1eb2206c40c87ef18ce213477e87db034e3ab40ca8f1e82b70e24174838902b5080e0ee820287f3126c93843f5a55e4b3c91184ac87c71d8434e8fc6846b1abc1d58234869f123c1a743b1903e00b47c1842706ad0eae30984d08727044c61243538842109c61e434f8a2e494493785a6868f103476841f38fc607cc868417383920ea41f781d9077e05ca198cec7013a374c13881f5034608a41a942bb8ce6080e2c5903c83f70ea41ba836f03f6065415d41738d36031c0b98a5f0405085e9338736837f1a7c1988217037d0cc634f8251042f33c40c68216865f1c74390833085970b2c796432b8e723b6c6aa913c865319ec79642cb8596222216ac81f02850b2e4338526856323a458784b2853743fc796428d8c3e2c0a0dfcbcd09a206ec6788f27037e3322144c69f179a124c08f4281849e44aa12dc74d152610cc60b414b8baa052a102c28904a9078e27b8428831f020c03f82ba830b1d8414d417da4b207ec1bb415b849e1d1c451923b1929048e35982ca804b00640128122829710c40634135877e031a087c027065e0924926403b821e02741d7829500760f5c00787610626374c1e281350dbe1ba4378826d04de37fc6e48ca919be37a416a8031136d04d6087803b07ae003c0bc848d092241a208cc1cb03b60462087c3d70076003c34f810f0cc2096a08cc69f0ede06842588085091a078a087c6710075036e04c909a8077043c06d803b07ae003c09a80e109e6121c59a40e19d3a05e424681cb01c1043e06d8015026a))))) (q (q (q (ReplayFast.packedGroup 6 0xfc3fd82ef04f1012674d80cf02a200fc024844508923954137807504ea3cac00f8f4d053a16fc7fe87c11eba1e84164913a80933a6c0248e5502d21ebc633907c80933a6c04a801f00923cac23282751e9a16fc3e1885d25be3ff47ae409582a200fc874409388563d5203cc01502490166081853f06b900fe06f80d91d36395401f80c917ae00c445d403f81ce3d5c01f8f59089a01e201fc0e70172016432180df007d016605c8d951b2e01640498f531bb61e4431b853d0a7e3bac04a80e51e99025604a80d91d3502560738f571eba1b841648f5b035e017425e80c900ee3bb43bc88731ea21b1c33b82e105323d22049c0e71eae112403cc0df1ca901660738f57088a02e482f85391ea610ec224801f1b1e395201fce551eae11246ed8f528047180c04e887109b207ca00ec1db007e016400e8351001e1684335801d0646008c02c8e451a6a2ec202cc5af00b200fc5d886690cb6028a02cc5af003a00fc01182cf012a00544668ee302bd00760f68079021616bc7398023052a026c34f881f0926016412786190cb606ec33f801d0402026404984b103c63b4204ccc850d9e18643a3869f085a0e1c0e181c506fd01662d7809b0926008c14a869f002a00fc0518059069219cc2498023052a207c34f8099200e140c2658db88157124c34f84d10512047c3eb870b0b56132c4a285668147124c34f87270c2619ac08f87d70f1a16ac094819b0acd026e01f82cf0046005417b8e4502be46ec35985a1016619ac5d840798cde19a400a805997621684011916102bd015e39d83b70d6e1df201fc0570cc2016404d85af1ce61d8c00a803f03aa01e201fc09b0b5e39cc2ea8edf079a028c3b5803e81470e241d481d9026a0fba01fc0570136199c2d78e73079a3b7c28885d5049e0e2400a80590e8e00fc01182950e9a1d8c0ea82090b2607647ac80c70a0609141df827906de036c135409b807e0f5c5d880598cb6015e2d780590f120ea435292e9007e1d8c495812b00460a543a681d50ce208242c98df70712015a02cc023007e016400a815f22c22ec202cc03f00b21cc42d78235004600540af809b0ea20d6445e87a70cda028c14b86e50215028e3988751117a1e9c0858e451a861b8c59f84dd16dd026e2d786a91ce6124c30983ab023e1a341a083a480b316bc11a803f0e9a07b41d886d3071219b47338fbb03aa164a02bc3d7176100fe0ed85af0ec60ea401f87270b421e1443d403f97620ea42d78763007e35342d0403f8b423924011876d04221a9401f805700b2180c736888b1056026c772866515e5026e2d99003067a1494089851d076619944f18b0b073e1cf46204059813616cc8f44057804608441c5811100ae20a443e8e6d0c5e016404dc665185101662d9841518de198c5f7405787520ce408586fb210a391201fc02304221a943b683a9073a00fc760850e807f042c1ce81d9004608446ad8501114a222c415888110f20cd42d783a90d623b24372847b05da0dbc0ea9213223a07b415d83bf07b9008e00a803f0046305402c82270156303404e86ad229639e489c4023829604c402c82271ce6008c385876b0712027435683a90392015c18483151dbe122c08d873680af42841f74023829604c402c8763044e1ab41d492e907d6008c38e871f0e220db40fb817d07da3b1a011c059044e1ab41d492e91ce6052c3c48023018a02e4061848b086605e413890070365008e02c82270d5a04c43b183a925d20fac739814b0046123c02b809b0e923a84114836c81371ab43b181d503920f6c1f3820303f61cda02bc6ad07524ba43b1809d0a2216940d183db07d6058417f40239ce6052c098822700b2008c38987210a32015c9448dd301360c5202bc22704e21d8c02c8d93044207d404d83151d8d008e13881790d5a0ea497487891ce61d8c2d380ff0bbe0c543a488651d8e374c72187f100ae02dc01180a28297016411380ab1ce60e0a098c03f00b204c41eb85a08263016411380ab17610026332866f0e2e1b4c0044059807e16840e3803f044e063404e801500b204c4741913902964622098ce83227245040c34059831a027402c8131040e44e48a0814b030f096c121414b8eaa220c0df4131831a16cc02c86ad075e04847208dd305da0b5c0c38bbf124a04c43aa8de7116e13642808f3302f210342498ed9174104c654a814b0261061e6e982ed030e239c0854059854a452c02c91391a96062a0e3c03f16ea00fc113818d038e074c0edc01502bd074e7419138838f16bc3b1818d0d5a0ebc085878d111a306c7f7834d16e106fe3178347072d063604f8b6d0b66027c5a6418b91ce061e2f58fc28147368c4d9802c8137061c138403f844e16bc3378e730cca026c00a83af0ec61c9404f86ad013a00fc0518cab1e6605e424581871b0e374c10d8c450426188c0c685df03461d0407e4187813a0ebc0c585d5034648e40e392372231028e04e8e73002a0ebc27580a30182062c2ea81a32472071c87a9237188a0494720801d0525028e27590ef1b0e3b1c6e9828501460fe420f818d1889028e6e982291b46027c1d787630e4a09c4198848f081631140c680fd0e821cda01fc09d0d5a39cc04d83af0e4a00fc0c38cc724de48dc0d980a3069e311449241b3813a1ab404f83af0ec6126c2d387130e4237f41758a5a830f) (ReplayFast.packedGroup 6 0x2be40648503216e400201cce55019600e2064c03d1d8a3d647a9852317ba197432a89b90f3644a401d8be10896059c72a40998b2a00f476280030a8e168c7758f0f034e060a01ccf591eaa00f47628e550066000c01c8f57089a17a425d80f880733d6401e8ec51caa00cc001849f09363a6c0648f528027004c01e8ec50072000c0808079022a026472a411580260404086c04b08b2028c69f41018202004c001803d1d8a00e47ab8f59021a3954025808707f6116441a410d889a0262080cf57019e00f476280390006040429b8e54820311bc009cf57007a3b1401c80031ea6099c83e8e550f7a1f5400984471eb20434292811480273d5c7a9800304ce395401e8ec5010e004c7ac846302021cfa086c03d1d8a03b40778eeb1e0e3c3a009d07d0f7a1f540678523197a004c328410b807a3b1401c810380060262080c0cf007a3b1401c80ff8a723d6c04580ad90c61f7204dc65d0b11022e01e8ec5000614a429f857b1dd501e622283fd1a7e01e405680ff1ca901e62228d3f07fa3d6c04580ff00f1022e22288e90a5234fc26683fd093612847ab8e9b019e12ec0458eeb013603fe0258f5e811701dc01e8ec5000600fc07681af1b360b0404040799caa11144748529007a3b1401980031e1e126c2508f5701363a6c0678eeb00f2022a056c44525e63d6422680ac81f3200c03340e3861a416418b40db89e60072056c49b1ead00f601e819d1d35028e32d8370807b028c72a8031007a3d4c00e800303263c3c0568eeb02c214a47b680db0132026e7ab8e55089a026a06dc1d70196016c2f180030be6126c7ad8f5504b2167c16088d9098e1fb2056c0ad1caa00c40658b56815b03d46dd40a3807a3d4c00e803f03ae1fea023cf5d05923d3201ec01d007a033c0658f571caa13cc80f403d803a00fc01e8f59015a000c72a82670bee3d5a01ec0a31dd600f40238e54807b00f400180c988960262051c0a30a5214ac7ad819309a600f478781a701e6022c3dc80f50312165431c40a3807a36f4001901d14a6064c787409997c6032c45d40798d8a294a023c0f9008e058c03c40938cde401a044cebf13750126294852b0876134c7ad400b9e56000c72a86f5244a3d32001c03f02a2026472a80931eb21a9c0ac81b51d8a1f4c001800b03ca40f44dc400b802a365c0248f570126026472a86a71eb20564762815101f2067c6ca81930be63d6c2fd8f0f00163a6c01880cb22323d4c21592291ea9000e0248f5709e600fc0a880491eae002c74d80991caa024c35381b51eb2056476280891e9a1f4c07c81e503260f3c78780a31ea220cc0018f4925ae3d7446282f51e55028e04c8e5501263d640ac8ec5007e054435381b503263c3c0f287d300163a6c01880cb00923d5c6ca8d97077e0f6c86792711eaa3fe47ad842b094a3d4a044c0491eae13cc04c8e5501261a9c7ac81591d8a1f4c07c81b500163a6c06580491eae054401f864f1ea220cc26391811e9202244628f2a812701247ab85f700163a6c04c8e550062032c0a88d951b2e028c0c9819f1e1e03247a986f1012611146e5409380163a6c04c8e550062032c0248f57007e401c2818f5b098a024a064c0150bee119c2bb8175072a1aa46a682ac817700540ad814c8147026472a8ec502a63bac0248f570016054401f847317fe0ea405181010345026600580491eae054401f809908ea126480880a78036028e2fb8395055a401c2818cc7075213140d1905107a2162a04cc0491eae054413e8f530132028c76280a7007e382c7958f5902aa3bac0e580750036052472585230bf6002c74d8d951b2e09d47a68c1b053a15c451a40a7809211dc7ab40a380923d5c04c815109e6038a04cc0491eae054404c8ec508ee038a04cc0491eae05440868f5902aa3bac01f81b51e262f5400581a324c640f422f89b8801701247ab815100160eb472a400b80923d5c24f8f550952029c0ca8f0f033a3b1407781511b2a365c0a981591dd63d645ff80a301320f6c1f38f5b1ea23d3425f859f058e034400540a7834201247ab8d951b2e1f1a04cc1b50131028e0a881b503563d6c04cd04b0a76041410b85d6812b11e402240498092054404a8465008902560248095033a3b1204ace55012a3d4c0a8815302b23bac7ac81b50a7e11849338f0f089223a45dc8b371eaa134c7ad859f0b760c7204ac04902a236546cb819d1d8a054c0ac8eeb1eb206d429f805908aa053411b9019244501260a88d951b2e01247a980991dd6025405d80c3036e028c72a86a702a63b1402a83fb08aa1e4438c9021087a14d430884e501fa4462051c04901463d4a04ac09900923d4c0a8803f01b601247a9809501320324775805d1d36033c0a8803f1b2a365c3fd8e5502a63b146ae8f5101fe1b740c9819f0bde17e478787771eb603cc05340ff812a0fb404c8eeb1b2a00fc0a880491ea603243fd8e5502a63b146ae8f5100ba3a6c0678d9703263fa478780f320be3d6c053c4bb014e32e47aa8f490d120b5c154828e81b71a9c3fd8e54819342641ba40a382a200fc3fd4099813205847628e9b02a2499c78781b5029203ac0248f530192115422c80a31eb1032604788e91eb6029c7aa40a382b2395204cc0491ea602647628151007e1fec72a8159013714fc7ac409980923d4c0a88015102d02560248f5302a2)) (q (ReplayFast.packedGroup 6 0x44e415a8207133e374c34a82ed07b2263a07cc5b1132d035e07c80d70d5a19941fa40d78f061ab43a0857f1c960ebc8768bc50fca09dc06b8d4e81f32644337896312aa10546e1866512bd038e3378b42819f44d419740cb8d3a04a2064c763088500263b08008815b033c3c740a78d420ae2051c61905190036367800c814307a43ce409b8e6644f2046c72701190256222857081271a941dd408f967a022403c408b806a37c41e040898cd600745a28669013e022c33480891685022e5a183a90f160f8c1c4865b0d824a1a044cb2114360bdc329865b167d01e659e80678cd219ac32d8b4315d22b9489988cf117a1e9c35b809f141646b48b48acf0bce2b8a030c57f178901664428f7a80971cec35b83b7241d012600a8968808f184c05540418f06007201fc96d134a0f944be403d89f20072011c6b30d5a008a01cc01514d5009e0ee801c80371acc7c240198bc60072009c0d104fe00d4647400b8f023942001c00b0006115c7a940038016111401e8ec5003239540198003069600f476280131eb2148c00c8e5500363d541f9800b0066111478d401388c2002e00c8e5500363d5403e803d1d8a000c01f800b1ea6004c29480271eb612fc01c844b08923d647ab853f098e17dc775850301da06bc02386f51b3603447a64039804e3d6c009803d1d8a006472a8033000600e409b808a8073000c01e800b1d8a3d4c7ac85230032006c7aa80271eb60fcc72a803308322104424883f0f6e15045f180391e1d009e009800b1ea6006472a803d1d8a000c2a3853902fe03247ac4013807e004c21d840500823d5c02580491eb606e42f980270125012e0208f57002611040058f530032395401f844b1eb217dc04d8502809300f476280191caa00cc001806b166e006c7aa84bf00163d4c1f987ad107e1704240404180363d540058f5300323954001830d01c61eb43d785e3107e029c7ff85b91eb5004e0058f530032395400d8f550006131c2698f571eb6112418680e3166e1eb42db82c28017006472a83fb001614a4961843b1eae12dc2698f5b00263d6422685e90129004e1fd800b0a5210ec8b292231b2a365c009805902d63a8c11b90188027134c7ad80191caa14a49618f5701a63d7425b803d1d8a00cc00d8f5500fa000c77581af00263d3416491988027134c7ad8eeb035e006472a80d31eba030c062805b00363d5403e803d1d8a000c00987ad20ca42ec85884011ea20d44050401380323954069803d1d8a00cc00180648017004c00c8e5500163d5c069801b1eaa091c7ae84c107f600f47628033000600fc0208f59089a019c3db885d25be13847a685e91eb606e42a384d324aa05fc8c092770111010600c8e551eae034c01e8ec50066000c82f8f5b1926022a009c01300163d5c00c8e5524462cdc2268f590cca1622009c00b0082004c74d4041807a178c00d8f55048e3d742608ec51b2a365c2558f93032a17d478784251eb5002e6cb8d95007e129c74d84c700363d541238f5d098200f476284a500823bac0478f5b05de002c28185e32002109407f400b8032002a020c4a71d36006c7aa82471eba130400c8e55008204047ad404180323954065803d1d8a00cc00181af015a497200cc0791eb2010422c83fb007e012c03a81671dd6012401e8ec501da006c7aa80191eae12e403e8003048e09bc13a8f5d1e563d3416480d50dc2366c03081af035a3d247ad8f5109a63b5a020c465007a3b147a9804100363d541f980191eae01e47ac8523088e10644238795000626d40b38eeb01da32f200cc45f003217dc0bd83951215006622f80191ff6012c05140198036117c2638d951b2e00640eb890b0d4a1ffc2594019807a3b147ac8f530a46117c00d8003007e01d400c8e0b136a007c8148d1512da199432d89cd138a09c48b08570812b00f476280030066034c07c40939eb200fc84580930bae004c01c873680f305ec04a803d007e3a6c03c80128203000c6ca8d971206129c37880471d36032c71d80ff832e3c3a064c523089626d2023c6f50dd2011a053d1d3084e3ffa04cc5390b11009e26985ed08b6140c3308d6e8037026474d849f00363d5c013846111d1009e0138f530036000c06487ad061a39540bd80a68193006c85d853901163d6a053c0991d36025400d409980360264009817b098a17dc23a839521a5026672a80cb013200f476280271ea6010407f801a81330acc01f803d0036009c0438ec5002601e472a8f530082040a03cd01102f611d405340278942040474d401b80363a6c01380791e1e02647ad81ab007a3b14077801b1d363d640018523197a1f443ec80f5106e062424f8f57088e17a42e085788133006c74d84a31b2a365c7c985f5003901e600d8039832a3a6a013c4a11ea5006e23d801b00723d6c72a8f59004e3c3c0998012804f032c01e8ec50a92042c03c8f5280373d6401e8ec500063654201810d1ea6148c009845f1fea026406485291dd6006c7878f8b19ca294a00dd15f080613348108d3f11d20214013801b0212041c2a5868b1e19040624d80128193059c7ac803d1d8a000c01f8d951b2e34fc03a8e0b00963cac00a865b0cca3d4c4dc8523136a25b44e2844704223d5c24e8955075e400204cc03d1d8a3d646cb8d95007e126c7a98523093a100c26690211a7e23a404385110132) (q (ReplayFast.packedGroup 6 0x49b41bb800e81531dcc3b881210351023e2178de880f30a1c9368c38801305dc0048b3e80cf0e3c7004041876e1b0a004c0ff00f2286c35b86df0c6e061c033872500820ebc02887770da602a4700838f00ce002460c40418082019a03cc079026a2d0c0718067011e045c108832115761d0c1c7837881c7038c0918b3d002a450c0138a8281c7019c02580e2830f01e40c3802716421d9c0338775031a33745a1418d831a1ab450d418d81661acc34f8b4083171adc05941878d522cf20bbc66500cd04d63378066824719ac03340ff81c6019e5a28067002a04d459e9133116e140444b80ff14fa1cac15a818681ff2d14033801d026a2cf489c8187040e2cf489988bd0f4e22dc07f9133118220f404e86ad17f23a245c940ff8d5a048c07f8b42826b2d14033801d0c4a077409a800e80cf00740ee801514de2d140338187167a2c8489c8207041644ca044c8e90fd618640bb40678112019a03cc01514dd019e3348b4500f239dc033407980f222d47f0801d16860f8c32d8b911832425203ccb450c4a438403c40cd819a0a7417e4085846208b2041c083010a1da20a1c1e90285052e25d81b10295003600687ec82970ef412f814a83130d6c5a64187943600545a28b3d22c229ba0c2c1631fa501de03b89be828f01dc0a3418380ee16720bfc07710a505f603b8f2e82f301dc776417580ee38ba0b3c0771159058e03b879282bf01dc8b3415b80ee21320a6c07721cd052e03b890e828701dc3e6413780ee166208fc11f1bed04d61a8808e82671b4c0c884cb0936174a098c2111d2904ae0188c3e82530b3414f411f8122341a08dc6430ce902ae463834519a501f60b7853f24cd01de05580771a5101ee34f848d07a61a4203bc07b023e01dc095820700fa0054475407d8236124c41285010672241c37f91d704e101de095811b00fa01dc249809d1a1e374a08fc09f00f7047c4838813023604a403b807b11ca007482d87e7002a23b453f84f90ce20b5208fc8e500ee04a4409807b0fce19a4489411b823e02ac08d890c823f243408f89130cd2241a095c8fd0b622402094c02711f5047e055807d00f64234899411b91321f82055c91701560072064c113046502ae392878301562fac60d807d00ee01ec3b18eaf013a33640648ce88157009c00a81d711fa23ac3c1807d00ee01ec46b85b11202239447d811b0cd2244c3f3881110f202ac340890c823701dc03d81130546241a064d0f7019104566898d030dc23462086c593137237da085c6a5228d04260418085017a02fc54841079a0e34243bb41038372403a080c199223903ee7498f2c805710fc220802b03bd03e620a8dc28137005453f40498e9a007407c8093137a44cc0ee88bd134e1e9c02489d30cd2027c32c8be710ee216c8d640498126012407d874d137a03e404d8b4681f7024c91340f98ad2154c59b866d01f200740eb89d281f30074918922c81af0774007404980921d34049821913a5024e0eb801c8093007491692310c0600742a68049013a024c06b872f0475035e0118c068093012400a80d680930df400e854d0ac21cbc3a890f3116e22d420685011fc2142c07c804922c20e1454c843114fd03e652384311479035e54b91611475026e89988bd0f4e221c45b88970a021cbc2a984450b2a43cc736809b0086083c06b86b30381035e3338c2a816339b453e4065802a2a7a00dc01d000e19cc00d866b000d006e032899f0522264c4c880071336025c00d857f132a0cac332899c8037001c3c187250162035c4ca89a10656006a06bc0490a02229435991ad03ba263a032c065133619a40038783052202ae30986570155019604b899100ca10544c9409781ae001a032c625002a25a400382951e52207c28088a5132616c44cb8e490286263c26c84f91fb22682028c3af030901267368015042225a200dc65d1339001e00d80511342001c35b899d0c321abc2688290803300541d140078032001c4cd89a30e56381c0328048803301444d089a301f222f43d386e309b222d47f08019132a45b44cb8d23003501964d18051134203e400d88b51fc200644ca916d132e22f43d386e505da3cf42da8207012d006e003899b01f222d47f088bd0f4e22dc44b850100a2268400c8995134623544cf86030d6645bc736854f0dca1b8c2e385c9079207ac86c40078cda03e445a8fe1117a1e9c4258051134200644ca89a30e56235c46a89910aba04044cf916f1a8e1ad4218801b242a172426f82c7109a472c3d680fb02063ffc2408451000e0192081c8d701f222f43d3805113422644080899f0d6a22d47f089a30e56351c00c89950aba4854163916f0b92235400d84df121e45dc21889970ec61aa4359801d0e4e22dc44b867d0d02183c8ab91ad1f8e263a080c9a3003203e445a8fe10516265c1d58d110a2e4592028c669003a266c4d18051133e0404024c049129d040607c88b701ff0c4c1af40518d36266c07c88b51fc200644ca89a30092253c028899722da1abc8604049a2c2012207cd1331345006607f899b134603e44cf801d003219644bb899d08f6454200cc0f9133e03fc4cd89a3003219a44d089930a52235c46a89910ad2006c3d5909f242a137c26d81b1058e218207cc01d132634b407c40ff802a268c4b49161129e027489988c1107a22dc44b85010e56) (ReplayFast.packedGroup 6 0x17bc8094001888a0154008802500d61c9c39283b50002369403981f11c5619d431b8df304da01dc6bf8d370fea14c48558ceb0f5a467c0a9819d1a2501ce00084450e4e00940088da500aa1dc41fd8c5122a6232c6758d7f0c6e14c2000c44500aa004422480011b3a3144177824719aa35946d882c91b010006224800104da03a2000c055058a113422484450022009403587270e4a09e433a80011af2360c1fd8c51048e417c03b871919a236246c28d1f19f612f40d787f8800318dc162844d089201ac1da84450e4a1fd43fe90ab2106319c3d6919f02a2000470b86430b1e01dc70e85391a6212f40bc8e18800316fc0a887290e4e15dc3b88c5105620004677853f02a6332a02ac06b004a376465280111b220ed404980550e4a001a02ac0550f5e319c3d6805b00d61dcc0a88dc900e6340c0ac81531bba349c03e90731b9a0b440a38de10b0217bc1c4917080e701ac0ce878f19b50156035872700aa192c5eb8069234235b466d803302a2340c6e4809d0155015603581691ba21c9c3b88445089a37741fd8c510e320ac468183ff0a7e054c6934011804a00441308df28023098412b806b004a039c1da86490e4e1c9433a844500223f5c6e48d711b6e01540098dff00db19dc36940118e4e1c9433a844500d6092c6e48d710c961edc42e8011052e36dc00e85e309ce37fc3df84b709c1004632587b710ba00d40358dc900da01ac6e487090ee21b846ff801109aa1efa036cf21015e138a027c7270ee21ca4527804f0969015601a87290dc229fc16487271e424a3c10887b7184a21742d984e6804b00742798073011e01ac393872501b619d431b8055194a32640128cb1098e190c3248cc3193a1fd429887fd1912474c06e849f196601b476b8ca0804b326465d806b194a002439387730e4a1dc42538025057e322400e829d0b7e13b427d80950f7a073c87880c70fea0b9464e4055811e036c00484c70142360c2258d79234a03fc294805501c90286393872501b601ac33a86370c92190c2638073014203448d280ff18a214a402a8091026a340a068c00900e6036c39387250cea18dc32186490142112c38487710282367409187f5093e42ac34887ad02190286263805b00d6377471c8da901a20b2405085310ffa43c467791d301ba127c6288e231c2e01b42608dc1029a06946da407380e611cc06d40e784c232a206dc0e70bee1ea203bc72502de3c52039c08f0e4e131c22e800900e632646c1844b1af246941fd87190a520392039c0db08ba1924321807300ed05060358ca508963742039c00901b618dc035872700e632946f28d9108963c146e890ab094e0fec38c87ad19b60ba4681407381b6002431b87270ee201cc1588529086e024409a87190246112c64e8531191104d667e85310001048e6ce853119cd01ce035808f0d7e002424f8c5100e6048c6ce844b1939048e3b887090d2218dc386872900be07a42f287fd2156474c42187ad021a32c46568cc319660fcc2608163090603ac09185690aba1074048837d191a449402641238e4a1e5c291856b0aa232341c087c502ca3242086c72508964bbc70e85750ad61e5c618407780d6036c22e86430c9218dc65d8ddd1c1238e46d4805b01a20b1c78285310ffa43c48418cef23a6127c6288e231c2e0fcc260848102ea053403b85951c6a069469d854723b9036e393872501b619d2039c0731962010c64c408f84da023a07fc72708a60dc2047c08f01d30bbc6f640e3858a2564947408f81ce32a4263845d0012140c225821c80d701ac047877111d20ac462884ad011e01ac39282730dea166c0718151137a4a02071c7250153075c0034073806e00d46bc406b8152038c0a88445011e1c14386872504e601cc12e82691952000c6b881e9006a01ac3d690ab04ca37a459c824d1a5605ac0b08df7023e106c2a9923e8153038c0f081cd0e0a0f841f48151088a023c386870b1bd21194654825d04d22ce40018d7103d200d403587ad215609346958d730e6e175c0548dfa81c7023c392827504e632a42308df7000e1dcc3b5877102ae05646958161020d034e5c486b3170d02a6393872506c9023e12e80a90872023c06988ff055d034e054866704ea038c04780e902a20e6c0f08cc701a637ca074c0a90cce023c0e8872504e60432072c09119f5038e18d808f8152198407187270e4a039413980ff01d2348404740d384d218dc65480031ae2034c8cf87ad0c8642ac7828dfe81ff02a4333800904ea097413980e501c618dc2948df31952000c069844d01fe37dc6f486430a7e37fc69584bd147103fe15b8dc481cb039407181b7060e0f2a072c27301c61c9c392808e81c703940a280a90e1a038a072c7050e1a039416d82d9225d0396054870d0ee61ca4072824f233a484c21c80c681c709cc14040a981fe04d4139825d01c6048c054801c82471c24382870d0e4a1dc416d926d05ba0ddc91f88091c1d02a6392872701fe09a409a80a9024619d2071c7250e4e03fc134813501520974139867501c60074091c57d0ba2048c80240e38e121c14386877105b6038a09ac7250e4e03fc33a87730e520c2c0ea801d24260c92091c311060e050208bc6bd022d048663d86b318f9045e35b8c7e81ff09d4139877119521bd43388df3001211342248df71bda34f462884b081c7)))) (q (q (ReplayFast.packedGroup 6 0x3f7487c4035806e00d457890f9164500de4c290f9135900d681d88b7104a3f7a010c5b10033009c00c803d001200840278bb70cde2eec591866b01f22ed2010c015004229d2018c3910039008600e81d7006a00dc00d8019042200c402780530dfa0082029c0371826062c6074037803a00dc510404f8cca006201bc019007a199401b80190f0601840008037006a013c00c878300a219bc0048c6518c230ec1958c12809f000400c878300a21b7c369804f0046317a027c00100321adc0338c1a807b19cc00c4037800200643c183cf183635dc1e28240806b00643358b62806319bc00ccb6b006a00648b08036803300c436f8018806b288401a809f16c500d6510803516d644cc45b88970a021cac15a4035806a28845b5803116ce19a45b1869b0ec200748b0895d14e900d6000803110be36ac00e4031804e2c9c5b58031006e45845108b6b2266230441e80351d1100de00a8a74806300c45b14035840e00540188a7516d644e45b1403180622da404f865b14422dac17b865316c900c60138b26804b105400440218ce6002200ccb630cd22da2008c0151515001600a8a688003000423280210022001439285dd000200142a6852902e2047a008c0050a9a000439289bd0a52407c08f400580320004035876b0ee2001401886f704ee00940b6853f002100c600280010e4e1c94018867504ee098c1378637006a05b46fb4031800211e40124005804a00c4000877108c6001482f92f30bda12b2018c031000211dc3938725006e19d400c876b00d6042c00e40378c6e0004018826f08ee09dc131803500de40446fb40318032000403587270ed61c943b886f7006211e433a827704c609bc31b801900d635c46ff8d2b1bf637cc6e480030592130c0d780d5028500d6000806b008a35c46e480030a62337a018c01900d61dac3b886f70e0a1c2c71c8ddd1a76152c2fe8e351c560b24261805d035e1b8406a83610b4e23a42228166804b000413b8df680330064010c2770001006600e802100321c9c392811a80431194000401989f2000400c84791186007c6c740199be637dc000824708ca37b4009c4470011001639280988003000401e800480231c943f48df6800b1dc403580010ce2198469f876b0dee091c2564001812601540128011000a3694010807300021c9413680771afd001600080090cce015400286e1004201ac0128073076a016c00080110e0e1c94136803100d21eb43da90ab0f42004c6d88d89058a07a40458351003223fc1e783df019a383c029814714ae045471e8d41037202ec2c08529012238e2009c06b076a01a43d78c670f5a03d401a8d65002616fc01b40139aca4be42df8cd501b206546a480ef009e36340368012809f0b8c81781031b423bcc6d6403580d60ed403487ad00b60b1401a804f00fa334467d80d900fe42ac07a81951a8a03bc0478d6905c640bc0818d7b1b0a06ac719408f8e4a11fc67a83511aea0f7c00c407d8e4a01de0458351004e0062027c0690f5e319c056403580d21ebc63387ad215602b40ce872519a207a4045835100320f7c0294021800a01ac0128073076a0004004805500221c9c382870d0e5209e433380931be6000c37082c51bfe013c01a87ad0f5e42ec63380211bf623c41bb8077118a06740b9889519bd01de3b9876b0ee2041c03b8ea30b0214a408f40218976008203bc0030e0a1c34695837b01da054c0c08de9036e208201ac025000201cc03583b50ee61dac3b88034809f002403587730ed61dc41f788f11bf612ec01087ad006b2f5c0348cdf00660674083402180b62c1c0ad8d51035e064c69592670a52118408f400580d6009403983b50002015400887270e4a1ca40278035079e0e241ef802100ee0a540028d99058e0c0c40e906517ae01a40198036800b1c9c39482c50606207483290f10c962f5c03480050066014c67d8d0b02e60d5442a8cf680ef01ac1da8305103a4194878864b17ae01a40028033006e014c1368cfa80a71f4c0ce8ccb049a338a01bccd5033a33f201ac04f00d6009403983b5000201540088053006e00c40348c3f1e421edc6d280af193d00c60198031006a33ec0ce8cd0806f01ac1da87270e4a1ca414a807700fa3204531803680fb0b143948a7f0e4e44cc8b088b7118230945e38825107a07bc761808b235641aa03bc72914fe01ac1da87271b4a359432582110f6e309442e85b309d1014e136804e806f1c943948a7f0e4e32040298037251e038c3d681312156181c2f24037806600dc7b940538e4e1c94640872914fe18046ad813111162c7c415838d101a0cfa027c7250e5229fc035802500e60ed4000800900aa00443938279040e199c00182c500a605448d087ad0f6a42ac3d08301052a01dc6408b83009e18040f3813120d501de1ac823f2266410c0f740538e5229fc39387730ed61dc402981070066203461f9161072627b2029c7270e52014c0928173033a0a540958cde80e701dc0128771095a000400480250cce01dc3b884b508c24abc65d852900e501de0008457001101ce048819d1919000602a80110e4e1c942228001193a01cc6588077193219d431b853118a2322203bc001078d01ce00083c7004a000465b87270e4a111433a8643198612f431b84471976015406a8011193a01ac13c8c9900ee05f464881af197e) (ReplayFast.packedGroup 6 0x196c0598004804301ac03980790c123a3402c88a6801b01a40368073001a021c01080790d6e02cc002861305ee3a3445285b11026024404282a080431a7c0398069004201b2006c06900e601b4006869f0043196c0418004801b1a7c03c86b70166001430980cb0fae16c4048400780da00b4039804700ae01241a883af0d5a027c002800d00f21ccc35b802300d61d8400386cd040e08546e982ed0dca1df445288a7104a2214692833b065a104c1938182800f044c0298006801b027c002802100ae0074006802300d50036028800c80af011c033404980c2011c016806700e6012403f80770b6201f4034805705da374c10387a480af44c402b916300d601e435780a080fb22bc17b807d0009018600a806c808f0074016801500da19a40028061011a20a443e80471e5201a2046c04700d219a4002911b022602a2030c0610059011e02385b101150186334867101190026030800906e5029e77d8fb302ae407c73040a5814a3eb2046c025000900ee046803a814b3ed42cf8f1c8143024493b40098892002204ec44b0011026e2b580088133137400440958abe002200cc5ab003102462498018811f173400c408d8a220062045c7630031021613d87688107084405986af25ea09ec14f8129044a205202ac0551df101fe191804880fb015c32d8078800b00145be407b800a034a03cc005170501de002923e80e70014599406d800a2a02035c005170d01a60028a2c80cf00145c44049800a2b32016c00516a900860028918802316a400c400f822e0482002c00f013e0012007c0930022266c016872b001e16c400c8763003a0014023856d207622f43d388b7100e4554103811300222dec82287011b6603c2007c0111699001600e8067004201a42da800f009219a400240698092003c3098c831171003e033804900d601a4007406b80ce01240348351226622d47f088bd0f4e221c45b88250e56019c0248669005a16c400c806b00da28ac4718a290cb646ec9018d472336289c17d84bb0772350c08e87c880db44cc45a8fe1116e225c0368915170a1aa432d8b8106d22fc4389871d0e42146413d80850c2e0232036d133117a1e9c74682f72376196c5bf406ba26622d47f088bd0f4e1cac50c88f9165e2cc48dd92031a8e466c17882f9029501a63c585b100321d8c087406780d6012433480490cb644cc45e87a7169e28747468b52809300540c4802d003a0124089801103ae266a024d133116e2094016880706760cfc37f8701009216c42938019081a1d8c00e8011144a019c5bd878717ba1a9401b4067a26622f43d3801103ba0f245958b7906323f62024c01d03ae15b400d402d803a0054034809f005a28040338a7f009229f48dd82f700d707745914049802a019c53f8069013e00b450083e316460bdc329865b00c900b6010801d00d200540338a7f005a16d49018a7d0c26320c034801d00ce4134016c01514fe001453e802d009215a42b681dd0a2200244b48e9f001d001691b8eb3013e1a7430983e30cda021412a821f2306196c0028353086a094405a83ab09260d0438985ab196a0dfc59c9266805b40ec45e87a7246e3acc00a86770d661b8c26c81dd001e42440ae865b005a185c13d87cf14f501a600a801114f1019e0088669002a29e2028c619010602dc06082870685005e67980188023005c89988b7112e180c00880672272081c280812c802f019c89c9133002e230441e806b0021005e033801700221ab40368109004e1d341d7809d00a2029c3c6806901c2481c2f883411f2101b66f5801080d7081c6e9830f1d122cba033c015226622dc28080670162081c44b8a7d0022180c096406780221d8403380690136011c00e4069a26622f43d388b70a021b7c0088761007a02741d786ad0e9a04243c68069040e374c05382ed0dce136476587ec80d302741d786ad0c5618bc2ff840d00f201ec3f64067802a44cc45b850100221ab431283a7061e063c6e98207070602c201dc5a700310046013801500ce00ec008913322c223048ea8a7e80cf005453691610077286400a89ff2266230441e83d90e9a004401d9133116e209445a8fe12272083451588e3066e289c127872b042a14041a882fb05e601a4823877b07721aec09b8667000600241c68411000e05fc033915a80d344cc460883d07aa00443a6801d0bc600ec89988b7104a44e451582f305f60cdc513824f11c6083410a88bd0f4e14041a883b90ef21b8c0a384bb10ae04dc0af8003071a001c033833b064e058c20884e080cf044c50e4011802a019c0089133116a34a444b8501003a28a447189ff143a1cac76c8e6d0e0610342098417064e0a0c5fd4067802a007469481110022225c2808a7d1db210345fd847b222e198453d4011803a1a6c3b0801109f20462030cfab1f4a167c78c405d8422033a000c0011e050156000833280a30004028405380020292027c0010a29011e0008daa807b000460d403780023e4a01ac00101f900460008d1a800b001406b801c800b00d400c8005013e00442d89133117a1e9c01b8af7141a00741f18b231d1a196c5794037800a00d400c85b1003a1cac1f1823d164500d6002865b0022001430983570926007435487d70b9e13440998399008d004633480058076024c01380091fba00d4002802700123f7401a80110012)) (q (ReplayFast.packedGroup 6 0x482a00ec01b008a0144003802300420064049800b1396262c4f68025120a374c4b1401b8046008400c80930016005c00d80270056261405980970039009e014801b0046008400c80930016009c00c8093004a450c19482df012e026402f40298036005c00f8001002622c403380210032024c005803f138a084401e89548037007c00080131162008c0338019001600a40168025003500b600b8049016600f49058a0c8053005c033801f00420064005801d005a012401491df1052208c3d38fe10dc64454864402d802601140288021003218dc0168af11ba6012c520402d808a014401180210032024c0058113019200b417b8dd3142100b600e801f1d9a43d4030401b82260b2c38080688027008c00580130136006a013c04300b61b0a00dc0930035004e0228051000e008400c8013184a2bdc30081311ba6291a009c0490046008400c801300822bc2009c0590025002e00680350015004e19480130f65002e005802300ca024c04d89688017007c0138019000e0034028800b00063e340168035140a0bdc55a40358032002c013801711a6389a016c019001600b400f80031ec2011479f81e900a23e3416280011cd222c4006804d00460a5471687f3215603dc00b80551f9d009e0108035003a013c0138007006e007c006803b05be445414d4027804200d402480230049005e0118019002e1af435b8093000e008401c898b163a2c5457b8113004a017450b8005800a007200bc015002e009c35b8007006d005e01386bd002a29f435b8053000e007455085b1002d014e0138015012625a401183b70d6e001c554812f012a21b42044017811e005a013c7330646015c300801f009a009c1db840f24a6049c55b83d50b6a20e48e085050a5a152c02940278d6e001c01340698a3a146c07d833a80af008435b800716f5014e35b800716bd000613b8000809b0134000405184e60002022c26d0001007e00f8000805b09840004019805a0002004cf730226006a000c01d00d2015c029800d244601a42fb80010bde011402b805300a2065447480090031014603485f700ae014c39f4045808a11bc034404580d217dc034805100a6011402b873e80d30074034804f09da134c2fe406980d2015c00e4069804600342204067809e0072030c04f1a2a49542fe4027804e2cc201fc027007d017e01382bc80b7009c7cd4059804e106a002cbeb0009015e725800480a7161400240518b0e0012027c783000901363ac80048093009c5914047804e2f1a021c027135900ee0138a8c806f009c5474035804e2a2a019c027135d00c60138bc2805f009c56c402b804e25e2014c02715ad007e3ae80048023009c518400f804e28ca005c02714ca29b2001c027078900060028673000a000c01880008007001400780030002002c2c186650881003e134800e8007009c25b8f87000618b47ce40038052007c00182c500be002c0008011005e0534117802a805f002c00081ad005705ac77d4029801600040bd83c2803f095c007c0050cde001401380010016160c00f8239005209e4332866b05ce11049118fb7017e031405c80c31f4e0c7c00786a1011100a6005817b0001007e0018263000a3ce400580111cc2016c3ab825d0cca3e1c1e192ef0f5a0014000800b0b0637d470988e90056013c7db8fad049607f41b582c90f463bec0d68f9c801700143328fb3000234fc0058e61013a3e9c2ed922309a600ec05280050c161db4155400b804e098c001826f1e7200bc1a8800b088210fc061862d0052053c349400b800a34fc000860b00161db4038806f0cd6007c65780331f4e3edc00786910212170c09e80a2805f0014000866f00e201bc00f80331f6e00d49118fa70cd600bc0074035800a007c0198fb705a63df4400901d006a030c05f81e900be34fc7d680010cd60e841b8876d1f4e0fcc021800f030a1fac07585c2806b0004008844104a614a409f81a502723bea019c4d50db500be0008d3f005e3da421f402f800a27641d0401f800a34fc00080bd01820314220843d0bb619ac1d084071f4e1db43f586d31f6e003e007802510b500060028027001a000400f8e61008a09247258e51203e06f200fc005004e00340008fb3013a3e9c2ed92230172030c72581e48003001400086651a7e35bc00f84ae80030004769846f1cc200cc002846f1cc237d4008875b005e3ef4755402f895600da00fc1950091000600280151bea007c3ab866b0cca34fc25784ad0d3e00040264011804600bc4748010803f44642bb80050eae18c401a40118046004400f8367014e011c2f781930093029400c4047805e008c008801f06ce029c0a8858a805f009c00280150046004400f836702a2392c87a923d1bad004600280111c960072008c1b5003e39840a8926702c20524769810502b23ecc01181510b1617bc00888e90149007e00280df02a200bc725867300ea007c332843e805f00140a880df008e00bc3398074808f011c1318002808f009c0028bd51df6011c7d981551da619cc0534047804e2f5477d8151256206dc7ce923d01be42a40408f1d01e606940238f3908c6382a023c3550306295c1f88801203a118c21d8529027500b61c78004804719cc00240218cd60012006c6650009001e3378005803a077400a802d00e6011c02b806d000e01a4006807b0042) (q (ReplayFast.packedGroup 3 0x400c8af32416001c000800f15e60edc610800b1856216c45780051485000e00c809300160004007800313d2032458840038126002c0078025000616c404580110012284a001c0250016000c7b78ee48007002c108820700020edc0498003002600440318dd28027003c00580c912bd0046033803c8003019c0098049001e002c00f800d012600640118001006600bc012809b020222c401e80108027003c0068030801f008400c800b003e019c01180070002004c458801b003a003c58a8af70226009402e803d142d003e00d801f0002004c45880070046019c010800b002e01240238025020200f40074017802e) (ReplayFast.packedGroup 0 0x23002a00840068003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35531 : (runProg 6 (evenMask 217) (s35531,get4 s35531 0) p35531).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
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
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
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
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h63 h64 h78 h80 h84 h93 h99 h102 h106 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s35531 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5198 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),(R Z5755 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z6568 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3775,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1047 u29 29),(R (R Z5338 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z1893 u38 38),Z5860,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6890,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4391 u29 29) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),Z5478,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2074,Z6124,Z2074,Z2074⟩,⟨(R u57 Z2947 57),Z7259,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z599,Z4805,Z599,Z599⟩,⟨Z1421,(R (R Z5578 u29 29) u93 93),Z1421,Z1421⟩,⟨Z2277,Z6384,Z2277,Z2277⟩,⟨(R u126 Z3301 126),Z7682,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3550,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z895,(R (R Z5227 u29 29) u93 93),Z895,Z895⟩,⟨(R u102 Z1744 102),(R Z5774 u106 106),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2551 121),Z6656,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z304 7),Z3824,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5379 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),Z5982,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z2807 126),Z6978,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4568 u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1235,(R (R Z5509 u29 29) u93 93),Z1235,Z1235⟩,⟨(R u46 Z2149 46),Z6180,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u121 Z2963 121),Z7364,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R Z4823 u29 29) u93 93),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨(R u84 Z1440 84),(R Z5613 u106 106),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2334,Z6426,Z2334,Z2334⟩,⟨Z3326,(R Z7738 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z940 u20 20),(R Z5271 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5797,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6713,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3864,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1129,(R (R Z5423 u29 29) u93 93),Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6020,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2838,Z7062,Z2838,Z2838⟩⟩,⟨⟨Z529,Z4684,Z529,Z529⟩,⟨Z1317,(R (R Z5528 u29 29) u93 93),Z1317,Z1317⟩,⟨(R u99 Z2226 99),Z6230,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u121 Z3047 121),Z7538,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4860 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,Z5636,Z1585,Z1585⟩,⟨(R u63 Z2413 63),Z6478,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3378,Z7775,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z141,Z3703,Z141,Z141⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5308,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5829,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6843 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4040,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z5445,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2052 u38 38),(R Z6064 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2888,Z7179,Z2888,Z2888⟩⟩,⟨⟨(R u80 Z573 80),Z4780,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1372,(R (R Z5559 u29 29) u93 93),Z1372,Z1372⟩,⟨Z2252,Z6284,Z2252,Z2252⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7601,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u80 Z803 80),Z4883,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u80 Z1640 80),(R Z5670 u106 106),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2453 u127 127),Z6522,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3519,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z869,(R (R Z5208 u29 29) u93 93),Z869,Z869⟩,⟨(R u65 Z1703 65),(R Z5759 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z6586,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z268 u14 14),Z3782,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1056,Z5345,Z1056,Z1056⟩,⟨(R u102 Z1898 102),Z5954,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2755,Z6895,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4403 u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,Z5488,Z1210,Z1210⟩,⟨(R u57 Z2091 57),(R Z6132 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2951 121),Z7279,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z625 u29 29),Z4809,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1425 84),(R (R Z5584 u29 29) u93 93),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2289 u106 106),Z6398,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u126 Z3305 126),(R Z7693 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3568,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z902 84),(R (R Z5231 u29 29) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1762 u106 106),(R Z5779 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6672,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z311 7),Z3829,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1106,Z5387,Z1106,Z1106⟩,⟨(R u102 Z1966 102),(R Z5990 u28 28),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6995 u28 28),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨Z497,(R Z4583 u106 106),Z497,Z497⟩,⟨(R u121 Z1265 121),(R (R Z5514 u29 29) u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2189,Z6192,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7385,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4830,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5619,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R Z2344 u110 110),Z6434,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3337,(R Z7744 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z945 84),(R Z5275 u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1831,Z5803,Z1831,Z1831⟩,⟨(R u116 (R u99 Z2649 99) 116),(R Z6754 u28 28),(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨(R u7 Z1139 7),(R (R Z5427 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z6032,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2854,Z7112,Z2854,Z2854⟩⟩,⟨⟨(R Z541 u67 67),Z4716,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1337,(R (R (R Z5543 u29 29) u93 93) u106 106),Z1337,Z1337⟩,⟨(R u99 Z2235 99),Z6242,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u121 Z3060 121),(R Z7568 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z4864 u106 106),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5641,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u63 Z2420 63),(R Z6494 u28 28),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3385,Z7786,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3715,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5321,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1856 116),Z5835,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6852,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4240,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),Z5452,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2056 u38 38),Z6080,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u116 Z2910 116),Z7211,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4785 u29 29) u93 93),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1377,(R (R Z5563 u29 29) u93 93),Z1377,Z1377⟩,⟨Z2256,Z6354,Z2256,Z2256⟩,⟨(R u126 Z3199 126),Z7619,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4889,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u80 Z1649 80),Z5681,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2459,(R Z6534 u28 28),Z2459,Z2459⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3527,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5216,Z882,Z882⟩,⟨Z1715,(R Z5764 u106 106),Z1715,Z1715⟩,⟨(R u121 Z2535 121),Z6600,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z287 78),Z3787,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1074 u93 93),(R Z5353 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u102 Z1903 102),Z5962,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2766,Z6900,Z2766,Z2766⟩⟩,⟨⟨Z454,(R (R Z4409 u29 29) u93 93),Z454,Z454⟩,⟨(R u84 Z1220 84),Z5494,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2121 121),Z6148,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2955 121),Z7326,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4814 u29 29) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1430,Z5593,Z1430,Z1430⟩,⟨Z2293,Z6406,Z2293,Z2293⟩,⟨Z3318,Z7718,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3608,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z906 84),Z5242,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u99 Z1796 99),(R Z5784 u106 106),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 Z2589 116),Z6686,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z317 7),Z3835,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,Z5401,Z1116,Z1116⟩,⟨(R (R u102 Z1974 102) u110 110),Z5998,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2826,Z7005,Z2826,Z2826⟩⟩,⟨⟨Z505,Z4624,Z505,Z505⟩,⟨(R u121 Z1277 121),(R (R Z5518 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2213 u35 35),Z6202,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u57 Z3022 57),Z7508,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4834,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,Z5623,Z1553,Z1553⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6446,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3353,(R Z7756 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3665,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z969 u67 67),Z5285,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R Z1842 u35 35) u52 52),Z5814,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u99 Z2658 99),Z6773,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u7 Z340 7),Z3884,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5433 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6046,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2864,(R Z7131 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z546,Z4771,Z546,Z546⟩,⟨Z1341,(R (R (R Z5547 u29 29) u93 93) u106 106),Z1341,Z1341⟩,⟨Z2244,(R Z6254 u28 28),Z2244,Z2244⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7588 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z794 80),Z4869,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5647,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2432,Z6502,Z2432,Z2432⟩,⟨Z3412,Z7837,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3726,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1013 84),(R (R (R Z5330 u29 29) u93 93) u106 106),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 Z1860 116),Z5844,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6870,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4313 u29 29) u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1186,(R Z5467 u106 106),Z1186,Z1186⟩,⟨Z2061,Z6092,Z2061,Z2061⟩,⟨(R u116 Z2916 116),Z7232,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u80 Z583 80),Z4792,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1384,(R (R Z5568 u29 29) u93 93),Z1384,Z1384⟩,⟨Z2260,(R Z6362 u28 28),Z2260,Z2260⟩,⟨(R u126 Z3204 126),(R Z7648 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z827 1),Z4894,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1659,Z5691,Z1659,Z1659⟩,⟨Z2488,(R Z6548 u28 28),Z2488,Z2488⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),(R (R Z5222 u29 29) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1734 u38 38),(R Z5769 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2544 121),Z6618,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3805,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1079,(R Z5374 u106 106),Z1079,Z1079⟩,⟨Z1923,Z5974,Z1923,Z1923⟩,⟨Z2771,Z6955,Z2771,Z2771⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4416 u29 29) u93 93),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u84 Z1225 84),Z5500,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z6166,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2959 121),(R Z7354 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4819 u29 29) u93 93),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1435 84),(R Z5609 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 Z2299 46),Z6414,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3322,Z7729,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,Z5256,Z917,Z917⟩,⟨(R u99 Z1808 99),Z5792,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2626,Z6698,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z322 71),Z3860,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1125,(R (R Z5418 u29 29) u93 93),Z1125,Z1125⟩,⟨(R u7 Z1981 7),Z6012,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2831,Z7024,Z2831,Z2831⟩⟩,⟨⟨Z518,Z4652,Z518,Z518⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5524 u29 29) u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2220 99),Z6216,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨(R u57 Z3032 57),(R Z7526 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4842,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u63 Z1563 63),Z5628,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u63 Z2404 63),(R Z6456 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3372,(R Z7763 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z87,Z3690,Z87,Z87⟩,⟨(R u84 Z1001 84),Z5296,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u99 Z1848 99),Z5820,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u116 Z2695 116),Z6823,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4020,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1161 71),Z5438,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z6056,Z2030,Z2030⟩,⟨(R Z2875 u127 127),Z7146,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z561,Z4776,Z561,Z561⟩,⟨(R Z1364 u28 28),(R (R Z5553 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2248,Z6270,Z2248,Z2248⟩,⟨(R u116 Z3106 116),(R Z7593 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4874,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5666 u106 106),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2449,Z6514,Z2449,Z2449⟩,Z3420⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5334 u29 29) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1864 116),Z5850,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2735,Z6885,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4369 u29 29) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1198,(R Z5471 u106 106),Z1198,Z1198⟩,⟨(R u102 Z2070 102),Z6104,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z2939 57),(R Z7251 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u80 Z589 80),Z4800,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1390,(R (R Z5573 u29 29) u93 93),Z1390,Z1390⟩,⟨Z2264,Z6370,Z2264,Z2264⟩,⟨(R u63 Z3231 63),Z7673,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z847 65),Z4899,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1678 1),Z5702,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u80 Z2499 80),(R Z6556 u28 28),(R u80 Z2499 80),(R u80 Z2499 80)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5199,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5756 u106 106),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u57 Z2512 57),Z6572,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3776,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u29 29),Z5340,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1894 u38 38),Z5864,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6891 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4392 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),Z5479,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2081,Z6126,Z2081,Z2081⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7262,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4806,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u84 Z1422 84),(R (R Z5579 u29 29) u93 93),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2278,Z6386,Z2278,Z2278⟩,⟨(R u126 Z3302 126),(R Z7688 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3563,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R (R Z5228 u29 29) u93 93),Z897,Z897⟩,⟨(R u102 Z1750 102),(R Z5775 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2556,Z6658,Z2556,Z2556⟩⟩,⟨⟨(R u7 Z305 7),Z3826,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5380 u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1960 102),Z5984,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2809 126),Z6986,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4572 u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u57 Z1239 57),(R (R (R Z5511 u29 29) u93 93) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z6184,Z2151,Z2151⟩,⟨(R u121 Z2964 121),Z7367,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4824 u29 29) u93 93),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1443,(R Z5614 u106 106),Z1443,Z1443⟩,⟨Z2336,Z6428,Z2336,Z2336⟩,⟨Z3328,(R Z7740 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z941 u20 20),(R Z5272 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5799,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6725,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3866,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1132 7),(R (R Z5424 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z6026,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z2839 63),Z7089,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z535,Z4688,Z535,Z535⟩,⟨Z1322,(R (R Z5529 u29 29) u93 93),Z1322,Z1322⟩,⟨(R u99 Z2230 99),Z6232,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u121 Z3048 121),Z7540,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4861 u106 106),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1600 u93 93),Z5638,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u63 Z2415 63),Z6480,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3380,Z7782,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z159,Z3708,Z159,Z159⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5310,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u99 Z1853 99),Z5830,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u116 Z2700 116),(R Z6844 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4197 u29 29) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z5447,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2053 u38 38),Z6066,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7182,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z574,Z4781,Z574,Z574⟩,⟨Z1373,(R (R Z5560 u29 29) u93 93),Z1373,Z1373⟩,⟨Z2253,Z6292,Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7604,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 Z804 80),Z4884,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u80 Z1642 80),Z5673,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2454,Z6524,Z2454,Z2454⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3521,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z871,Z5210,Z871,Z871⟩,⟨(R u65 Z1704 65),(R Z5761 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),Z6588,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3783,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1062,Z5346,Z1062,Z1062⟩,⟨(R u102 Z1899 102),Z5956,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2757,Z6896,Z2757,Z2757⟩⟩,⟨⟨Z436,(R (R Z4405 u29 29) u93 93),Z436,Z436⟩,⟨(R u84 Z1213 84),Z5489,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2097 57),Z6134,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2952 121),Z7280,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4810,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1427,(R Z5588 u106 106),Z1427,Z1427⟩,⟨(R Z2290 u106 106),Z6400,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u126 Z3306 126),Z7699,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z903 84),(R (R Z5232 u29 29) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 Z1792 99),(R Z5780 u106 106),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6674,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3830,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,Z5390,Z1108,Z1108⟩,⟨(R u102 Z1969 102),(R Z5992 u28 28),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 Z2816 126),(R Z6996 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z499,(R Z4584 u106 106),Z499,Z499⟩,⟨(R u121 Z1270 121),(R (R Z5515 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R Z6194 u28 28),Z2196,Z2196⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7491 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z720 7),Z4831,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1544 126),Z5620,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2345 u110 110),Z6436,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3341,(R Z7745 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),Z5278,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1833,Z5804,Z1833,Z1833⟩,⟨(R u99 Z2651 99),Z6758,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z335 7),Z3881,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R (R Z5428 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z6034,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2855,Z7122,Z2855,Z2855⟩⟩,⟨⟨(R Z543 u67 67),Z4768,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1338,(R (R (R Z5544 u29 29) u93 93) u106 106),Z1338,Z1338⟩,⟨Z2238,Z6244,Z2238,Z2238⟩,⟨(R Z3069 u127 127),Z7572,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z4865 u106 106),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R Z1604 u127 127),Z5643,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2423,(R Z6496 u28 28),Z2423,Z2423⟩,⟨Z3386,Z7787,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3716,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1010 84),Z5324,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1857,Z5838,Z1857,Z1857⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6855,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z387,(R (R Z4259 u29 29) u93 93),Z387,Z387⟩,⟨Z1177,(R Z5464 u106 106),Z1177,Z1177⟩,⟨(R u102 Z2057 102),Z6082,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u116 Z2911 116),(R Z7217 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u80 Z579 80),Z4787,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1378,(R (R Z5564 u29 29) u93 93),Z1378,Z1378⟩,⟨Z2257,Z6356,Z2257,Z2257⟩,⟨(R u126 Z3200 126),Z7637,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4890,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1651 80),Z5683,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u46 Z2465 46),(R Z6536 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3528,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z883,Z5217,Z883,Z883⟩,⟨Z1720,(R Z5765 u106 106),Z1720,Z1720⟩,⟨(R u121 Z2538 121),Z6608,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3789,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R Z1075 u93 93),Z5356,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u102 Z1905 102),Z5964,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2767,Z6911,Z2767,Z2767⟩⟩,⟨⟨Z456,(R (R Z4411 u29 29) u93 93),Z456,Z456⟩,⟨(R u84 Z1221 84),Z5495,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2123 121),Z6150,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2956 121),Z7337,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R (R (R Z4816 u29 29) u93 93) u106 106),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u84 Z1431 84),Z5594,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2294 u106 106),Z6408,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3319,Z7720,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3609,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z909,Z5244,Z909,Z909⟩,⟨(R u99 Z1799 99),(R Z5786 u106 106),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u116 Z2602 116),Z6688,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3854,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,Z5405,Z1121,Z1121⟩,⟨(R (R u102 Z1975 102) u110 110),Z6006,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u63 Z2827 63),Z7010,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z514,Z4633,Z514,Z514⟩,⟨(R Z1282 u93 93),(R (R Z5519 u29 29) u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2214 u35 35),Z6210,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7516,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4836,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1558,Z5625,Z1558,Z1558⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6448,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3355,(R Z7759 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),Z5288,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u99 Z1845 99),Z5817,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2659 99),Z6800,(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u7 Z341 7),Z3886,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5434,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6048,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R Z2872 u127 127),(R Z7132 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z548,Z4772,Z548,Z548⟩,⟨Z1355,(R (R (R Z5548 u29 29) u93 93) u106 106),Z1355,Z1355⟩,⟨Z2245,(R Z6256 u28 28),Z2245,Z2245⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7589 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4870,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5648,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2438,Z6504,Z2438,Z2438⟩,⟨Z3413,Z7841,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3729,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5331 u29 29) u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 Z1861 116),Z5845,(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6871,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4329 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,(R Z5468 u106 106),Z1191,Z1191⟩,⟨(R u102 Z2067 102),Z6098,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u116 Z2921 116),Z7242,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u80 Z584 80),Z4794,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1386,(R (R Z5569 u29 29) u93 93),Z1386,Z1386⟩,⟨Z2261,(R Z6364 u28 28),Z2261,Z2261⟩,⟨(R u126 Z3206 126),Z7654,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4895,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1666 1),Z5696,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2489 80),(R Z6550 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z891 84),(R (R Z5223 u29 29) u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1735 u38 38),(R Z5770 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2547 121),Z6620,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u102 Z292 102),Z3806,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1082,(R Z5375 u106 106),Z1082,Z1082⟩,⟨(R u102 Z1951 102),Z5976,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u126 Z2800 126),(R Z6961 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4429 u106 106),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1226 84),Z5501,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 Z2141 46),Z6168,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u121 Z2960 121),(R Z7356 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4820 u29 29) u93 93),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u84 Z1437 84),(R Z5610 u106 106),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u46 Z2300 46),Z6416,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3323,(R Z7735 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,(R Z5268 u106 106),Z932,Z932⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5793,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R (R Z2634 u35 35) u52 52),Z6700,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩⟩,⟨⟨(R u71 Z324 71),Z3861,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1126,(R (R Z5419 u29 29) u93 93),Z1126,Z1126⟩,⟨(R u7 Z1986 7),Z6014,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2833 63),Z7031,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z519,Z4656,Z519,Z519⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5525 u29 29) u93 93),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2222,Z6218,Z2222,Z2222⟩,⟨(R u57 Z3033 57),(R Z7527 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z742 71),Z4845,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1572 63),Z5629,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2407 63),Z6460,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3373,(R Z7765 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3691,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1002 84),Z5304,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u99 Z1849 99),Z5821,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6833,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4028,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z5439,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,Z6058,Z2036,Z2036⟩,⟨(R Z2876 u127 127),Z7158,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4777,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R Z1365 u28 28),(R (R Z5554 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2249,Z6272,Z2249,Z2249⟩,⟨(R u116 Z3114 116),(R Z7594 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),Z4876,(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u80 Z1635 80),(R Z5667 u106 106),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2450 u127 127),Z6516,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3755,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R (R Z5335 u29 29) u93 93),Z1023,Z1023⟩,⟨Z1871,Z5853,Z1871,Z1871⟩,⟨Z2738,Z6887,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4371 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1202,Z5474,Z1202,Z1202⟩,⟨(R u102 Z2071 102),Z6114,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z2941 57),(R Z7252 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u80 Z590 80),Z4801,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1391,(R (R Z5574 u29 29) u93 93),Z1391,Z1391⟩,⟨Z2266,Z6378,Z2266,Z2266⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7674,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4901,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5703,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u80 Z2500 80),(R Z6558 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z5203,Z859,Z859⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5757 u106 106),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u57 Z2515 57),Z6580,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3778,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1050,(R Z5342 u106 106),Z1050,Z1050⟩,⟨(R Z1895 u38 38),Z5866,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2746,Z6892,Z2746,Z2746⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4396 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1208 u20 20),Z5481,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2083,Z6128,Z2083,Z2083⟩,⟨(R u121 Z2949 121),Z7266,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4807,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1423,(R (R Z5581 u29 29) u93 93),Z1423,Z1423⟩,⟨Z2285,Z6390,Z2285,Z2285⟩,⟨(R u126 Z3303 126),(R Z7691 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z899,(R (R Z5229 u29 29) u93 93),Z899,Z899⟩,⟨(R u102 Z1751 102),(R Z5776 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2560,Z6660,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z306 7),Z3827,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,Z5382,Z1103,Z1103⟩,⟨(R u102 Z1962 102),Z5986,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6988,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4580 u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1244 57),(R (R Z5512 u29 29) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u46 Z2154 46),Z6188,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7383,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z705,(R Z4828 u106 106),Z705,Z705⟩,⟨(R u126 Z1539 126),(R Z5615 u106 106),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2339,Z6430,Z2339,Z2339⟩,⟨Z3333,(R Z7742 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u20 20),(R Z5273 u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1818,Z5800,Z1818,Z1818⟩,⟨(R u116 Z2646 116),(R Z6738 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3868,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),(R (R Z5425 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z6028,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 Z2842 63),(R Z7097 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z538,Z4693,Z538,Z538⟩,⟨Z1328,(R (R Z5530 u29 29) u93 93),Z1328,Z1328⟩,⟨(R u99 Z2232 99),Z6238,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u121 Z3058 121),Z7552,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4862 u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5639,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u63 Z2417 63),Z6484,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3382,Z7783,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3712,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),(R (R Z5313 u29 29) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5832,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6845 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4199 u29 29) u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1172 71),Z5449,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2054 u38 38),Z6068,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7185,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z575,Z4782,Z575,Z575⟩,⟨Z1375,(R (R Z5561 u29 29) u93 93),Z1375,Z1375⟩,⟨Z2254,Z6350,Z2254,Z2254⟩,⟨(R u126 Z3195 126),Z7606,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u80 Z809 80),Z4886,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u80 Z1644 80),Z5676,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u46 Z2455 46),Z6530,(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,(R Z5212 u106 106),Z873,Z873⟩,⟨Z1712,(R Z5762 u106 106),Z1712,Z1712⟩,⟨(R u57 Z2524 57),Z6592,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R Z270 u38 38),Z3784,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1070 u93 93),Z5347,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u102 Z1900 102),Z5958,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2758,Z6897,Z2758,Z2758⟩⟩,⟨⟨Z440,(R (R Z4407 u29 29) u93 93),Z440,Z440⟩,⟨(R u84 Z1215 84),Z5490,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2099 57),Z6136,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2953 121),Z7314,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4811,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u84 Z1428 84),Z5589,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2291 u106 106),Z6402,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3315 u127 127),Z7701,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3572,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z904 84),(R (R Z5233 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u99 Z1793 99),(R Z5781 u106 106),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6676,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3832,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1110,Z5394,Z1110,Z1110⟩,⟨(R (R u102 Z1971 102) u110 110),Z5994,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6997 u28 28),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z500,Z4600,Z500,Z500⟩,⟨(R u121 Z1271 121),(R (R Z5516 u29 29) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2202,(R Z6196 u28 28),Z2202,Z2202⟩,⟨(R u57 Z3020 57),Z7495,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4832,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5621,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2346 u110 110),Z6438,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3351,(R Z7754 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3661,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z5279,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1836,Z5807,Z1836,Z1836⟩,⟨(R u99 Z2655 99),Z6760,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z337 7),Z3882,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5429 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6036,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2858,Z7124,Z2858,Z2858⟩⟩,⟨⟨(R Z544 u67 67),Z4769,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨Z1339,(R (R (R Z5545 u29 29) u93 93) u106 106),Z1339,Z1339⟩,⟨Z2242,Z6248,Z2242,Z2242⟩,⟨Z3071,(R Z7578 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u80 Z790 80),(R Z4866 u106 106),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5644,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2428,Z6498,Z2428,Z2428⟩,⟨Z3388,Z7791,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3719,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5327 u29 29) u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 Z1858 116),Z5841,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6857,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4275 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,(R Z5465 u106 106),Z1182,Z1182⟩,⟨(R u102 Z2058 102),Z6084,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2912,Z7221,Z2912,Z2912⟩⟩,⟨⟨Z581,(R Z4789 u106 106),Z581,Z581⟩,⟨Z1379,(R (R Z5566 u29 29) u93 93),Z1379,Z1379⟩,⟨Z2258,Z6358,Z2258,Z2258⟩,⟨(R u126 Z3201 126),Z7639,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4891,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u80 Z1652 80),Z5687,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2485,(R Z6538 u28 28),Z2485,Z2485⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3530,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z5218,Z884,Z884⟩,⟨Z1726,(R Z5766 u106 106),Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z6610,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u102 Z289 102),Z3801,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1076,Z5361,Z1076,Z1076⟩,⟨Z1911,Z5966,Z1911,Z1911⟩,⟨Z2769,Z6926,Z2769,Z2769⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4412 u29 29) u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1222,Z5496,Z1222,Z1222⟩,⟨(R u121 Z2125 121),Z6152,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2957 121),Z7347,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z4817 u29 29) u93 93),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1433,Z5596,Z1433,Z1433⟩,⟨Z2295,(R Z6410 u28 28),Z2295,Z2295⟩,⟨Z3320,Z7722,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3611,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,(R Z5248 u106 106),Z910,Z910⟩,⟨(R u99 Z1803 99),Z5790,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨Z2611,Z6690,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z320 71),Z3858,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1123,Z5409,Z1123,Z1123⟩,⟨(R (R u102 Z1976 102) u110 110),Z6008,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨Z2828,Z7022,Z2828,Z2828⟩⟩,⟨⟨Z515,Z4636,Z515,Z515⟩,⟨Z1288,(R (R (R Z5522 u29 29) u93 93) u106 106),Z1288,Z1288⟩,⟨(R u99 Z2217 99),Z6212,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7518,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z4839 u106 106),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1559,Z5626,Z1559,Z1559⟩,⟨Z2401,Z6452,Z2401,Z2401⟩,⟨Z3357,(R Z7760 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z999 84),Z5289,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 Z1846 99),Z5818,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u116 Z2693 116),(R Z6808 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z3993 u29 29) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),Z5436,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6050,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R Z2873 u127 127),(R Z7133 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z550,(R Z4774 u106 106),Z550,Z550⟩,⟨Z1358,(R (R (R Z5549 u29 29) u93 93) u106 106),Z1358,Z1358⟩,⟨Z2246,Z6260,Z2246,Z2246⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7591 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),Z4872,(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5663 u106 106),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2440,Z6510,Z2440,Z2440⟩,⟨Z3415,Z7850,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3732,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5332 u29 29) u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1862,Z5847,Z1862,Z1862⟩,⟨(R u116 Z2713 116),Z6873,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4331 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1196,(R Z5469 u106 106),Z1196,Z1196⟩,⟨(R u102 Z2068 102),Z6100,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u116 Z2923 116),Z7244,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u80 Z585 80),Z4796,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1388,(R (R Z5570 u29 29) u93 93),Z1388,Z1388⟩,⟨Z2262,Z6366,Z2262,Z2262⟩,⟨(R u126 Z3208 126),Z7656,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4896,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1668 1),Z5698,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2490 80),(R Z6552 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3547,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5225 u29 29) u93 93) u106 106),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1737 u38 38),(R Z5771 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2548 121),Z6626,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3821,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1088,(R Z5376 u106 106),Z1088,Z1088⟩,⟨(R u102 Z1953 102),Z5978,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u126 Z2803 126),Z6965,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u78 Z472 78),Z4492,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1227 84),Z5503,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2143 46),Z6172,(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u121 Z2961 121),(R Z7357 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),(R (R Z4821 u29 29) u93 93),(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u84 Z1438 84),(R Z5611 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u46 Z2304 46),Z6418,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3324,(R Z7736 u28 28),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R Z5269 u106 106),Z935,Z935⟩,⟨(R u99 (R Z1814 u67 67) 99),Z5794,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R Z2635 u52 52),Z6706,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z325 71),Z3862,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1127,(R (R (R Z5421 u29 29) u93 93) u106 106),Z1127,Z1127⟩,⟨(R u7 Z1987 7),Z6016,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2836 63),(R Z7043 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z523,Z4664,Z523,Z523⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5526 u29 29) u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u99 Z2223 99),Z6220,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R u57 Z3034 57),Z7533,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z745 71),Z4847,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1574 u29 29),Z5634,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u63 Z2409 63),Z6472,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3375,Z7770,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3696,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5305,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5824,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u116 Z2697 116),(R Z6839 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4032,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z5440,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2047,Z6060,Z2047,Z2047⟩,⟨(R Z2877 u127 127),Z7159,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4778,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1369,(R (R Z5555 u29 29) u93 93),Z1369,Z1369⟩,⟨Z2250,Z6276,Z2250,Z2250⟩,⟨(R u116 Z3117 116),(R Z7596 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z4877,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1637,(R Z5668 u106 106),Z1637,Z1637⟩,⟨(R Z2451 u127 127),Z6518,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3756,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1044 u29 29),(R (R Z5336 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1885,Z5854,Z1885,Z1885⟩,⟨(R (R Z2740 u54 54) u61 61),Z6888,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4383 u29 29) u93 93) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1203 u20 20),Z5475,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2072 102),Z6118,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z2945 57),(R Z7253 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 Z591 80),(R Z4803 u106 106),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1392,(R (R Z5575 u29 29) u93 93),Z1392,Z1392⟩,⟨Z2273,Z6380,Z2273,Z2273⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7675,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z5193,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R Z5753 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u110 110),(R Z6560 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3517,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5205,Z864,Z864⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5758 u106 106),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u57 Z2516 57),Z6584,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨Z247,Z3780,Z247,Z247⟩,⟨Z1053,Z5344,Z1053,Z1053⟩,⟨Z1897,Z5869,Z1897,Z1897⟩,⟨Z2749,Z6893,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4399 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),Z5484,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2086 57),(R Z6130 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2950 121),Z7278,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),Z4808,(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1424,(R (R Z5582 u29 29) u93 93),Z1424,Z1424⟩,⟨Z2287,Z6392,Z2287,Z2287⟩,⟨(R u126 Z3304 126),(R Z7692 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3566,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z901 84),(R (R Z5230 u29 29) u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1757 102),(R Z5777 u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2570,Z6664,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z308 7),Z3828,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1105,Z5383,Z1105,Z1105⟩,⟨(R u102 Z1963 102),Z5988,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u126 Z2813 126),(R Z6992 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z493,(R Z4581 u106 106),Z493,Z493⟩,⟨(R u57 Z1245 57),(R (R Z5513 u29 29) u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2160 u58 58),Z6190,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7384,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4829,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1541 126),Z5618,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2342 u110 110),Z6432,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3335,(R Z7743 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z943,(R Z5274 u106 106),Z943,Z943⟩,⟨Z1829,Z5802,Z1829,Z1829⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6742,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3875,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5426 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u99 (R u71 Z2010 71) 99),Z6030,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2848,Z7101,Z2848,Z2848⟩⟩,⟨⟨(R Z540 u67 67),Z4709,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1336,(R (R (R Z5542 u29 29) u93 93) u106 106),Z1336,Z1336⟩,⟨(R u99 Z2233 99),Z6240,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u121 Z3059 121),Z7553,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z4863 u106 106),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5640,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u63 Z2418 63),Z6492,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3384,Z7784,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z163,Z3713,Z163,Z163⟩,⟨(R u84 Z1008 84),(R Z5317 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1855,Z5833,Z1855,Z1855⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6850,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4236,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1174 71),Z5451,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2055,Z6070,Z2055,Z2055⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7209,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u80 Z577 80),Z4784,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1376,(R (R Z5562 u29 29) u93 93),Z1376,Z1376⟩,⟨Z2255,Z6352,Z2255,Z2255⟩,⟨(R u126 Z3197 126),Z7618,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z811,Z4887,Z811,Z811⟩,⟨(R u80 Z1646 80),Z5678,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u46 Z2456 46),Z6532,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3524,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z881,Z5213,Z881,Z881⟩,⟨Z1714,(R Z5763 u106 106),Z1714,Z1714⟩,⟨(R u57 Z2525 57),Z6598,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3786,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨(R Z1073 u93 93),Z5349,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u102 Z1902 102),Z5960,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2761,Z6898,Z2761,Z2761⟩⟩,⟨⟨Z443,(R (R Z4408 u29 29) u93 93),Z443,Z443⟩,⟨(R u84 Z1219 84),Z5492,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2105,Z6146,Z2105,Z2105⟩,⟨(R u121 Z2954 121),(R Z7322 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z638,(R (R Z4813 u29 29) u93 93),Z638,Z638⟩,⟨(R u84 Z1429 84),Z5591,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2292 u106 106),Z6404,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3317,Z7704,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨(R u84 Z905 84),(R Z5237 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u99 Z1794 99),(R Z5783 u106 106),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6680,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z3833,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z5398,Z1114,Z1114⟩,⟨(R (R u102 Z1972 102) u110 110),Z5996,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2825,Z7003,Z2825,Z2825⟩⟩,⟨⟨Z503,Z4604,Z503,Z503⟩,⟨(R u121 Z1276 121),(R (R Z5517 u29 29) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u35 35),Z6200,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u57 Z3021 57),Z7506,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4833,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5622,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6440,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3352,(R Z7755 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3663,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),Z5283,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1839 u35 35) u52 52),Z5811,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u99 Z2656 99),(R Z6769 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z338 7),Z3883,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),Z5431,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z6040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2863,(R Z7128 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4770 u29 29) u93 93),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1340,(R (R (R Z5546 u29 29) u93 93) u106 106),Z1340,Z1340⟩,⟨Z2243,Z6252,Z2243,Z2243⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7582,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z791 80),Z4868,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1606,Z5645,Z1606,Z1606⟩,⟨Z2429,Z6500,Z2429,Z2429⟩,⟨Z3390,Z7793,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3725,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5328 u29 29) u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1859,Z5843,Z1859,Z1859⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6869,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4283,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,(R Z5466 u106 106),Z1184,Z1184⟩,⟨(R u102 Z2059 102),Z6086,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2914,Z7223,Z2914,Z2914⟩⟩,⟨⟨Z582,Z4790,Z582,Z582⟩,⟨Z1381,(R (R Z5567 u29 29) u93 93),Z1381,Z1381⟩,⟨Z2259,Z6360,Z2259,Z2259⟩,⟨(R u126 Z3203 126),(R Z7646 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4892,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1654,Z5689,Z1654,Z1654⟩,⟨(R u80 Z2487 80),(R Z6546 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),Z5219,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1732,(R Z5768 u106 106),Z1732,Z1732⟩,⟨(R u121 Z2542 121),Z6614,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u78 Z290 78),Z3803,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1077,(R Z5373 u106 106),Z1077,Z1077⟩,⟨Z1914,Z5968,Z1914,Z1914⟩,⟨Z2770,Z6953,Z2770,Z2770⟩⟩,⟨⟨Z464,(R (R Z4415 u29 29) u93 93),Z464,Z464⟩,⟨Z1223,Z5499,Z1223,Z1223⟩,⟨(R u121 Z2126 121),Z6160,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2958 121),(R Z7353 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R (R Z4818 u29 29) u93 93),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨(R u84 Z1434 84),(R Z5608 u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u46 Z2297 46),(R Z6412 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3321,Z7727,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z915,Z5251,Z915,Z915⟩,⟨(R u99 Z1805 99),Z5791,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2613,Z6692,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z3859,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1124,Z5415,Z1124,Z1124⟩,⟨Z1977,Z6010,Z1977,Z1977⟩,⟨(R u63 Z2830 63),Z7023,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z517,Z4644,Z517,Z517⟩,⟨Z1296,(R (R Z5523 u29 29) u93 93),Z1296,Z1296⟩,⟨Z2219,Z6214,Z2219,Z2219⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7525 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4840,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u63 Z1560 63),Z5627,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2402,(R Z6454 u28 28),Z2402,Z2402⟩,⟨Z3359,(R Z7762 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5290,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5819,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 Z2694 116),Z6812,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z3995 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5437,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6052,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2874,Z7139,Z2874,Z2874⟩⟩,⟨⟨Z555,Z4775,Z555,Z555⟩,⟨Z1361,(R (R Z5551 u29 29) u93 93),Z1361,Z1361⟩,⟨Z2247,Z6264,Z2247,Z2247⟩,⟨(R u116 Z3105 116),(R Z7592 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4873,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5665 u106 106),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2448 u127 127),Z6512,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3752,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5333 u29 29) u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 Z1863 116),Z5848,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2719,Z6884,Z2719,Z2719⟩⟩,⟨⟨(R u1 Z405 1),Z4359,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1197,(R Z5470 u106 106),Z1197,Z1197⟩,⟨(R u102 Z2069 102),Z6102,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z2928,(R Z7248 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z587,(R (R Z4799 u29 29) u93 93),Z587,Z587⟩,⟨Z1389,(R (R Z5572 u29 29) u93 93),Z1389,Z1389⟩,⟨Z2263,Z6368,Z2263,Z2263⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7661,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4898,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1677 1),Z5699,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u80 Z2498 80),(R Z6554 u28 28),(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3548,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R (R Z5226 u29 29) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1739 102),(R Z5772 u106 106),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2550 121),Z6628,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3823,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5377 u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1954 102),Z5980,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z6976,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u78 Z477 78),Z4500,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1232,Z5506,Z1232,Z1232⟩,⟨(R u46 Z2147 46),Z6178,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u121 Z2962 121),(R Z7358 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R (R Z4822 u29 29) u93 93),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1439,(R Z5612 u106 106),Z1439,Z1439⟩,⟨Z2310,Z6420,Z2310,Z2310⟩,⟨Z3325,(R Z7737 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z938 u20 20),(R Z5270 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5796,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6708,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3863,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1128,(R (R Z5422 u29 29) u93 93),Z1128,Z1128⟩,⟨(R u7 Z1992 7),Z6018,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2837,Z7047,Z2837,Z2837⟩⟩,⟨⟨Z526,Z4683,Z526,Z526⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5527 u29 29) u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2224 99),Z6224,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u121 Z3046 121),Z7535,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4859 u106 106),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1584,Z5635,Z1584,Z1584⟩,⟨(R u63 Z2411 63),Z6476,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3376,Z7772,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3699,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),Z5307,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 Z1851 99),Z5828,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u116 Z2698 116),(R Z6842 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4036,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1167 71),(R Z5444 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2049,(R Z6062 u28 28),Z2049,Z2049⟩,⟨Z2878,Z7160,Z2878,Z2878⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4779,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1370,(R (R Z5556 u29 29) u93 93),Z1370,Z1370⟩,⟨Z2251,Z6280,Z2251,Z2251⟩,⟨Z3120,Z7599,Z3120,Z3120⟩⟩,⟨⟨(R u80 Z802 80),Z4878,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u80 Z1638 80),(R Z5669 u106 106),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2452 u127 127),Z6520,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3763,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R (R Z5337 u29 29) u93 93),Z1046,Z1046⟩,⟨Z1888,Z5857,Z1888,Z1888⟩,⟨(R (R Z2741 u54 54) u61 61),Z6889,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4384 u29 29) u93 93) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1204 u20 20),Z5476,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2073,Z6120,Z2073,Z2073⟩,⟨(R u57 Z2946 57),(R Z7254 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z596,Z4804,Z596,Z596⟩,⟨Z1393,(R (R Z5577 u29 29) u93 93),Z1393,Z1393⟩,⟨Z2274,Z6382,Z2274,Z2274⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7677,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5194 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R Z5754 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z6566 u28 28),Z2507,Z2507⟩,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35531 ok35531)
