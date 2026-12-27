import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s20427 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 1035944469373550632) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16644513974) (lf 114359142547476) (lf 16644513974) (lf 16644513974)) (lf 1071986469458690250) (lf 1116992772475125814)) (node (node (lf 46732801155093) (lf 1116992771199516724) (lf 46732801155093) (lf 46732801155093)) (node (lf 56629748359235) (lf 972865490509299734) (lf 56629748359235) (lf 56629748359235)) (lf 7986667575) (lf 136347495235608)) (node (node (lf 15235063971) (lf 7896161326730020814902) (lf 15235063971) (lf 15235063971)) (node (lf 14698569923) (lf 972878686393663544) (lf 14698569923) (lf 14698569923)) (lf 3424597) (lf 1117010363385823256)) (node (node (lf 16040583343) (lf 981896874993221704) (lf 16040583343) (lf 16040583343)) (lf 14832853149) (lf 117656804573208) (lf 7822338307344378200092))) (node (node (node (lf 2483200005) (lf 963864884029063212) (lf 2483200005) (lf 2483200005)) (node (lf 106115691405495) (lf 972868788373094438) (lf 106115691405495) (lf 106115691405495)) (lf 16040943847) (lf 117656804573256)) (node (node (lf 7896026205551422750854) (lf 117653516124212) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 129206375243971) (lf 936857584211116054) (lf 129206375243971) (lf 129206375243971)) (lf 1941725) (lf 126450682724376)) (node (node (lf 125355399856260) (lf 8633941019886220738618) (lf 125355399856260) (lf 125355399856260)) (node (lf 9002984002601856041108) (lf 7969903268128231079992) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3514795) (lf 6715389547731715719196)) (node (node (lf 1387139475112869924) (lf 1026940568519524424) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 14497218720) (lf 1026906486276390940) (lf 9150611967044938924060))) (node (node (node (lf 112711552835717) (lf 8412580083304722071596) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115691389089) (lf 972865490375082004) (lf 106115691389089) (lf 106115691389089)) (lf 1941713) (lf 1117010364392734806)) (node (node (lf 120409073868947) (lf 981902372551442484) (lf 120409073868947) (lf 120409073868947)) (node (lf 121509793849541) (lf 114362498154566) (lf 121509793849541) (lf 121509793849541)) (lf 3375405) (lf 954865381221548056)) (node (node (lf 129204227498147) (lf 1026926274868215872) (lf 129204227498147) (lf 129204227498147)) (lf 9076770979996205891734) (lf 3539307) (lf 1026906483658752028)) (node (node (lf 105015642841239) (lf 9150639015030982262860) (lf 105015642841239) (lf 105015642841239)) (lf 1603336999258325028) (lf 128651921014824) (lf 126450682724392))) (node (node (node (lf 927837191354269830) (lf 9150539918246993887276) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 14161633475) (lf 7969822183543728963604) (lf 14161633475) (lf 14161633475)) (lf 2023651) (lf 1035913683047514136)) (node (node (lf 990879889489084556) (lf 8043645207327418089526) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1071971074416656582) (lf 972874287676063782) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 3506491) (lf 119852807815192)) (node (node (lf 130304007577741) (lf 8043744292016778559552) (lf 130304007577741) (lf 130304007577741)) (lf 14564384981) (lf 3187075) (lf 864776895194464284)) (node (node (lf 66524279136297) (lf 1103483073708097556) (lf 66524279136297) (lf 66524279136297)) (lf 16040911047) (lf 9328721972) (lf 1053947873035026472)))) (node (node (node (node (lf 1335429) (lf 1026938369496236072) (lf 1335429) (lf 1335429)) (node (lf 1414164371814629418) (lf 114359276765206) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 1071985919098699946) (lf 963872584167505978)) (node (node (lf 954848892909928580) (lf 963872580610506804) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1035941177349128326) (lf 6789149499130388987926) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712130743) (lf 954857684640038936)) (node (node (lf 12013887651) (lf 9150539923744552026166) (lf 12013887651) (lf 12013887651)) (node (lf 48933972369429) (lf 909835988191756358) (lf 48933972369429) (lf 48933972369429)) (lf 3359063) (lf 1117021358502264856)) (node (node (lf 12953460909) (lf 1117004865827602504) (lf 12953460909) (lf 12953460909)) (lf 14832804045) (lf 136348502523928) (lf 7896161312436369653788))) (node (node (node (lf 11074183301) (lf 7084369473998944649260) (lf 11074183301) (lf 11074183301)) (node (lf 106115691372703) (lf 114361558466616) (lf 106115691372703) (lf 106115691372703)) (lf 1958119) (lf 125353386082376)) (node (node (lf 5972893719) (lf 128649974579252) (lf 5972893719) (lf 5972893719)) (node (lf 8043708269824413548682) (lf 6789149501329412243482) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16510730430) (lf 864791188308672536)) (node (node (lf 819750800901554310) (lf 981886979388538938) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 52232775721031) (lf 972891881875374148) (lf 52232775721031) (lf 52232775721031)) (lf 3457381) (lf 7822194192156302082076)) (node (node (lf 1499191) (lf 1035953265466703944) (lf 1499191) (lf 1499191)) (lf 7181475939) (lf 9060122664) (lf 954857684640038952))) (node (node (node (lf 918828891447050372) (lf 918828887084433452) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115624272032) (lf 792724803814735892) (lf 106115624272032) (lf 106115624272032)) (lf 130857723101360) (lf 1053967666190827620)) (node (node (lf 8043618171440365453450) (lf 1053967664244621364) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 121509793800333) (lf 828759099465728036) (lf 121509793800333) (lf 121509793800333)) (lf 3391797) (lf 1116994970222805016)) (node (node (lf 8633913991695816810634) (lf 7822338327135587500096) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 48934106603593) (lf 3391859) (lf 6863008536317934354460)) (node (node (lf 9076626847213796245654) (lf 8634103163766457532500) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15906676933) (lf 837764098019508268) (lf 100060390408232))) (node (node (node (lf 10403094675) (lf 9150611975841031946284) (lf 10403094675) (lf 10403094675)) (node (lf 55530505183301) (lf 882786897133862932) (lf 55530505183301) (lf 55530505183301)) (lf 1859763) (lf 3489988632)) (node (node (lf 10805829783) (lf 9150449851752004452406) (lf 10805829783) (lf 10805829783)) (node (lf 1712333) (lf 936849888703348774) (lf 1712333) (lf 1712333)) (lf 3162439) (lf 954875276826345496)) (node (node (lf 1062946280693907596) (lf 9150548936441364922432) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 136354006221012) (lf 9060024344) (lf 8412580074508629049372)) (node (node (lf 66524816023605) (lf 1103500666028621846) (lf 66524816023605) (lf 66524816023605)) (lf 9076870067985174806694) (lf 136348502523956) (lf 117653516124200)))) (node (node (node (node (lf 1597575) (lf 1117018059967332392) (lf 1597575) (lf 1597575)) (node (lf 105015911276699) (lf 93469226926122) (lf 105015911276699) (lf 105015911276699)) (lf 15906726061) (lf 105562176553024)) (node (node (lf 116558702747780) (lf 963875879145439284) (lf 116558702747780) (lf 116558702747780)) (node (lf 48933166964805) (lf 972874286602321942) (lf 48933166964805) (lf 48933166964805)) (lf 16577650871) (lf 102258474123288)) (node (node (lf 29140078370853) (lf 9150566945342316298294) (lf 29140078370853) (lf 29140078370853)) (node (lf 1531270608053633044) (lf 114362766721098) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3342681) (lf 864776894657396764)) (node (node (lf 3959857203) (lf 1035944469373550664) (lf 3959857203) (lf 3959857203)) (lf 23488880726) (lf 85771235524636) (lf 8634031075386093895708))) (node (node (node (lf 1368199) (lf 8043600165833586163756) (lf 1368199) (lf 1368199)) (node (lf 12819325111) (lf 6272568606372032331796) (lf 12819325111) (lf 12819325111)) (lf 16040943823) (lf 136348502523976)) (node (node (lf 1269787) (lf 1053954470104891444) (lf 1269787) (lf 1269787)) (node (lf 8634058124478159274122) (lf 96768030408740) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3260675) (lf 963870381587218456)) (node (node (lf 8486322024707295297670) (lf 1116994970222919738) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 52232641372183) (lf 972891882009591878) (lf 52232641372183) (lf 52232641372183)) (lf 3408231) (lf 819740897712701468)) (node (node (lf 93696104730989123407855654) (lf 1117019159478976584) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 15369789603) (lf 102263909990440) (lf 100059182432296))) (node (node (node (lf 1433739) (lf 1026915279751938092) (lf 1433739) (lf 1433739)) (node (lf 4765294659) (lf 936839991890591764) (lf 4765294659) (lf 4765294659)) (lf 811091) (lf 774704900767711256)) (node (node (lf 156132597514260) (lf 1117021358502264884) (lf 156132597514260) (lf 156132597514260)) (node (lf 8707854107422429315212) (lf 7305739405685070168100) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3522869) (lf 963875879145439256)) (node (node (lf 164929764409380) (lf 8633995066380284166208) (lf 164929764409380) (lf 164929764409380)) (lf 48934106505241) (lf 3539315) (lf 7822239228152575868956)) (node (node (lf 35737953558581) (lf 9150639019429028773972) (lf 35737953558581) (lf 35737953558581)) (lf 1892455) (lf 981879286095626284) (lf 1116992771199516712))) (node (node (node (lf 12013723795) (lf 100060390408244) (lf 12013723795) (lf 12013723795)) (node (lf 125908377182341) (lf 891794096388620308) (lf 125908377182341) (lf 125908377182341)) (lf 2007269) (lf 4832165912)) (node (node (lf 12819095703) (lf 981884780365283382) (lf 12819095703) (lf 12819095703)) (node (lf 6107619411) (lf 7453367402570055188518) (lf 6107619411) (lf 6107619411)) (lf 3490121) (lf 981901273039798296)) (node (node (lf 11879702695) (lf 9150566950839874437184) (lf 11879702695) (lf 11879702695)) (lf 121510733373595) (lf 9328558104) (lf 918820090991411228)) (node (node (lf 35737953443865) (lf 1103490773510832196) (lf 35737953443865) (lf 35737953443865)) (lf 2040037) (lf 100064618414134) (lf 136347495497768)))) (node (node (node (node (lf 1335443) (lf 837764092583641132) (lf 1335443) (lf 1335443)) (node (lf 104466155389082) (lf 828752500785348644) (lf 104466155389082) (lf 104466155389082)) (lf 15906676941) (lf 1116998269764829248)) (node (node (lf 819742003734659206) (lf 1053947873035026484) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1477229061188665412) (lf 936849887629606934) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 16711884985) (lf 116553870114840)) (node (node (lf 125905692565667) (lf 9150639002936354357302) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311307415701) (lf 7969876246530466807864) (lf 119311307415701) (lf 119311307415701)) (lf 3473755) (lf 963856087935942684)) (node (node (lf 12550824099) (lf 1026938369496236104) (lf 12550824099) (lf 12550824099)) (lf 14564335777) (lf 85771235688476) (lf 9150548916650155622428))) (node (node (node (lf 1155211) (lf 7527136367765052981292) (lf 1155211) (lf 1155211)) (node (lf 12819292319) (lf 6125012668180596998164) (lf 12819292319) (lf 12819292319)) (lf 16040960177) (lf 981901276328181844)) (node (node (lf 102814874558611) (lf 1026937269984591924) (lf 102814874558611) (lf 102814874558611)) (node (lf 22280773700) (lf 118759068270680) (lf 22280773700) (lf 22280773700)) (lf 3326231) (lf 1053942375476805656)) (node (node (lf 1400875) (lf 918839882200711232) (lf 1400875) (lf 1400875)) (lf 118211661586583) (lf 3391851) (lf 918820090991247388)) (node (node (lf 105015777091763) (lf 9150548943038434689100) (lf 105015777091763) (lf 105015777091763)) (lf 8634112179769926238370) (lf 112159514787880) (lf 112155286732840))) (node (node (node (lf 1695879) (lf 9150503889449974857772) (lf 1695879) (lf 1695879)) (node (lf 15235326147) (lf 972874286468104212) (lf 15235326147) (lf 15235326147)) (lf 2023669) (lf 85766739034136)) (node (node (lf 88521223348365) (lf 864791188845625398) (lf 88521223348365) (lf 88521223348365)) (node (lf 16040730831) (lf 936857585150640164) (lf 16040730831) (lf 16040730831)) (lf 3522871) (lf 1116998268757737496)) (node (node (lf 97318390292621) (lf 8412670166292385923136) (lf 97318390292621) (lf 97318390292621)) (lf 66526426865689) (lf 3449251) (lf 9150404801462079504412)) (node (node (lf 35737953558569) (lf 9150639022727563657306) (lf 35737953558569) (lf 35737953558569)) (lf 13208400238163494748198) (lf 100064886702132) (lf 105557948629032))) (node (node (node (lf 1220629) (lf 981884780365135924) (lf 1220629) (lf 1220629)) (node (lf 1026937276495052932) (lf 6051225692985136201750) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8121147479) (lf 119852807553048)) (node (node (lf 105563922088092) (lf 1116992771199664182) (lf 105563922088092) (lf 105563922088092)) (node (lf 14295916691) (lf 7969885243834116915238) (lf 14295916691) (lf 14295916691)) (lf 3490125) (lf 1117009263874179096)) (node (node (lf 12819226795) (lf 8634112159970596012096) (lf 12819226795) (lf 12819226795)) (lf 990912328639266970) (lf 105562176487448) (lf 1026906483658915868)) (node (node (lf 136902151184567) (lf 134703462727750) (lf 136902151184567) (lf 136902151184567)) (lf 1630363545429098538) (lf 981884783653765174) (lf 1117004865827602472))))) (node (node (node (node (node (lf 1106053) (lf 1053958868151468072) (lf 1106053) (lf 1106053)) (node (lf 136352328261814) (lf 693636815382593558) (lf 136352328261814) (lf 136352328261814)) (lf 1071986469458690218) (lf 102263641669690)) (node (node (lf 46732801187861) (lf 864793387331960884) (lf 46732801187861) (lf 46732801187861)) (node (lf 56630687899719) (lf 792723704437309462) (lf 56630687899719) (lf 56630687899719)) (lf 2040055) (lf 94561490010136)) (node (node (lf 11476983971) (lf 8043735279319965663286) (lf 11476983971) (lf 11476983971)) (node (lf 14698569875) (lf 891820490170613828) (lf 14698569875) (lf 14698569875)) (lf 3473749) (lf 1035947767908483096)) (node (node (lf 106114751783085) (lf 1026932871938015304) (lf 106114751783085) (lf 106114751783085)) (lf 1810645) (lf 117657073008664) (lf 8486421093999130017820))) (node (node (node (lf 10000375941) (lf 1035922479140732972) (lf 10000375941) (lf 10000375941)) (node (lf 106115691405487) (lf 828755799320231978) (lf 106115691405487) (lf 106115691405487)) (lf 1958123) (lf 117657073008712)) (node (node (lf 1677910037) (lf 119852807815220) (lf 1677910037) (lf 1677910037)) (node (lf 129207314784459) (lf 8781559988681230073878) (lf 129207314784459) (lf 129207314784459)) (lf 16376496348) (lf 128649974415384)) (node (node (lf 1026915284114751620) (lf 918836583665827898) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9003002017000365523092) (lf 936857587298123844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3375461) (lf 7084324429206577840156)) (node (node (lf 1387139475112869908) (lf 1035947767908483144) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 120960776274080) (lf 1053928084040663068) (lf 8634112140179386712092))) (node (node (node (lf 112711552966797) (lf 8486367059599694495788) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691323553) (lf 87970863104020) (lf 106115691323553) (lf 106115691323553)) (lf 1941681) (lf 1053962168901124186)) (node (node (lf 6862900449933387776138) (lf 1053959967663112244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 121510062301381) (lf 792724804888477732) (lf 121510062301381) (lf 121510062301381)) (lf 3457325) (lf 963872580610506776)) (node (node (lf 129205167038635) (lf 1035933474257174592) (lf 129205167038635) (lf 129205167038635)) (lf 1108004270018969750) (lf 3285391) (lf 1035913683047710748)) (node (node (lf 7010591510958326464662) (lf 9150548947436481200212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1603336999258325028) (lf 128652189450280) (lf 128649974415400))) (node (node (node (lf 1543675923) (lf 8634040091381441675308) (lf 1543675923) (lf 1543675923)) (node (lf 15235375299) (lf 7305793440084505690132) (lf 15235375299) (lf 15235375299)) (lf 2023635) (lf 1053928081825431576)) (node (node (lf 990878240020267148) (lf 8412580088802280210486) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027448525) (lf 7231952430489609371686) (lf 14027448525) (lf 14027448525)) (lf 3522875) (lf 125351037042712)) (node (node (lf 130303739076749) (lf 8412679173491640680512) (lf 130303739076749) (lf 130303739076749)) (lf 136903762043093) (lf 3416479) (lf 7527136358968959959068)) (node (node (lf 66524279136281) (lf 1103489670777962516) (lf 66524279136281) (lf 66524279136281)) (lf 16040911015) (lf 116557561364532) (lf 1116998268757737512)))) (node (node (node (node (lf 1597573) (lf 1035945568885194792) (lf 1597573) (lf 1597573)) (node (lf 1414164371814629402) (lf 747682209934393370) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1941739) (lf 1026922978950807610)) (node (node (lf 116558702747794) (lf 105557948629044) (lf 116558702747794) (lf 116558702747794)) (node (lf 1035945575395639430) (lf 7969741119849947774998) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2023655) (lf 963864884028997656)) (node (node (lf 15235113123) (lf 8634040096878999814198) (lf 15235113123) (lf 15235113123)) (node (lf 48933972254741) (lf 114362498285638) (lf 48933972254741) (lf 48933972254741)) (lf 3408215) (lf 774704900767809564)) (node (node (lf 105564995961004) (lf 963886874261880904) (lf 105564995961004) (lf 105564995961004)) (lf 14832803997) (lf 85770966990876) (lf 8043735265026314502172))) (node (node (node (lf 13221666949) (lf 819749695013699628) (lf 13221666949) (lf 13221666949)) (node (lf 12953575607) (lf 5682272796012252938260) (lf 12953575607) (lf 12953575607)) (lf 1958095) (lf 125353654517832)) (node (node (lf 3825410069) (lf 136347495497780) (lf 3825410069) (lf 3825410069)) (node (lf 8634004080183119200394) (lf 7305658335394219212826) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2015422) (lf 100060390408216)) (node (node (lf 1035923583015338118) (lf 1026922976333332538) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 52232775720983) (lf 114362363396164) (lf 52232775720983) (lf 52232775720983)) (lf 3506533) (lf 7895981168451274506268)) (node (node (lf 31339772698647) (lf 1053967664244621384) (lf 31339772698647) (lf 31339772698647)) (lf 7181492323) (lf 9328558120) (lf 963864884028997672))) (node (node (node (lf 918828892453707914) (lf 954857684640268332) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 106115624206496) (lf 6789149498030877360148) (lf 106115624206496) (lf 106115624206496)) (lf 974947) (lf 1117021359509012586)) (node (node (lf 8043618172539877081226) (lf 1117018059967332404) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8707854109071898132676) (lf 891809494249029668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3424565) (lf 105557948629016)) (node (node (lf 8633913990596238000266) (lf 7896125303430559924288) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 66526426882133) (lf 3424627) (lf 7084369465202851627036)) (node (node (lf 9076653869361651826838) (lf 9150611997831264501844) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15906676901) (lf 94567060275244) (lf 954863182198259752))) (node (node (node (lf 12013707411) (lf 9150638997438796218412) (lf 12013707411) (lf 12013707411)) (node (lf 55531042054213) (lf 7453376399873705295892) (lf 55531042054213) (lf 55531042054213)) (lf 1728691) (lf 100059182333976)) (node (node (lf 12819112095) (lf 918834384642572342) (lf 12819112095) (lf 12819112095)) (node (lf 1728595) (lf 7969822193439333613606) (lf 1728595) (lf 1728595)) (lf 3260743) (lf 1035940071326973976)) (node (node (lf 1062944631225090188) (lf 8412697187890150195264) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 52232909840411) (lf 9328459800) (lf 8486367050803601473564)) (node (node (lf 31339638497305) (lf 134703463268422) (lf 31339638497305) (lf 31339638497305)) (lf 1892581) (lf 136348770959412) (lf 119852807815208)))) (node (node (node (node (lf 1204363) (lf 1117019159478976552) (lf 1204363) (lf 1204363)) (node (lf 105015911211163) (lf 107762878087236) (lf 105015911211163) (lf 105015911211163)) (lf 1941733) (lf 105562444988480)) (node (node (lf 1237015) (lf 981890277923356724) (lf 1237015) (lf 1237015)) (node (lf 4899528773) (lf 7231952421693516349462) (lf 4899528773) (lf 4899528773)) (lf 2039929) (lf 105557411659800)) (node (node (lf 55528357437477) (lf 8634103147273783115830) (lf 55528357437477) (lf 55528357437477)) (node (lf 1531272257522401300) (lf 118761215885400) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3359067) (lf 85766739132444)) (node (node (lf 3557187603) (lf 1053958868151468104) (lf 3557187603) (lf 3557187603)) (lf 14832836817) (lf 819740903416971292) (lf 9150539909450900865052))) (node (node (node (lf 1630343) (lf 9150404810258172526636) (lf 1630343) (lf 1630343)) (node (lf 12819325103) (lf 792716007721582612) (lf 12819325103) (lf 12819325103)) (lf 16040911055) (lf 981896878281670732)) (node (node (lf 50031738724379) (lf 1117004865827602484) (lf 50031738724379) (lf 50031738724379)) (node (lf 1679437) (lf 96768164626470) (lf 1679437) (lf 1679437)) (lf 3514795) (lf 981884780365135896)) (node (node (lf 2751782949) (lf 9150503897146556252218) (lf 2751782949) (lf 2751782949)) (node (lf 103367511405016791359471638) (lf 114362497613894) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3424615) (lf 837755296490618908)) (node (node (lf 93696104730989123407855638) (lf 1117021358502264904) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15772475619) (lf 105562176487464) (lf 102258474123304))) (node (node (node (lf 1695883) (lf 1035922479140896812) (lf 1695883) (lf 1695883)) (node (lf 13356277955) (lf 7969741118750436147220) (lf 13356277955) (lf 13356277955)) (lf 811059) (lf 819740897712504856)) (node (node (lf 19059154964) (lf 837769591081353270) (lf 19059154964) (lf 19059154964)) (node (lf 8707854109071898083468) (lf 936849888569131044) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3359031) (lf 1026926274868150296)) (node (node (lf 164929764409380) (lf 9150503900445091135552) (lf 164929764409380) (lf 164929764409380)) (lf 66526426882073) (lf 3375481) (lf 7896026204447548293148)) (node (node (lf 31339772813353) (lf 9150566962934502342742) (lf 31339772813353) (lf 31339772813353)) (lf 61029808136231) (lf 1116987274648551468) (lf 864793387331960872))) (node (node (node (lf 14161207443) (lf 918834384642424884) (lf 14161207443) (lf 14161207443)) (node (lf 1026937276964839618) (lf 972891878654148628) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 2007253) (lf 112155286634520)) (node (node (lf 10805829789) (lf 1026920777310076982) (lf 10805829789) (lf 10805829789)) (node (lf 14430150867) (lf 936856485773213734) (lf 14430150867) (lf 14430150867)) (lf 3391821) (lf 1026937269984591896)) (node (node (lf 12819243183) (lf 8486529200181396406336) (lf 12819243183) (lf 12819243183)) (lf 120960977617098) (lf 100064618266648) (lf 954848888547246108)) (node (node (lf 66524816023593) (lf 1103500669115629636) (lf 66524816023593) (lf 66524816023593)) (lf 16644882660) (lf 100064886849590) (lf 954875276826345512)))) (node (node (node (node (lf 1597587) (lf 864785690750517292) (lf 1597587) (lf 1597587)) (node (lf 102816283967642) (lf 882795696313892900) (lf 102816283967642) (lf 102816283967642)) (lf 15906676909) (lf 112159514787912)) (node (node (lf 963857191810515078) (lf 1116998268757737524) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1663051) (lf 7969822184643240591382) (lf 1663051) (lf 1663051)) (lf 1121531563521802424) (lf 117653515960344)) (node (node (lf 94569074278532) (lf 864793387868880954) (lf 94569074278532) (lf 94569074278532)) (node (lf 121510330671253) (lf 936857586492817464) (lf 121510330671253) (lf 121510330671253)) (lf 3490139) (lf 1035913683047612444)) (node (node (lf 12550824083) (lf 1035945568885194824) (lf 12550824083) (lf 12550824083)) (lf 14765719760) (lf 918820095219302428) (lf 8486484144393913319452))) (node (node (node (lf 1269899) (lf 7822284272944942678060) (lf 1269899) (lf 1269899)) (node (lf 7084410014100092207262) (lf 828750302298963988) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1958097) (lf 1117009264881107028)) (node (node (lf 120407060603027) (lf 1035944469373550644) (lf 120407060603027) (lf 120407060603027)) (node (lf 114912724082885) (lf 972885282389688388) (lf 114912724082885) (lf 114912724082885)) (lf 3440925) (lf 1116992771199516696)) (node (node (lf 58827831877675) (lf 954868679756546112) (lf 58827831877675) (lf 58827831877675)) (lf 1108004270019068102) (lf 3441003) (lf 954848888547082268)) (node (node (lf 101717107957911) (lf 9150566957436944203852) (lf 101717107957911) (lf 101717107957911)) (lf 1876069) (lf 117656804573224) (lf 116553870114856))) (node (node (node (lf 1433759) (lf 7896161321232462676012) (lf 1433759) (lf 1433759)) (node (lf 13624729795) (lf 7231952420594004721684) (lf 13624729795) (lf 13624729795)) (lf 2007267) (lf 963856087935844376)) (node (node (lf 121506840682637) (lf 7527136373262611120182) (lf 121506840682637) (lf 121506840682637)) (node (lf 13893198023) (lf 972891879727890468) (lf 13893198023) (lf 13893198023)) (lf 3359035) (lf 112155286896664)) (node (node (lf 95119232770189) (lf 8486457142587358347328) (lf 95119232770189) (lf 95119232770189)) (lf 66526426767385) (lf 3473785) (lf 7084387479601361141788)) (node (node (lf 35737953558553) (lf 9150621013826612281444) (lf 35737953558553) (lf 35737953558553)) (lf 13208400242012120989734) (lf 105562176487476) (lf 918839882200645672))) (node (node (node (lf 29139004465171) (lf 1026920777309929524) (lf 29139004465171) (lf 29139004465171)) (node (lf 8412670172895966150788) (lf 6125012669280108625942) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8121147447) (lf 125351036780568)) (node (node (lf 11208532131) (lf 7822338321638029361206) (lf 11208532131) (lf 11208532131)) (node (lf 14698602707) (lf 972891879862108198) (lf 14698602707) (lf 14698602707)) (lf 3539277) (lf 981902372551442456)) (node (node (lf 16040452267) (lf 9150639008433912496192) (lf 16040452267) (lf 16040452267)) (lf 1810651) (lf 9060286488) (lf 1035913683047874588)) (node (node (lf 12886417590) (lf 134704671621208) (lf 12886417590) (lf 12886417590)) (lf 1630361895557480490) (lf 1053942377423388726) (lf 963886874261880872))))) (node (node (node (node (node (lf 1138821) (lf 1117009263874179112) (lf 1138821) (lf 1138821)) (node (lf 16644571321) (lf 96767090720790) (lf 16644571321) (lf 16644571321)) (lf 1071986469458493610) (lf 102263910105146)) (node (node (lf 117108525670533) (lf 102259413696564) (lf 117108525670533) (lf 117108525670533)) (node (lf 1468220762355195970) (lf 7231862349700968775702) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 16712130791) (lf 864785690750451736)) (node (node (lf 12013854883) (lf 8486457137089800208438) (lf 12013854883) (lf 12013854883)) (node (lf 8043744303020015894674) (lf 114362364067908) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3490133) (lf 1117012562409111576)) (node (node (lf 11879702701) (lf 1035940071326974024) (lf 11879702701) (lf 11879702701)) (lf 1810637) (lf 119856096296984) (lf 8633995046589074866204))) (node (node (node (lf 11074117765) (lf 1116987273641361452) (lf 11074117765) (lf 11074117765)) (node (lf 106115691405471) (lf 909820592613048362) (lf 106115691405471) (lf 106115691405471)) (lf 16040943823) (lf 119855827861576)) (node (node (lf 48929945346069) (lf 125351037042740) (lf 48929945346069) (lf 48929945346069)) (node (lf 120410416439491) (lf 972891878788366358) (lf 120410416439491) (lf 120410416439491)) (lf 16577847487) (lf 136347495333912)) (node (node (lf 125355869642884) (lf 954865381221662778) (lf 125355869642884) (lf 125355869642884)) (node (lf 9003002018649834291348) (lf 891820484667686980) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3391845) (lf 774704902646890524)) (node (node (lf 1387137825643986964) (lf 1053962166686400584) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1859683) (lf 1116978478823964700) (lf 9150638988642703196188))) (node (node (node (lf 774704907278172292) (lf 8633941012189639344172) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106115288670369) (lf 792723704303091732) (lf 106115288670369) (lf 106115288670369)) (lf 15906513073) (lf 1117012563415990362)) (node (node (lf 8043492070650799079562) (lf 1117010363385823284) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 114912724033677) (lf 6789149506826970382372) (lf 114912724033677) (lf 114912724033677)) (lf 3522861) (lf 1026922976333217816)) (node (node (lf 6862972516324592599178) (lf 1053947873035092032) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1108003719927611542) (lf 3482023) (lf 1053928081825628188)) (node (node (lf 9076653869361651925158) (lf 8634058127770183745620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 195719848296484) (lf 136348502523944) (lf 136347495333928))) (node (node (node (lf 1812127763) (lf 9150548925446248644652) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 936856484565254164) (lf 1613893) (lf 1613893)) (lf 2023603) (lf 1116978477548142616)) (node (node (lf 990879889489035404) (lf 8486367065097252634678) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14027448525) (lf 7305739406784581795878) (lf 14027448525) (lf 14027448525)) (lf 3350935) (lf 128649974579224)) (node (node (lf 792728653582860428) (lf 8486466149786613104704) (lf 792728653582860428) (lf 792728653582860428)) (lf 16711885015) (lf 3383707) (lf 7822284264148849655836)) (node (node (lf 35737953542185) (lf 1103490770289606676) (lf 35737953542185) (lf 35737953542185)) (lf 16577781959) (lf 117657073008692) (lf 112155286896680)))) (node (node (node (node (lf 1204359) (lf 1053959967663112232) (lf 1204359) (lf 1204359)) (node (lf 1414162721943142426) (lf 765696608443908122) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15906726117) (lf 1035930178205564986)) (node (node (lf 116558232961156) (lf 918839882200645684) (lf 116558232961156) (lf 116558232961156)) (node (lf 1035945575865442438) (lf 6789167513528898502678) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2023639) (lf 1026915279751708696)) (node (node (lf 1351717) (lf 9150548930943806783542) (lf 1351717) (lf 1351717)) (node (lf 1531272257522516036) (lf 972886382975057990) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3424599) (lf 85765396955164)) (node (node (lf 1466419) (lf 981901273039798344) (lf 1466419) (lf 1466419)) (lf 14832738461) (lf 85771235426332) (lf 8412670146501176623132))) (node (node (node (lf 13221798021) (lf 7822239236948668891180) (lf 13221798021) (lf 13221798021)) (node (lf 12953575599) (lf 720658413683654676) (lf 12953575599) (lf 12953575599)) (lf 1958063) (lf 126452897726536)) (node (node (lf 5972893717) (lf 963882476215304244) (lf 5972893717) (lf 5972893717)) (node (lf 8634058124478226456714) (lf 7969741122048971030554) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 1949886) (lf 918834384642424856)) (node (node (lf 1035927981061849222) (lf 1035930175722291258) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106488855) (lf 972885277960503364) (lf 48934106488855) (lf 48934106488855)) (lf 3539301) (lf 8633850931400998748188)) (node (node (lf 34638307581975) (lf 1117018059967332424) (lf 34638307581975) (lf 34638307581975)) (lf 15772459235) (lf 100064618266664) (lf 1035922479140667432))) (node (node (node (lf 7527046286980775231620) (lf 963864884029227052) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 869299194036617376) (lf 7231871355800711905300) (lf 869299194036617376) (lf 869299194036617376)) (lf 974931) (lf 1117021359777448042)) (node (node (lf 1286173) (lf 1053968763756265524) (lf 1286173) (lf 1286173)) (node (lf 8117504253868195217548) (lf 972874287541846052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3473717) (lf 918839882200645656)) (node (node (lf 8633913991695749628042) (lf 8043699256020504772672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 48934106603545) (lf 3473779) (lf 819740898920677404)) (node (node (lf 9076653868811560468630) (lf 8634112170965712289876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369543845) (lf 954857688331354156) (lf 963870381587218472))) (node (node (node (lf 14161191059) (lf 837769590141796404) (lf 14161191059) (lf 14161191059)) (node (lf 55531042086981) (lf 936857584076898324) (lf 55531042086981) (lf 55531042086981)) (lf 1108019663920054450) (lf 102258474024984)) (node (node (lf 10671579287) (lf 954863182198407222) (lf 10671579287) (lf 10671579287)) (node (lf 5839167571) (lf 828753597209968678) (lf 5839167571) (lf 5839167571)) (lf 3342663) (lf 1117004865827602456)) (node (node (lf 1062946280693858444) (lf 8486484164185122619456) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1558297154224275530) (lf 94567328481304) (lf 8633941003393546321948)) (node (node (lf 66524279119913) (lf 1103483074916057126) (lf 66524279119913) (lf 66524279119913)) (lf 16711999717) (lf 837769595577647158) (lf 125351037042728)))) (node (node (node (node (lf 1335435) (lf 1117021358502264872) (lf 1335435) (lf 1335435)) (node (lf 104466155454634) (lf 108862389715014) (lf 104466155454634) (lf 104466155454634)) (lf 1941709) (lf 954868683179196480)) (node (node (lf 47832447000599) (lf 1026926274868150324) (lf 47832447000599) (lf 47832447000599)) (node (lf 5973286983) (lf 7305739397988488773654) (lf 5973286983) (lf 5973286983)) (lf 1693419988264353848) (lf 4832264216)) (node (node (lf 55528894308389) (lf 9150611981338590085174) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510599237829) (lf 7305793459875714990136) (lf 121510599237829) (lf 121510599237829)) (lf 3391835) (lf 918820090991149084)) (node (node (lf 3959873587) (lf 1117009263874179144) (lf 3959873587) (lf 3959873587)) (lf 14832836769) (lf 837755301926486044) (lf 8043744272225569259548))) (node (node (node (lf 598041) (lf 837764093523214380) (lf 598041) (lf 598041)) (node (lf 12819325087) (lf 7231799298206673846292) (lf 12819325087) (lf 12819325087)) (lf 1958125) (lf 1053954472319729740)) (node (node (lf 102815008792731) (lf 963886874261880884) (lf 102815008792731) (lf 102815008792731)) (node (lf 182524098199620) (lf 828753601639153702) (lf 182524098199620) (lf 182524098199620)) (lf 3547567) (lf 1026920777309929496)) (node (node (lf 3825541159) (lf 8634031091878768312378) (lf 3825541159) (lf 3825541159)) (node (lf 119311441748119) (lf 972886377472131142) (lf 119311441748119) (lf 119311441748119)) (lf 3457383) (lf 864776894657495068)) (node (node (lf 93696104703966975552176150) (lf 8634031101774372962380) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15772442819) (lf 9060286504) (lf 105557411659816))) (node (node (node (lf 1302663) (lf 1053936877918814252) (lf 1302663) (lf 1302663)) (node (lf 13624713411) (lf 7453250299084138692628) (lf 13624713411) (lf 13624713411)) (lf 679987) (lf 837755296490422296)) (node (node (lf 88521223397525) (lf 7822257256844736544822) (lf 88521223397525) (lf 88521223397525)) (node (lf 14027448523) (lf 8781478931584518651940) (lf 14027448523) (lf 14027448523)) (lf 3408183) (lf 1035933474257109016)) (node (node (lf 20133027876) (lf 7896161332227578953792) (lf 20133027876) (lf 20133027876)) (lf 66526426865737) (lf 3408249) (lf 8486322014807327686684)) (node (node (lf 31339772813337) (lf 9150639020528540401750) (lf 31339772813337) (lf 31339772813337)) (lf 13208400242012121219142) (lf 1116987274916986924) (lf 954865381221548072))) (node (node (node (lf 12013756563) (lf 954863182198259764) (lf 12013756563) (lf 12013756563)) (node (lf 954875284410613892) (lf 114359142170644) (lf 954875284410613892) (lf 954875284410613892)) (lf 2023543) (lf 116553870016536)) (node (node (lf 12953329823) (lf 1035927976699035702) (lf 12953329823) (lf 12953329823)) (node (lf 14698586323) (lf 7969876236634862157862) (lf 14698586323) (lf 14698586323)) (lf 3440973) (lf 1035944469373550616)) (node (node (lf 16040468655) (lf 8634103152771341254720) (lf 16040468655) (lf 16040468655)) (lf 120960977617050) (lf 100064886702104) (lf 963856087936204828)) (node (node (lf 66524816023577) (lf 134704134668358) (lf 66524816023577) (lf 66524816023577)) (lf 61030076604459) (lf 954863185889493046) (lf 963882476215304232)))) (node (node (node (node (lf 1597603) (lf 94562832252972) (lf 1597603) (lf 1597603)) (node (lf 1564735) (lf 828753600296976422) (lf 1564735) (lf 1564735)) (lf 15906480301) (lf 116557292929096)) (node (node (lf 963870385950048390) (lf 112155286896692) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 58829979623499) (lf 936856484699471894) (lf 58829979623499) (lf 58829979623499)) (lf 2007277) (lf 119852807651352)) (node (node (lf 125355869642914) (lf 7822284280641524072506) (lf 125355869642914) (lf 125355869642914)) (node (lf 9003002018649834406084) (lf 7969885253729721565240) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277151) (lf 1116978477548240924)) (node (node (lf 837769598262853778) (lf 1053959967663112264) (lf 837769598262853778) (lf 837769598262853778)) (lf 14765719712) (lf 954848892238331932) (lf 9150566931048665137180))) (node (node (node (lf 1400971) (lf 7896071249239915102252) (lf 1400971) (lf 1400971)) (node (lf 1581121) (lf 882793497827508244) (lf 1581121) (lf 1581121)) (lf 1958065) (lf 1117009265149542484)) (node (node (lf 120409073885339) (lf 1053958868151468084) (lf 120409073885339) (lf 120409073885339)) (node (lf 130306155323595) (lf 107762877710404) (lf 130306155323595) (lf 130306155323595)) (lf 3490077) (lf 864793387331960856)) (node (node (lf 102816082665643) (lf 963875879145504832) (lf 102816082665643) (lf 102816082665643)) (lf 972895731106496662) (lf 3457387) (lf 963856087936040988)) (node (node (lf 105015777091735) (lf 9150611993433217990732) (lf 105015777091735) (lf 105015777091735)) (lf 195719848542276) (lf 119855827861544) (lf 117653515960360))) (node (node (node (lf 1695903) (lf 8486457131592242069548) (lf 1695903) (lf 1695903)) (node (lf 14161600707) (lf 7305739396888977145876) (lf 14161600707) (lf 14161600707)) (lf 2007251) (lf 981870486713761816)) (node (node (lf 720662262378037388) (lf 7822284278442500816950) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16040714443) (lf 828759099599945766) (lf 16040714443) (lf 16040714443)) (lf 3440955) (lf 116553870278680)) (node (node (lf 130303739125901) (lf 8634031095177303195712) (lf 130303739125901) (lf 130303739125901)) (lf 12691760790363645214744) (lf 3506553) (lf 837755297430192156)) (node (node (lf 66524816023607) (lf 9150639028225121796196) (lf 66524816023607) (lf 66524816023607)) (lf 15504007367) (lf 105562444922932) (lf 954868679756480552))) (node (node (node (lf 29139004497941) (lf 1035927976698888244) (lf 29139004497941) (lf 29139004497941)) (node (lf 1026937276964839556) (lf 96767761891350) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7986798679) (lf 126450682626072)) (node (node (lf 11476967587) (lf 8633995060882726027318) (lf 11476967587) (lf 11476967587)) (node (lf 14430134467) (lf 882806693846089784) (lf 14430134467) (lf 14430134467)) (lf 3375445) (lf 1026938369496236056)) (node (node (lf 12819226791) (lf 954875276826345544) (lf 12819226791) (lf 12819226791)) (lf 14832853205) (lf 116557292929048) (lf 1053928081825792028)) (node (node (lf 136352328261814) (lf 675621317361451028) (lf 136352328261814) (lf 136352328261814)) (lf 131407411962059) (lf 1053942377691824182) (lf 981901273039798312))))) (node (node (node (node (node (lf 1204357) (lf 981902372551442472) (lf 1204357) (lf 1204357)) (node (lf 34638576050203) (lf 828744804203954198) (lf 34638576050203) (lf 34638576050203)) (lf 1062978719843958954) (lf 954865384912748602)) (node (node (lf 85771907383428) (lf 954865381221548084) (lf 85771907383428) (lf 85771907383428)) (node (lf 963883583311200390) (lf 792724803948953622) (lf 963883583311200390) (lf 963883583311200390)) (lf 16712130775) (lf 94562832187416)) (node (node (lf 15235080355) (lf 8634031089679745056822) (lf 15235080355) (lf 15235080355)) (node (lf 1744981) (lf 972885283463430212) (lf 1744981) (lf 1744981)) (lf 3539285) (lf 1117019159478976536)) (node (node (lf 12953460911) (lf 1053954470104891464) (lf 12953460911) (lf 12953460911)) (lf 1810589) (lf 126453166161944) (lf 9150503880653881835548))) (node (node (node (lf 13221601413) (lf 6863008545114027376684) (lf 13221601413) (lf 13221601413)) (node (lf 12953575611) (lf 118759068106840) (lf 12953575611) (lf 12953575611)) (lf 16040943791) (lf 119856096297032)) (node (node (lf 3825410071) (lf 126450682888244) (lf 3825410071) (lf 3825410071)) (node (lf 129207314800843) (lf 747685509408800794) (lf 129207314800843) (lf 129207314800843)) (lf 2015470) (lf 837769590141796376)) (node (node (lf 56628540153895) (lf 963872580610621498) (lf 56628540153895) (lf 56628540153895)) (node (lf 1761367) (lf 936859786321412164) (lf 1761367) (lf 1761367)) (lf 3424613) (lf 7527046286976412385308)) (node (node (lf 1387139475112755220) (lf 1117012562409111624) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 6913040483) (lf 94567328481320) (lf 864785690750451752))) (node (node (node (lf 918820095354028164) (lf 9150449846254446313516) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106115624272048) (lf 7969732111551181389844) (lf 106115624272048) (lf 106115624272048)) (lf 1712305) (lf 1117012563684425818)) (node (node (lf 8043618172539944263818) (lf 1117012562409111604) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 121510062301325) (lf 7231871364596804927524) (lf 121510062301325) (lf 121510062301325)) (lf 3375413) (lf 1035930175722176536)) (node (node (lf 8633859947400709554314) (lf 1116998268757803072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1777753) (lf 3359091) (lf 1116978477548339228)) (node (node (lf 9076653869361651925142) (lf 9150566961834990714964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15369789637) (lf 819749699509993516) (lf 864791188308672552))) (node (node (node (lf 10134659219) (lf 9150566939844758159404) (lf 10134659219) (lf 10134659219)) (node (lf 46734412161093) (lf 7969876226739257507860) (lf 46734412161093) (lf 46734412161093)) (lf 1859795) (lf 94560953106456)) (node (node (lf 10805829787) (lf 8633941017687197483062) (lf 10805829787) (lf 10805829787)) (node (lf 1712335) (lf 7453313359374526644262) (lf 1712335) (lf 1712335)) (lf 3547567) (lf 136347495497752)) (node (node (lf 1062946280693907620) (lf 8634040102376557953088) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16711885013) (lf 85771235328024) (lf 7896071240443822080028)) (node (node (lf 35737953542169) (lf 1103489670912180246) (lf 35737953542169) (lf 35737953542169)) (lf 131407143526599) (lf 119856096297012) (lf 116553870278696)))) (node (node (node (node (lf 1335431) (lf 1117012562409111592) (lf 1335431) (lf 1335431)) (node (lf 105015911276715) (lf 828747003227209754) (lf 105015911276715) (lf 105015911276715)) (lf 15906726093) (lf 1116994971498381370)) (node (node (lf 954848892909928580) (lf 954868679756480564) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8486466157489704943750) (lf 891809493309505558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023607) (lf 100059182432280)) (node (node (lf 29139809902627) (lf 8634058111277509328950) (lf 29139809902627) (lf 29139809902627)) (node (lf 1531272257522515988) (lf 108863463080006) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3178841) (lf 819740897712603164)) (node (node (lf 3691421747) (lf 1026937269984591944) (lf 3691421747) (lf 3691421747)) (lf 192420910940246) (lf 774704907143184412) (lf 8486457122796149047324))) (node (node (node (lf 1237127) (lf 7896026213243641315372) (lf 1237127) (lf 1237127)) (node (lf 12953575583) (lf 6124994653782087483412) (lf 12953575583) (lf 12953575583)) (lf 16040943847) (lf 128651921014856)) (node (node (lf 5973155865) (lf 1035940071326974004) (lf 5973155865) (lf 5973155865)) (node (lf 8634058123378647646346) (lf 6789167515727921758234) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 991297) (lf 954863182198259736)) (node (node (lf 1035927981531652230) (lf 1053944574500208698) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 47834326425623) (lf 936859786455629894) (lf 47834326425623) (lf 47834326425623)) (lf 3359079) (lf 9150359765465805717532)) (node (node (lf 93694038668630720082395158) (lf 1053968763756265544) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 15369789635) (lf 100064886702120) (lf 1116987273641295912))) (node (node (node (lf 1302667) (lf 981879282807144492) (lf 1302667) (lf 1302667)) (node (lf 106115221553312) (lf 7305658332095684329492) (lf 106115221553312) (lf 106115221553312)) (lf 974899) (lf 85764591550488)) (node (node (lf 156132597514260) (lf 1117019159478976564) (lf 156132597514260) (lf 156132597514260)) (node (lf 8707854109071898132620) (lf 7231952429390097743908) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3506485) (lf 954868679756480536)) (node (node (lf 1417261) (lf 8486421113790339317824) (lf 1417261) (lf 1417261)) (lf 66526426882121) (lf 3506547) (lf 7527091322972686172188)) (node (node (lf 1515577) (lf 9150621005030519259220) (lf 1515577) (lf 1515577)) (lf 9003074083391570215076) (lf 963864887586111532) (lf 1035927976698888232))) (node (node (node (lf 10403111059) (lf 864791188308672564) (lf 10403111059) (lf 10403111059)) (node (lf 125908377247941) (lf 7969885233938512265236) (lf 125908377247941) (lf 125908377247941)) (lf 2040053) (lf 105557411561496)) (node (node (lf 12819095707) (lf 963870381587365942) (lf 12819095707) (lf 12819095707)) (node (lf 6107603027) (lf 7305793449980110340134) (lf 6107603027) (lf 6107603027)) (lf 3408201) (lf 963886874261880856)) (node (node (lf 11879702699) (lf 8634058116775067467840) (lf 11879702699) (lf 11879702699)) (lf 1558295504352788506) (lf 9060122648) (lf 9150449837458353291292)) (node (node (lf 66524279119897) (lf 134703463399494) (lf 66524279119897) (lf 66524279119897)) (lf 2040039) (lf 864791193073483830) (lf 128649974579240)))) (node (node (node (node (lf 1597579) (lf 819749693805723692) (lf 1597579) (lf 1597579)) (node (lf 104466155454618) (lf 118757994365016) (lf 104466155454618) (lf 104466155454618)) (lf 1941677) (lf 954868683447631936)) (node (node (lf 1252047977019793426) (lf 1035933474257109044) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 5973286981) (lf 7453313350578433622038) (lf 5973286981) (lf 5973286981)) (lf 16712130745) (lf 112155286732824)) (node (node (lf 55528894341157) (lf 8634112154473037873206) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510599237781) (lf 936856486981173304) (lf 121510599237781) (lf 121510599237781)) (lf 3440987) (lf 954848888546983964)) (node (node (lf 12550856883) (lf 981902372551442504) (lf 12550856883) (lf 12550856883)) (lf 14832771233) (lf 85770967253020) (lf 8634040082585348653084))) (node (node (node (lf 4899282969) (lf 864785691287486508) (lf 4899282969) (lf 4899282969)) (node (lf 12819292335) (lf 936831195797438484) (lf 12819292335) (lf 12819292335)) (lf 16040960209) (lf 1117004867103031372)) (node (node (lf 120407194837147) (lf 981901273039798324) (lf 120407194837147) (lf 120407194837147)) (node (lf 182524098199620) (lf 108863463620678) (lf 182524098199620) (lf 182524098199620)) (lf 3277079) (lf 1035927976698888216)) (node (node (lf 3825541157) (lf 9150639005135377612858) (lf 3825541157) (lf 3825541157)) (lf 135804250415303) (lf 3359083) (lf 85766739230748)) (node (node (lf 93696104730989123407757334) (lf 9150539935839179931724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 15772442787) (lf 112159246352424) (lf 4832264232))) (node (node (node (lf 1433735) (lf 1116987273641525292) (lf 1433735) (lf 1433735)) (node (lf 14161584323) (lf 114361021661204) (lf 14161584323) (lf 14161584323)) (lf 1666396739890462770) (lf 864776894657298456)) (node (node (lf 88521223397517) (lf 8633913996089433210934) (lf 88521223397517) (lf 88521223397517)) (node (lf 14027448519) (lf 936856485638996004) (lf 14027448519) (lf 14027448519)) (lf 3424567) (lf 1053947873035026456)) (node (node (lf 97318390292645) (lf 8043735284817523802176) (lf 97318390292645) (lf 97318390292645)) (lf 48933972287513) (lf 3424633) (lf 8633895967397272535068)) (node (node (lf 66524279136309) (lf 9150612001129799385178) (lf 66524279136309) (lf 66524279136309)) (lf 13208400242012121219110) (lf 100064618266676) (lf 963872580610506792))) (node (node (node (lf 14161240211) (lf 963870381587218484) (lf 14161240211) (lf 14161240211)) (node (lf 1026932878448541828) (lf 972858889681436692) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 8121147495) (lf 117653515862040)) (node (node (lf 12953329821) (lf 1053942375476953142) (lf 12953329821) (lf 12953329821)) (node (lf 14295916739) (lf 936857585284857894) (lf 14295916739) (lf 14295916739)) (lf 3457357) (lf 1053958868151468056)) (node (node (lf 11745452199) (lf 9150611986836148224064) (lf 11745452199) (lf 11745452199)) (lf 120960977551514) (lf 102263909990424) (lf 981870486714122268)) (node (node (lf 66524279021593) (lf 1103500669249847366) (lf 66524279021593) (lf 66524279021593)) (lf 1630363545429098570) (lf 963870385144250422) (lf 1026932871938015272)))) (node (node (node (node (lf 7158066364012550996100) (lf 954857684640104492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35738356244535) (lf 891803995080278054) (lf 35738356244535) (lf 35738356244535)) (lf 1957999) (lf 116557561364552)) (node (node (lf 963870386419851398) (lf 116553870278708) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 120410416455883) (lf 7969876227838769135638) (lf 120410416455883) (lf 120410416455883)) (lf 2007261) (lf 125351036878872)) (node (node (lf 1026915284114751620) (lf 8412580091001303466042) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 9003002018649834406036) (lf 891813887597920312) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3342687) (lf 774704901304713244)) (node (node (lf 31339638464533) (lf 1117010363385823304) (lf 31339638464533) (lf 31339638464533)) (lf 14765654176) (lf 963856091493089308) (lf 8634103132980131954716))) (node (node (node (lf 1663115) (lf 8043645201829859950636) (lf 1663115) (lf 1663115)) (node (lf 106115691389105) (lf 891800697082265620) (lf 106115691389105) (lf 106115691389105)) (lf 16040730801) (lf 981902375839809622)) (node (node (lf 120409073901723) (lf 1117009263874179124) (lf 120409073901723) (lf 120409073901723)) (node (lf 114912724082829) (lf 909835987118014534) (lf 114912724082829) (lf 114912724082829)) (lf 3522845) (lf 102259413696536)) (node (node (lf 129204361732267) (lf 981890277923422272) (lf 129204361732267) (lf 129204361732267)) (lf 1108004270019068054) (lf 3506539) (lf 981870486713958428)) (node (node (lf 135802102669463) (lf 9150621000632472748108) (lf 135802102669463) (lf 135802102669463)) (lf 195719848542244) (lf 119856096297000) (lf 125351036878888))) (node (node (node (lf 1695919) (lf 8634031084182186917932) (lf 1695919) (lf 1695919)) (node (lf 15235342531) (lf 936849887495389204) (lf 15235342531) (lf 15235342531)) (lf 2007219) (lf 1026906483658555416)) (node (node (lf 990879889489084564) (lf 7896071254737473241142) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 16040714439) (lf 891809494383247398) (lf 16040714439) (lf 16040714439)) (lf 3473723) (lf 117653516124184)) (node (node (lf 97318390243469) (lf 9150539929242110165056) (lf 97318390243469) (lf 97318390243469)) (lf 103972048106303450790821912) (lf 3539321) (lf 8043618171436002656284)) (node (node (lf 31339772715033) (lf 9150639029324633423974) (lf 31339772715033) (lf 31339772715033)) (lf 15504007335) (lf 9060286516) (lf 1026926274868150312))) (node (node (node (lf 46731190542357) (lf 1053942375476805684) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630279) (lf 828750302433181718) (lf 1630279) (lf 1630279)) (lf 7986798647) (lf 128649974317080)) (node (node (lf 12013838499) (lf 9150503894947532996662) (lf 12013838499) (lf 12013838499)) (node (lf 14430134419) (lf 114361558761528) (lf 14430134419) (lf 14430134419)) (lf 3391829) (lf 1035945568885194776)) (node (node (lf 16040452263) (lf 963882476215304264) (lf 16040452263) (lf 16040452263)) (lf 14832853197) (lf 116557561364504) (lf 1116978477548503068)) (node (node (lf 136352328261814) (lf 96766956503060) (lf 136352328261814) (lf 136352328261814)) (lf 131407411765419) (lf 1116992772206690358) (lf 1026937269984591912))))))
set_option maxRecDepth 524288 in
private def p20427 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6da630c0290119317e0b9823a98bb00f40bc806098b703b403780a098930b6c6244c5981de084c0bc823a98af0e9c1df4c558a3e148a5cec3a71739314e1c184a298a30e0c18e409185f60dd2045c091000e022a627c4bb01a1313617a831c98970d9c61f4c4984b60a22623c3bd188b13cc29d4c43834a114c1e1427d8822128a139c273001609f2620c4d1034130fe1be82f5063d30f622983bc987713fc29283bd08a20c3261cc2f5064530de1798320986b0bcc18f44c18a5e1302619c143043530c61d68400985f0e04616c0bd06e930ae17a83729853118c1b94c27830a0182612c4ad184710b42158060984310b40304c1f81e6018260ec08301a1306e0a184029833050c10a4c178312112260ac1910419304e2ab853a98230ea41fd4c0f882e128a606c2ef06dd302e01c80609813009c0234c07855a0ac412a8b5a980b00a40904c0388e20482600c3b308012c1e1c380e496072c1c586829716052c1e1498295160d2ffe076806f01850b4620e82d097fb12342544bfb81da02625fcc2fb06f60dca063c06901ce035406140778186031c03b837297ef0b9c5f14bf587122fce23984a297e300e40714bef8716128a0dfc48f094d06ee0dd81bf04bb097c12e846c81b7036c5ea4bed85ae0a225f5c42b094d2fa6177836c97cf0f841444be5802602625f1c02f01e201825f0c48d09552f7e22184a297bb10c42534bdb8816128a5a8c40b16a12f66211840497af016c07c4bd5888a128a5e9c41516912f461288284979f10940304bcd882a128a13dc02d079a09ea5a8c3ad080d2cbe2058406964f2c9c5a88b2e97970e2418f4bc984f210645af43dd85da152a000c3dd00012f1e06d85658882128a2b1c46f0945156627184568a8b151411d45518032001c08d454f85be2d422a5c4b1098d15160c084a68a870b7c0304259882205a212bc25904ae11b229ec48d094d058e0b184a28a6702341c580e08397026c24881c48387070c23281ca820300cc08043e580520f92293c5590a9514862ac85328a1b156428644d78ab2135a279c5590a4d139e2b184f289c7139c27144d189ce1342262c4e7098912fe27384be8a37148428d45058a42141227cc52109f113c629084f0897b148425e45378a8a14f229ac5450a6913de2a284f68a53151429444b18aca12c2297c5650a6d147e2b2852e89cb139428f451189ca144228ec5430a39115e2a884568a9b153c22b45478a9a115a258c54708ad00062588000978b05e421182270299041e243810696db00f45b64b4d80662d32154c03f0551013601c804c809300e40244129806204a2155c03f05550abe01f82ae826300c4098412d806204b2095c031025504be018812e829b00f40a64145807a05120a3c03d028d052601e8148968f00f45a3414b807a052a18fc473063d0a260198288813300bc04c409f805e027a050c02f0141011e01c8046808b00e4022404b8072012a04ec02f0139026e017809a879f11c41e7432588e60c92190c47306410c76239831c864711cc191449b88de126a59dc03b1675031601d80c4818700ec06140c980760322145c03305150a36019828c850f00cc1434b6184b62d825e1c0e9173700bc5cd44c38a8a130a5e0c02f01d202625dfc41d02cd2ef61ca84a2851f00cc1474bbb884612b25dcc46309552ede1ea85490a610ab601f82ac856300fc15845498ac6152422b4bb58052021a5d9c18904952ec61258204975f03f40b444ed89ca13b25cacb9517492eb607e811a8993158c2644bab893208123c8c76d095e1e9237bc6f700fa02043c846f78dee020c33144b38966141228ac5630a29155e2ac855689ff158c27f4ba98322068a5d3c0f704952e960c881a097470b640304ba181662e7a092c02f01e204925cfc19103422e3410544db8aca136a264c4c903412e761df8b7b88ae2dec291456181ee093a274c56109d1031e01d80c69737019c04c4b7b8aca151a59ecb3d16f614ea29cc5630a7104960de8098823b047400481249733002c00e811a819700ec06544d9885212a225ac4b509b12e365c684da820f11cc1b1849a820b0414083846c896712cc2ae4b978166033a5cac5551727158c2644b91891211bc0fc849a971f009408f44d38aca134a5c6c565098d2e2e177830e971302540d9454b8a96115a25dc4bb0a0315642804b87890612a25c2c23f0482112425084990745138628d852109c12e0e27e85138aca144a5c0c45909452dfe07b83a296fb115c28b8b7b8ab2152a284c5650a112de610b82190332051a5bbcb6f08d92dd625d84cb8ab2132a5b9c18700c12dc621a84a296df006400d83b896db05dc0a34b6b86922da6176830c96cf001c00d827496cb085c10d803d01fa05e40a34b63844e085a1a1c25b068512de033808687cb021c00c812087bb150c25b410185120f741f2846c81ff03fc080846c96c300cc16d828696bf0e141674b5d88c2119c19f4b5b870a0b4a5acc41d09452d5e237848309350d0e01f82db05510cf61a1846306792d561cb84a2969f00fc12a8b4e96a70b5c5a8c03304a60a225a7c2bb05aa0aa25a6c2d7050d2d2e20e845d16930e342514b47820605125a2c5550a4b158c2924b4388ba10745a0c38509452cfe14e836e967b0ea422b4b3b80ee031217cc2f705f2007a59cc195043e082259bc2830531) (ReplayFast.packedGroup 6 0x2d4c1f3846c8c73307c2e446358a6e0fda28cc5370a3118ce04d81cc8c1b13442af84948c17182c306865f01021e32306c07d01061bca305c69f0e8201fc45c4609886a2e1a303c4290bdb122c25345e584d6173e1d483bc8b9b11342278c8c8b930e1c1cf45b9891e16c611584aa8b4b0bec1b98c490689168e13483bc8b4303ac62e459f8942167607080df004601222ccc4f90a5516561d48c4707ed163e291852f07ed163620e804302d1161e06984bb06211616013804c8aeb2b8c1498ae48adb0ea42b3c3bf0813310429640538bc6004e02984090026183c2e485ed00a200e40028015025216c40f08567024e18341f5860b023e044c50c456780722872009c4090bda014c5f280390026001406e85a70b2a18242b383670c0e02242f285768acf014c5ab440980a62f942ba80dd0812169c2b385cf16ae163c01c8013000a0d9c04485cd0bca15b22b3c0530b4e03745f285850b3e161c2d1813b16ae004c002803d06ce02242b38095146202ac54645878b4e167c01f80170026001401e8b510c6a168424d83670b3a02242b3859904f202541358a3501562a4a2c2c0530b722f942c280b3007600e450142cd807e00e400b800517920b322c2c0530b4e037431985870276169431a849b06ce2f9401c858d06f60e4c31f8585012a282231ac03f007a1184597458d97ca00e400980050112163431f86390b0a179603f85e48b4b00fc01d8c930c85161e2d2848309360e542c34633843a180624184aa8b4b169c0ca820909ba1404241858d093618fc1b386390b0a160e03f8c90881303742ba858300a617542d28be500a200fc01c803d002a00ec300813b0c9a325432380b3140604c41d9842f0811180601c803d007628340598c950c8d17e61c48473179917d610e84d9891613622e1c21d095106ae5678a8503562b1a2dfc113078916e60288015025116ae21a84a68aeb160c300805317ca16e42ba859386ce2d5a2bac5f501ba164c0598013000a00ec3198575011201fc0538a2a8b4f0d9463d45838b4e03742c185930b5616e664a85f88b5702cc01c803d0076282c2fe813b1419166e179848d067d160e2d380dd0b86014c5f2858d0b56282c2cd8a0f0b0604ec2df459b807a00ec2cd85b90c6a04ec5574a0f80a200e400a803b0252280a505c40b17b1170e02985a701ba0dec1c285c3027600f401d85bf0b362abc2dcc1e10b7116fe01f8039007a2894511829d03c216fa2e1c0dd06f612842e14a03941e280c0d58a0a8b87170c5ec85828b87014c5ec863303c2170a553c26d14f7153453cc505061928e601c8013000a00ec04680e2942314142a649fd8826128a2e8c38d059d171e0938aa88b4f171c02985d103c2169a2e8c0dd0b1e18cc0598c950ba118ce01c803b141d17de1c285ab882a16aa2f9c3bf0bcf14a426645e3807200f40c48c868bc3063c03e81a28bb3063c0d145af87060d8461a459b8b3602cc31945ab807e00e417482ce8b23044c63f405380a608022c6c03f00760dda2c3c039007a28422c1cc7d0b4515fe282855d0929014e02980dd81ee03720d6c3a902760fe2029c051002a04a4009819d17ca014c00b857f0b2216342d781ad0aea01f42ec41ad8be616ac2b885770ad6161405985830b0e0d9c0d645878ad6001400a803b14f6049c099858714f20fb409041ad839e014c00b803b035a2ab4553832d04822aac14783e1170d06b60d68133173d16be1b185ae8b5701f42d580370bc116be23785e68b2315fc0098005010e00540ce846f039e2f940298017007a00ec2d785930b2a159c2c881950346131c26983670bc6167c2f3c2f3090e04041a045e3832a179a2d7c57f0be6004c002808700a2005409481cf17ca16bc2f18c970aed17ce01f803b06fa32222f1c5af0afe004c002808717ca00e42f18367070630d430485e5812a27f22f1c5af0afe004c0028087189617922d7c5750b5e00dc2f9457f8026001404381cf17ca00e42bf8a390bda15d42ec85f50322068c267850513fa326464885f7007e0bbc5fc85f88aff2f9c2f18571010615fa2f1c07f00fa178a5f3c5670b2202042ce45e7890202542f381b2947328e42c6c58d0ace00dc2cc4a39947215dc5f385b0993302a41874be7806e181251cc013000a021c64a85e597ca073c02880150252325c2f28053002e0d9429e8be7067917960ca803d007617940d184c71932179c04a81ad0c7e02cc51c45e79462081c51545e58076179c2f280b3012a28aa64cc19509a6136c10580b30c7e2e262408b88992f065401d85710b0a068c05984c7145628e426d81ad0415325601f803b19270dec1bb4c9185da0d341874c8f875204ec14e83fa991b0c3c645c1a30a67134428340dd8072004c002803b0a660372644c2f506f12f960278be4954f00ec5534c038072001401e80150946300c0b54c87882e05a2642c53709bd320e29483bc9903044c62b4c7f87520efa63ec0b30c852f6601f803d17b131ee243849a98f3108c2244c7782ee040c09547f38ffe1fcc13487e682130424085846c82b305640244c7581de084c0614c7381d60182638c2df051931be205840098bf03ac62f4c63805e318a636c2fb185931ae1d483c298d33174030803b0435080e101848706ca319e0fd849a98cb0e9c1d5891298c700cc19e41b785be129a0d7c1af089e)) (q (ReplayFast.packedGroup 6 0x15a60e78568859b0e14166459b83ea166a586c17318e52ade1c08ab689cb0df42724b0b81d2026a0e0c48d03812c0e1c08c6c95fb01bc5fd43df881a30c218ac3df062928961b18a2495bf05dc5a34acb855a0aac17a8ac184aa0c8a0a5c2ad055600741308c2d02952af625084a7095a118c109c21306e92ade05e8376954b128454ac0bd151f0dd4235821a951b119410a4153822e054a53bc0f70b91139605e84e494e3065c0e24a6f8102324250cc41f141f08ac32f417182e204ba4fcc019000e04824fac279188e09da07dc0fb025927a623581c88407090410149e7891a0bec19d49e38052023a2e0c26d18d516f61c1831e8b77086c0ab8b648b13162444581ef0d9516260f481f50d291606452898f01061de22bec26d04d61f922b9c37b09cb0bd41ba44b387c21e3222dc10316d90c5e18b8ade876b06fc11d42a1881e0ed41508400871f03e40c58319870e303a18ac46108b6119c082817102550b0e013804482c30c641618161005e0a541498a9f062a0e7414a802f154a0a4c54f8b2f13d22d5218cc2c302c20e3c1498319005e325c4f3438f858605841c78b2f02c20b0c2dd838f805e0a4c54e42c382c216f44f1829314ee0b0c0518161052616f41a3806300f20cc422085810b8212e41b2857d09ca16241c784b30ae527ce06b80468ae7125423d84af17c215cc115857893e30bbc18645bb992e16ea08dc11b079d12ce17784b28b7b0b0c051816113e2058414a829313e616f459649f1866200cc017833d0b01278e64b85bc8b8316bc2c045bd965e16ee18a84a28b6f0e4c25144418662025a0b0c03302c211042db8399163516de161802f0066110454a80a3163a318c55e8b1e888305841618079006600bc00880030b6e11042de8b0d151e2c2c507827504ee16bc1e68b0f13c616ea2dec2c302c200cc1cc85b71615110601982c302c211044f58395093201e42de82410b822f841b445c197720c8a2dec16100660b0c22089eb093216f40518b2b0b1116f6019802f1541110601985bd08822d522dec39913e116de01984430b6e111c4fa45b780f22d0421e84470b6e0e545ef45b780b200cc008800314e227ac132827504ee30fc1e683eb078e0aa456c8401026617042db85bd053a2c9a4f5cb31052e2c8a0b0c033156e27e450c816114de000c023803313d627ba537ca1902c200cc4f584a3058e2b0250cc03313d6000c0228049071a2f7a4fcc033142927be1c384a293cb0b1c2b249e380662a3418bc13315950c56008800307063262161c2c313de0c5418b8393006632344f284a2862f0c5416189ef006629b44fa800d000628640464315858600cc221844116150b0e149831513de0b0c0178a6f13c6322457e849906d20c5c4fc858106622c0a4fcc9ef062a0a4c4f18a6f15fa12641b48317191200bc4fc8b038aca2a724fcc03714de27e41614afd85260c540198b17088e2bf2537c293062a27bc53789e393c60c645324a6f93de00340018c7c86330e4c2b2431593de000c008831904ee0f2413a8315192e128a18cc9ef06320e1464b8bdf13fe0b1452b4a0f992e2cbc5074a438a0e13440d349f7852a0a5c58a49ef93de00440068003070a0e1c1c18275148602244fb44b389660c32521c00d000602240198295052e298a4fbc03314de0a4c53349ef873627bc14a8a4293df27dc0198b0313de2f0a521c29313e615922ddc32b0b7527de4fb844714852af61958580948700cc536829514e527e619885ba93ef32245ef49f193ee0a5c4f842c394862af41618293052a27e464d8b2c93f30b0c55e89f893f7179c1e249f985260a544f9856513f127ce64b89f293f30a5414989fb17862ca2161ca43157a00cc59a89f9052e2c9459982c30ac9326e0088003063632661c28274992f0044001847308e209e2161c01100060b0c18d8274991b128c644c00d000611cc04645a9891e16a263ec36101192af65218033157a0a4c63e8473070615945994abd957a290a595c4af0af12af618c8a7796560e6455e4319863231f253ac47108322d22538c03300622bda521c03314e20a5453b8a750732290a643c4950962154a63ec00d00060232625cb93034d311e1c48c3493c70044001847308e209e44f14b1796360a4c58b49fd88e227f2620c3c909452f9e02c8011155d2f9608a8ba497b314945e4c11707892f0e2518b2f8022000c20a83c904ed2abe20a840b05552ab61d383bc955706241274a938836128a546c03300622b7a512c48714492a162a581a094ff102462b4a3b815a2912518c031005e02a40568a2e9457063c08a83a718ae11fc5bd4a25806600bc17983409447288c51d80a71459288e05180ab14fd286618b84a2941f0b0c2514a0d844e092a505c3810945175e0408ba9099e141464845ad8a662ea22d4c031005e08c40cb81cc8adf04cc5644569941a282c2d685a90ad2074c2b745a983aa077c2d445ad8ae616b40f585d6941b283450785b303ce16a2507c1f103d6176a506c56f0ad207942bc4a0b806200bc11581c294070944148828485f3002c0088017003a0be4190478d85be0a22379c2550551197e24784a88c8f01145a480488c87090410a463f81ae01122cdc1f103ce1f12138c27100520f3a1f3c2dd07fa098c15541c18a7a2f841b085af073a166c1cd8bc303820bcc239833b063a) (q (ReplayFast.packedGroup 6 0x181c2578d0107520fdc29d84cb09e62ccc4198d03822e31fa680c9db19a624541d58cef0bb132be5c084a68aaf0dfc65d85570ac6328a586c27f07a9155e1bf856319760dfc65a8607053e00fc14d82e907360e7c1a38caf113622542ed889710de0ea45868477083e0fdc29d8557092a33f60f18692995f32ec303803f053633f42578caf1196233c1d48b0d083e0fdc29d84f31a012c362568b0d0891340664087c499ff11dc43e4cfd895e209267dc45307ed18760b0861c99f3063c0d04cf78bce069a676c0810cb133960418ce3834e337e26784bd01a51a160f5868499ab322c5374cc9964e0fda4f3c0b1019d163e174839e8a8f0ba41cd44fb8906129a204c213197613ec2048cb50c0e151c2c7885f139a241c4e4895d105f045c1d385f31529163e65d8cb50b1e256441d88dd022e063c4f384cd0342074c3ee458f996a12bc2c7882f022e279c2668a951992242254ac18f03a206824f3c3a919a920be66488608f0b063c0e881170341163e66489ca8a8f084c65d84fb0812223c2578cc9117d13ee08d8cde8813084c4f38cbb196a181c27d8a950a8e1e1439687a30eae1e7c3b6826d022e0e9c0c781d108120f0a2a3c9e7197632d414d8ce50a8e1da43b787230ec60ea42418117094e170420f858e8a8f0a6c65a8cbb13ce339467683a919c620bc136808119e6194408b85c10a4614bc1fb841f094e11d4241848d0eb21e640c782ed0a8d33b64f38cc90f41338e1d487270e9e1e1c08b818f03a2120c67181a099cb12bc3b4872319b71d8c66d874a952b279c65d8735095e33243a349e787022a545fd814a89f733944f3829b197633a427d8ced19922702674cce9095e2544676c37b09e933a6257897493cf084c6728083197632d464c829b19d233b44178cf504da33cc266850306260c441a3845505da279c0d28117107933d61d4895311b620e4241818f022e129c0d2841f19df18d4266482f996a3264677826d19e61334281831306220d1c22a82ed13ce068c0d281d1022e20ba679c5290b9d33be1d48cbb196a181c14d8cef022e33c42378cc709060aac253826104c6107c23683f7031a14ec26581a499e323fc4df818f03a211fc0d084cd098e14dc25883f705da107c29e89b899df332442c4ced8536181c65a8cbb042633946748cc919af020c66989db122a0eac23f818f0bb20dec66b4ce399c61332674c0830c0e12bc1bd8ce799ce0ea467484f584da13d2675c5e70b9d33a646d88391662045c2f94ce78106238c4b9818f08f62cc41d58cd7898e133c25884bd19ad339665d860705363394660c8b11192233413683a71981339614d8ce119ca166466488b299cb33244654ce38a6e129c20f83f699c312bc44688950b3309b415b85990b9d337e66382aa809b00940264cdd8752045c0c781d70acd336e08b818f19b3075c20485c0952b0e0454a44fb9992277227ac083056e13d427d8501097e0c4466bcc1d05d602c41ba4cd58a520efa669c91503a225da08dc01d0016046a663c05f198d330615b8cc109e9334608b818f0349333e0cb8221042d3336231837499930dec2b14cc783162d2a08dc26304aa046a59ac275079d165e0b0859684470094023421384462cd41098cc7151a08d46644ccb8a5614b42688505198a0692592c1e91649332601f837b17f60aac0088060998f017c0c282ab02d2002c0234cc588aa0c42661c50506252c3e0e987e284270dec65f8b0f08ba084a660c4f3077932fe1bd84a296970b545a54cbd860603041ba4cbb844e2c3c2558371197311945b14cb785aa0aaa65ac2311967123c2554cab84da2da264cc25b05b60aaa59ac381151f02f459a422386fe083c54a8041841e010402c8a8d046a32ac64c4041841e0dfc251847108be08540208a8f017e0a7c01f823300c2088c15f8cb181f20e7a657c5db195b12bc2f44cab807e0b740c0806099532fac232821a951b2a342554ca7842a03bc06242238006003c090816a80830dfc14f803f0946062422e845f02ce05a41ba8215008202fc1118061001e0482652c43b094d2b0601f801f010e2b02636c53b09e6173a063c0c707392c6e31885ff03a20582107cb1b041d1386270820c841f31b410784591681083e09e805917d612ac107823518d1328e46884af1131328600d800b0119327e0058120993b14cc1864c9b83d2075c4714059802201641584c999682325e22c84a699130e142b14c7d86ca121c19d4c758a0a14aa636cc6d095a05e40a6801d056201741728c17076931b616e817b029a00741584c4b838e03b403780c496fb063c1d58b7c988b15545c984ff034611541874c318162085a616cc4b0aa930562418bea97070bbc6068b8306192fee5c08bea8caf020c0408656978708d45874b6d83ca07a440a4b4b85ba112258dcb1b00860a7c01f8b6d17860dfc5a54bc3816e2f0c0a6817917bf05ec2564b8d982a2e345d24bc3801e03f4613816c96db0dfc05e8b4b96960dd25b2c5270a760fea5a3c26b16d52c6e58d8b46965b0e6c169826516592d1e1bf8b3586ea11742514b3383a21762598c1d70bb12cb61a386f706252cae271820c964f31141df4b2583ae239a591c1d703de07b43354b1f94860c4a58dc29f06fe00fc58d8b0f961e128a58dc17918ea03bc0068060962b11c42514b0f88b212aa2b7c1350add) (ReplayFast.packedGroup 6 0xab22a6c127158d13d62378197091211b20d9c2b103650db620982ad055e0b5416e8c170235083e20b8c16836706ac10984f50c0e32d42dd895f12b623740eb83ab031e0db43ac820f03650db60d58cb511ba063c303895b0756075c10981b3041e1c8a0d9c47b12ae0a6c15682dd17d612b4246821d12aa0bc42a684570962146c25a855306da06cc19584948b77084c2dd84f5196a06ac109863f041e192425789cb10c2045c4238c7e8c7f32d414d82ad17d6119423a848d095e271c4e5890913860ea40c782f10a9a149c28d853b06de2a9460844f589ea06ae10982b10b761f6c10981ab082a13de1078647070a0e7c5fd863e835713dc1588cb50c0e084c15682af00be017416a8beb003a006c232845908ea12340d58147165a0e6c1a38ca3105e12bc592884512ea25e44b788e7022e0e9c177818f150920be4ea89df123227744e082ed074e063c55341ab855a0174157801b0142017c00e813104aa002c20b84a303fa04841c3808f194620bc4ba87e111ce254408a81aa905f12bc5b689dd13821e94136808314b513de15882130fb613dc2ddc47108261d6410784a3055a0abc1c3805d17d62d2c00d826304aa119406285bb079d1f6e10982b1182a0ab420a820f0edd0ac61098227056212b4107882e89ef084c32384f7082a0e14107839f198e18fa3d0c26b0bca29e429544f78426191c65a860705360ab4157805f00ba2fac00e801b00160954232847509ee012409181470f422cb41cd8347043602c43ed891507521e9c1df8a1b0a4609b42898c0d129924564b9896b16fa238a3edc4af122a1f6c1368a1b1706045c433491593ae276c48a8b7d85de2df46064b2d870e2cb258ac2ed13a51f6e1d484af19e2045c42c47a197d611943d084a10736086c1a380b1162a12bc3ed4b159196231c58a88b28f432fac232805d0f422cb6062821a8fb722544498b1511191e861c38bfa89ef084c15682dd196a181c02f82af003a04c45f5845908ca14f412a800b0036017414d841709460e1c062808f03fa086c09c84f70f4212bc59683a9182214ec27985cf077e09b408a87da965b25cc47187df0ed2326c59647a18f420ea4608853b09e6173c1df826d022a1fe23d0c9db122a1e846698811165b020c0938a4a89ef07f4596889b112a224444682ed069613da596c4af1196233c44088b30f8a0764136812715c51d662098758905f0b7415647a7822e04543d342b1844e12b454682dd085a20bc158420f882a084c02c803f0082083c5e18bfb184d2c561368b82835709b40d54abd81020c3a3c8c1d3034101061c680408c8f0b543c8463f80b20ac4603800b0c8e18fc022845f0436085c0798c5c954b02c409c821a952b09b461d48b984da210e67985030619083e020820f0b1913de136830d0a0613dc15b482f803a051a3c8c2e905591dbe6638c8905591d6608d8cc705610f9e02f818a87bb0e142a34213842612742508417082610541ee8cb50f460f9c41e82270c0e13d439189cf121221844e5882f12bd1c8e257883b12b2256c46e8117031e16660eb8a7e89eb22fc257888e87bb084c20a8413082e128424e829b0c0e1e8c1f3883d044e052c1ee8cc10f2233a44e084f513b90f761098417082a052c25087a3107a089c24e83e7196a104c1ee88430b321c8c3d087870eb21dbc08b85c1108f179c54a4723895e336c3b4414b89422a940a582dd157916665f38417007e1c8c2cc872e8e47105c25785990e45210e25087a3107a089c24e841507ce2f9c01f85990e8e12bc39a459989421e8c5528c2315790f7610984a10f4620f4113849d082a0f9c65a8607193232f420984170536166404183dd1086335c1d4811709ea33c467a4843810612bc67343dd81060f7443488591066211c1368ceb16650f7625783dd05f6123404c83448b3310542098ce111661664465483d97ce00fc25682dd18410f9e2418601182a129c15583e704c20dd4108846c8f3f04e4608474599160c4a3a0c083199631aa2abccc30a55132e24481f90389102613683bc842710241bf8b1508120dfc2ab8cbb099632bc20f821305361d044ac895d0e8a20ea3a0c4090aae132c65a860704261d0442f89c9139a241c08b8a95099a14a464088028e830dfc657841f0ac60a6c3cf87408f4702fc11a8bb906e91e7e3a284af13951d161d4811719911d0625788608c9312bc4844557899610241bf8caf083e181c109829b103e22f445d83ab07ee14ec2798557162a22e22abc607117632043dd44cb88120dfc58a84ca87bb020c4238843105220f4598847b0756063c1ee44cb88120dfc5478cbb196a181c10984cb0aae1d14396879f0eda1e8c41787568aaf0dfc657841f151e32ec14d85570c920ea41fb853b09e6340c2f287248c932a3c3b484af0ac61e822abc60705361d0438f874307520fdc29d84f319021c32265c40906fe32bc2168a8f197632d4303829f04260a6c2ab808309961924596884512f2239c08b818f034a13342948c56965b32d41bf8563095e246443581d1022e3392324c083196a25d43248913095e2ccc4ee84cf0c020ba4282823518162cb2265c37f195e107c65a8563099525de0c7847f0961132e04186071a0225dc1d483f70a76132c2798cef108e33444744cef81062cc4681882892ef25dc4b988e3075633bc5984d018106)))) (q (q (ReplayFast.packedGroup 6 0xe1c0cd85d308ca03cc30080030422038a30cc26d19dd17fe2358c2e81e703cc58d45d3800a02344ef45ab88be2f4a101c20317c107463c2853313e1056600a81590b56074432585d28bd3089c5f041d182b207442d585e91606005429e80b50bfe0bbc3cf87a1131117fe3228c228bd305642d580150c76174e29e80b5184516ae1c38563086a14f20e8c1d102b113ce09c8c6c89af335c4f841d1802a02d45f0848d196a080c0e8864b1635074600a80b5091a2adc29e841f17c2089c65a820309e62c0c0e8850d0296172417784d70f42215a286c6190bd1135e28680d709ad143610d8139198214ec2a08501098a054c65841d190ce231c48889a7022e07440c7826b19b513ce31d8b1a84070e1c1b285a704060e720aaccbd02a9135e20a82e9035f00445af4159816a02e400a8387035e03dc113824b042a05bc0a38009001e135c0ac808d01c9135e0a58a76835f16ac241848f0ba617fc54781af193a270c43089d112be341448441af8906174c2ff864109062a3c24780b9016a028424589c310c227444af89b71212273c14e8ceb035e02c459f851709e6320440241af8916120c4e7848f1212274423a80bd042e16ec10d821d094a007409c82af18221be429d809509ae14341998aa307a606ba2ffc4830bfd22e617688b88ba711645e940b5846a02d410b45ab8ba616ac2ff8a8f1916334c2f98c9d9a0221ac4bd89c1123209b464e87849a030ea43cf895310b226e466888fe99a7270c43089d112be0ea466885f31211322e2e985ab0bfe190445f48e984d62622320c8b30f3e328a2ffc0bd13b2271c43389d313760ea4176826d061a140c29483c30226203a2d5c3870b56158a2e9c0151976334c5478d0111d2322c05a85f31636192c2e985ff0c8234161d48cd09a0708cc21684a899a312046688784991700542dd800f191523a600a8cd3151e34044af897b12d20ea42f988e90902063c53d826b128d34062f48cfd991602d458d4cd3817a27644e389d307520bb446385f30eb3244466987589917085c5efc2351637308c2534ab784662f7c10a461996361862547c2ef05e2270a0a5c2e300c102f600a8387017a085c2dd87a3156e2a3c119800f0296322c03045198a322cfa5c7c0fd171d33d622a883c99e7089c4b984a9016a308a66dccdb03412b1e5b9824e92e311ec679482f84ca20ba0e8c97103a224424dac9b5158e166c44d4cb1996222aa63acb7b18ad170613685c118ea27c2225c44b077d31b66368cc099e7063c0eb8c8699e3154c24a4a85831e075c5424cef890229ea675c1dd03b61be2674c29b1821339e299831099cb063c0ea8bd899c331d42e04cdb8bce31aa2b3c4830936073c2b34cd798ea31aa66ac8db1296223424082f1031e152c610484384ca210a508ca11062102e600c80b899a71204668c18f0a95332604081a2998f063c240852698b7316c04e8019033616ea661c0a3152127764ee81e703a207943354cc187520fe265ec4c50a5932ee2378bd29973044c3344cb184d627c2654c1170ad9326609383d699170a7c1bb4305803a0c1261dc29d05693086366883911b607545c1c11719f11e7e14e826d13e22e0c28180b10a6e1e7c10d4c1784da27c460acc750789303606f80e1004602325fdc29b04ca0b2a071c08d01c51e460c781110f212fc61fb8be7883e13ea317c1610c5d2f660408cd492e7089c4b94bc384ce2daa5dcc41f094d038e02480e296fb0bbc59f4b6d8012007413a4b45968a077467e4b458f6207cc437490588f611dc48245898b1222ac37381e7128d2cb60f481ed0cdd2c3e0f28680958f26d4347869303ba1a922bdc1610af527260b085de802b00ec00a85ba936b25e44e489b495830b7427d4aa588f611e443b4a1b842e086401e8a1a94f300ec01e8218817302e42dd45f38ede02e43b785f3016a026a50dc1990336007a4efc03b17e127764ee81d503d61f1a4eec6a903a619ba4edc47b08f2237a4b9c219042e00f4232897293af32e44b549c983d227224e6c227049127260e881e70d7526d658788e892f3075c0f781e90d5125ce1138b79043205ec25445f3832e08c424785f3039925ae11384aa922b095415548bd871627f2423c4130ac520f608881a0905f0bac18e480385be0a1a319c215042e116c05a80b90c651f6e058876f832e08c410b42b1832e08c410a405988320f3a020cbd90aa900460208473002201641c18647073e17e415682af003a006c005826104aa2b0419180d50946105c158475990ce25c43c289108c93114c0d2463f8036002c04345f388b608522ddc21b042e05e40a3454d88f618340d042b180be051c6544011808211cc17a837d06ea02fc00882b1094513de5a2849489eb00ac13b42b1844e20f2008c04106fa11cc5e6804105ea0df42728cbd06ea02fc15882ab003a00440058ac085630b5465842138be6069a0d9c347063d01060208415042613da0d5c4af12b9010610982af0366010408dc413023501060d58041136a06cc42f88bd04260abc12a826304c2002c00e82ad00be272409181170562274427a83ef120e27340988993100609a42a642b1808206ac25782b112b906ce10981ab00820ab416e82d5082e305c4ae84af182a2742020c2b1008216ec0d98213082a1dba020c5bb082a06cc2378041094516ee0d98213182a) (ReplayFast.packedGroup 6 0x242c48c83531226241c03f89511922243c283837b06ea12fc4f349138706128c47b8353082a27f447e891318ca09a41de852b0a5212f42ad80d3015612524afc5fb0bfa2fac4a6495185de01fc18784bb89762e5a4a6c22f045a0182488c4af11cd23fe2018adf07d10de601d803f06f11c0625781868c7b03dc58345bb85de0c421d8c02b011908461d88700830b05ac0b68185029907ce108863d0b7607ca474c1e30cdd2346213816f0891054609d815091372234133888a9103104c23889ee8f3f1084201470188261c022d5c03f0f3d02ee05d85aa90d7046c155416f82de05d4201486782de0512432c13b041103b6076809a90b3016c0c5484583be07ac440483f88260eb421e8402906703bc06547e382762e320e8c9d303a227523cfc255003d1d6612a8b4b05511c8e15783af04aa0f3a380c009003a2cd2325c64b14811b660c4816c8c97028c540464584022aaa320c18902ce092c130c1790299072613082a8838b07240e280f1013518f62dd869303ee1ed20e5c1cb038518ee5478b15138d18ce05b83748c6305842b785b48c3304445d2407380e611b230bc407084e051230ac05d05110cd619a846c8bff05842da45d182fe04aa27bc31f09ed166e02185d08adf15bc56e4211842217fc2cd8b0e8bff1f8c0f586d883e7166c0f986688be717cc0ec81db0d0117ce35d81f10fa117be0fa81dd03e619aa2f5c9dd0f621ed40ed86688bb70e1c2b145d380d601b423642d1871a0b422ddc1ef165916ae18183748a9b14344da45478846100a286c97916890d462388a0a869b0d441a6835706921b421a8c95512760d4436744f789ee257a18fc31f06960c7c1ac86d0869b1b2c1a6893c817b0c0415540b9817a02e41ab834d133d13de4b4834d0db1129600a8347070e151a21cc35506b61bba21bc4af12790c7e49d834f12a9038e1a483570d3502f64e186f906a2265205cc6e706921c02050c9fb0341021635d81eb0fa101060e981d50d01005607180bd08e60e1c00a8465008203cc2514041802a065c2358085017a11cc1b08c5b17a630bc0508979095e276c05c8945108a25441348041092902e625789db18b6124c0ff83a9002210dc2528cd5152e10e449e88d9012a1b2a050cb45092607fc2578ca3112621bc3498891094a004404a8a96802b0c7c00a80bd08e62f4c27280b9010a124c1c381c1016a1864050897903fe2a6c25784f7002210dc2528b2089ef239c36b809512cd12961d4829d19a910e627b85a2863f02f41b0801508e62f4c042861912f212bc4ed84950aaa14945c98c21063e2514422826917910c7e1d485a3063d10de319883e863f20dc30a88d8802b02f40428015016a18641c381c1154a124c5a284950aaa14942578ca30bb6222c1d485a2846705842e5419982720662108c89b0b361a920ccc29b07f5037e08b81150f5d021605e8473070e128c0428211046611ac2328199063e340c2548147086e037c10c4233870e11cc25182110c12085c30c84ab08c60c7c06a81ff136a0e8c5ea8b00842311cc1c384a3042211940794211870e084418f823301aa0e72119c23504660e1c2dd800f0b560e6a108c38708e6128c23180f3873610dc25340df81aa0e8a042c4a508ca12ac2528465017a0d9c1c381c10be61434108808513be03cc06f4085894a08d40cc8465017a11cc1b38387038217cc4da81ff0a1a128c04281231636129c2ea85eb0872045c56444a5817a0d9c1c381c10be6143400a80b5184a02d400a80bd06ce0e1c0e085f30a1a08cc2d5854d0b9208cc1c381c101e6307c231848b094a004417083230b83094c145454d86ce0e1c0e085f30a1a02d411985ab0a9a17222d5c2e718d11536119801501e603541cc8c1f091612942dd801105c20074145421587520fda0e8c29d1371061e0b08630817b02f4071c0f7070e038c22f846503a2128a071c0dd01ee089c0718215049611640c38cf3001e051a0d5c2ed100d038e07b8387044e092c5ea8a76817b038c05e81970a9a02f40cb845f031a038c1d481ab095e2f4c2ff85ab0ba60bbc31d882911b6045c2e045d3907e23844a6811719b116ae449886f111a0bbc23d8aa683570ea405e819708d6038c2578617111e30bc39185ab046a136205ec0e30c3206ac05e854d895e226442288e7022e2c940c7854c817b12bc30c80bd0ba6206c41f882905de18ea2e9c619016a02f400a863305de1e7c2ed863b0bde174c46d463b875225c22edc88d0bb6174a319c89319ba238230ac18f195106ae071861503551866247823117c218ca30ac0e3002a02f405a83a9095e16aa2e9cbd308b22c6a2d5c88f12ae20ec30a81170b56255423c82f1150a17cc46e45ab891a2c6a0cdc5550929056617782ed12c1038e1c3815908be119407184a3033603dc0e8454384da23a20e8c227049610e4254419b88be2f4c0cb819b08ca06342358c2f1a0616ac2e981d10c3214f45f082350a85074643589c113b224644bd826d03a118661d4864105de18ec43288590c3220ca31dc2ef0752045c26b826d11fe254c66889b88ba722cc4688881118e09b41d482ef14f611fc30388ce8b5718ec31e88bf0b562f7c5f04543870e174c04c83450a1a150a320c9d305da1d622d5c9c310c22744484895f138e0bc468240e38b560e1c2b1819b01c63034108860881c7)) (q (ReplayFast.packedGroup 6 0x104c59a44398816234205cc439017117be2f785f28083075c02049e988c627a24a9c9eb052a254a641c38306ce0e6a4dac3a7069626d21b1c3631961312e20b8ac897bf087c4664baf89020a0c1d3812707b12dfe23f8a9a96bf10a45074b37882e06245d786d8936b320c5b4495f89020a0c4da48cd832a2e22464c48f0ede065c1188c4a91870e1c5bf48b1870e2d7a454c3a7160d226616c895e90ff0d5c53347c397c2257c29e46a391521a8c01b87c289e30b9c4a6843b095903ce45484131192105445882690942181c46683a70b4614ac278887f01e61234461834f166d21fe20988c9082a22c44548607119a0e9c2d185290ab611dc1a38495095e22642dc8bdf10fd163e1c2858e9907320c2814cd9874e0f525bdc0830625048e5bd812299af2f7451d41c5891e071221cccd7069e10e266bccd706a60d644c54cd78dba0d2c36f425d833a097266ac1910349334e3f9812f02fa2e1a668c17d0261146614e851907ed32f61d3840899630bcc61a831d005609dc129833a9693103c5a4451d881a14722a4c1950a91192632483be88a7045c2928b9308a60efa5d7c11d0242105c5d7476580fa02043b24a0b874e11f422b40a1832202823fbc94d17c11fce1f18a0a8867122c21984a68afb15f43f987f6995709741434c4d914a2274136889e8fe71fcc2be82670fd915f62be87f298273134609807f01061a82609c6f500fa22ea559c423141d0a16194828509d20d722a2c5450955039e1fc8c850411031603480e70189084e08a82129533304c24a44eb822a2a640d342a3882a108c15184ea95632ac40998ab28b3f105c2cf415582aa0efa651c411028605aa54bca970945327620a8b40979f108c2544427884e2f3a54cc5e707812a4e20e816c946f28dc3c5807d116d28de03f80810e7d02ae5498a3701562a62549c0a3014e297a0e3c46308d6071a265c47115250cd60c48246862b11bc2448b910996071c1238315066a01ba64bc13b02a52ca61a58caa945b063c5ec44078822050c203459b883a166a511c08b14450f861f08c7093ff0414095451d875a0f3a275c4a708c21002084c10902990e461948a0307221474275432387060c8a1ffc9ff088e28021b8c009025501ce0388072857703ac1c7417b82f60b741ff82ab055a00741b88c0f028d05de15d81768b3f10542cf495385262ca20facc9703ea07bc0f3895283eb22340fa88b28e3f0e9c1ec4689815202b451646518ca21a2439480810e3d1a2603e807f103d1946344865101061a0a319c3810c6532661c682ca992f1bb434b81e90d99322e21e8c9698e7008c0474c6d8056023a634c6690cea020c327449f893e0e6a632c94118b712bc4d64c4d8cc21e3c040874280eb01d40614c2f8f6a1e9c3ef47d999021f62612c3a9150b11ec5424c2185da0d2c1874c1b85de01fc1874c0d8a6e33ea028c41d1691013e028804f002608ea600ca7900a5067600e801b03392fce20b856297df0a7c1b9403f807a00fc5a841938286011c0b5407b832601ec0d14bdf83c21f0a5eac1e10e19143e28786f897a712bc3494ba38d1e2e5e35780830ca5143e0f5880488a7114c0d044c989921352274c4e90a1d2dee00e827896bf03dc1ce4b4596f60ef2596cbe10a7a0e6c116822f17450b161628c08964b0e9c4bb4b2181061dfa18fc4af063d1d1e3c980810e8d2c560c88b0f82760832583c47f19312c0e07389d695bf063c23f812703a620f41eb851f098d2b262398bee956f04540e9818f0ad92a9e11382468b87107c2e14aa3852a2b6254dc127032a06c254bc37b070e0312547c02b010d1e7e1d9879e950310846004a7b82f60532520c2d7051928ee4a684aa8f5f20443e281170f5d245608881131195095e1c18bf2812f005c13b406580ca025a105c47b08f223ba0bbc2d5122904a60ca820a8207007400d819d04ad03b60818177025101be03780ec851f0b6c12d828e939b10344e649db882e059a000c00113b5286e1bd8374813b019c04e4a0b82fe04ba078c0f1013d27ee4fd88db03d221ca4fdc1dd03ae22324f3c0830bb1277e0c781d717b1276e04b81b488cb11ac232833e93a7103c2b1442596961094200401f805e286c037801e8293039c061410b829205140858400939b0eb420149b5824e0f6a277c4ff09dd244e2318c2e921f1234019802f05f60d12485c1910961239e62a83d891af104460d479f88161e7a168c04305a102ee1c080ba8d730df462645fb80ce2c2a0e0c383038115760998a3a8307060c03040d3922617ec47e890f01a6246435c88d7136a0e0c1c389070eae0d64177807f061e14142ae84af11ce17a44e6890b039e11e424a49b5922617ec1cf48d7922617ec46b890707060e7a4bcc60d1751235e46b89130bf623f448780d312321ae41ac85c912a21d5a47ec37b073d16fe28185290b7d034e2fd8913073e25e41b2890b06ce241c17688f7068e1ae41c388fd0eae141c03f80d292f700ac5b3808892f317ec48983a08bfb120c25381810c0117ee21d84fb123212b417385fd0bf625344884969887e12b24b0c083175123f61c2830d04ce23f2489c9130bfa17ec25384ab17d6257e0c08c729227120c48c8911122603d42fe85fb1849034e25f80d2922f10b4256491381ee1d5c35c822711ae257c231845908ea122c2468483122e) (q (ReplayFast.packedGroup 6 0x17b613684b50fde17b447b81f9172208ac1a38335182e044c42a45ed85de167c2f84521934224ac4d582ef053a181c2dc89a911e611361d585ec825316542268981124625f44c189390bae04a44c3451999f614b2271c3ef130904a61d482ef08de13ec3008607083e08744c2812911d6000c300823909f6186c6114129832a11fc22b80e709c604ec0948849063202cc3b8444d8b2a14644c6898f0bae264c30189250bfe0bc44c5844d05d60a741d484fb083e085429d8521161a31f22ffc5ff0c070fbc4c845ff87520a742f688ed0006187c27d86010472308a2f6c19508fe149c29d8bf08a33165428c85d70a8217b449f89a504da1fac2e7852d09a2220c45145ed84da12d44a285ed0be30fbc4d745ed8fde1b940f88aad0a5614b428284d10c621a8a2a0c929096a24ba28cc3ef125625044d082ef1352175c4d583ab09f6000c14e862b08de107c28c83f701661504300877909c60c646118851047204ec59c88f28baf108c27d43f58752149c26e85a907ea08222e5c191113916a629384b10a76148c6608c7f027204ec08689db109116960ca847b0a4d167e1d3819508fe2d122cbc6071351165630383f28b17269c257893e8af70a742ca4579932a12bc49d43fd891a0ff22b4c4af1235150e0388124896b09b4217c29d17ce16521fec29d04da2ee42ca430580320c121e9c46317ba07221d1c8ab113e229c62688a5136a22821c7c4af0ec10df60418c6d07fd0d164ca854313590d061bd846708c20dcc1fe84a685770dec211840b195d08ce34a81170dc507a639b81170ef1061e241837d06ce05ee0018c9516ed03065908994817f25ac22c8463044e12b454689d7018202fc1bd8373152e10540bd409186d212340488afd0b49058621785ec811b10545ad407384860aea019c073013500be1c18368801f0dec4fe400d949204cc52240038ad2003c006800302c202340c3802f0c4227242bd835303d20d0430e83830066323404384170816104c07b82330c5e18a42cf8117002a02c43f18602868305844ef85d70be216a4301403388e600cc0018c9d008e0ffa019c00f000600ca0f4c00f000601e4040807d0c3a165c23980338c7a0c6401941a3978a2eca019cc9d009100be046818702c2003c019802f0c0e318c48785e9091a2f8429e81c10c5a0d1c3128603043a08ac20f8423068a187423b857b05de17c4317845d032a0eac07384b108ae04ec27e84b50b96306c54d83190b1502361e981e902c2003c0fc808d0c4218742f889c9145a15ea046c02f090e00cc0f4836506820bac001800f001a02340fc81610c3a17c44e4857b0bfe063c04081a3099e14141f7830f0c5a049c51841e982c2003c1b38b910be20fbc31681e90bfe0fc43148a2b139107a6512846f02c21884178862506fa128c59783670d71003e0f48bab001d02261bd8bda80af0df461c405599862962018c0ad015228ca007cac500ae015400680030e02003c645844706320e3c1d183850706011c0448a93142d003e3808ac503d20034007884714fa028c0188a59176a30142bc820494fb00bc54848478e022b1405480ad03d200bc0078031146629f46028ad504091c065628057005e062c3808a7d01522ae2380c847195900c6562870100622a0c0548a87959a04cc5704a83806200bc5418133150d32b638081e9039e08cc02b818b158a05840178003001e047c3148113150602a4566484780aa03e41c381e9108e081256ac0550af203e2562c1e9039e15ea549c02f0d111c060f481cf0bfd18c604085df998a068a2e2c529081116d60218a928af3106c2ed41e98af216d438085790b6a32b42bc85b503ca07a42e245b58af22b142ef85b503ca0f4e56285df00622b142da80330006003c1f783f10c5a04843148631022a10f41e94ac58ad20582318c0310c610f4e5688ac507a62b52687c26d136918461c1839a8b6702c450d45798c2215e401b85b2992f01e419244c58a5a131464b4d0d8902267a685c2dd094d342623b847b0f9d341e07886009a0b06dc1a04d0184722f8267dc4c502a133ce1c1832499df0bc44ab4ceb83c207743ef4c1d86f60bec2438c1d067d33761b2839a98db278c63683ce85930b2460443b7880e0b7446b414188220edc0a0840284b3050c12c4065865601921e0c3a7022a0f025cacb950929336e17d833e97cb050c4e64a1184da155c20442cb859e0b0c16544ef81060bb41368a1085330d245b584ef0531168e1d385a2910707945f245338a662e2a129c8930e6a02cc44141b7891a094c0db8288812f001404b4b0787562c1a658c0eb0a8930ae01c8164811f006c005808e983b0e740748c2a96eb24ec1ad86ce946f02cc4b08b75183921b6436874901062352378ca370de2020c34e4c5185e63142615c0f907392dde253889989560e6c44c839c8b5b16b45c5474796ee1d1c03f807d117d2dde37c866501061a92094c21f025101d603a8b7701852ffe5ff88950da607ac3ef4bef97de16925ffcbff0f7e079c33d4bff83e2079434f4bef97fe02425c7c4230a792de653c8b78884b102c21244a58776129200ac3bb0029056e0ad8b8e966b0dec5f749db8312276a501c3291405151e20585468db3105c36c40d586fa30aa062c0d5018927ae2468bea91a3102c5404641882e190230bc40b0c2d061620b81848be7) (ReplayFast.packedGroup 6 0xa8c49c41af819e24f4176894106e211bc03a86cb069a00543b0807f061e140c29481af070a2d641f788370fb2250a0d7c0cf0d9601d44a0837108de0d3400a876100fe24f4176830f0a0614a449c826d155a0fbc4a140cf86e201d41f4837100ea033c078c00305d210542418beb1a0613ec0d78600819f12d40a5807506e20e0404580cf04e603c436d889d12fe080c08a87e481e309b465a814b0906319c1a383130a0e134427d860718e203c44508b3311dd03c630080f114c629a41988a34896b033c03a837107020fa43ba87370cb2020410181150e25033e03a83710702160445283810ef21b8c0f383e9019e26621f4c48306ca32d463340cf99222f64283818d031e12fc47980cf046230c21c0c48308de27bc1c08015068e18241188c6687030304241862b13322294371800303ce2f640c68cfc86e301d41b88941128e0e043b083e91116020c222893d1842141c2688b31196a2362222c00305d2105424689eb17c214f468181af846a108c60581ae87d31b2c49c826d06b201fc18985030a52181c55689428703184c1f4888b070224fc1778939128e1b2c3038359157a250c28183a70b8900561c3831917b600521b8c075088a022c257877f0e8e0dc42c484b486e3162403a8273068a296c1b881ff09df08c45f044b5993a278465a81fe888b316c03a83871472181c1c083e9095e1b9c45589b1134e0d1404083a705de0c4427e89770b9623e21f4c003193a117c22c8cfc8703000c1c389130f462c6a1b8c6e700fe267c1b480b91576299c2fd8a9f012a0b4e65a88f88547251425a893e840729bc0f38a428297020c03f869481fb000c241836516ed030665a8202811b2d645a484a480eb03041bd808d01fa0e040608c9509f6108c2418beb08de052c255860700ea02f207ec0c106f60e0406082a30702030404685210006120c5f5846f02f612ac2fe860700ea286c05e830106061054174858f01fa2c2c0758c0b09320b4c4f4837104f101d607780c3060601d205eca1b017a0dda1c0c0c1043e023406080030702120c5f58c95068212ac58d85fd0b9603bc319863901fa0ddc1808cb68547181c2ff408d81820234151837f0c0e0f742ff836885470304046858d06d20f72046c0c1011a15e4001861f05450236001808d01823254151c37b0c0e13c415143a395020ecc5b083e8843f000c1c08c9514ee16d4251844505ce25345d340e788462eec253846308c2123c1ba8c590a8d023606080e706f6181c2ff808d18ca0e8c0c884ef095e087c49c44ef9312267c4d8877f08fa0e9c27745ff891a2fba2f8cc29094d039e290808d018232543038c650b6a0c642c680e70b97000c24784ab04722c6a2c6c003192a0bec246858c8b6b000c64a845d08b216363198b1a81cf162c0738939128e087e49e8d0f1285039e257899f11f226cc176821f01cd162e41b84af10ad148606083418846129c1a08bbb08c6123c2a38c59143512ee1d3847d18e906f60de80f080ef01dc1bb40e7875204ec07342a38b7202441cd419b952a066a046c92b097603042908923124a000c1bf848317d60ba40bd85fd0c020a8c2c78cdd068e24bc075892718160bb4421808c8a432494241837b09f605ec211834706ca24bc45c892689c710742b1414b80060dfc24185fd0c0208bc51d814b1582324c53b80768977030429984bb06fe181c2dc809107b912ee060892b0a66248c001892504da24c4302837b0c0e16e449689b5124e0244596412988de3272060c0c108de327409440fd89061804658858e818304a407e84bb01822634492898f132a212c2a08773113e02cc08b84e303da1f9a271c19114fe2e7c2fa8990818303f409480c100060d1c1c285f7165a02e2119c3a50272151a060c12901fa12ec2c5858d0182268442787771146045c0418cdf19a9030607e81290b1a12ec2c58233135a215c45580c1022e1482119c2ef01fa04a425d858b0b1a16d411985b909c625c40eb83a70b5a020c303877a89c720ac271874c84671cdc4a882328b6b22942c085ad03da1fb22c6c1290a8203f22c5c92b125220d42a0875d110a138e08b808309c62e2a2a0c2e914ed135e0f781d70d5512ee09480fd05d2083c21483f281fb12ec2bc405180a2116464585b50b1a03f426b814d14f605e425444d780a21164260c423094d12ee29981290a82172c63284bb0b160e14174859f05d2105426b84af11162514260883689af22ac42b89b30983045c09d84d704ca326414d8153098230422f6cc1b00fe313a2e5c38505d21054211844908460e7c5dd84a7091e317a2a0c1290a66150425dc5a90976162a2d8c9b3095e25122d4c38505d2167e1a3839a897715a42cd808309762e2a2cdc38f0efd15a645584af11151506174841500a2010c2cd8c8b169631e460345338ad224c2293c38d13a508ce34386950cb208cc04185218a66335228cc08103aa16b2271c5030a0e14a4268864889bb2d8447f444d8a3231fa073c1950412039c26e841f0a4e14f468643f5883a010c0b541298b2a120c09485d70a42261c4c0892312fa260c1fa85b111d50fd617784e30b960ea4226847f0b52107c5c3821d07e914862ca81290bae14844c789930b721f9c4768ab7113d14862ca81290bae120c29085b1000615042f6862704da23c41f789a30b3e0bb44cb89eb0fed))))) (q (q (q (ReplayFast.packedGroup 6 0x1260af80488a2f25a412544f785b2129a272c4af09ed138623d8cfe89bf2c8c3d881e383c619a20b4c0f5073d059e0b4816689bb020c3a244db895e225a262c4af12b5130e23884191681115e30980b70a8910d604183fe83bb326c43d81dd112910164e68b5108620aa2072c0250052039211bc237085a197a1d9c49303e50e9663b85d1080505a6111816886df123c11c84aa823f0074005811e86c3001c02441c7838e27fa085c10b08090bd6239846c854b08dc030429b85ce0182119c2330d320d4c45a423386960d6434d417b86f605ea0e6c373166a29dc15282a7196d01be0cb876f046201bc0e6421f85de339c5d4420d86c23142104c29b17f1081e239838306ce2d5c2b18565086a2e1430441e988162fd20a9c4730706303a060c1f103ca1a5203ac0750182054627d843b190503ce1c183670b6903060a88579018103561d480d4818f137c26181528183031c49889ad02a201d42398383040e303c47c8857032a0304079877e83b7075437340f38ae607044cf838308e632745ed8989136604ec270820d134e137c29b84568183031c4988151040e23e40ca80750382267c24084730706303c4d6821f134e1b9c5ed88ab01820bc40ea89b3174a0ea42a540c782a215e406340d5898a0efa063c4e502a203cc1b781db040e01d40f480c7032a082406a8195022e075c0d08a7f098e136c30389af13462c5417a85b281ab1a8c06a88a28417102c211848b076613744684209870611cc5ed40c78382082c43888f1022e031c1a3862b172907a60e0820b08e60e0c607881d0e4a213c41581d7018e0d1c104868683b7054410384e501e60dbc03a84730706303c0e0820b0a82152411981e90166076c17888a1133a045c0eb87e283b702cc0ca860703b61a8c4d781170b3107a639b877503d21df41788c2484670dbc2728075038203cc1c18473181e15042a4819504160e94059823305e2228408b81d714fe14cc5cf4233816601d40e086070466078c0eb86948467065428b8117150a08cc5c645178c06145c45343a58816108c39b877503d2075c1788a8514fe0e94316877a8a93082c43888ef0322045c1788607173a23d22a0c20b103a213441582f103ae181c42983a70ad225dc1a38cf081ab04ec17a8a1b01aa02c414d820d190a30420edc3a90276076a28bc3a7190d0dbe03a847302a20e0c60784e5106a221408b86070b7224b44698629031e29fa103c22b0a4103ce03a847302a20e0c60781c109ca150410f8ac917b616e42c480f30322081c42786e1132e23c408b81ef170629fc26389a309a6145a103c1910416081c08b836f03ae2e0c53f84cd098e14dc26985490752323c54282f112fd1526372899d135e145e2fa8b8886df23bc47588f705e22cf464742078322082c343884d1092215441581ef05e20ea414e8cc70a922d9428b84d506de081c5c440f39142207444e88a301e621c41788c8f0752169429d4589924e20d44948885125e234c178811718491396452892b09ca1de403a81c1133211e437185ff03de0822272c0750382266423c8383125622940c8815108e6150410f8c4b130626844288bdb05e226ac09d829d16ca0eac2cb44e1853a0bc405984e106dd05460a884e50dcd15a623c8191074e1712299c5f5133513960a884af0d95115e67480d482a301d40e0838302a211cc6328589181e115c06088ab00fa338a22bc4af127a20dc445835308f2045c03e860d034d10de1a98479041301f44bc41db9656115a0a8c1510b3601d40e0847318ca0824239831903b60704301818f086e0d4c4a388570f0a131c2698bdf171224c410e84e509b217ec31289b084130c640ed80150a6610dc2b4858b1706045c26384d317be23344a3821d09b216c20edc1e303b6251a0a8c59b00ea07042398c6502a2005465a88f906a623ba0a8c62118ca01d42398319091e130410484d90a6616242c58569022e2e9426684c30b6205444d945b1832212bc53f89428413087429985890b1615a40c88117174a131c26d8209027616c2310c62111b115ce05880b30ae6269a316ca8109161372315c87103de1aaa314c6bf03de2212313c5230a5e3302312c2f11649188625788f88007000c25340c787060bd461f80c7143510de21b899e8c3f03a404f461d832232a230dc1eb03be21c2027c22b009e13c2309c8330955181606580e08c0722ac34a8353114117fe4d686e306a626622fdc9a70dc20d4c4cb45c594162d142688265192e2ea22dac483000613ea060c0c1115516860ce8caa8183045c42b4075818201d411386010b4116ae0a58cec8b4301d40608579844e148626c83f28a2727ac29040f1840612b2060c57900ea03c406087e7113e11bc4c780750bae264c1d4851306f613ec3038cb5181e107c4c888ed15be212a289c0c10bae264c4c680750182263c4be889f12760fbc4c887e703ca04542d0856d0a462adc22a851311da1f6c59f4579818215e22d0caad18ae04546264003800622622c6c0030f8516060018cd6884f000c213452180061fda0c1c003030513c6001894c897f000c2d544b580062c6a222c003158d0fa600185a08703000c62e43718006309a1a6c00318150a8e0018c1e8407000c61141af80062dca030c00300c1033e20f821d17f9030603a8371019e25040d783650a7a03042228c1d0846) (ReplayFast.packedGroup 6 0x1ee43db8267062601fc33442b9827e068c2d2821107ea11ec24a855509fe156c29a84e70d460fac209847108622c1c20f82b9041e178c5aa82e70c1110c645788a704ce304c18942b988262c1c20f853d057209941e7846109522fac02742b996d20ae445643f586aa0d2c3be88a08503062436c82c50dbd068e09f85a50422068c0bfc3ad0826108c140817f08020624433811b0576089c21841a388f60fac2d28211025a04fc3c284950aaa156c5c98535034614f420f89e70bb20fd437b8c13160e193a0d1c47b092a15545c989e709fe084420984710e260f6c37181890946276c54385b7072a068c22447138e2a1c645e187128f0b04fc24980b90efb17a429e842d0ef205344ed477997c227ac027477587562a123b8c08319ce279a3b7c2010add0f6e23d860d0f210a0621189cc8003049c2a984d30ab614d41ed895f050200023b5c4df03c207de0fb81ed0d1d0b0646080b30e7908ce07a820282ff0eb4212803f09e22eea001c347192a0dec0018232827f003c28e82c1027d009e0c98027194504fe00783410ed6003c28e817f0286003c3b5851d02fe003c09f865f8846197c12a83de8cbf108c32f83de8ed7003c28e82c10ed51ca639d87290f221d42160c47108460f7c1608bda8ed7003c28e842306821daa1f3c3e708911dae1ef840d0eba11241f386f28ebb10ec5a783de8e570d544f8472790ce20fa152c43b12a504161828104847308e415247258e0a0a74376470185b212b2372c24b091710f425643a38846122c1d146e38e521c9c3958bc30e49189e3138c7e8a8f050c2a384c08093009402440cf96fe033c45446df881631e236dc47f024e239c64041ab85de06aa307c22f018505561d38154877f0a0c1df44059386273c1418994868b183c1a2417f880a09545a84131826233440bf454788c2151a355cca5073d1aa607584aa8d0f049425546618326008c651443188620aa2201c4270805197e1548659895a01741da465792da256c36a8c1b0ed519264ac83590da519064d98989053a269a31ec63300c1028e50080a3141118e602f8130857b16dc15e837287ab12bc46d43bf874e0f5462a83be8c1f183c4e5826704d626f2307c26904d626da2eac5d50276183a232c4650515042e144878d1892017c08546178816185c2004431886212b2309c613067d18d61498ad88bff17fc57d463193fa0fca317cb13052e2c12310c295142916f62de88148bdf18842f7462d824e1982315ca150526284a314cc490f1a0f7a312ca65052629b2310c0a3147a0a4c51f461380ba2e6a13cc01b04f1182627885168c0703b43f989cc8bdf17bc54e40af815e2bac0548a88815f02bc0538a8a8bff0a5c57945fb8c82089c5d94123879a048a2fac29515ed04de57a829315f104d609b8135158517be1498aa08bc331c427d45c581521b7a2dec7f9053a203a2d9c5b3163102f61bd80bc8aaf09ac2ab85e48b670a4c58e45b184d630545a3429984ce0a622cdc59b12b116ae4a583530d99166e1a589628af30dbc247837b196a129c03b82dd055602f400d80c2842b149429c85cf17f608522b9c47708f225921a7c901069e23b22a2c5450aa505fe0bf84a88a8b0eac485454186f60e721dec4510621066e1a5819a86b700f401c816a86a3106c1a841598f121e3c141877281c3056407041a187520ef441784b0801f12bc0d08545001d0686257835b001e07040d0435b895e003c1ad8353038224f20d0c5410d9506662578544801f003c488800f033212bc36b4199895e06840cc847b092a15545c9800f0eda0c5435141a1895e003c0cc847b092a15545c981a112ea22f435183f512b9068600787e1033211ec24a855517261a8c0a9c11519f1003e0078153095e1aa20a9c4af001e06842b9874b0f8e07dc414886f02a601f408881a709a20fac2af88e508ee12522b9c00f0a1a22040a9c4af0f8e21bc0a988e2834312bc00781a110de1f1c0fb815311c611c43a5807d0ae623742e684950aaa303c27f837b183623822b9c7c703ee054c471841b04ad0686257800f0f8e07dc0d0857311c506863e3886f02a7045463f852d0a5213442ad81a1089e1252007c57902a60664257847b092a155427f8b930b361cd434985a5111e306c00788928b4b104c12b459b8826095c2ec85998cae1d943674199892617bc0cc45799102054a2b9c471063106660f088e882a712bc23d850d092a15545c98525033215cc63f81530af2223c2f2888a82a711ec24a85550a4a2e4c0a985988ae715cc3694579822a17643b2866e833314340cc857912b2143423d84950aaa14945c98c4b0b31066623d84950aaa14945c98599082e14e41d48c7f0b9e0434132819904ae15f408a80750bca223a2ccc5990fbe21043c888948b3331fc3d38c2f0226206a2cbc6350a05162e4a4829d12ad162648e813b107515e623d8ceb092a15545c986d307ea22522b9c895062a1da22b4c14b0b561cda2a5cbd706990fd60c78cc882d30dec0b44003891a000a027c227009d02361c6808c86c70d9460e41b7836e170218ac1d50bc107e60fc831485a3121c1b1421383da084a0c9c4110325007e53c801e83330fd40cc82d08a9312bc446454596ea0d641aa86ca8a830d6c1a786d08a67124c1a385bd01710386677895480d303dc1c3863d00d203820afc195161d)) (q (ReplayFast.packedGroup 6 0x33e42b684d10abe07040c28494825f04340e0875308f204bc3ab8c7f0a52156c24a83530ca5027604e80a183ae07bc329409d804e043404e80a10e95027604e80a199f2133429481e3078902763a8826d01420f143a4852b0bd21414594875280071cc45ea873108f6009c086809d0d4631fc294855b092a000c2398383181e0472001c73b0006066c39f83fd0e790276398847b013a05fe013812f82fe047204ec73b03362e3c39e4027895e04bc0588001112a009c10f80b10426000409789630ed21b4c21b8cb5123d009e0588001025e1da444a821312c6003c0ee809d1082092401384370da5043e233810e813b0004058812f042607740a784930ed2012c471889512c61b4c0ff807d012a0ffc04e8a06849325642cd83f4842712bc0e08212804f009c48f4213816200040978769112a084c10fc1ed0fbd084e4ac80830c920ae2105c36f091e109c253412f825e124c05881f2836709b4188412f836611cc09780b1070612bc3b1888d03821b342d5820b181e20e20d9c12f016212bc3b18949111a0fd41ac86cc825f04bc65a8280825f12bc10f8315049202c418f83a900020e0c0e08213032215b408a8711025e173c291852d0a5213442ad8ba900f201f40d984790da106ce485849505d606ca109c3a90eb61af403e82130fa50c7e3b6892103821b5c21b8966843f12bc18a8249050202c418f8191043e15b408a8711065e173c29684d112c21f72197c26d0fb9087e4ae876d0af209b4041821f12dd0c7e490875b123a0ea4136808309d61f4a18ac4af050202c42ee85ca861f0dbc11b82b797d6018214dc48f098103b6205879f01da0e8a140c0b1001e0926000849302c20fca123c18f168905e6205805b02f2100a105c11703de01f422981a70aaa133424a8529089508262f1820f05ce13c425641f7845a08bc14d41e3877604ba0f0c3a70db5054e0e98152807700ec030406f891e01ba039c17300e5072e66684a6816316e405884930002068e2f181a3046619120d1c5e3041e0b9c2788520827b089c09e8bb316060d342158701041d02c62dc80b08327108c29e820b07e502c624980b10026064c21984f109b1066610084448327000409f414386960bb464340b1844e29e42dc814301e2017410080b08287080455340dd86960fd202bc0dd070e073431e40278286064c0138661000e002c02b819908d2329c6194199880e0edc154417f88e605fa0c2c66306a61e5a0bfc41118a504fe24983f2825f09a403a40e185262b42058cc01049203d40d74039825e05f4123400187d622040004021992a12d2000c5a500420ecc0108039063e00040bf8cb5004202c401c84af0af215cc4ae891d12b6223c0708545092902c60108039063e008401c80b108f20bb424a855509fe12bc09f40b1895e22441fa87668073124c01080b102fe0814108841b000211c465f8d010a7a23240c28039040505fe058841b004211c428e83ad004e32fc3ae84390cbd051e378865c8163008424981f3028e008424984e5004202c42098147000212bc2b9848f0af22fac24a87230aaa13fc32b80e1011604fc14686cf12aa24ec4ae888f0b161d941418a6a828f008424981f3082602c42388021197e1c8c10880010332022c257823709de051c0bf8599057225742c5858914a905fe349888f0e6a224c12985ec827f0c34187889b01061d841338762821f0f4c20040b1821e02c41188000816314745b680b0821f008400084930a3a2d9c5b683ad081a08141d281f30162065c53881cb092221641b480b9160102c61d6840d08e21c9c30b80890eb101a61b0806880f703dc1c3859c80d303dc1c380690c0900862dc80019102000426f802103ee0002010c00103ae07840f140018b4a04fc1f58211025a068c482800110ea1f2c47d817f00f600840c484cb0bf60e54543407b8efa0d3a010c82d0222241c24a8b950aaa23545c9851512e602fc41e80b11206115459f4001800205fc2d282110f0900062d281a30422000403d83eb027e008438b407b827e00044ed8139041205fc1f585a50346241424a85550a722e4c108841308e2176418a86f70dd2008440083ab197e0fec14e87fc8043062409684930edd0006104817f07d616940d18905092a15545c980010e521c5a000c4950aaa2e4c67c85d9004201ec1ed8001109501ee18a8674800312542aa8b93062a01ec0c7855309a6156c29a83db021e217442f8001024e0eac20f81b512ee0f6429e832f10b508260bf83eb0b4a068c48284950ab614d43dd88bb0d46049c1d58b0707b2107c29e88b50506227a0d1c20906960d5414085a50346084409f877d11dd082610485a503460fac108812d027e124c15b818907ea1dbc38743f581060ae215bc20903460fac15b82b901061d3c133874c857317346228494850308242d281a307d604fc28e826512f60a042c282b706aa10d43a642b7856e155424a844f08ee13743aa42b7972613fc5bd830d0e1e33d43904209834608241aa88708413068c43983eb10fa11dc24a855509fe139c438826716d627c415b8877041221e20bfc5a5042205fc09f41a38b4a068c108813f05721ce40bf870d07d61d0c23d813f0d460fd424a85550ab613fc29a8b070e6e107c1338b6b0a7a1cf215cc5a5042204fc0bf85a5034611ec108813f07ea12542aa84ff0572) (q (ReplayFast.packedGroup 6 0xf343174085821a13440d381a50042063c042414187ba18440a081dd068a09cc1cd83870c22022c3a38a6483bb01d424f83a103760f74308827312a506ee1f084b318f6121c00d82fd067e03a40dd809882830fc41ee861104220fac2e8839b06f60e1c250843d03ba07e4604897b0a9e05b40a087c5150e084e14a83168283050440284350e39050610481110282295a0fcc3dd0c220e6c250838706f610f40ee83cf075e12cc4a941dd9156026c4c4877f132a269c51b808305de24c40ee851d03f226cc14e8b1083bb1dfc1328586816b0e1422e845906ea129c25580ef030202d20edc1db03a6077c34d41db8f7a075433b41b58bea2bea06fc7af036a245406f8824836b204448a8868835f008426b802103b623e20d4c38701f90326450822b127a03242dc88ee81931fa4119899f01922134124892703ba266c23f818f0426049c08884c9172a17140da40c9843e2664115893d0466267c3f4841b0492249c0d4821308e207744cd8623019206240c7821d045e2dfc10184c9089204340d780b0849307744cd847f0426087c4cc841307e21fa44cf8249109a1e44268855f092a095c05c4249843e26641f8822b127a089c0d480c8845708ac119c21f07e22662115c4af133d087e1dd807484271fa401081d311dd08265518ada83b31a3c33481d90d2507e628e801083df081458b4157887a055c4e641e784021f443e2868103aa28a20f2c02113b904665dd81e504aa098c20983cf03ce0464256801105ba29ec21e82ad06a2104c0b341e583ca0aaa0f3c86b03cb0b742564135826a15ba0f1c5a1050d066e0ff854d033501665ae805883bb0fac03a40ff860a03fa0ebc0eb0c0102a6056855d015228ba0e6c6890c95071e0a48a1a838718b432941af882e2794223816c8357001c13c41a382e62e1a0cdc9f70b65065e63884a681c3038456741938baa19320c2ca41051a31c41f3411386fe138a04dc09b0fe1008608985b900420fc45ff412b82560c144ff417f897e0b3a0a0c86101061cba010c021022716e40f9409b915607ac37340218912026c1b78020818327bc22185608137073c244849b068e169c23783ef022605040d7809b018209ac3d0830d02fe175c28186a30a520612060c1cf02fe03040c9418583d607941e086d482ff105c5de8aaa8137073c2d383bb0912126c0d7834700ea026c13581970b7e0c320a0c1cf0776122424d83670226066c04dc48907de169c237836f046e08ac559809b0309044e0e7848907de126c1b383470b4e11bc1dd81a3035601d413587a1061a140c29481130bae16e418c817f02821f82089c11318ae1f045e487ac8347073c244849b06ce169c0d187fd0f761f9c3fd880102be0a0c178847d074e1f540c88a19176d06be17782ed118207ac37d419b833607ac0f286ce83471eec3ee81e70ce9066e44781f10d31044e0cd8113022e1ef43dd80ed0f81066e0cd8115103e208c076882083371eac3d680ed0f51065e0cb81f103ca1a0a0cbc6851035064e44581eb0d950616244846f038e070a0bfc6690cea193c338867f0106155a0bcc67304da19d2078c0f10cce0454341409b80662dbc04d415f832e08840fc8cce82870a7c03b414183ce1a8a09fc52518ad04f667081b281db09ac076412f979609dc19040d5822e0352076c28308fa2da4281853501da129a090c19704623062087c9b9050626fa078c117197103b620f8cd881bb05e45fb40b5870a0de459a8060807b00f46154051813a003c001838d016a010c02882591916303a028c0b500a2000a05ac09d001e000c06e840f13de117c1c68b810bee02d425a40dd8926027400783bb0325032e23181cc8193080419a409d800603dc2c7809c80f7007464f406980f601a4065409d89260eec0d1811d0161000e3b58003001e2e3c07683bb027d000e04e85f9000502864ed813d0db1027604e8003193a11644b5409d8006032406e8003002602841d4809d01e2043c23d818f156e32a43d483f502860d643bc868a821f043c6548117032231fc4368cf6821f20c44138a37105903c6078818f156e32a438540f18e4218743a440dd81420ea400180130a260374552810f013a03c440f8887116a22dc0ca80b305e20482078c3a9025e065440c8889069612542aa80f10f6504be0a188891042230416082ef024315640af410f954a205c43a8877069612542aa87b101e314942c840dd954a1ccc398873b0e7a06540a140a18142000c064c41d070a300c2c782330411028600185f90192000c06e80a101a603c4396885f0bd20fd41a5886281e311ec22985550b521252050c0030bee028206ec0030bee028435140c980060ba41c280c90d461bdc069847b0bb213442af859f09290326001801301430ba42c786df01ea090c078409d85d2027411988fc813b0ba40b485f7070a105422482cb053e06ba001c3bb000500a607a84268007000c04e89fb001e00a4013810d07aa063c2578a7f02c2253a014c003013a1522001c4af013a143404e8003004e0284007811d02c210440868423171e0d040a0810f024200a401683230192063c53f895b01ba2592064c8dd01ba237a050c09d001e009c249886f171e0d0408e89f903fa1ed40768547112e03ec12980c90b8d0276013849303460472001c0030142000c04e8027021a04bc0bf818f08f6) (ReplayFast.packedGroup 6 0x2e629e80b882372afc32080370b79038e0718b088233104c23885b70b4a0fc426180730b92022c08c80010e8e28fa08cc3f1011601241e6811914ba2c5c0a54119840216e410241118e8e1b9c38486ed0e0a199435286f91716099c2818c0d09b904063d2879d053a1e1a071c7250e1103762dc8200811300843b54073811211c406e80730959037621e80898826022422481af13f90226238841316a901260208048807f11c464e803e805f0e84017839e807f00fc00583ad02021094238842307be0224154408f8efe265420980e306fa22aa01fc1010dbe00fc1d68413087627341ef8bad0236095c2f9403f82220fc408083ad084a2e3c01f841308e20c640a3843b139a0f7c5f2811907d2037404482570b6e0724154808f039a0124373814b0dc21a5436e86bf0a6616b20a3c1010dbd04461f88b8f022200bc4fe41118202104c08889fd072e0014224411193fa0fc408083eb171e0eb4212828d007e104c1bd811108460f7c3ac820b033504461f88101049e092c0888423075a10941c089cc822308a41004101822204040c4843d028e27340048867044e04620a3c1110312046c1d6841308e2051c62985f2828f10f44e68157175904060808413075a05bc21e88d70315040608883ad082605bc238843d011219640804111887a0f7a080c3ad08260aa4379811b02ae0f3a07cc225049503c609a81e681c7001c00d85510be5038621d800481bf07c42f5406b81e201aa06dc1f3001e07f406f813501c21fc2020c0210ed62114010876b0f8a01043e8409380fe01f443a40698042186c3e440578042024a024c0210ed61a9402086ba8073129c034846300ad008e09486a517a616e407180db01f21a94028869f07d6008c350868f0cd2080409380390091008e06d80f90d4a014434f83eb0d421a3c0ff800f08460a8431486030cd2049c01140f98d1e15c420a83ef0d4211fc071869501b60fc43348cd30d3e049c1d3804903f603e420f843b08460f5c35185310a4a08542f283890d3103e620a8449170e0b9427840e381b610f4071868f01f20fbc5c386a10cd2334c0938049047e07ea07cc0e30d1e036c35280510d3e0fac334817104021a84093804881d32f4c35240e3846e123c2b8836f056d036e01080db0ed61a9206dc3850042073c23783ef0b4e1a6c60780db07e21a7a06dc6830d1e1a8433481e105061a5206cc6990d4214f434d8695018b120c07180ec813f0fc4305409393ba0762035c68d0d3e044433d4065894e0604255404983f22ba2011c9ed156a008c5748bc71439008e5748063156a0e641cb8aed00d62ad4074804915ce01945258023013e2bf461a8bf915520dac0a3406b956a018c07485b901f1018e0328a4b1512018c572802301262b8c2ba806b15d9024e50e8ae9156a27b45e382c480932ad40d9804880d7110419884b909da2f42024caed143a2bac4f68ae915ba2ad415f806b00922b9414a80db065201945258023058a009c571830b03b6280a036c27d055501ae4f682bf0686096c16d8aaf197d0196574809315ca07d40dd80650706083418e82f7169901960328a8900ce0362032c09315ca27b4032801b00d601b4080406583ea2b8c0dd8aeb052e2bb40628aa903762bac011832b00ca12e4288835d060e036606c8c73143903160fa81bb01b22ad406286b90115024e04981f503760c1c571825115d60a44011828515d9024e06c8a1d01262a240338c72812706ec57581f515c60a4419680c90376024c13f833c83eb03640fa8ae882032ba416b810083f3111c56e41f5858a287206cca1d01b22ad20eec3c70ba5076e274835e8047008c50e41bb956a06ce1cc8ae8815f022c043806d0639008e5748ab507322bac05780ad1496008c06c84b6835f0e5400241a58e2e1eec03e867482b71c1c4d88037102501be118848f09de0ac40378bcf08b5050611a84ac81cb14141de408581ee0e1c36c80e5166d00a601081db0d61005e19d833d05fe2f02002c39b070e0f7401480270446001404283ff07360e1c308808a800b0e6c1c383dd0052009c308813d07420f743088005054a0f8416f858c800b001400b827509660a92042c61107360e1c0a5402987360e1c30883dd0742127c0a08029010a056c0a5c1a50e6e052c44f41a58ad21dcc03e86dc810b04f4042415b873612840a08029070e18441ee83f1087a27e408e816713c6056c500413d879a09ca042c1bb054900a60a0810d07360dec1c3861107ba0e8404283bb068a04f40d286370f0e26ec4db82ef01060c443a085071382134401481f5034d069609e861107ba02141dd8345028204341cd83870e8e06bc0d281b308a2332c1e141a5932a077429684d1034e0694010818f1211077663585a313a210844e741af8a06141c29484d1188504f60428141021a0e6c1bd861107ba231c45988bf115606bc17781b3027a140c35185290842168c46740858282021446581dd115506be308839b070e1d1a042c61107360e1c3a38141021a0e6c1c3861103f20e6c0a0810d070e02143bf81af19c502161ee861107360dec108821f0282099c042850717160d5c376421f938e26ec13389a6842305041cd837b070e184410889c70f3a269c04180850a0e0c4c1ab8704842318440a0839b070e1d1c0868387010a141c2dd81f98f26143c67141dd887a)))) (q (q (ReplayFast.packedGroup 6 0x9e64a8027007203d4278891700c100e6013806d0072013c256403980da009c0278601007203741264039887e23f2013c06d017e0dec02f805d004e23f416a82e305b200e403b40278866017403685b9017e0dec07b814300ee012c16a82dd1582342c2568463038e0904121801919a2154401380f080db02fc1bd84cb00da01bc039809b06e6023c02e82d5054e0b7406188fd095a006400389f3048609844fc8164811f0dec0378c950136023c13e84590b0101be64a8a7700da02dc037822d00c20dec06584f681370dec05a8b58811f0dec05f806d00e60dcc155801b01860524304816880e7118c181860f095501b61bd8a1b06ee072c22e830116860b74036406f974e1c040c1402f917a11cc6208347064a0c740578467082609c2011c0230027000434f802f00261a92026c38305a1004e00980730d2a1a4c074846f009a1a0c18c808f0bae1a8a026c48307a21a5c2d185230a5e09a4026869d00de1a8c14d842318ce0d9c06c406f890615c4647857b0d22107c0a084b4809b120c5f5846f068205ec03780bd009a0d1c05d801508ad023e11e802307de1a5c34a86a104d201bc217869c80df0d8c0c3869b018a1a62026c0010d461a7c0a7806b089a01bc348402f97a6004e1dd80230d2e1a7c1598013005e1a9404e80b10562283c559810d0272107c31386a2805f004c334869f02be00bc34740138d3e0134047806b0026081c34c408f809a1a4434f869504d20f14291852f011e1a641f780130d06036420f843b087a1b7c0d686a2811f1a7c34a8269078a148c28f84d3009a1a4433485b90d1e01cc5d7869b020e073c06740138906004c039c3ef0d41013634f86a5007f16e404e402f805e09a434a402f844e2e1c20f802f08521a82017c8a918aa2ab2009c3a704da1024291851f005e1a4411384a9083e00fc009868e807f048415884f30d4500be2dc851f074e1a3c23f819509620bb434d853d083e004e4548668801f10ec27d400188e2104c65f84c3011e0004017827f00e600fc06680d317320abc00785b90dca08bc009804f04060b9c170400f807e01cc0478881098600041f880d30136169402680b90d460f34017827f001e07cc071862b07ea264a069c03f00e6023c06680b907e21a8c2618001021a1694069800f03e632cc071821d01360fd449a8ba11389034e261808f000202e401f86a300e604342dc8aab01a6073c23d8cf90136183205cc09b011e16941f580fb08ee02e408089051a1213840f683f4820300842dc84db07ea131207dc03f00e6023c06688810986000408685a5095e02e407d80210b7212542aa8b930a2a04044468893111e094c5be4101974a0fd448e40fb807e01cc04780cd005e09fc2618413001e0db402986e5045e03ec0fb844905c208fc22240fb807e023c00780730dca08bc066805307e210ac0cc40cd996a003c5068227091502e6261808f00020f34086802f0b4a0fac44080cd01c604041aa80fb0f061c6c3aa874304ce07b423d857f017103ee1f5808f0986000408688810b4a00bc1e680cd01c6040401f800f06da03ec1d5810f0e1a1cfc39c8731053a099c0938af0821f00bc141803f011e003c44084c3000204341f8804908ee0d5424a8b95021e1d7c2f48794821f155427f855305de27c44bb82670e9d04063bb877b0e6e1d34177877481c722041f884c3011e00041e6802f091e16e4253843b071e16e4010827f03dd033613f87730f021c5c3c7878b02b21cec23b83ab053a14f40f6841f054a0fdc1a38a9881731dec395879a811f00bc2d283eb07e2130c039808f137626244db810f0a7a0404459843b019a020c1d083470092022c2d68a5f126632d4100408f87e20fac0ad802f007e038c09c808f050604444ea810101721a8a088c3f107d6056c01780e30272023c141811b020204643cc410187e216942618073007e14f420f843b074217241a3871d0202012401b811082370fc41f5815b075600bc0718139011e0a0c2d2809b0172231c45f88c5053a0bbc133853d061a107c2cb40b987e20124066802f07e20fac0718139011e16942618413017210f421d816707e20fac2d2802f017200fc08d8cb506de064c101411b819a1d1c045820114bd02e60ad8283094e14f424784050c762434133877081370fc42d28073068e0e8421d80b8811f0fc41f5815b007e169426180730826269c4d98995075622ac04d88810efe020c08d8347074210ec22384a702ce1184025808e823722ac1778b8b0b5a13f4498897705a5038e2d284c307e20fac0ad802f007e038c4d389b3132a190445583ab07f614ec29f850109f2146c5f48c3b07222e2c041877f02330e1c31840e387e216941f5815b005e01cc01f828301c627644e889d50d46099c177853d17c210ec1d085c9068e1e9437b804901161dc452f85ad12320814110893681c70fc41f5815b005e0a0c2d284c300e600fc1d5811903a20a7429e821f083e10ec1fc83a10b9214ec1a3850101c504661f883eb02b60eac01783fb0a7e13e414982b481c7271c3ce8b7b118d00be1f8807301c6046408d84470a7a00ba08dc11907d6104c224853d148104661f8807308e210f421d83e109660e8419b825f05fa11b40248aff040206e45d840e387e2130c039803f02320e841ce8647088e0e1c071800104462852071c11b01c5) (ReplayFast.packedGroup 6 0x121c54380b10ca202bc056802281630bfc00d8007016230da01fc03f015a2a1a018c46b00e20674018833a8153086c2a18218814b01e42438b57039e02743288a27140a029401180af007e02cc0c680a9107902ce2438b5708de190c07c821b16ba11b417d8b3a815f1864054c4cd013314a404c409d85e6341461b40999826320404f400d9722334c006405b808a2efc023400d802a00345ab805b00bb08fc5f0405b80b60cf200bc4871722005a021c3cb0085016e2438b9116ae0cec17f802f97820494125400d802a121c0328b91001a007e31f808b05120bcc309400d802a121c017833917222d5c006801f0036027200fcb5717222f040928bb2801b024457e8c4908de003404c8bc1024a016c02e828904be09741258b79087a31ba006c46f0032006c2a88071001a11b411f83f10886007c08583b88123001c00580318c2a0262017cb57005e0734122803080cf2fb41f8807a805f01940178015090e019c17e833e80cf2e445ab81cf090e06dc0e18067009e2fb4144846500ba0cfc66d8b3b042e08fc3174067804600fc5d484cf097a336c06880b30e06049c359402f802a121c032846f005e02445a98a5100ce2a3a048c4870106294c5278295009d00be032802f010e013a041c077011500be02785ff17da18fc526829714a500565c880c9015202bc358812719a600542e08090802b2e4405786b10152049c66980c9010e2d5c0e780af004601945c886b10106176426685290152049c13283c10dfa334c5ab80c9002a00bc14a8a4e805f022c18d802e802b11bc529808b092e09bc00a408381522e4405786b1024e019432d802300f2020c37780b9016e02d467982c5144205c451340b98516170417c40b596ae019405780a917221ac409380b7016a090430040b79722032466981b4816b032432d80790046020c3778621058a33ca058c2f5078e04ba057c037019102a606480370dfd02860548a86813b12cc5f6820e80cf019c5ae85d281372e446694091948217fa047c5e71559021e09b8297052a2bba00ec28b051a007431c40558d520e7a018c03100a902160ba81a280ff09fc38f407785e60cea039c49901c214f2021c417023900fe00086c500861b24257803f0d7901460078004808700043628073009e000c2bb802300a2015c08a86c1008616c40d486c280e7000c03983ef0d8d01ce00086c50046045462b852d09a2054c2dc86a680a3014400086c480a311cc1dd80510d9212bc35e83830382027460786c3141e2d7c0358479083e1b1c1df804e80a315dc07940438d8219541358083022a069c27580e5099d00ee0d2807f01021c32015c13500050056015863f010e077427a400380a201cc00a83470086126c0e78003000219ec01d81790cea19cc011856b074e32f4291852b0a5a141426885df061225dc187866a8087000c000867b007605e433a802308ea121424384890cfa19dc33583a705da091a01dc15100a100560288043002a0544634401580a211bc000867b07de19f400a85db007619b2028c681000219ec257803f0cdd010e000867b0006008c021867502f20c4c28384d100a21a0402484af163e2ea4337810d00d602843364051800601dc00180010cf6010c0bc86750626140c2948023187a1d12021c04300a216bc33b405180a2073c001802302a21a041028479016212540868c2c80a3010c0018607000201441f9836714c1010e0218049000601de1f78051809219cc000867b0cfa0e9c50881510ce9010e021868100a20544045407387de19f2028c0430d02000c011800100a201ac0d384cd0a6e199c2378673000219ec0088015090619e433684c1191e19fa028c0430d0211bc18c40438002000c257866f016204744fc8c6118960f92001c0030cde010c257868080870e142378b590002047403583850ad603f433b8483000619ec20a82e907de19f40c2804f154603b410483670ce9000e00186810086199c20e8c888087000c3408483008625ac336404380061a040118191000219ec08b856b070a004407e86790cee0bc425d80d50cfa058433f4003800219ec02185b90005010e000867b0086149c3408ab300a1010e000867b0086129433686670cfe035401140438002010c042406f869203b201dc4170cce102c33f813b074e0eec011806b018e06442418b27007501b6016812280cb230c1c3846f0ac9013e0008074807706b42e18864804f045409f40118c0e009c008843b11f9009e1bd84a708c60dcc0df84fb002223f4027803b0a82009c04883410b1e2b2a027c37b05aa0b642f8403b86f6009c07380110b1e013c00888fd00ca129c16c803b0179019647e837b08c60dcc31f8cb6807712ac032803a809f00442a088fd06f6013c231845909061234247891306e618cc14782d5057a2e0415d8177055601bc000806c80df118c319806e80db009c25683b502e605f420b811f01b5013e00888fd094e0b6403284ab009e00ee077803a809f004447e84a705b2009c1a0858f017900460088c950b9500461bd801108de2dc427d4011804e0d041bd806d01d601cc253846308b20dcc50d80110476017c02781f303fe1594514407380da03ac037cc95040501b60138341192a0dec25584ad08c61164215842d06e6286c15180110292006c5e682aa809f035c2a5403993ba17ac06f81df10dd)) (q (ReplayFast.packedGroup 6 0x6ac00d4003800e0d9424184fb004217f40078367000a0044009801700361264036843d003e04d40558002803f0f8c019401b800e008400cc00f009e0d9427d83e10035005e0278ca10056200c1d8801a800f014427d400589f610ec0038004802b00ec6344007801e0d9400a85e107da001c1b280150bc210cc03d8286802b001c00a8027070a013c1b38007001604f400d4015800e00441b2848306ce00dc0278015002e002c00d401784e600b40d58385083a05fa00ac007009e002c1e6801a80270d942418d0706de00c2004c00b0932297c5698063144604cc63440078026120c004800716ae111c00b83f107de2fac039812906e2025c0cb80188013004c008848306ce0d940148385070e0e541c984ab17d6022c250835b010a120c030823917c608d401a8009002a05aa004c04f0592002200ac4c10029004e20b8013003e008a009c01316ae001c01e8005090612ac27d82d9047207ea009c025070e0e141c983ef0016013c1b28483032e302400d40098bde006c0048625033e004a012c0250072002c0278367007a03f424183f104e60fbc0cb801b07321aaa01cc03d0b69007e250816c800b001427d401d803e007200ac01f002900de00f80fe806b007c0f14033803e04aa018c01f006500be00f81028057007c2e94029803e303a013c01f02c5009620e80238946007e22c8ca519161274224842908e211bc1f9401d820a04c2006c48312d613ec2dc81d700a6080a005c00d0016000a006c0890016008c00e83f103a607ac01086b503ca01d40e78b5703a607ac1b38021001a089c1f786b700a6120c357806f0a2600a200ec1d303d6008435d401b89322c5a00bc36f03f500560848305029900360058021039e2e1c3f983f1087a003419a811d0055003602b800b80160754020800d002a0fbc3e04015839e002c0ea80410b4e00343de8b5706ce1eec176804f068e120404a82830666142c27f858317861c3465d87b880170084006804900160fbc3e7400b8092005c005804907a2003401081cf00d2169c5ab83470f961f3400a82830b060bb427e8509014e0cca00bc1cf0b25002e024846f001a00840e7800b01821c3a006c1df006e01a2005c0210071002631a8ad6800f081c4588007064e2d5c5c88009037a187c28b83a080130fbc5ab808b0252005c0038327039e2e44004801d0b820a2c520800b008e003400d8023009e17fc0938b971401006e04580a280132d5c0948017000e073c5c88009001b003401b88a71322339447a400d9826008c02786eb0d6e1bd40c7826706921d12004c129002e001c5c8801f0012006c027800d05062db4012812d024e287a00dc01f011611bc0e68b5500862d5c04580171722006a006c129002e001c5c8804f050600940938cd3010d00265ab808b0252005c0038b9104460b140238009025a00340278283010e049c012c6ad05321aba00fcb570252005c0038b9100322db4096804f050604f418b82450741006e669800c8033254c0274017800600d4027401588fa12043e74007800e005400d8019002e29d44044017800e000c00a80170ff6006c00c801f0a4e20343de8b910f9a063c237808d07521f5c28c880702261eac08b85668033001c00a8003002e1fec00c801f86ae032200cc01b070a005400380191012005c04587bd00061fec04084e3023a1eac08b8a468033006c1c280188037001c5ab80150f7a000c00b87fb17221f340e787f5031e0324040826706ae1d1200bc0170716001c5ab80150f7a2e443e6818f039e11bc5ed880d17e627f43d58ca91011005e00a80c916ae005400383f110122e443e683ef101611fc0e780030f7a1c6403e85d9099a14a4263818f0b461fd41c481a103d2203200ac007002a019400b40198832158a00bc3dd07e2005c5ab8003039e2e44026803b07de1f2c3ff857d1002023c2ec401780060c1c040808b07e2013c139857d10fd00560038065090e2e4400a808307de007a00ac04f000600542d787bb00760d5c5394015802a0b1402784870006006403b87bb06ae005c50b401987de2d4a00ac04f000630dc3dd803b06ae299c13583f10f7d001e1f78006801b073412280a0800f01945c88015001a01e404d80070036009461b8c130296006409385ff00ce021a012c3cd005a2cdc08e401b800e01e4012801b079a01ec4fa401b800e010c04d8079172230dc609814b0032049c2ff8223058e158a00ccba301261d440408730800f006c0c480270136006400d8b9115622f04003805b008e057464440278036121c00c809b00f202740508c13004600bc29880270c16106c5ae84cb05920f3a017cb57090e01e404e8c131722026c0508023172e11fc0c78127039e00bc125821d03621354013809e805f121c03c809d18260fc400b807f0c15006e00c809b00f22e44017803f0ca200c4050801a806300c4558403f986e311c2c24031808a001c5e0402f96ae01e45c8846f048a012c02282c3188e304c0a5802f012227944a9402f80f2311c32881cd00b201ac0aa860a80332d5c02e86d9013601e42438b910032027405086510037008c04c84cd0f222e5a00ccb57172200bc5c88b57090e026c01f801915fa01c45b1401980f200c43438019003602c40a2814b00be2a1c1448212807f026c2438b57039e2e440528afd015200c401f802f00f2) (q (ReplayFast.packedGroup 2 0x3c1b3801107da170400e800b12d629dc017808b0986003413d80088017004400383670906000c1b283ed003a001400584fb001e07ec21e83cd07920f1c09a801714be176c00a4005800e002c00c4003800e126400185fd09f6001c1b283670022120c00f8005078e006a002c00308d2001c1b28367038a) (ReplayFast.packedGroup 1 0x180010b29000e00384fb0906003c1b38005000609cc1c282cd00aa080a001c007000a0d940018d070906))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20427 : (runProg 6 (evenMask 217) (s20427,get4 s20427 0) p20427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h4 h8 h64 h76 h84 h90 h94 h100 h111 h112 h116 h120 h127
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u8 (R u7 (R u4 Z335 4) 7) 8)
  have u16 := (R u8 (R u7 (R u4 Z339 4) 7) 8)
  have u24 := (R u8 (R u7 (R u4 Z340 4) 7) 8)
  have u40 := (R u8 (R u7 (R u4 Z341 4) 7) 8)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20427 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5152 u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z6896 u6 6) u40 40),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R Z2766 u125 125),Z4364⟩,⟨⟨Z456,(R Z5325 u90 90),Z456,Z456⟩,⟨Z1768,(R Z7198 u16 16),Z1768,Z1768⟩,(R u57 Z3034 57),(R (R Z4766 u76 76) u84 84)⟩,⟨⟨(R u65 Z847 65),Z5464,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u121 Z2126 121),(R Z7693 u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3710,(R Z4874 u76 76)⟩,⟨⟨(R u71 Z1175 71),(R Z5655 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u126 Z2384 126),(R Z4014 u76 76),Z5002⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5199 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1580,(R Z6967 u6 6),Z1580,Z1580⟩,(R u120 Z2852 120),(R Z4478 u100 100)⟩,⟨⟨Z545,(R (R Z5354 u90 90) u100 100),Z545,Z545⟩,⟨Z1903,(R Z7273 u40 40),Z1903,Z1903⟩,(R u126 Z3207 126),(R (R Z4794 u76 76) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5517,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2186,Z7755,Z2186,Z2186⟩,Z3763,Z4922⟩,⟨⟨(R (R Z1310 u30 30) u58 58),(R Z5681 u100 100),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R (R u112 (R Z2505 u111 111) 112) u128 128),Z4100,Z5045⟩⟩,⟨⟨⟨Z292,Z5241,Z292,Z292⟩,⟨Z1638,(R Z7078 u16 16),Z1638,Z1638⟩,(R u120 (R u116 Z2916 116) 120),Z4614⟩,⟨⟨Z644,(R Z5382 u90 90),Z644,Z644⟩,⟨Z1955,(R (R Z7469 u16 16) u40 40),Z1955,Z1955⟩,Z3527,(R Z4816 u76 76)⟩,⟨⟨Z1056,(R Z5592 u100 100),Z1056,Z1056⟩,Z2239,Z3809,(R Z4946 u90 90)⟩,⟨⟨Z1379,Z5748,Z1379,Z1379⟩,(R (R Z2584 u52 52) u58 58),(R Z4174 u84 84),(R (R Z5083 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),Z5275,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u65 Z1703 65),Z7133,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2955 121),(R Z4746 u76 76)⟩,⟨⟨(R Z702 u94 94),Z5435,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z2024 u111 111),(R Z7584 u24 24),(R Z2024 u111 111),(R Z2024 u111 111)⟩,Z3595,(R (R Z4841 u76 76) u100 100)⟩,⟨⟨Z1118,Z5617,Z1118,Z1118⟩,(R u112 Z2269 112),Z3866,(R Z4979 u100 100)⟩,⟨⟨Z1403,Z6130,Z1403,Z1403⟩,(R u116 Z2645 116),(R (R Z4268 u90 90) u100 100),(R Z5123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5159 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z6912 u6 6) u40 40),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2771 u125 125),Z4388⟩,⟨⟨(R Z488 u76 76),(R Z5331 u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1814 u100 100),Z7217,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z3048 121),(R Z4774 u76 76)⟩,⟨⟨(R u65 Z854 65),Z5471,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2140,(R Z7712 u24 24),Z2140,Z2140⟩,Z3716,(R Z4899 u76 76)⟩,⟨⟨(R u120 Z1223 120),(R Z5661 u100 100),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R u126 Z2391 126),(R Z4042 u76 76),Z5012⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5209,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1585,(R (R Z6996 u6 6) u40 40),Z1585,Z1585⟩,(R u127 (R u120 Z2856 120) 127),(R Z4490 u100 100)⟩,⟨⟨(R u4 Z555 4),(R (R Z5359 u90 90) u100 100),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1919,Z7322,Z1919,Z1919⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4800 u76 76)⟩,⟨⟨(R Z964 u84 84),(R Z5524 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2194,(R Z7808 u40 40),Z2194,Z2194⟩,Z3780,Z4927⟩,⟨⟨Z1341,(R Z5693 u100 100),Z1341,Z1341⟩,(R u57 Z2512 57),(R (R Z4126 u84 84) u90 90),(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z5247 u100 100),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z7096 u24 24),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R u120 Z2928 120) u128 128),Z4678⟩,⟨⟨Z650,(R Z5404 u90 90),Z650,Z650⟩,⟨Z1968,(R Z7512 u24 24),Z1968,Z1968⟩,Z3564,(R Z4824 u76 76)⟩,⟨⟨Z1073,Z5598,Z1073,Z1073⟩,Z2244,Z3835,Z4952⟩,⟨⟨Z1391,Z5775,Z1391,Z1391⟩,(R u116 Z2598 116),Z4200,(R (R Z5090 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5301,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1724,(R Z7149 u111 111),Z1724,Z1724⟩,(R u121 Z2962 121),(R (R (R Z4752 u76 76) u84 84) u90 90)⟩,⟨⟨(R u71 Z736 71),Z5441,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z7592 u40 40),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,Z3642,(R Z4849 u76 76)⟩,⟨⟨(R Z1126 u94 94),Z5623,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2292 u76 76) u100 100),(R (R Z3978 u76 76) u84 84),Z4985⟩,⟨⟨Z1407,Z6218,Z1407,Z1407⟩,Z2665,(R Z4306 u90 90),(R (R Z5129 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5181 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1485,(R (R Z6934 u6 6) u16 16),Z1485,Z1485⟩,(R u126 Z2807 126),(R Z4422 u100 100)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5343 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1820,(R Z7244 u24 24),Z1820,Z1820⟩,(R u121 Z3060 121),(R (R Z4785 u76 76) u90 90)⟩,⟨⟨Z875,Z5486,Z875,Z875⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z7718 u24 24) u40 40),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3732,(R Z4908 u84 84)⟩,⟨⟨(R u57 Z1242 57),(R Z5667 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R (R Z2426 u15 15) u39 39) u48 48) u63 63),(R Z4060 u90 90),Z5017⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5214,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u127 Z1592 127),Z7041,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u127 Z2865 127),(R Z4506 u100 100)⟩,⟨⟨Z599,(R Z5369 u90 90),Z599,Z599⟩,⟨Z1923,(R (R Z7400 u16 16) u24 24),Z1923,Z1923⟩,Z3323,(R Z4804 u76 76)⟩,⟨⟨Z969,(R Z5530 u100 100),Z969,Z969⟩,⟨Z2207,(R Z7823 u40 40),Z2207,Z2207⟩,Z3786,(R Z4937 u90 90)⟩,⟨⟨Z1363,(R Z5700 u100 100),Z1363,Z1363⟩,(R u121 Z2542 121),(R Z4136 u84 84),(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5252 u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1663 1),(R Z7102 u40 40),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2945 57),(R Z4734 u76 76)⟩,⟨⟨(R (R (R Z677 u6 6) u30 30) u46 46),(R Z5413 u90 90),(R (R (R Z677 u6 6) u30 30) u46 46),(R (R (R Z677 u6 6) u30 30) u46 46)⟩,⟨Z1975,Z7524,Z1975,Z1975⟩,Z3570,(R Z4829 u76 76)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z5604,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,Z2251,Z3841,Z4956⟩,⟨⟨Z1395,Z5784,Z1395,Z1395⟩,Z2613,Z4224,(R Z5100 u84 84)⟩⟩,⟨⟨⟨(R u65 Z427 65),(R (R Z5315 u90 90) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1758,(R Z7155 u111 111),Z1758,Z1758⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z5446 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u57 Z2095 57),Z7606,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3658,(R Z4860 u76 76)⟩,⟨⟨(R u71 Z1161 71),Z5630,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2330,(R (R Z3988 u76 76) u90 90),(R Z4991 u100 100)⟩,⟨⟨Z1411,Z6602,Z1411,Z1411⟩,(R u120 (R u116 Z2703 116) 120),(R Z4322 u100 100),(R (R Z5136 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5194 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6949 u6 6),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u126 Z2815 126),Z4462⟩,⟨⟨(R Z540 u76 76),(R Z5348 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z7252 u40 40),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R u116 Z3117 116),(R (R Z4789 u76 76) u90 90)⟩,⟨⟨Z897,Z5504,Z897,Z897⟩,⟨Z2177,Z7744,Z2177,Z2177⟩,Z3738,(R Z4912 u84 84)⟩,⟨⟨(R u121 Z1279 121),(R Z5674 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u112 Z2498 112),(R Z4076 u100 100),Z5027⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5236,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u127 Z1598 127),Z7055,(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u120 Z2908 120),Z4560⟩,⟨⟨Z631,(R Z5376 u90 90),Z631,Z631⟩,⟨(R (R (R (R Z1950 u6 6) u40 40) u46 46) u54 54),(R (R Z7440 u16 16) u24 24),(R (R (R (R Z1950 u6 6) u40 40) u46 46) u54 54),(R (R (R (R Z1950 u6 6) u40 40) u46 46) u54 54)⟩,Z3430,(R Z4809 u76 76)⟩,⟨⟨Z1023,(R Z5587 u100 100),Z1023,Z1023⟩,Z2230,Z3803,(R Z4941 u90 90)⟩,⟨⟨Z1368,Z5723,Z1368,Z1368⟩,Z2556,(R Z4148 u84 84),(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5266,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1695 65),(R Z7124 u24 24),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2949 121),(R (R Z4739 u76 76) u100 100)⟩,⟨⟨Z689,(R Z5431 u100 100),Z689,Z689⟩,⟨(R u71 Z2013 71),(R Z7547 u40 40),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3579,(R Z4836 u76 76)⟩,⟨⟨Z1105,Z5611,Z1105,Z1105⟩,Z2258,Z3861,Z4964⟩,⟨⟨Z1399,Z5833,Z1399,Z1399⟩,(R Z2637 u52 52),(R Z4256 u90 90),(R (R Z5115 u84 84) u100 100)⟩⟩,⟨⟨⟨Z440,(R Z5319 u90 90),Z440,Z440⟩,⟨(R Z1762 u100 100),Z7174,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u57 Z3021 57),(R (R Z4760 u76 76) u84 84)⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R Z5452 u100 100),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,⟨(R u121 Z2119 121),Z7614,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3677,(R Z4866 u76 76)⟩,⟨⟨(R u71 Z1169 71),Z5643,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2346 u125 125),(R Z3998 u76 76),(R Z4996 u100 100)⟩,⟨⟨Z1427,(R Z6642 u111 111),Z1427,Z1427⟩,(R (R Z2741 u54 54) u61 61),Z4340,(R Z5146 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5153 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6901 u6 6),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R Z2767 u125 125),(R Z4374 u100 100)⟩,⟨⟨Z459,(R Z5327 u90 90),Z459,Z459⟩,⟨Z1773,(R Z7204 u24 24),Z1773,Z1773⟩,(R u127 (R u121 Z3045 121) 127),(R (R Z4768 u76 76) u90 90)⟩,⟨⟨(R u65 Z849 65),Z5465,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2128 121),(R Z7705 u24 24),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3712,(R Z4878 u76 76)⟩,⟨⟨Z1210,(R Z5657 u100 100),Z1210,Z1210⟩,(R u126 (R u112 Z2386 112) 126),(R Z4016 u76 76),Z5007⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5203 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1581,(R Z6972 u6 6),Z1581,Z1581⟩,(R u127 (R u120 Z2853 120) 127),(R Z4480 u100 100)⟩,⟨⟨(R u4 Z548 4),(R (R Z5355 u90 90) u100 100),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1905,Z7282,Z1905,Z1905⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R Z4795 u76 76) u90 90)⟩,⟨⟨(R Z915 u90 90),(R Z5521 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2187,(R Z7798 u40 40),Z2187,Z2187⟩,Z3775,Z4924⟩,⟨⟨(R (R Z1311 u30 30) u58 58),(R Z5682 u100 100),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R (R u112 Z2506 112) u128 128),Z4108,Z5047⟩⟩,⟨⟨⟨Z293,Z5242,Z293,Z293⟩,⟨Z1640,(R (R Z7079 u16 16) u111 111),Z1640,Z1640⟩,(R u120 (R u116 Z2917 116) 120),Z4636⟩,⟨⟨Z646,(R Z5386 u90 90),Z646,Z646⟩,⟨Z1961,(R Z7490 u24 24),Z1961,Z1961⟩,Z3531,(R Z4817 u76 76)⟩,⟨⟨Z1058,(R Z5593 u100 100),Z1058,Z1058⟩,(R Z2240 u111 111),Z3823,(R Z4947 u90 90)⟩,⟨⟨Z1388,Z5759,Z1388,Z1388⟩,(R (R Z2585 u54 54) u58 58),(R Z4176 u84 84),(R (R Z5084 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5281,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1704 65),Z7145,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2956 121),(R Z4747 u76 76)⟩,⟨⟨(R Z703 u94 94),Z5437,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u112 Z2058 112),Z7589,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3596,(R (R Z4843 u76 76) u100 100)⟩,⟨⟨Z1121,Z5619,Z1121,Z1121⟩,Z2271,Z3875,Z4980⟩,⟨⟨Z1404,Z6138,Z1404,Z1404⟩,(R u116 Z2646 116),(R Z4276 u90 90),(R Z5125 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5160 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6919 u6 6),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 (R u120 Z2800 120) 126),Z4400⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5340 u90 90) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R Z1815 u100 100),Z7223,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u127 (R u121 Z3055 121) 127),(R Z4775 u76 76)⟩,⟨⟨(R u65 Z856 65),Z5477,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2151,(R (R Z7713 u24 24) u40 40),Z2151,Z2151⟩,Z3718,(R Z4904 u84 84)⟩,⟨⟨(R (R Z1229 u72 72) u84 84),(R Z5663 u100 100),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,(R u126 Z2393 126),(R Z4050 u84 84),Z5013⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5210 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u127 Z1586 127),Z7037,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R u127 (R u120 Z2859 120) 127),(R Z4492 u100 100)⟩,⟨⟨(R u4 Z560 4),(R (R Z5361 u90 90) u100 100),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1920,Z7325,Z1920,Z1920⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R Z4801 u76 76) u100 100)⟩,⟨⟨(R Z966 u84 84),(R Z5526 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2196,(R (R Z7809 u40 40) u111 111),Z2196,Z2196⟩,Z3782,Z4928⟩,⟨⟨Z1349,(R Z5694 u100 100),Z1349,Z1349⟩,(R u57 Z2518 57),(R (R Z4128 u84 84) u90 90),(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z5248 u100 100),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7097,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u57 Z2939 57),Z4714⟩,⟨⟨Z651,(R Z5406 u90 90),Z651,Z651⟩,⟨Z1971,(R Z7515 u24 24),Z1971,Z1971⟩,Z3566,(R (R Z4826 u76 76) u100 100)⟩,⟨⟨Z1074,Z5599,Z1074,Z1074⟩,Z2245,Z3837,Z4953⟩,⟨⟨Z1392,Z5777,Z1392,Z1392⟩,(R u116 Z2599 116),(R Z4206 u100 100),(R Z5092 u84 84)⟩⟩,⟨⟨⟨(R u65 Z421 65),Z5308,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1726,Z7152,Z1726,Z1726⟩,(R u121 Z2963 121),(R (R Z4753 u76 76) u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z5443 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2083,Z7593,Z2083,Z2083⟩,Z3647,(R Z4854 u76 76)⟩,⟨⟨(R Z1127 u94 94),Z5626,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2310,(R (R Z3980 u76 76) u84 84),Z4986⟩,⟨⟨Z1408,(R Z6322 u16 16),Z1408,Z1408⟩,(R u120 (R u116 Z2693 116) 120),(R Z4308 u90 90),(R (R Z5130 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5185 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1487,(R (R Z6938 u6 6) u16 16),Z1487,Z1487⟩,(R u126 (R u120 Z2809 120) 126),(R Z4424 u100 100)⟩,⟨⟨Z493,(R Z5344 u90 90),Z493,Z493⟩,⟨(R u4 Z1822 4),Z7249,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z3071,(R (R Z4786 u76 76) u90 90)⟩,⟨⟨Z877,Z5495,Z877,Z877⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7723 u24 24) u40 40),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3733,(R (R Z4909 u84 84) u100 100)⟩,⟨⟨(R u57 Z1245 57),(R Z5668 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u112 Z2491 112),Z4064,Z5019⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5220,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u127 Z1594 127),(R Z7042 u24 24),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u127 Z2868 127),Z4524⟩,⟨⟨Z609,(R Z5371 u90 90),Z609,Z609⟩,⟨Z1924,(R (R Z7412 u16 16) u24 24),Z1924,Z1924⟩,Z3337,(R Z4805 u76 76)⟩,⟨⟨(R u4 Z973 4),Z5540,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2213,(R (R Z7824 u40 40) u111 111),Z2213,Z2213⟩,Z3787,(R Z4938 u90 90)⟩,⟨⟨Z1364,(R Z5703 u100 100),Z1364,Z1364⟩,(R u121 Z2544 121),(R Z4138 u84 84),(R (R Z5074 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5253 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1689 65),Z7103,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2946 57),(R Z4736 u76 76)⟩,⟨⟨(R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46),(R Z5419 u100 100),(R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46),(R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46)⟩,⟨Z1976,(R Z7526 u40 40),Z1976,Z1976⟩,Z3572,(R Z4832 u76 76)⟩,⟨⟨(R (R (R Z1101 u6 6) u30 30) u54 54),Z5606,(R (R (R Z1101 u6 6) u30 30) u54 54),(R (R (R Z1101 u6 6) u30 30) u54 54)⟩,Z2252,Z3858,Z4957⟩,⟨⟨Z1396,Z5794,Z1396,Z1396⟩,Z2632,Z4246,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u65 Z428 65),(R Z5316 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1759 u100 100),(R Z7163 u40 40),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4757 u76 76) u84 84)⟩,⟨⟨(R u112 Z788 112),(R Z5448 u100 100),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R u121 Z2112 121),(R Z7607 u40 40),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3672,(R Z4862 u76 76)⟩,⟨⟨(R u71 Z1163 71),Z5638,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2342 u111 111) u125 125),(R Z3990 u76 76),(R Z4992 u100 100)⟩,⟨⟨Z1412,Z6614,Z1412,Z1412⟩,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z4324 u100 100),(R Z5138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5195 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6951 u6 6),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u126 Z2816 126),(R Z4472 u100 100)⟩,⟨⟨(R Z541 u76 76),(R Z5350 u90 90),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1871,Z7253,Z1871,Z1871⟩,(R Z3120 u128 128),(R (R Z4790 u76 76) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5509 u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2180,(R Z7749 u40 40),Z2180,Z2180⟩,Z3739,(R Z4916 u84 84)⟩,⟨⟨(R u121 Z1280 121),(R Z5675 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R u112 (R Z2501 u111 111) 112) u128 128),Z4080,Z5031⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5237,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1600,(R Z7072 u16 16),Z1600,Z1600⟩,(R u120 (R u116 Z2910 116) 120),Z4582⟩,⟨⟨Z632,(R Z5377 u90 90),Z632,Z632⟩,⟨Z1951,(R Z7464 u16 16),Z1951,Z1951⟩,Z3454,(R Z4811 u76 76)⟩,⟨⟨Z1032,(R Z5588 u100 100),Z1032,Z1032⟩,(R Z2236 u111 111),Z3805,(R Z4942 u90 90)⟩,⟨⟨Z1370,Z5730,Z1370,Z1370⟩,Z2560,(R Z4154 u84 84),(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5268,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1698 65),Z7129,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2951 121),(R Z4742 u76 76)⟩,⟨⟨Z693,Z5432,Z693,Z693⟩,⟨(R u71 Z2016 71),(R Z7557 u40 40),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3589,(R (R Z4838 u76 76) u100 100)⟩,⟨⟨Z1108,Z5612,Z1108,Z1108⟩,Z2262,Z3862,Z4966⟩,⟨⟨Z1400,Z5855,Z1400,Z1400⟩,(R Z2638 u52 52),(R Z4262 u90 90),(R Z5116 u84 84)⟩⟩,⟨⟨⟨Z446,(R Z5321 u90 90),Z446,Z446⟩,⟨Z1763,Z7175,Z1763,Z1763⟩,(R u57 Z3022 57),(R (R Z4762 u76 76) u84 84)⟩,⟨⟨(R u65 Z840 65),Z5454,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2121 121),(R Z7623 u40 40),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3679,(R Z4868 u76 76)⟩,⟨⟨(R u71 Z1171 71),Z5648,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u126 (R u112 Z2377 112) 126),(R (R Z4002 u76 76) u100 100),(R Z4997 u100 100)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6674 u40 40),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R (R Z2744 u54 54) u61 61),Z4354,(R Z5148 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5155 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z6906 u6 6) u24 24),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R Z2769 u125 125),(R Z4376 u100 100)⟩,⟨⟨Z484,(R (R Z5328 u90 90) u100 100),Z484,Z484⟩,⟨(R (R Z1787 u3 3) u39 39),Z7207,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u121 Z3046 121),(R Z4771 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5468,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2131,(R (R Z7707 u24 24) u40 40),Z2131,Z2131⟩,Z3713,(R Z4881 u76 76)⟩,⟨⟨(R u120 Z1212 120),(R Z5658 u100 100),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u126 (R u112 Z2388 112) 126),(R Z4020 u76 76),Z5008⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5206 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1582,(R Z6976 u6 6),Z1582,Z1582⟩,(R u120 Z2854 120),(R Z4482 u100 100)⟩,⟨⟨Z550,(R (R Z5357 u90 90) u100 100),Z550,Z550⟩,⟨Z1908,(R Z7283 u40 40),Z1908,Z1908⟩,(R u127 Z3255 127),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5522 u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2188,(R Z7800 u111 111),Z2188,Z2188⟩,Z3776,(R Z4925 u100 100)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),(R Z5683 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2507,Z4116,Z5052⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5243,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1649,(R Z7084 u24 24),Z1649,Z1649⟩,(R u120 Z2920 120),Z4642⟩,⟨⟨Z647,(R Z5388 u90 90),Z647,Z647⟩,⟨Z1963,Z7491,Z1963,Z1963⟩,Z3534,(R Z4820 u76 76)⟩,⟨⟨Z1070,(R Z5594 u100 100),Z1070,Z1070⟩,(R Z2241 u111 111),Z3830,(R Z4948 u90 90)⟩,⟨⟨Z1389,Z5764,Z1389,Z1389⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4182 u84 84),(R (R Z5086 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5283,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,(R Z7147 u40 40),Z1712,Z1712⟩,(R u121 Z2957 121),(R Z4749 u76 76)⟩,⟨⟨(R Z704 u94 94),Z5438,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u120 Z2059 120),Z7590,(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z3613,(R (R Z4845 u76 76) u100 100)⟩,⟨⟨(R Z1123 u94 94),Z5620,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u112 Z2274 112),Z3881,Z4981⟩,⟨⟨Z1405,Z6142,Z1405,Z1405⟩,(R u116 Z2647 116),(R Z4280 u90 90),(R (R Z5127 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5161 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6920 u6 6),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u126 Z2803 126),Z4404⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5341 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1816 u100 100),Z7228,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u127 (R u121 Z3056 121) 127),(R Z4778 u76 76)⟩,⟨⟨Z864,Z5479,Z864,Z864⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7714 u24 24),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3719,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z1235,(R Z5664 u100 100),Z1235,Z1235⟩,(R u126 Z2394 126),(R Z4052 u84 84),Z5015⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5212,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u127 Z1588 127),(R Z7038 u16 16),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u127 (R u120 Z2860 120) 127),(R Z4494 u100 100)⟩,⟨⟨(R u4 Z561 4),(R Z5364 u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1921,Z7328,Z1921,Z1921⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R Z4802 u76 76)⟩,⟨⟨(R Z967 u84 84),(R Z5527 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2198,(R Z7812 u111 111),Z2198,Z2198⟩,Z3783,Z4933⟩,⟨⟨Z1358,(R Z5696 u100 100),Z1358,Z1358⟩,(R u121 Z2538 121),(R Z4130 u84 84),(R Z5068 u84 84)⟩⟩,⟨⟨⟨Z298,(R Z5249 u100 100),Z298,Z298⟩,⟨(R Z1657 u128 128),Z7099,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u57 Z2940 57),Z4716⟩,⟨⟨Z652,(R Z5408 u90 90),Z652,Z652⟩,⟨Z1972,(R Z7518 u24 24),Z1972,Z1972⟩,Z3568,(R Z4827 u76 76)⟩,⟨⟨Z1075,Z5600,Z1075,Z1075⟩,Z2246,Z3839,(R Z4954 u100 100)⟩,⟨⟨Z1393,Z5779,Z1393,Z1393⟩,(R u116 Z2602 116),Z4216,(R Z5093 u84 84)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5313 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1729,(R Z7153 u40 40),Z1729,Z1729⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4754 u76 76) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z5444 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u57 Z2086 57),(R Z7594 u111 111),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3651,(R Z4857 u76 76)⟩,⟨⟨(R Z1128 u94 94),Z5627,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2316 u46 46) u61 61),(R Z3984 u76 76),Z4987⟩,⟨⟨Z1409,Z6410,Z1409,Z1409⟩,(R u116 Z2694 116),Z4316,(R (R Z5132 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5188 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z6939 u6 6) u16 16),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u126 (R u120 Z2812 120) 126),Z4430⟩,⟨⟨Z503,(R Z5346 u90 90),Z503,Z503⟩,⟨(R u4 Z1827 4),Z7250,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R (R Z3095 u52 52) u58 58),(R (R (R Z4787 u76 76) u90 90) u100 100)⟩,⟨⟨Z879,Z5497,Z879,Z879⟩,⟨Z2173,Z7741,Z2173,Z2173⟩,Z3735,(R Z4910 u84 84)⟩,⟨⟨(R u57 Z1248 57),(R Z5670 u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u112 Z2493 112),Z4068,Z5021⟩⟩,⟨⟨⟨(R u8 (R u4 Z159 4) 8),(R Z5223 u100 100),(R u8 (R u4 Z159 4) 8),(R u8 (R u4 Z159 4) 8)⟩,⟨(R u127 Z1595 127),Z7045,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u120 (R u116 Z2905 116) 120),Z4540⟩,⟨⟨Z628,(R Z5373 u90 90),Z628,Z628⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z7413 u16 16),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3339,(R Z4807 u76 76)⟩,⟨⟨(R u4 Z978 4),Z5547,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2219,(R Z7827 u111 111),Z2219,Z2219⟩,Z3789,(R Z4939 u90 90)⟩,⟨⟨Z1365,Z5713,Z1365,Z1365⟩,(R u121 Z2550 121),(R (R Z4142 u84 84) u100 100),(R (R Z5075 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5254 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1692 65),Z7112,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2947 57),(R Z4737 u76 76)⟩,⟨⟨Z679,Z5421,Z679,Z679⟩,⟨(R u71 Z2007 71),Z7530,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3574,(R Z4833 u76 76)⟩,⟨⟨(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54),Z5608,(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54),(R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54)⟩,Z2256,Z3859,Z4961⟩,⟨⟨Z1397,Z5812,Z1397,Z1397⟩,(R Z2634 u52 52),Z4248,(R Z5105 u84 84)⟩⟩,⟨⟨⟨(R u65 Z430 65),(R Z5317 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1760 u100 100),(R (R Z7164 u40 40) u111 111),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z3018,(R (R Z4758 u76 76) u84 84)⟩,⟨⟨(R u112 Z794 112),(R Z5449 u100 100),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u121 Z2115 121),Z7608,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3674,(R Z4863 u76 76)⟩,⟨⟨(R u71 Z1165 71),Z5639,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2344 u111 111) u125 125),(R Z3992 u76 76),(R Z4993 u100 100)⟩,⟨⟨Z1413,(R Z6634 u40 40),Z1413,Z1413⟩,Z2735,Z4332,(R Z5139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5196 u90 90) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1553,(R Z6961 u6 6),Z1553,Z1553⟩,(R u126 Z2818 126),(R Z4474 u100 100)⟩,⟨⟨(R Z543 u76 76),(R (R Z5352 u90 90) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1879,(R Z7267 u40 40),Z1879,Z1879⟩,(R u126 Z3204 126),(R (R Z4791 u76 76) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5511,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2183,Z7750,Z2183,Z2183⟩,Z3754,(R Z4919 u84 84)⟩,⟨⟨(R Z1282 u90 90),(R Z5676 u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R (R u112 (R Z2503 u111 111) 112) u128 128),Z4084,Z5034⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5238,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1606,(R Z7074 u16 16),Z1606,Z1606⟩,(R u120 (R u116 Z2911 116) 120),Z4584⟩,⟨⟨Z635,(R Z5378 u90 90),Z635,Z635⟩,⟨Z1953,(R (R Z7465 u16 16) u111 111),Z1953,Z1953⟩,Z3456,(R Z4813 u76 76)⟩,⟨⟨Z1051,(R Z5589 u100 100),Z1051,Z1051⟩,(R Z2237 u111 111),Z3806,(R Z4943 u90 90)⟩,⟨⟨Z1373,Z5741,Z1373,Z1373⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4158 u84 84),(R (R Z5079 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5272,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1700 65),Z7130,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2952 121),(R Z4743 u76 76)⟩,⟨⟨(R Z699 u94 94),Z5433,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u71 Z2019 71),(R Z7578 u24 24),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3593,(R (R Z4839 u76 76) u100 100)⟩,⟨⟨Z1112,Z5613,Z1112,Z1112⟩,(R Z2264 u48 48),Z3863,(R Z4967 u100 100)⟩,⟨⟨Z1401,Z5858,Z1401,Z1401⟩,(R u116 Z2642 116),(R Z4264 u90 90),(R Z5117 u84 84)⟩⟩,⟨⟨⟨Z452,(R Z5322 u90 90),Z452,Z452⟩,⟨(R Z1764 u100 100),(R (R Z7191 u16 16) u24 24),(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z3032 57),(R (R Z4763 u76 76) u84 84)⟩,⟨⟨(R u65 Z843 65),Z5460,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u121 Z2123 121),(R Z7689 u24 24),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3707,(R Z4870 u76 76)⟩,⟨⟨(R u71 Z1172 71),(R Z5653 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u126 Z2380 126),(R Z4010 u76 76),(R Z4998 u100 100)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R Z6884 u6 6),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2757,Z4356,(R Z5149 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5157 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1461,(R Z6907 u6 6),Z1461,Z1461⟩,(R Z2770 u125 125),Z4384⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5330 u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1813 u100 100),(R Z7216 u24 24),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z3047 121),(R (R Z4772 u76 76) u100 100)⟩,⟨⟨(R u65 Z853 65),Z5469,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2136,(R Z7708 u24 24),Z2136,Z2136⟩,Z3715,(R Z4896 u76 76)⟩,⟨⟨(R u120 Z1217 120),(R Z5659 u100 100),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u126 (R u112 Z2390 112) 126),(R Z4032 u76 76),Z5010⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5208,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u127 Z1583 127),(R (R Z6988 u6 6) u24 24),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R u120 Z2855 120),(R Z4484 u100 100)⟩,⟨⟨(R u4 Z554 4),(R (R Z5358 u90 90) u100 100),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1911,(R Z7294 u16 16),Z1911,Z1911⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z4799 u76 76)⟩,⟨⟨Z926,(R Z5523 u100 100),Z926,Z926⟩,⟨Z2189,(R Z7803 u40 40),Z2189,Z2189⟩,Z3778,Z4926⟩,⟨⟨(R (R Z1314 u30 30) u58 58),(R Z5685 u100 100),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R u57 Z2509 57),(R Z4124 u84 84),(R Z5060 u84 84)⟩⟩,⟨⟨⟨(R Z295 u72 72),Z5245,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7091,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u120 (R u116 Z2923 116) 120),Z4644⟩,⟨⟨Z649,(R Z5395 u90 90),Z649,Z649⟩,⟨Z1965,Z7493,Z1965,Z1965⟩,Z3563,(R Z4821 u76 76)⟩,⟨⟨Z1072,(R Z5596 u100 100),Z1072,Z1072⟩,Z2242,Z3833,(R Z4950 u90 90)⟩,⟨⟨Z1390,Z5766,Z1390,Z1390⟩,(R u116 Z2589 116),Z4196,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5290,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1723,Z7148,Z1723,Z1723⟩,(R u121 Z2961 121),(R (R Z4751 u76 76) u84 84)⟩,⟨⟨(R u71 Z733 71),Z5439,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z7591,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,Z3620,(R (R Z4847 u76 76) u100 100)⟩,⟨⟨(R Z1124 u94 94),Z5621,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u112 Z2280 112),(R Z3976 u76 76),Z4982⟩,⟨⟨Z1406,Z6202,Z1406,Z1406⟩,Z2651,(R Z4284 u90 90),(R (R Z5128 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5170 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1484,(R Z6922 u6 6),Z1484,Z1484⟩,(R u126 Z2806 126),Z4416⟩,⟨⟨(R Z491 u90 90),(R Z5342 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1817,(R Z7241 u24 24),Z1817,Z1817⟩,(R u127 (R u121 Z3057 121) 127),(R (R Z4784 u76 76) u90 90)⟩,⟨⟨Z866,Z5484,Z866,Z866⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z7715 u24 24) u111 111),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3725,(R Z4906 u84 84)⟩,⟨⟨(R u57 Z1239 57),(R Z5666 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2423 u15 15) u39 39) u48 48),Z4056,Z5016⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5213,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u127 Z1589 127),Z7040,(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u127 Z2862 127),(R Z4498 u100 100)⟩,⟨⟨(R u4 Z566 4),(R Z5368 u90 90),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1922,Z7333,Z1922,Z1922⟩,(R u64 (R u62 Z3277 62) 64),(R Z4803 u76 76)⟩,⟨⟨(R Z968 u84 84),(R Z5528 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2204,(R Z7818 u40 40),Z2204,Z2204⟩,Z3784,Z4935⟩,⟨⟨Z1362,(R Z5698 u100 100),Z1362,Z1362⟩,(R u121 Z2541 121),(R Z4132 u84 84),(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5250 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7100,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u57 Z2941 57),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5410 u90 90),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1974,Z7523,Z1974,Z1974⟩,Z3569,(R Z4828 u76 76)⟩,⟨⟨Z1076,Z5603,Z1076,Z1076⟩,Z2250,Z3840,Z4955⟩,⟨⟨Z1394,Z5781,Z1394,Z1394⟩,Z2611,Z4220,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5314 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1755,Z7154,Z1755,Z1755⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z5445 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z2089 57),Z7605,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3653,(R Z4859 u76 76)⟩,⟨⟨(R u71 Z1158 71),Z5628,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2320 u46 46) u61 61),(R (R Z3986 u76 76) u90 90),Z4989⟩,⟨⟨Z1410,(R Z6506 u24 24),Z1410,Z1410⟩,(R u120 (R u116 Z2697 116) 120),Z4318,(R (R Z5134 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5193 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z6942 u6 6) u16 16),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u126 (R u120 Z2813 120) 126),Z4432⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z5347 u90 90),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R u4 Z1833 4),Z7251,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u116 Z3106 116),(R (R Z4788 u76 76) u90 90)⟩,⟨⟨Z882,Z5499,Z882,Z882⟩,⟨Z2175,(R Z7743 u40 40),Z2175,Z2175⟩,Z3737,(R Z4911 u84 84)⟩,⟨⟨(R u121 Z1274 121),(R Z5672 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u112 Z2495 112),(R Z4074 u100 100),Z5025⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z5235 u100 100),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u127 Z1597 127),(R Z7048 u40 40),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u120 Z2907 120),Z4548⟩,⟨⟨Z629,(R Z5374 u90 90),Z629,Z629⟩,⟨(R (R (R Z1949 u6 6) u46 46) u54 54),(R (R Z7437 u16 16) u24 24),(R (R (R Z1949 u6 6) u46 46) u54 54),(R (R (R Z1949 u6 6) u46 46) u54 54)⟩,Z3427,(R Z4808 u76 76)⟩,⟨⟨(R u4 Z984 4),Z5582,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2223,Z3801,(R (R Z4940 u90 90) u100 100)⟩,⟨⟨Z1366,Z5715,Z1366,Z1366⟩,(R u121 Z2551 121),(R Z4146 u84 84),(R (R (R Z5076 u84 84) u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5256 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1694 65),(R (R Z7123 u24 24) u40 40),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4738 u76 76)⟩,⟨⟨Z680,Z5427,Z680,Z680⟩,⟨(R u71 Z2010 71),(R Z7541 u40 40),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3575,(R Z4834 u76 76)⟩,⟨⟨Z1103,Z5609,Z1103,Z1103⟩,Z2257,Z3860,Z4962⟩,⟨⟨Z1398,Z5826,Z1398,Z1398⟩,(R Z2635 u52 52),(R Z4254 u90 90),(R Z5106 u84 84)⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5318 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1761 u100 100),(R Z7167 u111 111),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z3020 57),(R (R Z4759 u76 76) u84 84)⟩,⟨⟨(R u112 Z800 112),(R Z5450 u100 100),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u121 Z2117 121),(R Z7613 u40 40),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3675,(R Z4864 u76 76)⟩,⟨⟨(R u71 Z1167 71),Z5641,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2345 u111 111) u125 125),(R Z3996 u76 76),(R Z4994 u100 100)⟩,⟨⟨Z1414,Z6638,Z1414,Z1414⟩,(R (R Z2740 u54 54) u61 61),Z4336,(R Z5142 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5198 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1554,(R Z6964 u6 6),Z1554,Z1554⟩,Z2825,(R Z4476 u100 100)⟩,⟨⟨(R Z544 u76 76),(R (R Z5353 u90 90) u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1899,Z7268,Z1899,Z1899⟩,(R u126 Z3205 126),(R (R Z4793 u76 76) u90 90)⟩,⟨⟨(R Z913 u84 84),Z5515,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2185,(R Z7751 u111 111),Z2185,Z2185⟩,Z3757,(R Z4921 u90 90)⟩,⟨⟨Z1302,(R Z5678 u100 100),Z1302,Z1302⟩,(R (R u112 (R Z2504 u111 111) 112) u128 128),Z4088,Z5043⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5239,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1637,(R Z7075 u16 16),Z1637,Z1637⟩,(R u120 Z2914 120),Z4592⟩,⟨⟨Z641,(R Z5380 u90 90),Z641,Z641⟩,⟨Z1954,(R Z7468 u16 16),Z1954,Z1954⟩,Z3458,(R (R Z4814 u76 76) u100 100)⟩,⟨⟨Z1053,(R Z5590 u100 100),Z1053,Z1053⟩,(R Z2238 u111 111),Z3808,(R Z4944 u90 90)⟩,⟨⟨Z1377,Z5745,Z1377,Z1377⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4160 u84 84),(R (R Z5082 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5273,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1701 65),(R Z7132 u40 40),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2953 121),(R Z4745 u76 76)⟩,⟨⟨(R Z701 u94 94),Z5434,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u71 Z2022 71),(R Z7581 u24 24),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3594,(R (R Z4840 u76 76) u100 100)⟩,⟨⟨Z1114,Z5615,Z1114,Z1114⟩,Z2266,Z3864,Z4971⟩,⟨⟨Z1402,Z5864,Z1402,Z1402⟩,(R u116 Z2643 116),(R (R Z4266 u90 90) u100 100),(R Z5121 u84 84)⟩⟩,⟨⟨⟨Z453,(R Z5323 u90 90),Z453,Z453⟩,⟨Z1765,(R Z7192 u16 16),Z1765,Z1765⟩,(R u57 Z3033 57),(R (R Z4764 u76 76) u84 84)⟩,⟨⟨(R u65 Z845 65),Z5462,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2125 121),(R (R Z7692 u24 24) u40 40),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3708,(R Z4871 u76 76)⟩,⟨⟨(R u71 Z1174 71),(R Z5654 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u126 Z2382 126),(R Z4012 u76 76),(R Z5000 u100 100)⟩,⟨⟨(R (R Z1443 u76 76) u90 90),(R (R Z6890 u6 6) u24 24),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2761,Z4362,(R Z5151 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20427 ok20427)
