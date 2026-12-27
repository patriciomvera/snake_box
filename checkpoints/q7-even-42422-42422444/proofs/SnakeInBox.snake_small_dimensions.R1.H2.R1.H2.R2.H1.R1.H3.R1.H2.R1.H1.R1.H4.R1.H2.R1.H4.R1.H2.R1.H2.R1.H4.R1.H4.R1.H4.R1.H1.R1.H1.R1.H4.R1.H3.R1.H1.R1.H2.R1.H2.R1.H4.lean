import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s43275 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 57349) (lf 57349)) (node (lf 6509830169) (lf 9150611964845915668504) (lf 6509830169) (lf 6509830169)) (node (lf 14295867589) (lf 9150593983432754987092) (lf 14295867589) (lf 14295867589)) (node (lf 6913024067) (lf 5903624713299868942348) (lf 6913024067) (lf 6913024067))) (node (node (lf 11611021453) (lf 3375461) (lf 11611021453) (lf 11611021453)) (node (lf 15503646887) (lf 1080983768879988826) (lf 15503646887) (lf 15503646887)) (node (lf 130305886822541) (lf 1026943868799320160) (lf 130305886822541) (lf 130305886822541)) (node (lf 16712081641) (lf 7010483406417541988374) (lf 16712081641) (lf 16712081641))) (node (node (lf 10182981044251920580612) (lf 126455917625355) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819243183) (lf 1035947773143072858) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 1103469879702585366) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974931) (lf 936849888703545382) (lf 974931) (lf 974931))) (node (node (lf 101715631349909) (lf 1026915283241828376) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076626847213796245654) (lf 1035927976967716918) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810651) (lf 134701986283568) (lf 1810651) (lf 1810651)) (lf 17248952545))) (node (node (node (lf 1597587) (lf 3440961) (lf 1597587) (lf 1597587)) (node (lf 6644097059) (lf 123157383315552) (lf 6644097059) (lf 6644097059)) (node (lf 1892567) (lf 1117009264277127252) (lf 1892567) (lf 1892567)) (node (lf 9003074085041039229124) (lf 693631314334793740) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1302673) (lf 3244399) (lf 1302673) (lf 1302673)) (node (lf 15637815461) (lf 1117019162968784998) (lf 15637815461) (lf 15637815461)) (node (lf 14966989007) (lf 1117018060370149476) (lf 14966989007) (lf 14966989007)) (node (lf 1957999) (lf 7674701301061115166742) (lf 1957999) (lf 1957999))) (node (node (lf 14295670933) (lf 112157300195339) (lf 14295670933) (lf 14295670933)) (node (lf 11879686289) (lf 126455917658214) (lf 11879686289) (lf 11879686289)) (node (lf 1761367) (lf 1103489671180615706) (lf 1761367) (lf 1761367)) (node (lf 2040053) (lf 936845485422542896) (lf 2040053) (lf 2040053))) (node (node (lf 14698143899) (lf 1116991673835913240) (lf 14698143899) (lf 14698143899)) (node (lf 12819194011) (lf 954875279644983372) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701855) (lf 1103496271069052996) (lf 69825498701855) (lf 69825498701855)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 1315106069256880132) (lf 100067101884470) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 50033081294923) (lf 9150611998930776129622) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911075) (lf 5903633724897170210836) (lf 16040911075) (lf 16040911075))) (node (node (lf 5436088337) (lf 3449251) (lf 5436088337) (lf 5436088337)) (node (lf 10994736874783047434250) (lf 1080963978207559734) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396716473473078755344) (lf 1103478674856214536) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 131957436235950) (lf 828753601639006240) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 118208171548823) (lf 1080981565829988363) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466531) (lf 7896161326730020814902) (lf 1466531) (lf 1466531)) (node (lf 48934106603545) (lf 1103512761327796256) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130775) (lf 111063023157322) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832279693) (lf 918817893981454360) (lf 14832279693) (lf 14832279693)) (node (lf 516145) (lf 8855464088253328293964) (lf 516145) (lf 516145)) (node (lf 8265145767599913156766) (lf 1103512766159634536) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3227925))) (node (node (node (lf 1188963496369373188) (lf 3342681) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 125905692565637) (lf 116559776137300) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535388921925) (lf 8486529214475047567450) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835916005) (lf 7674593213570546450452) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3422724115) (lf 83571339624459) (lf 3422724115) (lf 3422724115)) (node (lf 1062946280693907596) (lf 1026937275353432148) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353681) (lf 1103509461450686476) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107185) (lf 8560289137286418513952) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48929945346057) (lf 1080989262411497483) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015777091763) (lf 8265123229802647207990) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558297154224275482) (lf 1103496269055787046) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1121531563521933496) (lf 999903577189843006) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6375858207) (lf 963853890255241240) (lf 6375858207) (lf 6375858207)) (node (lf 15235375299) (lf 8486466160781729382484) (lf 15235375299) (lf 15235375299)) (node (lf 123710025212065) (lf 7674566185375712411656) (lf 123710025212065) (lf 123710025212065)) (lf 3178785)))) (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 15100813471) (lf 9150620972045170425880) (lf 15100813471) (lf 15100813471)) (node (lf 14295801989) (lf 8855464092651374805076) (lf 14295801989) (lf 14295801989)) (node (lf 15504007363) (lf 6493920523659648335884) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 3506533) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879637157) (lf 1035951071141085280) (lf 11879637157) (lf 11879637157)) (node (lf 8707854109071898132620) (lf 9150666047623862812768) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 61030076604459) (lf 8560027923010472411158) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 117108257235091) (lf 136351522422795) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040452267) (lf 119858848055386) (lf 16040452267) (lf 16040452267)) (node (lf 48933972254741) (lf 1103478675795738646) (lf 48933972254741) (lf 48933972254741)) (node (lf 1666396739890462770) (lf 1071957877524906022) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 720660063086346376) (lf 1116987275789402136) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101717107974297) (lf 1080963973644107830) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832804045) (lf 134702926594110) (lf 14832804045) (lf 14832804045)) (lf 3227907))) (node (node (node (lf 872488965) (lf 3490115) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 131953476337776) (lf 12013838499) (lf 12013838499)) (node (lf 126458200178882) (lf 8855419057754612645974) (lf 126458200178882) (lf 126458200178882)) (node (lf 9003074085041038983332) (lf 7453250294686092181516) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1695903) (lf 3408241) (lf 1695903) (lf 1695903)) (node (lf 12416589961) (lf 11543756906) (lf 12416589961) (lf 12416589961)) (node (lf 16040714443) (lf 1117019159881777254) (lf 16040714443) (lf 16040714443)) (node (lf 62129856897103) (lf 936831191771381782) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 30238247673875) (lf 963886874261880843) (lf 30238247673875) (lf 30238247673875)) (node (lf 1080961229026328720) (lf 131953475846250) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 12618104419557713788950) (lf 1103472079396962336) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023543) (lf 882809992917844030) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 7896026202248525037592) (lf 10671579283) (lf 10671579283)) (node (lf 12752076954) (lf 963882477557563468) (lf 12752076954) (lf 12752076954)) (node (lf 69825364418639) (lf 1103512763743715396) (lf 69825364418639) (lf 69825364418639)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3375445) (lf 13221601413) (lf 13221601413)) (node (lf 15369281699) (lf 1008918478260535372) (lf 15369281699) (lf 15369281699)) (node (lf 99739700883462732043010058) (lf 1035945570495938646) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 675621313871790100) (lf 16577781927) (lf 16577781927))) (node (node (lf 11879456909) (lf 3187075) (lf 11879456909) (lf 11879456909)) (node (lf 11611234467) (lf 963882482523619404) (lf 11611234467) (lf 11611234467)) (node (lf 15101206735) (lf 1103492968507588616) (lf 15101206735) (lf 15101206735)) (node (lf 131407076245678) (lf 855785095008075808) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 118209782210711) (lf 1035947767908483083) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098979476296319140) (lf 8486457137089800208438) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769429) (lf 1103486373316771876) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 114361558040656) (lf 16577650871) (lf 16577650871))) (node (node (lf 120956615032972) (lf 8043735262827291246616) (lf 120956615032972) (lf 120956615032972)) (node (lf 175926021586976) (lf 8855473095452583051340) (lf 175926021586976) (lf 175926021586976)) (node (lf 1004422578034032798) (lf 828743704423596040) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3211543))) (node (node (node (lf 10268844169) (lf 3473755) (lf 10268844169) (lf 10268844169)) (node (lf 56628540137507) (lf 981902378054402134) (lf 56628540137507) (lf 56628540137507)) (node (lf 1495239061920104460) (lf 1026940570264436826) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175145191) (lf 999900282278887444) (lf 16175145191) (lf 16175145191))) (node (node (lf 10134659219) (lf 119858310889483) (lf 10134659219) (lf 10134659219)) (node (lf 3288719403) (lf 1117009267901005908) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 1103473178103300116) (lf 6107603027) (lf 6107603027)) (node (lf 132507191877809) (lf 936849888569327652) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48930482233353) (lf 1117019159478976523) (lf 48930482233353) (lf 48930482233353)) (node (lf 105015777091735) (lf 981884782781349942) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350219) (lf 1103512761730449446) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105565) (lf 1071967769371279434) (lf 2105565) (lf 2105565))) (node (node (lf 14966595743) (lf 8265123213309972791320) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 963886876946251860) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890896033) (lf 828753600028393480) (lf 123709890896033) (lf 123709890896033)) (lf 3326241)))) (node (node (node (node (lf 286739) (lf 3277107) (lf 286739) (lf 286739)) (node (lf 15100813457) (lf 9150666008041444212760) (lf 15100813457) (lf 15100813457)) (node (lf 125907840311429) (lf 8855473099850629562452) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731139018789) (lf 7453151215494289850380) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385041) (lf 3309929) (lf 385041) (lf 385041)) (node (lf 12416589991) (lf 123156846067808) (lf 12416589991) (lf 12416589991)) (node (lf 5436465227) (lf 8855473108646722584676) (lf 5436465227) (lf 5436465227)) (node (lf 1630361895557480490) (lf 792716003695263766) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10268876933) (lf 1026920777309929483) (lf 10268876933) (lf 10268876933)) (node (lf 8781505959783715651750) (lf 1080987067951743072) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531270608053633044) (lf 1103496267982045206) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007219) (lf 8191264189316566958122) (lf 2007219) (lf 2007219))) (node (node (lf 828750302635262088) (lf 954862087250280472) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136901614297241) (lf 1080963974583681078) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332690034775) (lf 16443179096) (lf 53332690034775) (lf 53332690034775)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 3342661) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 954863188104085558) (lf 15235080355) (lf 15235080355)) (node (lf 1908945) (lf 8486511197877514797142) (lf 1908945) (lf 1908945)) (node (lf 108203214782563847118798886) (lf 936849886958714892) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140957193) (lf 3359091) (lf 1140957193) (lf 1140957193)) (node (lf 828759099600830600) (lf 918834391621926966) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1712209) (lf 1103458883646619656) (lf 1712209) (lf 1712209)) (node (lf 61030076833839) (lf 8781695096670051434518) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 84022336846697872777953286) (lf 116555346771979) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1378131176212152338) (lf 131953475960944) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 122609976631447) (lf 134702523744288) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 1071961177267748926) (lf 8121147447) (lf 8121147447))) (node (node (lf 10805797005) (lf 819738702179123224) (lf 10805797005) (lf 10805797005)) (node (lf 4228309039) (lf 8412697194487219961932) (lf 4228309039) (lf 4228309039)) (node (lf 123710025195735) (lf 1103503968455868496) (lf 123710025195735) (lf 123710025195735)) (lf 3162383))) (node (node (node (lf 7231862348606289805445) (lf 3490133) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 1080976072298594380) (lf 12148121765) (lf 12148121765)) (node (lf 120410282221763) (lf 9150666042126304673878) (lf 120410282221763) (lf 120410282221763)) (node (lf 66527500755045) (lf 7453205263087864905748) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14026940553) (lf 3383707) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 1035940076561678412) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948557) (lf 1103509461182251016) (lf 16174948557) (lf 16174948557)) (node (lf 62129856716849) (lf 1071957877122252832) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 963870386419859607) (lf 1026943867054456843) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1098979476296204436) (lf 954863185017077814) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 12691900407449987498068) (lf 1103503965503078436) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 206716307161192) (lf 122058139484248) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214846487) (lf 954846691000483864) (lf 2214846487) (lf 2214846487)) (node (lf 1614019) (lf 1117004865827848268) (lf 1614019) (lf 1614019)) (node (lf 53332689952801) (lf 5903633718300100444168) (lf 53332689952801) (lf 53332689952801)) (lf 3326231))) (node (node (node (lf 221195) (lf 3277151) (lf 221195) (lf 221195)) (node (lf 10847144912192639614982) (lf 117659287765078) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 121510062301387) (lf 1080983764853407834) (lf 121510062301387) (lf 121510062301387)) (node (lf 1908967) (lf 7674728321559367811092) (lf 1908967) (lf 1908967))) (node (node (lf 10403111059) (lf 112162266251275) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 1026938374865059926) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1103486372243030036) (lf 14698586323) (lf 14698586323)) (node (lf 141303419117745) (lf 936838888352776228) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10330573015638421438472) (lf 131949851967499) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 135802102669463) (lf 8855446061760190873654) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253867210) (lf 134701583630378) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140753864851676) (lf 8781650092559614853200) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 12819095703) (lf 8486511163792654336024) (lf 12819095703) (lf 12819095703)) (node (lf 11953940561512599404548) (lf 981901274113589332) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1153045214564941984) (lf 999900281473581064) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3309861)))) (node (node (node (node (lf 1204357) (lf 3244351) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 112162267037772) (lf 2617548835) (lf 2617548835)) (node (lf 1761475) (lf 1117009263874359380) (lf 1761475) (lf 1761475)) (node (lf 1603336999258325028) (lf 8559955859918876213260) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 385055) (lf 3441003) (lf 385055) (lf 385055)) (node (lf 15637880999) (lf 1117018063457157220) (lf 15637880999) (lf 15637880999)) (node (lf 7449731147) (lf 1117018059967381604) (lf 7449731147) (lf 7449731147)) (node (lf 15906676941) (lf 936849887629803542) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108257235077) (lf 1008918473160097803) (lf 117108257235077) (lf 117108257235077)) (node (lf 1369155862660497424) (lf 125356406030436) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1098999269653364884) (lf 1103512760656707606) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1859795) (lf 101166881636400) (lf 1859795) (lf 1859795))) (node (node (lf 1270064574955216906) (lf 1026919681288339480) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 16711622809) (lf 8412670172889455689804) (lf 16711622809) (lf 16711622809)) (node (lf 53332690001999) (lf 1103489673596534846) (lf 53332690001999) (lf 53332690001999)) (lf 3178761))) (node (node (node (lf 4630683653) (lf 3375437) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 1026920782142144566) (lf 1351717) (lf 1351717)) (node (lf 15637979273) (lf 1008923972731666518) (lf 15637979273) (lf 15637979273)) (node (lf 135805726957799) (lf 7674755338759085572108) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 2214731785) (lf 3252619) (lf 2214731785) (lf 2214731785)) (node (lf 1044936280432230536) (lf 1008906384169500726) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 62128917192721) (lf 1103469878763061256) (lf 62128917192721) (lf 62128917192721)) (node (lf 110621361578709332299202606) (lf 936849887898239002) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 84023517546408279781031942) (lf 1008923970718318603) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 8265060179407863906358) (lf 12148170899) (lf 12148170899)) (node (lf 16577650839) (lf 1103496268653133856) (lf 16577650839) (lf 16577650839)) (node (lf 7986798679) (lf 999906881764573252) (lf 7986798679) (lf 7986798679))) (node (node (lf 14832328845) (lf 7822338305145354944536) (lf 14832328845) (lf 14832328845)) (node (lf 11732696719070564040734) (lf 9150593979034708475980) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123710025162911) (lf 134705744511064) (lf 123710025162911) (lf 123710025162911)) (lf 3293455))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 15369412773) (lf 981901278542774356) (lf 15369412773) (lf 15369412773)) (node (lf 119860593524939) (lf 8486511200076538052698) (lf 119860593524939) (lf 119860593524939)) (node (lf 1621361843598311524) (lf 8560009907512451268628) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 7674638256168252833928) (lf 3506559) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130304007577741) (lf 112162266660940) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178579089) (lf 1103478675124649996) (lf 132505178579089) (lf 132505178579089)) (node (lf 1657386792661942320) (lf 8560226086891635212320) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 13745439023113) (lf 1117015860944044043) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 963870382929657910) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987481624) (lf 1103478676869480486) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 141303956185273) (lf 1071978769453793374) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 4228112411) (lf 8043744270026546003992) (lf 4228112411) (lf 4228112411)) (node (lf 1663171) (lf 1117004866230616140) (lf 1663171) (lf 1663171)) (node (lf 1585320401457250336) (lf 675614716802023432) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195163))) (node (node (node (lf 1206973497100812292) (lf 3408225) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282290339) (lf 1008926174841929818) (lf 12282290339) (lf 12282290339)) (node (lf 130305886871693) (lf 8486529217773582450784) (lf 130305886871693) (lf 130305886871693)) (node (lf 16712016101) (lf 8560226080294565445652) (lf 16712016101) (lf 16712016101))) (node (node (lf 14161240211) (lf 117659824472075) (lf 14161240211) (lf 14161240211)) (node (lf 7449468967) (lf 1117010367412633686) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 134700107235348) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107209818288) (lf 828759099599880230) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 88520954929289) (lf 954857689203769368) (lf 88520954929289) (lf 88520954929289)) (node (lf 135801968320663) (lf 1026920777712959542) (lf 135801968320663) (lf 135801968320663)) (node (lf 999919527894007962) (lf 1103486374122078256) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1720444884563509310) (lf 8781695136252470034526) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1318945) (lf 1008889887871205400) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 8412724220483030745172) (lf 15369543875) (lf 15369543875)) (node (lf 1859683) (lf 8781505937789120135176) (lf 1859683) (lf 1859683)) (lf 3260711))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 90117) (lf 90117)) (node (lf 6509830161) (lf 1026904286380720152) (lf 6509830161) (lf 6509830161)) (node (lf 15369609413) (lf 1008922873220038740) (lf 15369609413) (lf 15369609413)) (node (lf 15504023779) (lf 6051198665889813790732) (lf 15504023779) (lf 15504023779))) (node (node (lf 13758505101) (lf 3391845) (lf 13758505101) (lf 13758505101)) (node (lf 127005875298467) (lf 1117012565899018330) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132676) (lf 8855473106447699329120) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974505) (lf 7674566193072293806102) (lf 1974505) (lf 1974505))) (node (node (lf 10182981044251920580612) (lf 12080463879) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16040468655) (lf 119858847891546) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 1103472078725873686) (lf 1744981) (lf 1744981)) (node (lf 811091) (lf 101166210547750) (lf 811091) (lf 811091))) (node (node (lf 101715094446217) (lf 1035922482496585752) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651826838) (lf 8855473083357955145782) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305045) (lf 1103503966308384816) (lf 15101305045) (lf 15101305045)) (lf 141303889133792))) (node (node (node (lf 1597603) (lf 3506497) (lf 1597603) (lf 1597603)) (node (lf 3422904355) (lf 125356406571108) (lf 3422904355) (lf 3422904355)) (node (lf 14430101699) (lf 8265123247394833252438) (lf 14430101699) (lf 14430101699)) (node (lf 9003074085041039229092) (lf 7453205258689818394636) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1433745) (lf 3285391) (lf 1433745) (lf 1433745)) (node (lf 12416491657) (lf 126455380951142) (lf 12416491657) (lf 12416491657)) (node (lf 16040730831) (lf 1117019159479009382) (lf 16040730831) (lf 16040730831)) (node (lf 62129856929895) (lf 855766398478565398) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136283269) (lf 1080976068271767563) (lf 117110136283269) (lf 117110136283269)) (node (lf 16174686381) (lf 1080990366486626406) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 134700509888538) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 999895880608448560) (lf 2007269) (lf 2007269))) (node (node (lf 1269907) (lf 98966248079384) (lf 1269907) (lf 1269907)) (node (lf 12013887643) (lf 8265105227498765598796) (lf 12013887643) (lf 12013887643)) (node (lf 52232909938767) (lf 134703328460868) (lf 52232909938767) (lf 52232909938767)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 160535408844804) (lf 954875282731991116) (lf 160535408844804) (lf 160535408844804)) (node (lf 58829174317131) (lf 1026938371241181270) (lf 58829174317131) (lf 58829174317131)) (node (lf 15504007335) (lf 828744804740546580) (lf 15504007335) (lf 15504007335))) (node (node (lf 5436219409) (lf 3473785) (lf 5436219409) (lf 5436219409)) (node (lf 1342130966160039946) (lf 1116992775226589238) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14027448525) (lf 134702523547656) (lf 14027448525) (lf 14027448525)) (node (lf 1080995317645164718) (lf 7674593220167616217120) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782161559) (lf 117656200593419) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466515) (lf 8043735279319965663286) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 1103473179177041956) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130743) (lf 999910180299456586) (lf 16712130743) (lf 16712130743))) (node (node (lf 87971266199692) (lf 8855355973274968883224) (lf 87971266199692) (lf 87971266199692)) (node (lf 516129) (lf 9150611993433217990732) (lf 516129) (lf 516129)) (node (lf 1008928926708973726) (lf 5460866824533992112136) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3277077))) (node (node (node (lf 1188963496839159814) (lf 3359067) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 125906229436549) (lf 1080980470345105492) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535388921869) (lf 1026940568922259546) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257893) (lf 7674638249566820237332) (lf 15638257893) (lf 15638257893))) (node (node (lf 1812127763) (lf 12081004551) (lf 1812127763) (lf 1812127763)) (node (lf 1062944631225090188) (lf 1035944474608189524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8855446076609906966672) (lf 1103464382010146836) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419363561) (lf 8781650066171335786528) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 18143619751945) (lf 125352782102539) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957927) (lf 8412697182392592056374) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224209946) (lf 134701315194918) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1153058410180968632) (lf 1044939574134636606) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10805829787) (lf 8855401009271242670104) (lf 10805829787) (lf 10805829787)) (node (lf 1613893) (lf 963886875604074580) (lf 1613893) (lf 1613893)) (node (lf 141302345490641) (lf 720650713075810312) (lf 141302345490641) (lf 141302345490641)) (lf 3211553)))) (node (node (node (node (lf 155655) (lf 3244337) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 1035911485635477528) (lf 123705863954585) (lf 123705863954585)) (node (lf 15369543813) (lf 9150611997831264501844) (lf 15369543813) (lf 15369543813)) (node (lf 15504007331) (lf 828743704692031500) (lf 15504007331) (lf 15504007331))) (node (node (lf 13758734477) (lf 3359079) (lf 13758734477) (lf 13758734477)) (node (lf 12416508069) (lf 123156845903968) (lf 12416508069) (lf 12416508069)) (node (lf 8707854107422429315212) (lf 1080987064327864416) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1630363545429098570) (lf 828753600967917590) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 12147925139) (lf 12080627723) (lf 12147925139) (lf 12147925139)) (node (lf 12819226791) (lf 1026943872423198816) (lf 12819226791) (lf 12819226791)) (node (lf 1531272257522516036) (lf 134702523662358) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023669) (lf 936839987864404006) (lf 2023669) (lf 2023669))) (node (node (lf 828750302635278484) (lf 94568201568280) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136901614297269) (lf 1116992771199942710) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810645) (lf 134703329247300) (lf 1810645) (lf 1810645)) (lf 3260675))) (node (node (node (lf 1409359877) (lf 3195205) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 136351522848888) (lf 15235063971) (lf 15235063971)) (node (lf 1712325) (lf 9150566962934502342742) (lf 1712325) (lf 1712325)) (node (lf 1892455) (lf 7453277316283856453644) (lf 1892455) (lf 1892455))) (node (node (lf 1695919) (lf 3441009) (lf 1695919) (lf 1695919)) (node (lf 15637881009) (lf 1117024660526923888) (lf 15637881009) (lf 15637881009)) (node (lf 1827023) (lf 1117024657037197418) (lf 1827023) (lf 1827023)) (node (lf 62129856897071) (lf 1044917583902081046) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 30238650343447) (lf 981901273039798283) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 136351522422890) (lf 1466419) (lf 1466419)) (node (lf 12618104422856315822102) (lf 1103473178908606496) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 8523817079) (lf 936853188446388286) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698143899) (lf 8264961083723387158552) (lf 14698143899) (lf 14698143899)) (node (lf 11946770586) (lf 8855401037858544992332) (lf 11946770586) (lf 11946770586)) (node (lf 105784551419033653416149022) (lf 134703731114058) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260685))) (node (node (node (lf 11074183301) (lf 3391829) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499043) (lf 1026932876770050124) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291179273090748661770) (lf 1080981565830152278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870068535266394278) (lf 7674539170375017906196) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940557) (lf 3219847) (lf 14026940557) (lf 14026940557)) (node (lf 11745452195) (lf 981896881033134156) (lf 11745452195) (lf 11745452195)) (node (lf 16174948559) (lf 1103496267042521096) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 936849888300892192) (lf 1974385) (lf 1974385))) (node (node (lf 819742003801809042) (lf 119853881704459) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1098979476296319124) (lf 954863183674900534) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287332377) (lf 1103489671851704356) (lf 53332287332377) (lf 53332287332377)) (node (lf 1117028512710705334) (lf 999913478834339920) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 120957017686156) (lf 8265096191712208519192) (lf 120957017686156) (lf 120957017686156)) (node (lf 1597507) (lf 9150621000632472748108) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 7010429355525432049672) (lf 1843297) (lf 1843297)) (lf 3227927))) (node (node (node (lf 1187977) (lf 3490139) (lf 1187977) (lf 1187977)) (node (lf 56628540203047) (lf 1008923975818674262) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495237412451287052) (lf 1035947768177016922) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175145191) (lf 7674701299961603538964) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403094675) (lf 126455380754443) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 116560313172052) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 1103475377126588436) (lf 6107619411) (lf 6107619411)) (node (lf 132507057856721) (lf 101166076330020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10330573015638421454868) (lf 126452293746699) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 135802505339063) (lf 8412724203990356328502) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 134702523826218) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007277) (lf 1044949469739286608) (lf 2007277) (lf 2007277))) (node (node (lf 10671579287) (lf 8412697165899917639704) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150469) (lf 8265123246295321624660) (lf 55530505150469) (lf 55530505150469)) (node (lf 141302345375905) (lf 8560081958509419560968) (lf 141302345375905) (lf 141302345375905)) (lf 3178789)))) (node (node (node (node (lf 548883) (lf 3309875) (lf 548883) (lf 548883)) (node (lf 123705863905425) (lf 1080947481909264408) (lf 123705863905425) (lf 123705863905425)) (node (lf 125908377182341) (lf 9150621005030519259220) (lf 125908377182341) (lf 125908377182341)) (node (lf 1603338648727339076) (lf 7674512144379207122956) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 647185) (lf 3342697) (lf 647185) (lf 647185)) (node (lf 11879637129) (lf 1035953270164340836) (lf 11879637129) (lf 11879637129)) (node (lf 6376005711) (lf 9150621013826612281444) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 8560081966206000955414) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147957909) (lf 100062672109579) (lf 12147957909) (lf 12147957909)) (node (lf 1450033) (lf 1117015864970772576) (lf 1450033) (lf 1450033)) (node (lf 1531272257522401300) (lf 134700241453078) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2023651) (lf 8560199070791429079082) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 963869286505037848) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 1116992771602710582) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034767) (lf 134705074077790) (lf 53332690034767) (lf 53332690034767)) (lf 3482023))) (node (node (node (lf 2483134469) (lf 3162443) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 963870387358842934) (lf 12013887651) (lf 12013887651)) (node (lf 1712265) (lf 1008923971389489238) (lf 1712265) (lf 1712265)) (node (lf 13208400238713586335782) (lf 101164465717260) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 2214731789) (lf 3391859) (lf 2214731789) (lf 2214731789)) (node (lf 1044936280432230564) (lf 954863188640956470) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 53331750412365) (lf 1103463281693196296) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 828753601236353050) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84023517438318590189256710) (lf 1080980466318344203) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12282405043) (lf 136351522472056) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 1103486373048336416) (lf 14430134423) (lf 14430134423)) (node (lf 8523800679) (lf 909834889216999492) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832378011) (lf 8855256894083166552088) (lf 14832378011) (lf 14832378011)) (node (lf 8523341879) (lf 981896876067078220) (lf 8523341879) (lf 8523341879)) (node (lf 123710025195727) (lf 1103509466014089296) (lf 123710025195727) (lf 123710025195727)) (lf 3211535))) (node (node (node (lf 73735) (lf 3539285) (lf 73735) (lf 73735)) (node (lf 11611185285) (lf 1117004869317623884) (lf 11611185285) (lf 11611185285)) (node (lf 120410416439491) (lf 1080981566769725526) (lf 120410416439491) (lf 120410416439491)) (node (lf 66528037642343) (lf 7674566191972782178324) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11879587985) (lf 3408255) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 112162266497100) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027432081) (lf 1103512759717183496) (lf 14027432081) (lf 14027432081)) (node (lf 62129454063665) (lf 7674701306558673305632) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870386419851410) (lf 1035951066443415563) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1499191) (lf 8265105215404137693238) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565912) (lf 1103509463061299236) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 206716307161176) (lf 127555697705048) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 4228128799) (lf 8855392002071987912728) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 112158642618444) (lf 13624713411) (lf 13624713411)) (node (lf 53332287299617) (lf 828744803935240200) (lf 53332287299617) (lf 53332287299617)) (lf 3490073))) (node (node (node (lf 352267) (lf 3318163) (lf 352267) (lf 352267)) (node (lf 10847144912193109417990) (lf 1080981569856733270) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082829) (lf 119855224012890) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803301) (lf 7674755343157132083220) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 12013723795) (lf 116560312827911) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 1035945574119817302) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1103489670777962516) (lf 14295916739) (lf 14295916739)) (node (lf 9445818464107210014928) (lf 1044925280483475492) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88520954929301) (lf 98967590469656) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642841239) (lf 9150593966940080570422) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867162) (lf 1103503965905731626) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 69826438225983) (lf 1044957166320730200) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14966579351) (lf 1008889886529028120) (lf 14966579351) (lf 14966579351)) (node (lf 11953940565910645915652) (lf 8855419056655101018196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9445746397716005126304) (lf 1071957875511640072) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3277119) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 116560313548884) (lf 2885984291) (lf 2885984291)) (node (lf 1892547) (lf 116556689129556) (lf 1892547) (lf 1892547)) (node (lf 1603338648727093284) (lf 8781316788803793485836) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 647199) (lf 3457387) (lf 647199) (lf 647199)) (node (lf 15637733513) (lf 125355869323364) (lf 15637733513) (lf 15637733513)) (node (lf 7449862223) (lf 125352782151780) (lf 7449862223) (lf 7449862223)) (node (lf 15906676909) (lf 101165136805910) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136316053) (lf 1026932871938015243) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702701) (lf 1080989266974998628) (lf 11879702701) (lf 11879702701)) (node (lf 1098995421161226388) (lf 1103473178505953306) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1859763) (lf 1071957878195994672) (lf 1859763) (lf 1859763))) (node (node (lf 1270064574753816586) (lf 1035926880543096856) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1116994424628740248) (lf 954875278302806092) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 69825498701911) (lf 134702925807678) (lf 69825498701911) (lf 69825498701911)) (lf 3211529))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 160531180961796) (lf 100067101720630) (lf 160531180961796) (lf 160531180961796)) (node (lf 15638077577) (lf 8486529212276024311894) (lf 15638077577) (lf 15638077577)) (node (lf 16040927463) (lf 8191264172823892541452) (lf 16040927463) (lf 16040927463))) (node (node (lf 3288473609) (lf 3375481) (lf 3288473609) (lf 3288473609)) (node (lf 1044936280432214152) (lf 1026920782679015478) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 12396644407632502292496) (lf 1103472077786349576) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192058063) (lf 101165405241370) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 100615582834835) (lf 1026938369496236043) (lf 100615582834835) (lf 100615582834835)) (node (lf 1499315) (lf 8412634131997808754742) (lf 1499315) (lf 1499315)) (node (lf 1108007568553951382) (lf 134700912541728) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986798647) (lf 1044942878038360132) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805747853) (lf 8265060162915189489688) (lf 10805747853) (lf 10805747853)) (node (lf 12819292335) (lf 1008918475173527628) (lf 12819292335) (lf 12819292335)) (node (lf 122610245099727) (lf 134706147213400) (lf 122610245099727) (lf 122610245099727)) (lf 3326223))) (node (node (node (lf 9739988966106397196292) (lf 3490135) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 1008922876307046484) (lf 15369281669) (lf 15369281669)) (node (lf 119860459299010) (lf 1008926170412744794) (lf 119860459299010) (lf 119860459299010)) (node (lf 1621361844068098150) (lf 8781370836397368541204) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 963886880570130516) (lf 130303739076749) (lf 130303739076749)) (node (lf 16175079633) (lf 134702523580428) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792259289136) (lf 999887084515426336) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 48929945346069) (lf 123153758814219) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 8855401025763917086774) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 134702523793446) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 1071984267011932264) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6375596059) (lf 8265105198911463276568) (lf 6375596059) (lf 6375596059)) (node (lf 1728707) (lf 8043744303011894837332) (lf 1728707) (lf 1728707)) (node (lf 12986944728738332016672) (lf 8559964864919107715080) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244315))) (node (node (node (lf 9887797105876965343236) (lf 3440993) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15503515811) (lf 1026940573351444570) (lf 15503515811) (lf 15503515811)) (node (lf 130306155323589) (lf 1026943867457142880) (lf 130306155323589) (lf 130306155323589)) (node (lf 16712016101) (lf 8781587009179482718228) (lf 16712016101) (lf 16712016101))) (node (node (lf 7748434236364146507923) (lf 119858847760395) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449600047) (lf 117659824799830) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 1103503964429336596) (lf 14430134419) (lf 14430134419)) (node (lf 9445818464106941382832) (lf 855785095410728998) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 101715631349911) (lf 963864888458526744) (lf 101715631349911) (lf 101715631349911)) (node (lf 7010591510958326464662) (lf 8855464076158700388406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305051) (lf 1103489672657010736) (lf 15101305051) (lf 15101305051)) (lf 1720444884026638398)) (node (node (lf 2214846489) (lf 8486529178191163850776) (lf 2214846489) (lf 2214846489)) (node (lf 117111747289283) (lf 8486511196778003169364) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 1044909887320686600) (lf 6913040483) (lf 6913040483)) (lf 3309863))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 155653) (lf 155653)) (node (lf 10625756950164884619280) (lf 1035911484293300248) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758931077) (lf 8486529211176512684116) (lf 13758931077) (lf 13758931077)) (node (lf 15369789635) (lf 6124985642184786214924) (lf 15369789635) (lf 15369789635))) (node (node (lf 11610988677) (lf 3424613) (lf 11610988677) (lf 11610988677)) (node (lf 127005875364007) (lf 119858311184474) (lf 127005875364007) (lf 127005875364007)) (node (lf 8117504253868195217548) (lf 1035951068054077536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2040041) (lf 720658409657204758) (lf 2040041) (lf 2040041))) (node (node (lf 10268876947) (lf 12080463883) (lf 10268876947) (lf 10268876947)) (node (lf 11745452199) (lf 1080983769416859738) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 1103473178237517846) (lf 48933972369477) (lf 48933972369477)) (node (lf 811059) (lf 999900283486847014) (lf 811059) (lf 811059))) (node (node (lf 101715631349897) (lf 94568201404440) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653868811560468630) (lf 9150620988537844842550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305037) (lf 1103509463866605616) (lf 15101305037) (lf 15101305037)) (lf 3162371))) (node (node (node (lf 106663500726404) (lf 3522881) (lf 106663500726404) (lf 106663500726404)) (node (lf 11208532131) (lf 126455918198886) (lf 11208532131) (lf 11208532131)) (node (lf 15503909059) (lf 8412697199984778100822) (lf 15503909059) (lf 15503909059)) (node (lf 9003056068993060733092) (lf 8560009903114404757516) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (node (lf 15637880997) (lf 131952938975338) (lf 15637880997) (lf 15637880997)) (node (lf 1695947) (lf 9150666050922397696102) (lf 1695947) (lf 1695947)) (node (lf 69826572574827) (lf 8560145016600784257046) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7822230218758660702340) (lf 112158642372619) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030833297) (lf 1117019163505655910) (lf 132503030833297) (lf 132503030833297)) (node (lf 12618104422856315822162) (lf 1103503964831989786) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2007253) (lf 1044931877553242160) (lf 2007253) (lf 2007253))) (node (node (lf 14698111123) (lf 7527091320773662916632) (lf 14698111123) (lf 14698111123)) (node (lf 12752142506) (lf 8412679180088710447180) (lf 12752142506) (lf 12752142506)) (node (lf 69825364451415) (lf 1103503967650562116) (lf 69825364451415) (lf 69825364451415)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 11611185315) (lf 963882481986748492) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 1035945569153761366) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577847527) (lf 7010438369321756573716) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731940489) (lf 3506553) (lf 9731940489) (lf 9731940489)) (node (lf 10994736874783047434250) (lf 100067638755382) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 123709085573325) (lf 1103486371437723656) (lf 123709085573325) (lf 123709085573325)) (node (lf 131957436039342) (lf 828759099197227040) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 118208171532435) (lf 1008926169741606923) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973740197) (lf 8265096208204882935862) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 1103478676735262756) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 1044946176573243466) (lf 16577781975) (lf 16577781975))) (node (node (lf 120957017735316) (lf 9150503878454858579992) (lf 120957017735316) (lf 120957017735316)) (node (lf 4228259873) (lf 1026932873683042380) (lf 4228259873) (lf 4228259873)) (node (lf 1008928926708908190) (lf 5534689829625983565832) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326229))) (node (node (node (lf 10268778629) (lf 3391835) (lf 10268778629) (lf 10268778629)) (node (lf 8412526040113556504708) (lf 1117009267364134996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 42336231399437) (lf 8855464095949909688410) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257893) (lf 936849887495585812) (lf 15638257893) (lf 15638257893))) (node (node (lf 3422740499) (lf 12081004555) (lf 3422740499) (lf 3422740499)) (node (lf 1062946280693858444) (lf 116560313008212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 1103469879568367636) (lf 1728595) (lf 1728595)) (node (lf 141303419363537) (lf 8781695102167609573408) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 48930482233365) (lf 126450951569419) (lf 48930482233365) (lf 48930482233365)) (node (lf 101717107957911) (lf 8486484158687564480566) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558295504352788506) (lf 1103503965637296166) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 2105589) (lf 1071961172301512766) (lf 2105589) (lf 2105589))) (node (node (lf 10805829783) (lf 9150548914451132366872) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150531) (lf 8855401042256591503444) (lf 55530505150531) (lf 55530505150531)) (node (lf 123710025113761) (lf 8560009900915381501960) (lf 123710025113761) (lf 123710025113761)) (lf 3244321)))) (node (node (node (node (lf 155659) (lf 3309873) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 1080947480969691160) (lf 10805780625) (lf 10805780625)) (node (lf 125908377247941) (lf 1026937271729553492) (lf 125908377247941) (lf 125908377247941)) (node (lf 1035953273856082082) (lf 7010429357724455305228) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 918828891648401540) (lf 3424615) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11208532105) (lf 1080987067414872160) (lf 11208532105) (lf 11208532105)) (node (lf 8707854109071898083468) (lf 1117015861346893920) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1630363545429098538) (lf 747680007421476886) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14295408787) (lf 918834384642424843) (lf 14295408787) (lf 14295408787)) (node (lf 16040452263) (lf 1035951071677956192) (lf 16040452263) (lf 16040452263)) (node (lf 1531272257522515988) (lf 1103486372377247766) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007267) (lf 8781587019075087368230) (lf 2007267) (lf 2007267))) (node (node (lf 828746454143238280) (lf 819754098428919832) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639129) (lf 100064014712886) (lf 12416639129) (lf 12416639129)) (node (lf 1810637) (lf 134703731900490) (lf 1810637) (lf 1810637)) (lf 3293443))) (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 12081004670) (lf 11476983971) (lf 11476983971)) (node (lf 1908933) (lf 981902374967394390) (lf 1908933) (lf 1908933)) (node (lf 61029942616103) (lf 882806691430170636) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 113261375897744) (lf 3457393) (lf 113261375897744) (lf 113261375897744)) (node (lf 15637815433) (lf 131952939090032) (lf 15637815433) (lf 15637815433)) (node (lf 1958095) (lf 136347898544234) (lf 1958095) (lf 1958095)) (node (lf 69826438324327) (lf 1071939182068957206) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 47832447000599) (lf 1026937269984591883) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405347) (lf 12080627818) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672278) (lf 1103475377931894816) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147495) (lf 104465953390654) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 8412535036313332006936) (lf 14698111123) (lf 14698111123)) (node (lf 104465551409306) (lf 9150548943038434689100) (lf 104465551409306) (lf 104465551409306)) (node (lf 105785658228184424664121374) (lf 1103509465611436106) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293453))) (node (node (node (lf 13221666949) (lf 3424597) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 1035940076024807500) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 1117010363385987158) (lf 113813212455107) (lf 113813212455107)) (node (lf 1908841) (lf 828750302298767380) (lf 1908841) (lf 1908841))) (node (node (lf 10805715081) (lf 3416479) (lf 10805715081) (lf 10805715081)) (node (lf 95669055742114) (lf 1008918478797406284) (lf 95669055742114) (lf 95669055742114)) (node (lf 132506252353743) (lf 134699301928968) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 101165807894560) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963857191877664914) (lf 1080983764853276683) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 9002839869819446395028) (lf 8855392018564662329398) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526426865689) (lf 1103496268921569316) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 1044949475108126800) (lf 2039929) (lf 2039929))) (node (node (lf 1302559) (lf 8412670144302153367576) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 1035940072937799756) (lf 5033730115) (lf 5033730115)) (node (lf 53332690018385) (lf 7674512142180183867400) (lf 53332690018385) (lf 53332690018385)) (lf 3277079))) (node (node (node (lf 1253513) (lf 3162463) (lf 1253513) (lf 1253513)) (node (lf 10846928735012479320070) (lf 1026938374328189014) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495239061920055308) (lf 8855473103149164445786) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16712016103) (lf 855765298966937620) (lf 16712016103) (lf 16712016103))) (node (node (lf 12013707411) (lf 11543592971) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 981902378591273046) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 1103478675661520916) (lf 6107586579) (lf 6107586579)) (node (lf 132507057660081) (lf 1071957877390688292) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10330573011789929414664) (lf 131948912394251) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 101717107859607) (lf 8486511180285328752694) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 1103486373719425066) (lf 122610245066907) (lf 122610245066907)) (node (lf 2007261) (lf 1071971067906162768) (lf 2007261) (lf 2007261))) (node (node (lf 12819095707) (lf 981868290106933272) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021381) (lf 8412697198885266473044) (lf 55531042021381) (lf 55531042021381)) (node (lf 1153045214564942032) (lf 936849886690279432) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195173)))) (node (node (node (node (lf 548899) (lf 3359031) (lf 548899) (lf 548899)) (node (lf 1008894837821472912) (lf 1116976278928293912) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172895966150788) (lf 1035944470984310868) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1603338648727339044) (lf 666609716570521612) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 253963) (lf 3359083) (lf 253963) (lf 253963)) (node (lf 15637815463) (lf 125355869159524) (lf 15637815463) (lf 15637815463)) (node (lf 7449747535) (lf 1035953267077333092) (lf 7449747535) (lf 7449747535)) (node (lf 16175177933) (lf 855785094336987158) (lf 16175177933) (lf 16175177933))) (node (node (lf 14295441557) (lf 1080963973643681803) (lf 14295441557) (lf 14295441557)) (node (lf 7583703087) (lf 123157382938720) (lf 7583703087) (lf 7583703087)) (node (lf 117112149942421) (lf 1103503964563554326) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 1044928579018358826) (lf 2023635) (lf 2023635))) (node (node (lf 1270031589404983306) (lf 981883685014552600) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 16711622837) (lf 7896161338824648720460) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 134705745166440) (lf 69825498701915) (lf 69825498701915)) (lf 3514795))) (node (node (node (lf 4630618117) (lf 3195211) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 981884785868357686) (lf 15235113123) (lf 15235113123)) (node (lf 1908873) (lf 8855446079352376918102) (lf 1908873) (lf 1908873)) (node (lf 131407277777123) (lf 999900281742016524) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 3288473613) (lf 3424627) (lf 3288473613) (lf 3288473613)) (node (lf 1044931881714614408) (lf 963870387895713846) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 62128917192783) (lf 1103464381204840456) (lf 62128917192783) (lf 62128917192783)) (node (lf 110621361578709332567834670) (lf 7453250302382673575962) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 84023517546404981246148614) (lf 116556688949255) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1482931) (lf 7822338321638029361206) (lf 1482931) (lf 1482931)) (node (lf 16577716439) (lf 1103489671583268896) (lf 16577716439) (lf 16577716439)) (node (lf 8523800663) (lf 936856486981271620) (lf 8523800663) (lf 8523800663))) (node (node (lf 10403094669) (lf 9150404799263056248856) (lf 10403094669) (lf 10403094669)) (node (lf 8523341871) (lf 1008918473831350348) (lf 8523341871) (lf 8523341871)) (node (lf 123710025195679) (lf 1103512764549021776) (lf 123710025195679) (lf 123710025195679)) (lf 3244303))) (node (node (node (lf 188423) (lf 3359063) (lf 188423) (lf 188423)) (node (lf 15369347237) (lf 112161729790028) (lf 15369347237) (lf 15369347237)) (node (lf 981897982156300482) (lf 1117010363788755030) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528037642341) (lf 720657310145576980) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 14027071633) (lf 3441023) (lf 14027071633) (lf 14027071633)) (node (lf 130303739125901) (lf 1080976072835465292) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353741) (lf 1103463281961631756) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662138960) (lf 855771896036704288) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1253401) (lf 123152416636939) (lf 1253401) (lf 1253401)) (node (lf 34638307680279) (lf 8412679167994082541622) (lf 34638307680279) (lf 34638307680279)) (node (lf 12691900403601495457816) (lf 1103512761596231716) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 206716307046488) (lf 130854232637528) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 6375612447) (lf 9150539907251877609496) (lf 6375612447) (lf 6375612447)) (node (lf 14161584323) (lf 9150666036628746534988) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457315920) (lf 7010438362724686807048) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522841))) (node (node (node (lf 614411) (lf 3342687) (lf 614411) (lf 614411)) (node (lf 88859811120685952352403462) (lf 1117010366875762774) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 1080983765792981082) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145189) (lf 936830092259754004) (lf 16175145189) (lf 16175145189))) (node (node (lf 14161207443) (lf 116560312827915) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 117659824635990) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1103492969312894996) (lf 14295916691) (lf 14295916691)) (node (lf 9445818464107210014896) (lf 8781650068370359042084) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 84122774184073) (lf 819749700382408728) (lf 84122774184073) (lf 84122774184073)) (node (lf 100617327796375) (lf 1008906380545622070) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253801626) (lf 1103509463463952426) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 1720444884563640414) (lf 1071978764487606360) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14966841503) (lf 8855446045267516456984) (lf 14966841503) (lf 14966841503)) (node (lf 13758931139) (lf 9150566961834990714964) (lf 13758931139) (lf 13758931139)) (node (lf 1153045214564843680) (lf 855758701897170952) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3309887) (lf 1597573) (lf 1597573)) (node (lf 3422855203) (lf 117659825176662) (lf 3422855203) (lf 3422855203)) (node (lf 1761487) (lf 9150666041026793046100) (lf 1761487) (lf 1761487)) (node (lf 125909316706469) (lf 6272586616372495335436) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 647215) (lf 3506539) (lf 647215) (lf 647215)) (node (lf 12416589989) (lf 126455380787302) (lf 12416589989) (lf 12416589989)) (node (lf 14027448523) (lf 9150666049822886068324) (lf 14027448523) (lf 14027448523)) (node (lf 15906480301) (lf 1044936278686892054) (lf 15906480301) (lf 15906480301))) (node (node (lf 12147925125) (lf 1035940071326973963) (lf 12147925125) (lf 12147925125)) (node (lf 132503030849709) (lf 1117018063994028132) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002017000365523092) (lf 1103478676064174106) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1728691) (lf 855780692129726512) (lf 1728691) (lf 1728691))) (node (node (lf 10404368998033136959498) (lf 98966247915544) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819259563) (lf 8855392030659290234956) (lf 12819259563) (lf 12819259563)) (node (lf 53332690001951) (lf 1103503967247908926) (lf 53332690001951) (lf 53332690001951)) (lf 3227913))) (node (node (node (lf 9463472261) (lf 3457357) (lf 9463472261) (lf 9463472261)) (node (lf 160535408844834) (lf 1080963977670688822) (lf 160535408844834) (lf 160535408844834)) (node (lf 127557309071496) (lf 1026938369899003990) (lf 127557309071496) (lf 127557309071496)) (node (lf 16577798375) (lf 8560199054298754662412) (lf 16577798375) (lf 16577798375))) (node (node (lf 5435957257) (lf 3408249) (lf 5435957257) (lf 5435957257)) (node (lf 1400875) (lf 1035927981933772854) (lf 1400875) (lf 1400875)) (node (lf 12396716465226540220432) (lf 1103473177297993736) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 132507192058031) (lf 1044919782925336602) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 118207768879251) (lf 1035945568885194763) (lf 118207768879251) (lf 118207768879251)) (node (lf 12282388643) (lf 918834386655871030) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348821) (lf 1103503965234642976) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986667575) (lf 1071964475802632260) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832378005) (lf 8412634115505134338072) (lf 14832378005) (lf 14832378005)) (node (lf 12819292319) (lf 8486529206778466173004) (lf 12819292319) (lf 12819292319)) (node (lf 122610245099679) (lf 1103509466953613406) (lf 122610245099679) (lf 122610245099679)) (lf 3178773))) (node (node (node (lf 9739988966106397196292) (lf 3227993) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 1026937274816561236) (lf 99517413499013) (lf 99517413499013)) (node (lf 119860593516738) (lf 8855446081551400173658) (lf 119860593516738) (lf 119860593516738)) (node (lf 1621361844068098148) (lf 7674584206371291693076) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1543675923) (lf 918817891967762439) (lf 1543675923) (lf 1543675923)) (node (lf 792728653582860428) (lf 981901279079645268) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101206673) (lf 1103496267310956556) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107241) (lf 1044923081460219936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18143619768329) (lf 1035953265466703883) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 9150548930943806783542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1103486373450989606) (lf 52232909840411) (lf 52232909840411)) (node (lf 9445854497302812360888) (lf 936853182003937342) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4228112407) (lf 8412679151501408124952) (lf 4228112407) (lf 4228112407)) (node (lf 1859779) (lf 8265105231896812109908) (lf 1859779) (lf 1859779)) (node (lf 1585320401054597152) (lf 828750301493461000) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277083))) (node (node (node (lf 9887797105876965343236) (lf 3490145) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282355879) (lf 1035947772606201946) (lf 12282355879) (lf 12282355879)) (node (lf 114912724033677) (lf 8855464099248444571744) (lf 114912724033677) (lf 114912724033677)) (node (lf 1908965) (lf 1044916484390453268) (lf 1908965) (lf 1908965))) (node (node (lf 1220629) (lf 123157382692875) (lf 1220629) (lf 1220629)) (node (lf 11879702699) (lf 1008926175378800730) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 1103509461987557396) (lf 14698569923) (lf 14698569923)) (node (lf 9445818463007429755056) (lf 882806693175001126) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 101715094462601) (lf 981879286968041496) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076653869361651925158) (lf 9150611981338590085174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 1103492971191943216) (lf 14832853205) (lf 14832853205)) (lf 17249018097)) (node (node (lf 6509830175) (lf 1026904285038542872) (lf 6509830175) (lf 6509830175)) (node (lf 125907840311491) (lf 1008922871877861460) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 5534689831825006821388) (lf 7181475939) (lf 7181475939)) (lf 3326247))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (node (lf 10805829785) (lf 8855473066865280729112) (lf 10805829785) (lf 10805829785)) (node (lf 15369674949) (lf 1026937270387376212) (lf 15369674949) (lf 15369674949)) (node (lf 15369789603) (lf 6272559594774731063308) (lf 15369789603) (lf 15369789603))) (node (node (lf 13758472325) (lf 3457381) (lf 13758472325) (lf 13758472325)) (node (lf 1035927981531652258) (lf 1026943871886327904) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707800064226900869260) (lf 123153758896224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 61030076801067) (lf 8560009908611962896406) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 99516071190675) (lf 131953475846155) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819226795) (lf 1117012566435889242) (lf 12819226795) (lf 12819226795)) (node (lf 48933972369429) (lf 1103475377260806166) (lf 48933972369429) (lf 48933972369429)) (node (lf 679987) (lf 1044936279760633894) (lf 679987) (lf 679987))) (node (node (lf 6789122479188201341064) (lf 1080958478770372632) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12416639157) (lf 1035927978309894198) (lf 12416639157) (lf 12416639157)) (node (lf 1843421) (lf 1103512762401538096) (lf 1843421) (lf 1843421)) (lf 3195139))) (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 12081004650) (lf 11476967587) (lf 11476967587)) (node (lf 15503909071) (lf 8486484176279750525014) (lf 15503909071) (lf 15503909071)) (node (lf 9003074083391570215076) (lf 828753600296828940) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433759) (lf 3375473) (lf 1433759) (lf 1433759)) (node (lf 15637717129) (lf 136350985551978) (lf 15637717129) (lf 15637717129)) (node (lf 14966972619) (lf 1080990362862747750) (lf 14966972619) (lf 14966972619)) (node (lf 69826572574823) (lf 8781505945485701529622) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1237015) (lf 963886874261880839) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 126455917822054) (lf 16174686353) (lf 16174686353)) (node (lf 103367511432038939215151126) (lf 1103509462390210586) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007221) (lf 1071953475720118320) (lf 2007221) (lf 2007221))) (node (node (lf 1794203) (lf 7822239225953552613400) (lf 1794203) (lf 1794203)) (node (lf 12752142490) (lf 8486466156383682871372) (lf 12752142490) (lf 12752142490)) (node (lf 69825364451407) (lf 1103509465208782916) (lf 69825364451407) (lf 69825364451407)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (node (lf 12148056227) (lf 981896880496263244) (lf 12148056227) (lf 12148056227)) (node (lf 58829979639883) (lf 8855473100950141190230) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911015) (lf 7674521155976508391444) (lf 16040911015) (lf 16040911015))) (node (node (lf 10805715085) (lf 3539321) (lf 10805715085) (lf 10805715085)) (node (lf 11745468587) (lf 954875283268862028) (lf 11745468587) (lf 11745468587)) (node (lf 132505178595533) (lf 1103489669972656136) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080995317645164718) (lf 8191147090228696973344) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 118209782145171) (lf 1026940568519524363) (lf 118209782145171) (lf 118209782145171)) (node (lf 101716973625493) (lf 8412670160794827784246) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426882073) (lf 134702523777060) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781943) (lf 1071967774337515594) (lf 16577781943) (lf 16577781943))) (node (node (lf 120957017735308) (lf 7896161310237346398232) (lf 120957017735308) (lf 120957017735308)) (node (lf 401441) (lf 1035940071595622476) (lf 401441) (lf 401441)) (node (lf 1008928926440472734) (lf 5903624711100845686792) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3162391))) (node (node (node (lf 1122437) (lf 3440987) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 116559776301140) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 9150612001129799385178) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803303) (lf 101165002588180) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3422773267) (lf 119858310889479) (lf 3422773267) (lf 3422773267)) (node (lf 1433647) (lf 1080980470881976404) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1103472078591655956) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 828753601907441700) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 48929945329673) (lf 1080990361923141643) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091751) (lf 8855419040162426601526) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287405265141786) (lf 1103509463195516966) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105581) (lf 8781650085962545086532) (lf 2105581) (lf 2105581))) (node (node (lf 12819112095) (lf 963853891597418520) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021443) (lf 9150548947436481200212) (lf 55531042021443) (lf 55531042021443)) (node (lf 141302345490593) (lf 8560027915313891016712) (lf 141302345490593) (lf 141302345490593)) (lf 3277089)))) (node (node (node (node (lf 286731) (lf 3326257) (lf 286731) (lf 286731)) (node (lf 15100813465) (lf 83571340296216) (lf 15100813465) (lf 15100813465)) (node (lf 117111747289221) (lf 1035944469642133588) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876069) (lf 7231790286609372577804) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 3457383) (lf 253969) (lf 253969)) (node (lf 15637733541) (lf 1117015864433901664) (lf 15637733541) (lf 15637733541)) (node (lf 1695823) (lf 1035953265735155812) (lf 1695823) (lf 1695823)) (node (lf 1630363545428901930) (lf 828755799991205910) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 117110136283283) (lf 1008906378532012043) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040583343) (lf 123157382774880) (lf 16040583343) (lf 16040583343)) (node (lf 12544182333624451366932) (lf 1103489670912180246) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007251) (lf 1044926379995103270) (lf 2007251) (lf 2007251))) (node (node (lf 828750302635278472) (lf 918833290231250968) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622839) (lf 9150666024534118629430) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 134704134553680) (lf 1826911) (lf 1826911)) (lf 3318163))) (node (node (node (lf 4630585349) (lf 3260741) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 918834391085056054) (lf 12013854883) (lf 12013854883)) (node (lf 1613961) (lf 8412724221582542372950) (lf 1613961) (lf 1613961)) (node (lf 13208400242012188368994) (lf 909828289194442764) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 15637880969) (lf 136350985601144) (lf 15637880969) (lf 15637880969)) (node (lf 16040845519) (lf 1117024657439916144) (lf 16040845519) (lf 16040845519)) (node (lf 61030076833871) (lf 8781650060673777647638) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 30238650327059) (lf 1035944469373550603) (lf 30238650327059) (lf 30238650327059)) (node (lf 3691405331) (lf 1117024661063794800) (lf 3691405331) (lf 3691405331)) (node (lf 14967038163) (lf 1103478676466827296) (lf 14967038163) (lf 14967038163)) (node (lf 8121147479) (lf 1044939579503476798) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805797013) (lf 8486322012608304431128) (lf 10805797013) (lf 10805797013)) (node (lf 1564735) (lf 963882478899740748) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 134704133767248) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3326221))) (node (node (node (lf 13221798021) (lf 3473749) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436579) (lf 112161729626188) (lf 125906229436579) (lf 125906229436579)) (node (lf 120410416455883) (lf 117656200757334) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129454243941) (lf 7010483405318030360596) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11879456905) (lf 3359103) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 1026932877306921036) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101206733) (lf 1103503963624030216) (lf 15101206733) (lf 15101206733)) (node (lf 62129856913457) (lf 1044936279357980704) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 963870386017198226) (lf 119855223881739) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1098977826827436180) (lf 9150539923744552026166) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769369) (lf 134701180977188) (lf 66526963769369) (lf 66526963769369)) (node (lf 1693419988264484952) (lf 1071971072872398928) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214846491) (lf 8486457120597125791768) (lf 2214846491) (lf 2214846491)) (node (lf 11880144581317376901187) (lf 1080976068272013388) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 53332690018337) (lf 666607517547266056) (lf 53332690018337) (lf 53332690018337)) (lf 3293463))) (node (node (node (lf 106507) (lf 3211615) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 1035945573582946390) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724082885) (lf 1035947769519194202) (lf 114912724082885) (lf 114912724082885)) (node (lf 16712016103) (lf 8781505944386189901844) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161191059) (lf 112162266251271) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 1008923976355545174) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 134702523645972) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314385) (lf 8781505953182282924068) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10330573015638421454856) (lf 8456585227) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 135802102669479) (lf 1008906379203444790) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 1103489672254357546) (lf 122610245001371) (lf 122610245001371)) (node (lf 1941725) (lf 8560289163674697580624) (lf 1941725) (lf 1941725))) (node (node (lf 14966579355) (lf 8412724187497681911832) (lf 14966579355) (lf 14966579355)) (node (lf 11953868503918561476612) (lf 8486484175180238897236) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1013431976714698912) (lf 101164197281800) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3227941)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 100067639132214) (lf 1335331) (lf 1335331)) (node (lf 1695939) (lf 1080980466318524500) (lf 1695939) (lf 1695939)) (node (lf 13134550210374361710628) (lf 8191020978444014092300) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 647179) (lf 3391851) (lf 647179) (lf 647179)) (node (lf 12416508041) (lf 1080989266438127716) (lf 12416508041) (lf 12416508041)) (node (lf 6375989323) (lf 1080989262411546724) (lf 6375989323) (lf 6375989323)) (node (lf 16175177901) (lf 909828289865531414) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516071190661) (lf 981896874993221643) (lf 99516071190661) (lf 99516071190661)) (node (lf 7583703057) (lf 1035953270701211748) (lf 7583703057) (lf 7583703057)) (node (lf 1098999269653364932) (lf 1103509462121775126) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023603) (lf 936849889374634032) (lf 2023603) (lf 2023603))) (node (node (lf 10404368998033136959498) (lf 1008905282778824728) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136901614280857) (lf 8265096220299510841420) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690034719) (lf 134706147819630) (lf 53332690034719) (lf 53332690034719)) (lf 3383707))) (node (node (node (lf 2483200005) (lf 3244363) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 1008906383632629814) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027366537) (lf 9150593984532266614870) (lf 14027366537) (lf 14027366537)) (node (lf 15638257891) (lf 7453340366678639755276) (lf 15638257891) (lf 15638257891))) (node (node (lf 5435957261) (lf 3506547) (lf 5435957261) (lf 5435957261)) (node (lf 1044936279761125512) (lf 981884786405228598) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 62128917192781) (lf 1103466580228128776) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 882806692369694746) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 84023517546408279848181766) (lf 116556688949259) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148170915) (lf 8043699250522946633782) (lf 12148170915) (lf 12148170915)) (node (lf 14967038103) (lf 1103492970118201376) (lf 14967038103) (lf 14967038103)) (node (lf 8523800631) (lf 107764488273988) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832328853) (lf 819738703521300504) (lf 14832328853) (lf 14832328853)) (node (lf 8523341855) (lf 8855446073854818779212) (lf 8523341855) (lf 8523341855)) (node (lf 123710025162959) (lf 134705073340504) (lf 123710025162959) (lf 123710025162959)) (lf 3260687))) (node (node (node (lf 319495) (lf 3408215) (lf 319495) (lf 319495)) (node (lf 12148056197) (lf 963886880033259604) (lf 12148056197) (lf 12148056197)) (node (lf 113263389532354) (lf 8412724223781565628506) (lf 113263389532354) (lf 113263389532354)) (node (lf 1621357445551800420) (lf 8191075026037589147668) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 14027202705) (lf 3473791) (lf 14027202705) (lf 14027202705)) (node (lf 97318390243469) (lf 1117004869854494796) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 1103473177566429196) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792662138928) (lf 8191210140623480274976) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 18143619768341) (lf 1080987063388209163) (lf 18143619768341) (lf 18143619768341)) (node (lf 30239992635415) (lf 8486466144289054965814) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900407449987498008) (lf 1103475378334548006) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 141303956299961) (lf 1044957171689521246) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 2080595991) (lf 954846692342661144) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1080976069211586636) (lf 15235326147) (lf 15235326147)) (node (lf 1585320401457315872) (lf 7674521149379438624776) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162395))) (node (node (node (lf 1155085) (lf 3375457) (lf 1155085) (lf 1155085)) (node (lf 11745419427) (lf 117659287928918) (lf 11745419427) (lf 11745419427)) (node (lf 112713566560397) (lf 1117012562812010586) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 8191291198819703324692) (lf 16175145189) (lf 16175145189))) (node (node (lf 12013756563) (lf 117659824472071) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 1080981570393604182) (lf 4228243495) (lf 4228243495)) (node (lf 14698602707) (lf 1103496267847827476) (lf 14698602707) (lf 14698602707)) (node (lf 8892402629997261095088) (lf 828755801064947750) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 101715094462613) (lf 918828892184739864) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642742935) (lf 8486529194683838267446) (lf 105015642742935) (lf 105015642742935)) (node (lf 990912328639266970) (lf 134702523875376) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 1720444884563640382) (lf 1071984262045827160) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 8191210140627843104918) (lf 9150593950447406153752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14295802051) (lf 981901275455766612) (lf 14295802051) (lf 14295802051)) (node (lf 1153045214430625952) (lf 8560145008904202862600) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3227943)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 119858848432218) (lf 2886000675) (lf 2886000675)) (node (lf 1892559) (lf 1080980467258097748) (lf 1892559) (lf 1892559)) (node (lf 128108474179749) (lf 7453178237092054122508) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 81605370723245044590002182) (lf 3162479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879620745) (lf 1080990365949755494) (lf 11879620745) (lf 11879620745)) (node (lf 1712335) (lf 1080989263351119972) (lf 1712335) (lf 1712335)) (node (lf 1080994217999302828) (lf 1071957876451164182) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 14295408773) (lf 112157300195335) (lf 14295408773) (lf 14295408773)) (node (lf 16174686383) (lf 125356406194276) (lf 16174686383) (lf 16174686383)) (node (lf 1098999269653250196) (lf 134702523695130) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1108019663920054450) (lf 8781505959779352690736) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302683) (lf 1080962876816883736) (lf 1302683) (lf 1302683)) (node (lf 12819259547) (lf 9150539935839179931724) (lf 12819259547) (lf 12819259547)) (node (lf 69825498701903) (lf 1103509464806129726) (lf 69825498701903) (lf 69825498701903)) (lf 3260681))) (node (node (node (lf 10000343173) (lf 3490125) (lf 10000343173) (lf 10000343173)) (node (lf 1315106069256880132) (lf 1116992774689718326) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1663051) (lf 8855464093750886432854) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 8781559983183671934988) (lf 15638257831) (lf 15638257831))) (node (node (lf 3288604689) (lf 3424633) (lf 3288604689) (lf 3288604689)) (node (lf 1342097980609806346) (lf 100067638591542) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 12396716473473078771728) (lf 1103475376321282056) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131957436235982) (lf 8560027928508030550048) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 100615985504407) (lf 117654858416139) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282388627) (lf 918834387998048310) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1103509462792863776) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 936859785516154954) (lf 16712130791) (lf 16712130791))) (node (node (lf 14832377997) (lf 8486421091800106762264) (lf 14832377997) (lf 14832377997)) (node (lf 105015575691422) (lf 1026932872340865100) (lf 105015575691422) (lf 105015575691422)) (node (lf 1008928926708973774) (lf 1103512765488545886) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3195157))) (node (node (node (lf 1188959098322862084) (lf 3277145) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125906229502117) (lf 1035944474071318612) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679437) (lf 9150593986731289870426) (lf 1679437) (lf 1679437)) (node (lf 132506789404901) (lf 828753600833699860) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1812111379) (lf 1035911484024225803) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693907620) (lf 1008922876843917396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16174948497) (lf 134699570364428) (lf 16174948497) (lf 16174948497)) (node (lf 132507192107217) (lf 1071944679627096096) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 48930482233367) (lf 125351439925259) (lf 48930482233367) (lf 48930482233367)) (node (lf 11437512784544503578646) (lf 963870384271835190) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 1103489671985922086) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1153058410315284664) (lf 8191291221909447508030) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6375596055) (lf 8486466127796380549144) (lf 6375596055) (lf 6375596055)) (node (lf 14161633475) (lf 8412679184486756958292) (lf 14161633475) (lf 14161633475)) (node (lf 123710025212113) (lf 7010483398720960593928) (lf 123710025212113) (lf 123710025212113)) (lf 3293467))) (node (node (node (lf 1207006482650996746) (lf 3514795) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 15503581351) (lf 119858311020634) (lf 15503581351) (lf 15503581351)) (node (lf 130306155323533) (lf 9150612004428334268512) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712081641) (lf 828750302432985110) (lf 16712081641) (lf 16712081641))) (node (node (lf 1243006692703223812) (lf 125356405981195) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11879702695) (lf 1026940573888315482) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 1103512760522489876) (lf 14698569875) (lf 14698569875)) (node (lf 974947) (lf 909828290939273254) (lf 974947) (lf 974947))) (node (node (lf 88520954912905) (lf 1008900884732313624) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925142) (lf 1026920779055136822) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853197) (lf 1103496269726875696) (lf 14832853197) (lf 14832853197)) (lf 17249018081)) (node (node (lf 2214797329) (lf 8855464059666025971736) (lf 2214797329) (lf 2214797329)) (node (lf 125908377182403) (lf 8855446078252865290324) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 5682263784414951669772) (lf 7181492323) (lf 7181492323)) (lf 3162411))))))
set_option maxRecDepth 524288 in
private def p43275 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e2881c4611769435625690d4a2030c2436450ff8da612fa137c05704dd1ede21985f6813f1edc04f50fd81ae434287dc0d721f3128405650f7863e02b287ac0cf015943ce07f87c391461f0a878c6d1097943be34186fca1db035406581caa1d70c8405650e98606439e25680aca1cb0e341be5053a0a6027a81ac2f12069438e0b48204a1c3035c86f4835919620d286fc2fd0159437603882f70f63014c04f87b111921e6402f8007206d436e19280ac833301c40cc5055813e415409950d985fe02b286bc5cb097d435618690a2a1a70d6482250d1893e02b2867c4d301594336045848c80fb00a403e50cb813e1ec44648841097941be029906ea19312b436447bb8f76027a85cc0532171431e3b983b8a18b014c0ae8132a18717447d650c18f3a211285fc7b1013d42f624b90bb8aba065a85cc09f0f6223243cc805ea06f40dc137509fa13e027a459c8cd11661c2202dc05300b542de3ce880aa16b22b403150b382ba42c605c90af80a6018a856c4cf0bed016e016805aa157057405c82eb208942a631586c8a14f014c82050a580a600bc02e50a38c8e1b2282ec5d1097d4116029905d10e61fec1368011000e411282ec0530f421f3c82e5053a0a609ca850c5910409427e3db881b9146206a84ec7cb0fb520164398804a1370c0c364482d917220b284cc22705c1425e07488008f671ecc04f504b813e412c0ca4fad813e12fc7d687b0a12b0c0c37950938056014c05c805d0f7e03fa848c3f9049d423e3ce87a8a11b038c098508b89d616442b042bf80e60afa844c7cb0fc9421e423881f0f5d1eb640288730f59421645f8820a10721cc3c6508189d2153481447958f2a214283fcfdf0bad41f63958750a0f7234c432c8cd10c941e63e58802917f230445f47b98f72027a83bc85b10fe2362425c8cd109541d639a859b0ef141ce3288f9c88fb11f404648cf91a2233c81047bf8f7e232c3cd5071894602b2837c00700bd412625785c4900307c41b4814a85830b0404f904910011ffe46487fe8fef22e43fb479d91721e72836c055013e415409c50599002416418c47a791961e9a403c807063141ae7c48880a0c301cc02b821f20c20b043fa906991962002829d0530fed419e02b9060a0cb0124046506395461a9454f47b58f6a027a830c21f04dd417e3688a0714261ab4506505d80b60014098505b8f4e41664658808a0af1274056480d901a027a3e5c8b90f9541563e5905391721ed2406c7b70c7a04c23c7c78f10191f1e46487c6a083016c456c09f115a1e623eec8a30fb91fce82087f2a0a3075c098504f86160e02826c8c90fe51f6646587d8832f065c04f904b8fb2412646587b2a08f03a40a547cd8f9a228c3fc50458262016c821c7c7208323243cc503f8fc640f646587bea0771e3c3fd503991a6225e4668896a06f1fec04f878f0f7140d610f826c900f027c40388ad91921ec23c9c793115940ce395877720633e2c3a7488b895617223cbc797111618ba7c7c72b1f1d40be337864aa05b1c9420085890a2d08c611782310e3d40ae390866d0eb540a6286902790a21d4c3cac7951189407e80f88cea04b050c1c0502381061232810c72b0ef14076393901ca03f1e5c45d8752a03b0ccc1a5501b8156171a7fbc7210efa3fda80cc72b0ea5405e39083910d0a1d8280ac2290049404e10085450bad40462eb84e710f62134286500d8e4213bc806500f8e6e1de21cbc113072d40360908518902b234440a43978e420cd41cb834aa01719fc37950098baa401e42588cd10f140160fc9003822a0712800c4eb0ac13ffe39284ef0b16045428c4ffd8e4a0cd408d834a86bf04b41af48b5916a1c22426c8c110993fee07c80f70e3d1f4e3ca87d29ff32124431c8d110c53fde333875a9feb1c8433f875a8f231e4440b835e9fe7212442ac8d110a93fc61d383a906820b3236ec6dd0ee1183600f80210c193fbe2c680830422071a7f6c23506120b327f5c73d0a8a3fa609685269fcf0c141664fe58eea1b547f1c8cf11a2229a7f0c5d51fbf22fc460887a9fbb1c8c310876f0a2d3f6e39b83b306b93f66273850a9faf0e9c1d58fd5844e3f4e18382cc9fa314dc29780fa9f530f647d44bcb894a0f6422e4bc197823f44327865517953f465ea865117912f065e18bc10ca62ef23b1c77f0ec50006003800105d609bc7e7c3190fe623244034fcd814202942e24fcb9f8a1d827e4c4ab03e614dc2e0463d91461f3231bc6370c7a1c7a115c335069108a6114822b0e3d3f1e253845c9f8b1d042df4fc38de61bf47e0c3031f7f12bc0564fbd8b0a12227ddc7130e3214ea7dcc4a11f6f07a42e04fb58e7e1d827d9c5950bb121b6464886c9f6316142464faf8e421d8a7d6c8c910813eae18186c69f53129422a45e38bd617a43b845df8bc6177c3b845c38e4e096431445bf8b8602a42df4fa783d2179425085c49f4b127422a424f84c6093c0124fa38e62153c3a94fa18b1a1dc27cfc4450d1d3e763a886151f3722f4441c8cd11053e662c287709f2f11142b24f958c8e3df27c9c0ef01f207127c8c4c909ba02b27c7c7511f1b1ddc7c5c8bb1f1323444674f878e5e151c3a94f858e2a1c3c3bf83910ebd3e0e7c18bff0a7e30d27c1c5430a922f927c0c7310ea53dfe27984f500493df61168305050d3dee2c884eb0abd) (q (ReplayFast.packedGroup 6 0x48462ca8562a3eb01c403a84e509e247d2907c06d087948364628752a4171d4c07e807500e622f442588970a1a1c0c3488964a41321e443d884b117e14343808752a40f09441a7520584021772901c3e30c25480608f851ca3ff181c3028024a3fb12c42ea51fb8a92143428580fd07c6072c24681f923f312c42ee51f780ea01cc34750db863a436a8fac565129147ce1088209015947c6090834ea3df045428c51ed84b20d228f5c83d10d147a619a83a4a3cf1a5c47551e58612478e11382cca3c31a644b291db12b9477e03a806f23a947764ae869b11d5476e03a80732391476634e88eaa3af22fc44c51d5896e11a28e9d08b23a3219c8e7c8bf0ea5473625084e189c202b28e5c07500e61a4c4ae8965239317f434851c7824214628e2c4e90ac9470e03a849910fd470606380aca37f15fc2bb51bd88b211741e98fb08adb12ac0f1852f0ada08442e051bb83d2035487c51b9805e46de05d805ea36b02d4232803500f546ce2c381caa363128c36151af8d3a122a2fac0a501461b122f7c5f50ed217ba8b3c07922ce08128d6c1dd06b204c28d5c4f70af616c42b851a9816e00d48af5059843641628d3c1e5042946960f38214a347148c09c51a18dd20ca28cfc6410c8a1c7a8cec58b0ee1466e180832887b70f741ed871ea09701cc179904aa3331fc400b51978fe609ba846c359211a1f34136519586b2037481a87cd0261464e0028060a32313bc28b513385b244ca8c7c89310ce157a83cd0790589463610c805b0fe609b28c5c333069146262558428a30f124c43f518583e202b28c1c5e504294606014846722ff0174847d08f00f545f63d18847097d45ee0f9814aa2f302c4014805d22ef1e6c3d380788ddb1bc43768770a2eb02c4014805ca2e70bd43da517186a60efa8b7c3bf06760eaa87dc30103ea43ea8b6c1f522c145ae277902ca2d303a40a9512383e2448a8b3c7a70fc545962579136a2c70bac31686cf0d6d45861878fbea2bf119c03d515d8f32017a377c5d304091bae37786eb0ee1456e05180a1077d0b6e16d8770a2b3174c85791578f3e1f9c10250898b9e148c102908902653f3e175862d0d9e3f3c1375155803e09928a9c10b048e00928a8c5090201453e0fa905ca13b04cc84e819ca29b1f0c3c5514b87a210a28a4c02900f1451e3cc87d7032945162ad819ca28714848a0c62b085144fe1148264a27b00b402f513ba0761e8485751398e4e1c841cd5137861e1b1a89ac49f085144ce23f808ca26307c4823512f89b61bf2896c30f21cd44ae0188078a21f134437e505985d2416416250f1803e03cc1a58264a18b1e64857447d819611f285fc3d7004942ae821805ca13f0f5c1ea871ea127076c43f506180ba410c828505d861e0efa829c0bb05d200b410d82c51196200a81bc77d1f5d3f2e43e85d487070e0c0a648d180f2232c3d448cd82ba41421c1c74906f90dee1bd87170705232e3ce805e80c7014c03145a783c2169a464c057206d230602b90529173030c87848b7817a12ea45ac49320b922c606f9092915f1c847e548a583a24312451c1d1215501f6037807c913f0bc4830405f80a6017a030c05300c10176029805c832b01c40ca426d80ae09b20cec071033901e60378078889701d4225427180ae09c213ac05704e909ce02b82728273015409c413380aa04ca09ac055026904de02a813682630154098444980ea112203dc06f00f501fe037807e858b01cc16242c380e60b0a0cdc0710335226e390909e912b05ec8874893918222d2446c8c1111921664608858902f230440b48859182221241dc8cd10751e2645c878890bb22e442e47ef91721fba3e0c8b90f8121fe46490be8f0b23243c248339192227a413c8c91065209641388248fab209c3ea43cf90fe0f3a43ec87f10f921ae43f886a90b721fc42d485190fe214241fc87f107d2246457889a911f22bc447483d915e20f2443c8af110d2046468881090eb234444a481f903e2292439c81f112521c640f887490c3207c4304847903e211a418c81f10611e36439878c90bf21cc44847f190e61fc2198c8a3066120ae45188709053228c42f47e791461f9a3c3c8cb0f0d204e465882a8fdb232c3f64709916e1c22408c8b10e110f3e41483ce86632044198478d90260cc200bc78d002d1e2e3c580168f131e2400b47878f0e005a3c2c785002d40d602b9034a0a3038c02a9050a2531cfc815500d8b164032893c77d1fe91d8e39087629f6b1c847da46238e46188a1a6c72706990d3e393834e8eb71c843ad45198e4a1462310c7230c4118a639186288c4b1c8c31246278e46189a28fc7250a3d146e392851a8a2f1c9428b451d8e4a14721a5c72706950d46393835086931c9c1a4475d8e421d723b0c7210ec11d7e390875ea12f05dc84b4ff78e7e3fda115c72704554496338864aa2470c3c838512183ca05ec0a5511f83ca05cc823511d8f061dc288dc47f0bc5446634e82dea13f1d043ad508d83b2015c1ac908c9f7317947dc40638176018a2d3d09f20da04e42d387cf103a0ee284fc5a50b46427c1dc511783d2172288ac5c50b8e13dc2bb481d90e62072889c59b14d144163d287d791921f5a841c06f016a44123fdc01721061fea888c0210829443e0f2910d86da052a885c1e5015944260118414a20f04ec07d51058066) (ReplayFast.packedGroup 6 0x17ca1c4c38920394d3e0f392a8a69b16549a687030e021a2c81c8774a69b16549459342a6971cac3a753498ede071c0e2804501194cd63019334a68f20fc444526b8d4a17f4935868aa68b0ce4087834ea68716542af53418d4617fc345533f8d3a022c170533d87f2102c01251118032444299dcef71dfe1a2478448ab910a22aa99cc25105b9465e8cb805ea66f01b415d53358cc61882999c0fd0a1948b61f1922ca66301b40c7532f9f121dda996c709265721442855329888a3dea993c58d09114c963b782e0a647160c91553218bfa185298fc71b069d4c76222868aa63711142af53198a964c5e274850c86bf1cf41af531589ce15042865313888a1a42988c4f10aed4c3e46c887d0bb118d631a871e8f231e4446a530d8b2a1582985c02922fd4c263a0875ea60f224c46a53058eca4c0e11982350e3d4c063b2834125ff1c7c11a83aaa5fb219443c85d68f7301cc17487b8a5f70f54277866308294be606b84e28f0b015c10c8784a5ef038c82a52f588ae11742bf8952a5e701d424b887ea5e30bdc0f087b4a5df086411d52ed808a4b9a975c161026d4ba62e685aea5cf0324168808ca5cb1ccc3bb52e381a64a7223ac58508ea1dc2970c0d325bf07a405648cf919e22ea96ec4e90ac14b6e32a861b25b33e6c3a852bfa57e0e6c19a81e725b202ac1df52d983ce4aa41d581af03460d3c12b824725af106401252d589ee48628e3c58709de471a969c5fd0c314b467be82b4a59f118c2308e0ea59b475c34652cb8dae4b263c988c2a58f22f4425850ca58b213444c52bf83ce4afa961ce1502c237f2960d07b0ac14afe10a92bd8efe4ae295dc0d5018e384a95cc74125594ade3449058a56b00a4231807aa567012c09247ad80f21eb415f52b18c8e0a1a957c77f255b1a143ad52ab83ae038c0ca515180724542954c30701594a9e3cf805c8f7f14243df805ca54b03740718dfe8f7f1efc08052a388fe023434b84e2a54345f402e529f8f0e1e6a94ec1e70159415602a9054a537013c01252998e8e1c7a94bc2e904360b1282dd05b06314a560f580f102a54a4e3a1838b0ebd4a46346928f875e4a3615e83a4a51721ac46c886911221a9434586ff0ee90b6616c928981920232943c33b07494a162c6808b03954a0e93c859b2503212493fcf890ee949f642488550a49404629e9010a4f717ec30a527989ce14f4286525b89ce496a93ac53d24e7166c83a925f8bae21f446c525b8a7a41d4286884d11a9493e2c385f0a44b0e541a5520b8766403a8fac1af0be1479e089834aa3c309441a451dd82260e4c1a551d98e2a162c8e351cb8b061dc24b5c58b0a3125a62c1851692cf1df43ae495d8e5642024a9c4f70ae525263528776925f100c310491d875e41d2480c4010a3d237e4ae88df113a24048e589669203237c44e896b00ea01cc91248df9202254c2c388df129201c403a806f107e21ac8e2892f23ea40b428b925d1239257648089530b0e482c4b4893d8efe1c843b8490191be2524905896912d601c403a80732422219c434884d107a2244480892f09d247748ec895d127a1df4927493da41625a433c889b0eb624f4389853d0c420f8c28551dda39647844b391df1239476603a807112d6237c4a4921110d2224492d490180ea01c44b588df12924844434883d0b16497c4804e218a2e1c64310490180ea01bc28f83e3080211ac48e48df834e237c48048eb89e240b246fd20b12d2160439088eb0ee21dfc4a991d900e201bc0908113125e237c2a592731c41259618383be91d747748f389670b0225ac03a807311d61a744b2891d2446227441f9274a4ef16cc22b527580ea01bc23583e307d224bc938c4f10a2d479e2c09270a3b3160490589690e4247648f38966a3b3160490589690e4247643b892772481476693a807500de498449791d9123a11ac47583e90d36257293ac96b00ea01cc93a5277a41625a44b5807500e61dfc4a988eb011624748ef9275907221d491252738b0225ac03a807312ca49c44b39223113a20fc8ef891d011623aa938d20b12d21c848f3c77d23ce1dc2937c4af0d8d49b606584e2a4d7184c4428898a4d3022c17252678efa1dc292fc12112014936065808ca46f1d6c3898622a417499c9059237125e4934930894912d601c403a85890b0624744a98543242224f443484ef107a497a933d20b246e24bc03a806f0a3e14641f1840123ea2474932c869107a11aa931c5950bad49862be84f10a3148de92685490a9a254c91b88dea49b25ac92688bd2031497e03a806f0a3649761f1846aa49b49344ae889724b7476c4b252599096220c30987030a15495e1f4846aa4ab16942b3525389ce212c285525189e21472927d22512cd49369058901248e23aa925c25f069d492633a8620a48f097c922c335069d490e2bf808b2483069c0e4523f861a1b2291ec74906fd487e90f9222a477101c277851aa473101c28f5237a416083c03681910726240291ac0d30bda07a47e152338f021dc2918c06d032148be3c084db0bed48b6426850aa45713bc28c52298e92050c1bf520b92d61cac4808121022624bc46f854d2415489e3938770a05314fc814522592ca488e352868ea443160490c521f90ea20e290ec8790ba9486e3a481430a7548660d38572a42f3f7c3a95215880e3f72909c58b0a2d))) (q (ReplayFast.packedGroup 6 0x100c313547d8cca188aa3dc6a5206540a63979028a8f3134c202848ca8ef235c83a5475965a41d457a5473a4461a94a38c89111ae1ddaa37cf8b1f0151b6208946b84c2189aa34c8bf20f9519e35392e4a8cb078c05654638cee188aa30c8bd2695475e8eb935ea8bf19e4a2ec2550c51516e3958f9ca8b322f43a75457a3ae488aa2ac6770c51514e18486f4a8a301b40c4544b8a86271a887d44b221d5116a2285cd0ba634f2a27cb230d5a2cc2a26c3090d89512e37c9449861219a436454478a9214f457c54459a7617446db54438a92152c4d05383817a4e0a3d6c2ed0f59459e0599166a2a7095c8a9508983aa4222825c1d92095456605e9158a1e303a4878544189524bd29b1c65126c54f1e39993c6906f0f3441b52f180ae4bc2871c0b921c54a0e39a9282a5d3124c974519583ba4652846c2f7211950fe24a88b8a80f1cbca03543d81a6469aa1dc03300f51e1e02b8786a69b1a949a6537d83b64df29aec72526b9468e0ef91a2a547032c951524f841e493a977c02d25dd457e05b915ea5c70c04971525589d64952897c781225d443e34a910ea30302dc8c048b5818222d2458c163116122be3b188aea85f1604a1748fd8afa23f2224c49108914fd60f793f4a7bb00c49ee50cd8b1a43329b9c1e526e550e6327927aa5630c3495852d58b024b52899c0cb226501f6058807ca6131dfc984438982260e22a1bd4272866023290cc45908ae0f7c90c543585520abc37b543380360074a18c2cd0156115aa17c1a70ae950b63b7942b834e50a62b9871d0755509e05180a5059a008c22b5425895e0c240565423896e175249fc075127e3dec4a5541f8f2a3e1a47ec1a727f923ee19d837c91e30e647d745678ace508c47845678ace509447f807500de11a441c88752851159ea1288ff0ace509c483807500de508c47884b711fa23ec41e846b07c60fa4a0f88f4a8471a7447248fb91ae508ca1389070da212c42b3876f0ece17b42c785b1121623e439a87748acf509c483942300ea01bc03988fb0ace23c4a158869107a11a43688891285d50ae47d942d11fa50ac47a876f0ece01c403a85650ac613942c78969085617b22b3d42d11fa23eca1588f50ede1d9c03880750d3240b426788ff120a13942f691db0b1e22744358566a85701c403a91c510d22244a15807100ea47144348891107a509c483942300de01cc23486d1285f3e7c482542d91f601c403a942d10d24844485542da84e241c41e889123be50ae478869911fe50a68ed8904a847508c48394278d2e2392a11c07500e62414a1192231215508ea118905112e22a436b86a51215508ea1188ff284b1a6c47254238c9a1d9c327865511be242439f875aa843145c38a875aa83f13c44b4541d91521b5aa0dd1d70ea550660ae93aaa82f1b6c9648754a82b0cd41d3541382a245a40c854118952503e18486c2a81b12bc0fa85c48df7087c37d540b8caa194c647540987d24b4aa03c53f09ce14a2a02c5830a311ce639c872f0e6a32a24e1c9ff13860fa44e954038e9214dc1c054018a5e222a8b0c0c522c14ffe10c82f704d94ff62788572a7f71c7c84f93f98c160092818c72b20621dd2224c3cd08c211229fbc20f23e616dc0a64fe7845a3f9a1f8c03b0c220fc29fac4a70ade17129f9c0f110014fc62c393ef8f024ee29c2c01d07a64de419993848d83089414346bf8d7e02ac3604fad8da63eb29f6c7ed0fe94fae2a085450a8e30029b1c72d0bf64d8c3a853e9a7621d429f3c4e90a154f96272850aa03f407c3ba4805857e20143dc482390fa208a9f1c6d106314f860ee93aaa7bf15fc244520d8a4a216c90653cf83a202e49e7478780e6087c3c353dd816601ea9edc74907094f662c5922aa7af04049eac7c10fb54f4e38c851ca7a30d6445153cf82ba455e8ab805ca79b1e6402e53cb8c0618829e4c21904d94f1e353862ea78b1a9c1d992e4a7871cbc3a953c1843e23229dfc62d270d419e1789066a77b233c83e53bb8fda20229dcc6970ee14ede1d793b5834e4e229d9d15700b54ec640888baa75f180c31153ad8e4e3e829d5c2f721a54ea637586ed05714e9e3958774a19b1a7486653a584324e3297bc1d725ed4e8e43e85d6830f07e40c353a18d2618829cfc5fb0c254e7602d879904d621fa85bd0b706314e6e1d78384a7331a143b04dd39bde057c6e94e4d82ae374a721ce4d02ba058c7214e4d9c9a056473f4dd79bae055c6e6527fa4fe21da9cbc7791f973f2c46c53958b02069c0e2539382ba058c72353918b021dc29c7c85510ed4e3617588c8a7171c6438e8236a7130cec1d3538784320be41375385a42604929c1c4bb1197232c42248378922118422483ef105a20da9c0c0a501461b229bfc3d308a91eb69bf8195000a00443d6537f8fbe1f7440287ab057e001c03c537d8aba0672863c1e105f6431a3d6c2e90f594dee0eb80e302714de627c937787c21c7a9bac3d3009a00929b9c17302994dc62b78fa88df70bc413a46f78dee1d9c37d536f81ea14cc0a9536d83ba04e244fc689113d4da69b4871ea6d73e442f6536989520f8422b5367a3e64d429b2c89110d126be4d7865113594d8e45e88830c254d862fe85ff17794d7e396874ea6bb13bc9adc7490e3d44d689a843ca6b31d0c9abc38f0ebd4d562fe8612a6a71d2429d53518b0e) (q (ReplayFast.packedGroup 6 0x122aae7c2fd0599573612d8624a4931a4c92455cb87a6115aae4c6a5274d571e39183410c0e1c7aae2c4ef2425570e222934ca84319e4a1055c18b2248747bd55bfab361d4a948c5ff0d5a4a4497255bd8b36150c7e593a6ab77162cacb55b98e8e0a0430186650c95569e35284451f3e569c34582bd075e1c0c1d495b783263e5aa58c621296218a2adad2cb20f956ce1d79592ab631a9c32986d4a51b0cec94655af814e07d47f854db8d32536aad6c7230d323e82ad5c4eb0b4a4a2c2af55a983261592ac9c74306760e941d38fe7033e068cac955a78d4a1a2c37f8776a9d753ac05655a58cde3ed2ad1c0fd03f20712ad0c7730db111a641f8468a9a31604a1594310d325342acfc3d308b5567642c8866ab371cac3988b8cab3309247bf5597822a147a48ecf891239565634a9266aa0b1654a825593870a23ec1c8814cab230ecc83a558f836a0ea2ac6c7470c161c7aac5c5a50b2a30daac4c72b161a2c044cd95878b2a0804abf4fd387563f4c1d355858b165432ab9d5731795560e19d935cab031694617557fa0fe1d4aabecf9b0e9d55ee30382490c4555e634986030cbe1882abbc7450e3d55d619d83bb074955ce47e85f2aae312a437b556f8b2a219c46a9211299b5334810556d8d5a54e481c92e4aad71c8419d87430e3d55a61df83a4aacf40e49d352d9a5b24d528ebd5390ca2475aab2d53920725562995d35511134cac444556389ce30aa811c58d2045528e45e884b294554fe3ba953f0ba955863c0955f8b0e17b2aaec193057a0eaaaadca1f144252dc2ca94df10d62c9446c95598d5a1ccc3ba555787d24962a98c2812a6117ce2f98bcaaaab218ca5b5551857a5542aa9c4a90de555062c29540aaa3064caa7c32b07553b8e2ca8ee2a85b1a8437b45f38be61a5c34a942caa9b0af48e45527aa4e2222aa5c3bd255155262cd8774a85b1dbca18942ca8ef1dbc3b3953ca0e717ec3969072a8530c9c37e510f8a922c322f9d51728525344a8b857f221e10fc2f995170afe2b945758ae115be069c96a942b0ae62b6c15e871d23920e9c44883af28ed425684a86fcaa8f19dc37e509ba1361bf22f9d4292a2e17cca68c57f2a46113c0d3942b0ae61c6438e8fd7074e189c23b8411038e53ac9a754b18e363f5a2f9d5170afe17cc887c7812a6917ce2f995170afe50a48879267154d443e2f995170afe10fc88781a725aa50ac9338573057a1c748e483a711220ebc46b8b1315f241d4599510fa4ce2c722f9d517089e50a4aa394b10afe13542f98781285647cc17e910ea96328b450b94d114424b541d988bb29622872aa3c33b0afe548c0d3942b074e0c1c1de82cd015a006ca75c083038e53ac0e455458efa4d1aaa1c6670eb9550626a85ec8fab1f540b550f7864e43daa68ca1729a22882805c4d120154d1e3a18681071e1d7230cc46b268e1862a9fc4b10d421bcaa8fc72d2a3d50ae2c0942aa6ef0f7c9bb553d89b617b2a9dc53f0a9230baa9cc5ff0d5a1a2aa4ac4db0de550ce0fc85f2a86350c4a1994371fce48640d392d5038e02ac0548453004a15cc0e48ff104661c540929373292954de3878770aa6b069ca99c7710e1e15caa98c74711f554be1078124a93b13942865431803e0084a185429a93a50a2a96c32305bd54ae1919510aa53184c7cd934aaa4f21442895461a4b25182a92c6030cbe188aa91c4ff035a15caa90c49d08ad547e3288750aa3b0c8c37e551b98fe14f4620551987d23f62a6cd4d91659545e1ec9515894a115aa89c71d074d50a62c081a70ae650a438784ff07be0b243b884570f0202940548025010a07240e38111042952762bf949d2855544612a82deaa1f0cec1de83a4aa1b3dfc28b851907a60434012550b88ba1274246550981520efa7efc5d71fbe1d3aa83c6a50b4a40c2a82c59b1849540e39591ceaa0322644429354a43b219490e54ff8042007409254fd89d253ee045854923f61d52a7cc403219953de27c8024a93b52745e5541b8bfa506c34854f586460b92a79cb2f29aa2c4aa78c73707661ddaa77c207015953b63c085eca9d7083409251fb8b1a22f4462884b10fa47eaa74c0d5038d539e1f190cca9cb134486653e98bfe1cb49f454e390a22222a70c72d28364d02a6fc72b0a924744a5b5469a8d22352a6ec65326bd536e2019334a9b30ecc55f54d787c64cd2a6acb07269a2ccaa69c8bd0ea94b16962850ca9a315247c054cfa6f21172a66c3af2997064c1d353cb8cc24f2aa64c193075e224c19583a6a98f225ca62c8a90da9530e39986a70ee952fea5f8c16a9830ef41bf42cf85720b3c15b54bf8d4e303aa5ec6a50d5a320aa5dc6a50d5a30425edc5950b362f6aa5cc6a50d5a2c8aa5bc4e9268552d60128343296713ec38f4ff989d23fe48e254b19f1241d27fccff90a1552be2d28c30a95b1a0c37b54ab9f12482aa54c0c32195499e39092668be71e042f954a790c64712814c4e7205152968138512a947152428954a1844e012c0125413a826063aa4fc25300495276045857f089e11440d382c92486071c2b980ef0e3a0e9c01292e300960b92a4dc0a7042952662ee94979fbe1d52a4ac3bf03020e02a49c6a3182952464678752a91f166c2eb548d91aa522e42c8524a9134d2c3a794878e5e2beaa42c851118a4d2aa41c4cf0bd952067c49466a8ff) (ReplayFast.packedGroup 6 0xebc1a780fd02264824a5195c12caa2ab44c3925b040229ccb1385d6acab595452a898b2cbb12dc90256558e561a947c6cf8d0ea5528e19a834f01fa152434c965d0c4e19341f194a30ea951fe34c947ea3a71cbc8e955c18d2619d4b0355bda5f2035c0558328ab5b19e444d55a781ea053aaadc0d5042a555605484e2a9bb0ebc15e91e8882310443a6955b21225554208874d2ab64244a6e8a7929ba2a44a6e8a8b29ba508452d94dd08221d34aad8335151a47743958a4912fe15348e7886711322354ad354dd88221d34aad909129ba5556ad684110e9a1e0aa6ec4110e9a556ca1094dd155229fcb2d8a60a9bb10443a6955b21225084208955515022a143528a590a92291c25b94dd2b7a29f42108a68aaab5084208874d2ab65554ae08a66ac4703f484055c1955a570452a55db81fa0e1c1a555c18a92111425b95c12bb5584e19a91dcabb71524a708a772ab310845515555acb6298cb2a934c882310445539623144d10462088a832c46287aa9fc87911a654fa208c411151e588c510521da43a157a208d555080656b420886992ab2556c8488782aab319e4aed8620aaab5554557962314595556aaa955b2ab22aac848c67521215566aaa934d088a294aaaad4212c46286caaa87172c22449c51455558cf2555429e961114521df444d8a1caaab1654aaa961307c6234caac9611144a55e45145623866a5992848c33504c6576c3499623249242443115667894e1162b32c39523d942460d19090acc7096431256618d4a56d2b2fc1b5069d597619a86992c0e068c13195db0c42188c1fe824eacb716543958549239e219c46a930d204259660c983af2829595e1f18482acab1114521561389d2212c432850b0a1a4c341f180fd0326584a131c11d04c60d3ab29c3950eb95946092960eac9f219c42693e6aa7f1cd42cd953eac9b166ca61563d834e1604b1e564bac1e01240e455f389d616447f554b1834e4c3c2c0942129a252c4afb833b0e8655ac7e9960709fe006c3b396352be6583c0c0875cac931a94a785647871e1d82b22c4452681590e4b280a103ce4d224b2c3ab12ca0e9ab20c01b003e57cab1fc40b0c4958f638e84ff1fa6006caf9563b8e2a15dab1cc6a3190958de33d930eac5f19eca58c699080652c2afec2fd07494c3e5158a212842556c0d395fd2c5e160439194d10b1e1e0c3b8963503f228b45138a19145212dc98795c8ac6b56bc0e39349014602947f8916f286e4452b19c6a50e6e1dd2b18c3bf1fe1571e27b87492b8d58be0d39622ac5b129c22b562b8e3a58a6a8b8576a9a3069c2c094d10ae9589e2c792d4ac4b0af4346555baab6287aa6ed5b125925372aadd55b14554536197832d229a03faaadd5fd284228845138a1b0a92556c38d8a2d2aaa0f8c9249624aaab4f9c50c8849088a5552aadd4212bfa286caad96259452584651695c31431556e34986752c0e064cb088867109a4f9c5168a1907c61114abc955aac4719d4349960729620d041a1933cac430e34812561f8cfa1892b0ec21b0f12200c15f561b8ece18a2b0cc6030c49553e15e954eaa4b1a4ca9256178d2618a2b0ac731204f409c9f34fe19fc21d4ab09d5f71fae3f4c313801b0ede583ab08d30d238a2b642228b2cac1f07140e480c7011958360a193daac1713a47cb5609896e1a9436a5607abee3f5c31152998e46180c94c54df888a537ab02c58f2ab14c36274930cac07096c314560187fa189a966d2cd0ea157fe398872d169157f634c95fd2bee24baafec699034e1044aed892f8cfa24ba208c58d0d32007404384112a1557ee601854f13ad57e63528f8eabb7181c30295daabef1c6c3038fd2abeb576438f55f3824a57b2af8c72d164d57be25385c6abcf3dac76e85d11ee5578eaec83a4abc308dc16580acaba71cac398872d170d56ae0d18fd6a843101ca10558984b20d3aa79c5ff0d461a32a3ac7310e5e2ad2a10c58b24e251d42c585170e3219e4a1087670c415356a6a8b090b222beaa6ac59b0b2a2bb2a3ac58b232251d2a44c4452b5551d6af281150242578caf394f32a0e047c086858b0e461e0c3b894d506820094a3a8a290ca6106cac45475a9e6541ca3a9489075e22f4461888f145257bcaf081931fe2028c05395d2abdf0094af7841b144957be38087032bdd535633e94d5242557be9e3862f0d462cb2a6ac71929aa18940c98fd6aa0f57c44cb854715dd51d6a799507291222f445d88651f1251d4af4947b16122b649948afaabd32bdc83a8b30a9ab579427295e302420454af395ef29aa57a4af8c54f0a86264aaf4d5e72bca0484af184e52bde535438c95e92b321892af7cafd15de2b345878b15162257bc22285a5251557be57e8acd1f2e2c3aac4d589164d57b6ae883a72bd7079c0e254d5965e2cac5838ad7088a5352accc25b2b3153ce5958b0715ae1114a7955e98c9a5784a6955e78b161a64af2867d0c4218a438d86051fae06d4a8555e58b16147aa83cafd15de2c3c58a8b132a0e2c42af1c58b0d2619d471055e190ca289c50c8f97143d577eaec83a6abbb26242a28a74abb757640128f5f83463f4a76bc0a50b813b4e7698f5f0ba63b5a769c5cf0b9a3b4a7b0ced51eba17447b055d986820d0c01255d7841a072c0628188abab08540e355d3842a4d22ae8c1c50392031c10a550baa16)))) (q (q (ReplayFast.packedGroup 6 0x48745544857abd22f5a333c39722261654b40885712f626144c384eb088a1df49a1956510d6260c46c873f0cce482c3ae838b12e9215e2ca82012a8629c427588570a8a3fac2eb96751475550e1008595088a5594b41920b2d0e29cc5198a6f0efa1d0c1c59542ad0f151497e8f7aad07234c4328f7b14e63fdc5375681872e25dc2ca8201148a13ac42b85451fd6175c5179675acea21da889ca551316080453b85910a8a175c43c8aa910ca4ca2809d5b3202e444c809567b840259e62a585d6acb3144ca04965381fa584611c834ea227216c5405013872e0cd4ad99017150a444c8098a350e86564c1c583bd06920d2c085814d07020a3c3ae877d1501404e90588d914d221f4809897cabd31df4340965290b71d0489348578e6a165442b885b10ca236484596590ef156ce28a95b32bd2584451355e9a02e287cad9d67f123948769568a66923b0e5c28a9017243a59e42ca95b3149e29c44c284b7123a59eaad9c5950d4a4d342228977148a08042a2873524fd48765428a55155229dc90e898aa55b152c7fc491d8a8a17540c98877123a505290ec4b709d611142c885452439145620885152d02288a28ac5152d021634aca8a288a2b5a0451392ad2d0e1654b40858d0a2a1d0439085fd0d4a5a2c27495e92b6659044328897261a1a340c982bd2d120eac50b832b0e6e22cab20c8a911a61b5c1e0877aabd31a942fe85952c8225cc50b82010a960cec2eb95e910f2064cb41568ba2d6286ab44c74106760e448128fe707555a1eb409685a02e287ab20c4e90a06165439b963311a62194459930d0656064cb20568390ca4b72b40c5152cff1d041ca9398abd33de41d592ff01fa0af427292c5a58a3bd2956d2ad2bd159f61cc9398abd328b428a83352baa262c8068a670a9608041ca834b035e3b32ad9c64d2a9f0e643b045158a2a064c2c69595202e553c1cb95b314520e5caf48a1f2cf62872ad9d2ad2a9f14540c9858d2b2a405caa795e92b6629cc5408987211608042a292fcab6757a4b3c967b14e21a94ad988d310ca4c342b08a5709ca40b2ad9d20b0ef656cc519567b8e6a422c43588d9241641d43ba83af0d4a564c51d5679abd225f45348a7f04021514b3bc7350d4a49fe93f85d6aceb2474ac956518b2a166c614554f8a2a064c80b947194ee2a144c585452116164410092fc8a2b51c428a83972ca151c680b85152a9e51c2af4c5952225553e1cb858d2b2a1c84a6a954f06761d0c1c895932c560ebcadd8a2707c61d84326935511023e24af486a50ef5553e1cb94d50b1a5654aa78a26ab831cd439b8ab4aa9f17f450f8a171452287439b920b0d4a13ac46988971166553c77a54718a2a4ab61cb8a2c9fe30cd45114515a02e145438e8717066a0d0c7f849d98b2a166c4ec4ff18b1a3de42c6902d024a007404384052a161d9c9564f79838a574405381e71fe114562c685151fae570481696409ecf51c477ac5fd0d1914567e9801f0e2a0eac7f38515015225940a6838f070114562c695ed202e3f4c011801f0a021c54893851502420eac11a8fe71fae1044a26902f1446289c89386850b7e535451694b91ece3bd43088f78ac5352e4a13c6a3164d4bfe97f8fd2a02f16040d39017284e13dcb145427834e51e438e84f10756509c1cb94312b5e57d625585c6a86316040d394310ae951e62c081a7244215dcad795eea84f16040d383ab1fae5904a13822b2b5e0e2c4b25017a8f257d43a19016abeb069c2c094792ce257d496a84f70b7a46fc4b284512bb159c60888087039157d6a3c85810e4257d493381a72cea1c5438c871d07560e9c4b28fe7060e02a4362902f2c5d58f6516925b143957d62c081a72b8e1c7438b871b237e114423c95f502220722ae3c581034e259410395af2ce151e60d3872128f20cec3a18fd307563f5c981963d071608aaa3cc581034e1c84b3b87672b8e58f481691bf244259d4b2084512b5e1d0438d83432ba257d4a10804528f20852b3bc5810e421dc4b3992b92cea58f6278963caceb069c8df9221089e56bc2e356738b02069c19a941512ca56bc0f396718aea11e40e3522582424892ae3c335034e571ab37c17702f60712b36c4012b755906b208fd2acd7006c00f8124a19f129c2e044c38986433ab34d1c52cab4d9434556518822288a988c58b034e4c42aa6c1a72bd93fe622283e927ce3fe44278193112255341d556378b22175ab15cfd30756007cb15563590c62202b17c3db085158ae01185012605581e2738a68abef0fa499555d5866a571e7eb95c1872a08aaa68c53b09561712a58c3e32491528e00d801f2ca150860e281c7261f01140924411a61e50842088a1aa8ff49348dd81c6a61f4c3c2088a20a61f4c3c51384118822069cafb83351fae51fc2088335034e57047eb834f02260eac7e985810e46581c3c18771284e56bcb1a8965042a571ca1bc0a50b8d509e2c08575243250dca1380a92ba94c3e20881a729464c3cb1794a30822069c2c0942129a256bca58962b12c952c6b1b94b0a947595419a8411034e3f5c1a780fd282a0eac18383af1fa6528cb038aaf24b629d496a95c72b5e0efab03d415066a0eac1838fd704560e2c1df86790142079c9a49606acab10440d383351fae57dca3f5627955e496c53a54a38822069cafb874d0a924c3c19a94151fae) (q (ReplayFast.packedGroup 6 0x1d149fd50cb8e5621443a950059ffe2b92520c4e910a322f445d88651f1253342b047df857a225c77a45f38182432a073d69f1482039c2a1854f0a92287450d8fff12e5039e5208a270be65a7c52080e70fbe3ffc4b98201145a1cac2ca957e8fbf17ccb4f8a4110a21cac2ca8a1b0f1a0ebc1d3819323a11e36395949081cf17ccb4f8a412b460d4c2fe855b29aa28b43958a1d200a13ac91290750326234c46a8fd31166216410b80e70a4e1e343ef92aaab4717ccb4f8a411fd6568a802c3af074e064c8e94feb8b16287450b859109d63e048e988bb118a064c42a887d1fd6175c8028972ab4717cc2ad969f1482214450d88e391c60ecc50b5503a0ea540c46a52738ea622f445d88971f124724810843f0b1e15d22f9ca410be649ccad184ef0e921c9497f81a7143d568e93985f31482287ca75cf5f034e13dc96a8581074e3f4c2bb85bd0b760eec00d802329d6115a939ca412d465a945208a1f2d3e29040d38581074e0ebc50e8a1b0a8649ccad1963c8be729042f98a1f2d1f069cb4792d48be72904b518a41143e14540d3858128f20e9c1d589650e1e56bc0f385752862071c2f9847922395a964288a412d4751c450f569f94825a6e28a8a2aad1f16f44b2547189e251e2520d683255a2144a388a40a3a7150c8e9568d9efe1462b41c121069e162c7af8257048e561c7bf83f70a3958d61f195baab0f091c12b8024a8e31524a37965b14fe1524395958728e2561c2a4946f2cb6194453e95bf870e106c1a491530695561e2a4946f2cb623a44738a3507663e048ee88bb118a231c4be8f8910fa2094100920b29e20f242ee85a10b3e5a12aacc41b004951be39581a7074e3f5c1d7834f01fa1d4c45e88bb10963e24286969b2041506e7eb81af0695290652092ad10a2506c1c4946f0a9e25e2a38d67504725a82a37c3890e562964ac38978a837506c2a791dd12f1506e52c85951f3728c4a37920a94834ab44288a61034e3f5c1a7811304560eac15e872b148256bc1c38964948316040d392d50aea58d421f941a90a34ab4adf8a2d14ce21445548a6707121524b51819328e25a8411c95591f35214655488510326152454284e923a629dc52087311f0222f4425850d01fa0d3c11c96752ab31944aac48518a923f5c1a780fd150a13a4286968d258a214432686a1118a1d4c394968f2ba556fe51692ad14ce1524adf9627834e5a8aadfc1a707560af41d38581255a2594ad781e7244215d40e284e5087e03f4286884f10a2224446291c92b7d4ab62088515153214549568a2aa2ab16040d3871d06760d0ca3c92210aee16f4b1880a322aa4874a8b56218e925882956c515255a2a3aa5ec4f90c1255da98cc3e92a4e5022956d683066a1454b4f8389155e2a9c4c4854b0402589c5418595255a175c52988790b1a212c4329319297a4c32b13c389066a1c9c28a81a70b0250541d58fd71fa63de41d7822b046a03f41b5871f09ee589ab51cfd72d430e1c115569f866a5a0c28a969f155e2a0c51f85950766482c83d88d30326212c7eb834f01fa044c98c8988a0f71654986907b201d5a7e19a81a7282a3f5c4b283af069e56bc07e92d52c4d5a76352963320721a32b4dc58f09ca4882543c411150d5a66208851515315a5e07e9278ad2b421c25d5693a3ba27a2471c549143e289c47288e3142e13a42fe87311f0222f446288c7109622cc43e882527ce1434196832f07d20f9c1f687890f1621143e180ff04020f242eb85dd0b2e164c06184bd062a1ed2b48c3e30909538e1f4940929c64f9a8e8d1d125b95a3e19a872725fe0eac38c8fe70c954b1619a8fd707560d3c15e80fd25895a362a48335069e03f49638754ad1716340da8484ad13193c2108aa0ad0f047412b834eaa03540477a4f9b9f361d52402c2e910095a1606186d105de201ab41c51514c94ec69d88f80ad030c9c26f86f6aceb1d3c7cdcf9b264159c62a6853f13b5594e32a874f117a58e6441884b2642594c28656358a9e512aaf4c6951f41575642a88ba951b58d496945158a2a10445468a86a65f4cbc4535343875e4892546ca8d0a2a2a2a415c09f105616aa546ca8d0a2a2882546d67f1519489639a84eb0b4a4b043bc501791a6212c98a4a8d8a2a2a345104f5f803e3d7a546c335244a2a3419a8397202e145453c8a492686296aad9cbdd2a86300a546c335244a1634aca90170a2a56ccaea8193152229e452d8a3714d62a3435294f109d2169496055b38b1a0cd41cb87210e86564c1c583bd077658ac1a4834b0346012c0da814d07020894012828f213e1d743b384c30919550e2d2920aa97b03f40c98f78a68729ac4bf85411ff1497e19a8a20a43b16040d384512ce257628aac2152841444ea5e96391915404e276832f1165403692f8778923b012c8aa48578a7a54623bdc58d2b29199e77a90390ef5145620890170a2a199c42b8a7b1536292c54a95c310b62a5a42bc6670822288c20890170cce29ec28a8397123a2a6c5258a952a862602333c5152b66199c42b8a19145a16545138a29088a55947fb8a24942741d41e185d690af5a14333d5b30a2a0e5c8098667201a215c2ca8a1322264874222956513063fdc4c3521d90b62832889c3352226216c5525113a55a216c5314a1390b6294242bc6670e820e5c42b911310b6284a889d00d066a) (ReplayFast.packedGroup 6 0x11440a9921d2bb20e6ca108027010e179c2f28e3308ea3d2474d8ebb1e6e457c882d105255554be19d833506861c740738587034e48842bb85b50b6658c422b80a3003a4d24a97960eab27039ca18c717255d48b619a8a1a81c303849169431154e038491694312b26039ca808a831ff2294aac9c0e1245a50c453255018b624b52a18c0e70b0e24f43bf87411fea1a7a916c0e1286248b2a62c2bd2a014b1644194c4a45b48b4553525f89d2161c0c98561238a163c21f85ef03621212916c0e7245a299492f92c5145551fe2f785f70b6e1d9c3b294cf1f794b162fe8f5f01ce161c3938a83155e2aac27486a5258a064c2679669087e528c3a4838706960d240da947f2b0d528e0c98a3f0e6e0ecca788f6711a60af443283a50ac2199c2c785eea8ff427c2424235874e3f4c1d58367046a5782a18d2bd01cd29a607383952611199e1078211035e4afc1a540e181c229a453286671506294c7fc8aa68ccf069c90c896501ce199c3c096272687039c2c381a71fa6006c1d383ab060e528ca18820f28fe17da5eac3870691199e55381a7075648644b28fe7057a3f4c11a8023074e0ebc53280e70b0e4d0ca18858f0b66115c2bb84e50e2a2abc5ea8666a6870eac7f38fd3046a0e9c7eb872706920dac97f84e5155e4b145eac6a10d5a1a946528bd50c961934afb521981ce161c05485b5243250ba7c2c3872c8529a65348193034e4d0c7c28a7f14c22cb453884e90b4a1584433884d27ce0fa450c534394d2069c7c28a1f2686564c52b534394d2064caca93432b273fe450c5343ac0e4d0cac956078b4a13ac2b0886b11b2482c518559594ce3fe452a4f8581ce161c49e869f0cfe0e543b14a6981ce161c49e8fd7074e3f4c1d59643046a55ac7c294a307160d22070c0e114d154d60cf95aea8671cd4a66877494d32a9c0738a69245b1e0434a93ad1455449634a80e70f0248b2534caaf224a2a0c55586a514ea1cd45345125955e039c0d383a71fa60eac1d782bd1fce0c1c11a95c7015216d41de86c5244250bc38a843f2ada472444888d725821ddc352912519494b0639a873716b948b62c381a72a6a0e9c1d58fef0b6616d4954502b906a210a473c73f2055038607088e701ce2984a198a610ab61c84b15819301ce2aa49169593075e489453848e781ce038447392c128671d0c916c4e90ab61dfc2c384cf29060cc42c781e912ca17240c981b1094e1584242922d10cd4b0607380e111ce13a42ad87212c56067c3bf8587099e520c198875b0b9206c432684a72d224caa815c77f2055239e07385872b2a298c473872914ce1a9452b8a698b4a1e2c3ba819311a61f7c1d548e9857a3bd2473c55b0e4258ac0c98a670d4a295c3c5c7350b4a13ac960877486631dfc8564223814a1722070c0e70b0e5654a19960706a6564c1d783bb077a571c53f85fd11ce23a45428a6915021a9439a84e70eee234c42588971166142c2868ef507da0f9c070822306621e2ab03c0e70b0e24f4a169433146a581c073877f0b0e2a145348a1f072e25f4ad1858f290550ce0738587127a50ccac983bb077a2964ae3c0e7034e3fbc056844f0b6650baa19ca59285b3d7c0738587034e59ccae3896504125082999c58f28653fc60d88488950f13a42758be6882327bc2a38c2e81cf039c2088a869517150cb1e48e38e4e3f5c97f834f09ca4cca208c0e708223fc407384111446238c09093d91515238e54588e301ce104492f942ca55b153c4e6525f834e13dcb4792ad1fa60eac3a4872726052a2e073841114462a2c92f563d8a9e277292fc8e301ce104492f942d944629ec52e965b1535497e20880e7285a288a545ca8b11c6039c2088121069e3f5c0c9925eab670ecc9125479aa7651c62a18bdea85b238c073841114da150c52e946f1535497e53d91d314d9455609093d891c75a64073c8e324be039a7f5c6832859238e07388e306860d0438e858b0a32145c08f8f7987ee0092471c0e71fd63de447194709ef30cd47bc91549fd7039c19a833b28e251e4ad98a1f143a150c7f555b3a8f251c407388e386760cd450d88e3145951e6073871d28f13de67ff858b06760d0c1a0871d11fa069c2bb85bd1ef258c408f80a3004a0854228808d038d51c607383352d354fe63a2871f0c1318249fc45158a7e30e2073c51501ce28829cdc8551f1213ac2d285270ef2049c9cd4a8b8e4a13c40d3947125fe1d24b474515ad06039c28a8a8aa9d7069c1d3451581ce145451052ada9d65a3a28ad1dd0a2a4ab42fe872b01ce56ccb49963d069e08e47ce86512d4e5a7c2a6897ead2756cc28a80e72d260d248f38fd7034e5aaab49d5b30e4e145407396a902aa044c1a78fd7034e5a4ab54d6a72d525aae5f5854d13d15aa60d384f72d1e0e9c7e983ab06d64c0ab53d67117ba151c4e555b3ab661454956872b01ce1d4c45e88bb112e3e24948842115115a7e2108bfaac7b03f4089963cab67145495692730e56039cb4f834b0ea622ec7c48a792d4e0e1cad956a78e561d4c27488510b4a29aaad9d5b316895a9627496a38b4a2142b4fd2ad0a2a49cc073811301fa29e4b1ec97f12ba296a939c72b034e16041d383ab075e0af493955c98a8e27e2956c0e7152114560738515255a2c4aad1c735025a482ca66d0770a4d4ab6b4192aca9231954a3495c8a3a3))) (q (ReplayFast.packedGroup 6 0x4a4a198c0e70b0e0cc43c0869509aa57a42fb85ed0e22082489289650362113624491bd089a3f1a198c0e70fbe0cc2333cafb1ffe268a198c3310cce289c5168a29142e0ecc32a95f88ccf0cd48ee833101c2199c530854d1309199e19a833101c2039c2c384cf0cce17bc2fb95350ece2594999854d13164cac4c3533394ce298c995c6550e5617f47ce92d904720f8c1a781b51f614af695e853f0a9a25ea95eca570a8e25e2534cbe30a8e2742198ca69066228aa8fac0e72b5e08242f7433181ce1f7c5348a2701ce4af48fa85fd01ce1dfc2c392af0662520c38b82090b1e172405583bf074a0af45148a172d3a28b28fac0e70b0e24f4a18942c8fbf23ac3ef4fbd874e4aa41d54a7f94ce1a945314a6994fe0cd407384cf1f7a199c53485ef14ca54d44b28aa72a020cd45418aaf155613a435294a28ccf039c2678fbd066a3d7c104890112ca0d3c33391f523d20b2cb4392d69f7b0cd40738587265617dc2f787672a6a25940d385c90156129c8fa965f1f794cae19a80e70b0e08244808965069e069c0d891f5015617242f68767237a12228fac3bf1ff3478c8f44a7594ca29d42a0898888f71cf427584450b4a19a4ace855e81c311ec07080e70b0e1c7428b8519023e0fdcaec447b81c211ec99591f50e4a039c2c3932309de1d247fc532d944e0f8c9aa532b81ce161c8fa9323120248ba8fac72501ce1e04af491d70b0e1dc48fa94770412222a93bc6831ea5497e395872f18a52e4639587311721486694a81c497ab194432a8b228fbf161c20084cf205a147c27992190ece123424181bb24bd11ee5ea8a2708f62f5451687df1451497e7e385eea433161c2fb85ed03763f1c242515fa9862c827fac2bd22bd11ee5ea80e10e4a039c2c3847b0f0257a490c871d0e2e0d0419d8519022a047c7fa839b14a654347a0922d154e1114541522d834e15da7fccff925fd48665ea847b2432216c515521997aa28ac073847b01c21e0490c94050e2a3fd290cc72501ce1e04af491d723ea4d1c48051f581ce1e042c385f10bee54d426685c888f72f5423d8a2aa3af039c27881a71fa6008c8eb4901841206bc4b2447b81c2039c2c3877f08f61c7438b8517085a1d6a23dc0e70efe4d6423d48e381ce11fe3bf935888f7039c2c3893d0d3e1dfc070872508fe238c9919191035e11ec2fb48e381ce03843bf8587127a1a7c392847f11c6069c0cf85c9098a24042fb4a8d951a3e5a8ebc58711fa49dc2bb515f887e1a4223fc0e70b0e2594ad7820908fd409e10785f69ff306bc91748e38b0e47d44714901835e2402270c4cd09c13fa67cd8ef5087e0af4ac784849f3717f43454ebb8e6a4e6a5eaca7f01c12aa62228bac94ff0cd4b4148e38a3e11ec2f646698b4a3fa22d9d5d30e9d11d627484e7185103863348335144e238c334833b066a1c4419580e101ce11d43c095e90b6617f450c83e9143e285c2748731265916ce07385870e221e043b895e92a5d11d6471866906760cd419580e108ea17f450f8a1709d21cc49d844758cd21c4407080e70b0e16cc07395010e9a11d24aec12d1d3516ce34f85b30ee1238e916866981c2238c3348a61144e039c3c087272bd22aa4527872b07d251bc8138a7e8cd3238c070866912ba3e6c50f8ff91432039c4ae8f9b143e161c26a8a2d0e561d4c34a84e9117a2144425858f27ce55ccb2b495d81ce1e042c387270ee257a475d915f07122f547fc8a5512ba25da5eaca85148e1cac3a988bd11062f54a04515f8f021c9caf4915f09d23fe452a8a2f0e563e048e78851113223542d29291148a1084526515f948e28d439883e90ea622f4441884b2cb119a647180e10cd2286a7cdc0e70f0244949a146698bfa039c3c085870e4e1dc4af48ebb1f36457c5338a430e5611148eb875314be22f445d88c7112e3e2441291c90d160af435084db0cd20e9437b83af0626408499983c8a2bf2fdc3958753117a22ec1c388971f120d241a5929122a6106c5f74f9b8f02161c5338f9b0b1e54f27c2c4db29593aee0d38fd7074e3e141a44aa586020efa471c8e3145203844718aa5144d2ab69478ef4954b19548af8a2c91c7038475d88e324322ab45528a811ff22942556c65524be2aa45568a4ea4bf1954a3d84e91ff2594c3958a54955b0fa4a3048e391c6486251ed58706911f7e352865520664d2c1d788bd0fbe0e92471d32b154a4cac5568a810e56473c433889911aa4a4454f88e3147a0e244c3895dabb62572471c0e71f02482c45e85a5109629cc9f3874507c6238c267925ea657039c32a932b14fe4d44554532b8caa039ca3d84e92ca64cac39483e3099e1d5445e884b10ca497c471547ba2be2a129a8d34b09d222f4425886524b214341f180fd069e133c92f8fd6a433486453052738d4a4b2c9a54bd584722f5290cca6314ce19548afc6a528f60f04ada4fe989d63fa279bc3e326c511fe23f81c69d7703840d38fd7074e0eac1a483071d7648641c396309d77069c1d383ab060e039ca8095c70b6a0ef491087151d763cdc45e884b11c53cde3a987550e5e1cc432a8b5a9d7729849398a6681c30384ac98eba8b67039c19d871d0b0e069c91085770b6a16cc2f38457038e58c400e80a3011911fe2c3877108fe4d4275dc335145511d619d833506861c4438e80e70b0e069c91085770b6a) (q (ReplayFast.packedGroup 6 0x262252dc54f0a9a296a53ad2bd14e921be2d5819d0fb221ba455c6d51156184ab7cc6a525b23e6cb7bc4610da95bd67bf8516ade7223c46b56f18d4a221a9ffd46720d650e2443c5fd110e22449ff8614a98f531c34556ef809e3952936c47324d95bb63bf875aa4a714fc9299018add7157475956e9858e039ab73c1bf0ee15b960618319097a211c40756ab8056037c05c819d2d560172b71c1df0a463a12b70c0d121f307d487c56df860a02b28bfc46522fd5b762e781d521c51efe01587beadb7075c09956d98a120fba9fec57d27f95b5e07e9394adab3c0c1ac8f2cada708042eb47918e6a1e4483a56d1834e544ab67c26b0c6155362c0954caaff139c29252c98a9255fa8aed2c90ea11e16016878522b95b361958810a53f4a7c02f52c7a58e1d3a9ffcef504720af416f5253a4a622f29e9c69b27a6189a3fdc2190ff64ffaa41c58529055ac633596b0a35f022c8d7522d8b0248b28f7c58b23dd51b634e946ca8bf1a6ca2f516183ea4582a1dc0b5287544ae059912a9c9b15ec726569f8b02548a9d9c69b2d3d49c62be9270a6e703a49b9538587be4e129cec0572739169e02a85a6901b0154406448781724eca242c4870ede121297bc07125ed01060209014ad9748cc07356c984fe192ab63c6212af64cf2b62c33906955b0e06a9070ad8308e430d56bf82365012b5ec30325c1426e84d86f2ad7701b40a1818cab9b0cfc19e860308364cf4ae694ce919f233c9a556b98b2a403ab5bc0a701521b12b5ac37f05160e12b59c13b07015ac618f86bd0ded5a46aec8025020a068c27d9690ad5f031404647ad816a1eb2b56c279046d5aae3ec879aad530e6c15c56a78282063ab4fc607049a188ab4ec0a32935562e0e581c701d64aca9cdc04d0249317eac5939b18bd5a6eada8024ad33181ca315693804a068caef5691827a03ea883c33b20493ef608291068e731ce47de5085a10a0f22b44d2950319593e0f38964a96f593ca5b55dd8a9e2e5a726c5b112a5390eaee8a8e9b93390c6ee8e4d1b915a1e08a9260ad070ffc279851ca9671d14a5954638d26518a794cf291e721dcc79e5673822608340e5565b8b8a4fd4b2cc1f5074d595e0d1810b039155c62639570aca712842e3535b89ee4d6ab21c1eb029959060278620989b0cd41a54c2b83d603c40a54aa998562aa4626521790c6484272ac3d30049392639592169bb3116c30283d30c4d373e6ec8e551b9e0574724563d8266003443f4e8581ba04ca6eccde31bb2058c7424de382ae05646f156318d120b12b15c3df08a9589e1c0837d2c0f07c40a642238142088aafcc149070157c6af7857687070c3c364437b87060deaadac5812b6957a627d80faabb73cb47a887731ea956d627f81a52b6a571eb168576ab6b16042b981a50049558e543956317e906860d0857283ef067c1de8207027e07da9abd3571cd956be0bd80faab3b1d1ca67871eab2b13c485655938702563e07a871eaa97533c1be553d8c461c6c3028607069e54be0858024aa1b0cdc19c8024a99f0cf4a67447d809211f2a77c1f3031d533e19f8024a98b1b2437b4f8d8e563e3280fc72b203d46f68de95d0a2b305a48ac54ad9e56174c764539b8b3630aa5edcbdb2735528e0d28576a8ff3d3c3b98f2aa8f71d2427d833f0e3d51be2c58f7f004a043428c52338b0e48ca9edd40d0b8a16fc0f993daa8d3081c0fb50258e924092a30c08b264d50c60898350a85b1c741be541b841e17ba9abd3571d454ec67968f19078a3b329cdcbdd0b4a2faa9abc1591be927664ec89e90b4a276a4f6c9ed26a316444f35347902e23529a1c58712794cce07680ef0e3d4b0639592c0a66302940548214a65707a42e351f5841a53ba8dec1e9038946be2c691aea24b1da40e250ad8b0215c27f4c3b315613f0e04081c69f7b1cb46244f5f8ea241f4af84aad876641ea53fd469274d1136a0d834886634884a1784fd08ad08d6073858706620cec7af84c5046a1e0434a84d52bd217dc2f6870b0422082422681b107563f4c1d38fe7059645b49fb8fc30df20aac1c0423581ce1f7c11a4a738b4a5242471caad129108d6070833111c61d2411a8a6114e615344c28389144d29ce0738a73154d08d619880e101ce08d453f854d1fd228a47de8a2c9fdf083c0a1838d26613fa61c4898713163ef635286552b6a0f047c74a7f94c6299c53f865514361cac2fe833b0b0e133c83e8f9d25b23e3c45e823907c60ebc44b8fe9069d08d60708331046a238c3a480e7145629ce3bf935691c703841988fbd144e038407388e3257a133c10785ef0b1e3fbc29f8a77292229ca7f7ca632922299a471c0e106623ef44718a2a9f7b0e2495e823494d329a429f854d13c1131619d80e7034e3ef47f783ab074e1314aa54ff18a8e274a7dec1a707563f4c8fa82cb2b8d08d619d80e70b0e1c9c1c49125046a2abc5538aab14ca29d43528749099e3ef4856947f0bde1d9c04195350b6e533c056848307760f8cb4494c523d13ef611a80e7224a2a0c2748aaf154e1a9419d821104123fc42c785b71f7a064c2b0968910ca59027f8c0e7099e1d2411a87270676161c2f68767083a039c10482110b0e533c7f88fbc846b0cec07381a7237a50547f78fd7098a0ef411a8348a5273074508854118a146f60d3941523ea0eecae351258efe) (ReplayFast.packedGroup 6 0x5dc62a4854d13e15dbe39187210e4a5dac390872728862c4abb3d7650caa1944bb3576d8a9215344fa576b98163074609c64f18255d9e2a68a06a1db486421090ed0e421c9cbb38b250c9a1c8c3939769162e1c9c5ea57698e221d943b59768aecf4864876976721da5dac327864d0e221d94390876b0e4e5da4597576b8e421c8c3938b1cad770e34b5d57678c9a194432997670e461c943938ae0aecf03f403687230e221d943b585492ece31f4bb4c31f0dea0c2418783a4aecf1db43b2820f031214dc2f850eda432107487657658e461c94bb286530caa3012bb2c7230e4a5d866048651182150a63b2876b09be50a2876c06d243203f4bac841d0832050432680fd0eda02b4876806d087a02b4bb091f50eda072abb0c7230e4a01240418414aeb347d40c452198e4248643938af8ad871d943b584cb095a1bca90cc0fd2ec215343b687232d865d640369765032206241c69218aecb1c8cbb0854d2eb21524bb28655041e54eabb2c20f18695d664ee865513c55b0ebb0854d0a921934bb296c3246a276ab61c20f0c9a1c8c386870b185e1944103820d18625d6426596c32d9202b2bb2c54901fa1db4917967100da5d8eb95819103120e3494a57618e4a1c9c56d52358eda1d943b59234aebf5af4379523589b644bc91a922eaebb15344ee575b8e421c9c59256c38d7a5b0abacc7650ed6425437986bb23e927b63b6876509ba084c2fb49d993b227b44fc57578e8e0e12966c5ff0d46194c96656f78d465bdc9a0575581020b928cec72523395d4e1ef856b08b95d46392837d070207c4ac9935d02995d3e92c9458ae9b0b241d5574b8ede145aba4c2552e8f1a6c31157458b12103428b56bd895e5af2b73c2b3056a01b41cd565983de5962240c7232dce120434d9064ae87075c0e78dd0ae83014c05d82e9013d5cfe011801b2bc55cf62ca93a6a99b1cd4a668778ae77139c39a90750b3614f4a6656f58b165bd2b57c03d2d5d58562a49614ae731cac96c5737a646160c0268516ae6b13ac98d57338d4a1a32004c009017a017c3d0878f27c55cc634c8628ae5f03ac07785729fcb193c35387331fc95cb618496c2ae571db40e25729a7fe2852b93c2f704e550b638a942cae4b02c402f57238b12147ab90c7070a5145768ae86daae3f0c3c3624dd39ba605a40ae8e9aae3b038c099571b81c60672b8cc4a70ade4dfab8bc6c50c955c5624e95caae2707cc0a8571190621ebab87c743071e4e62b85c9971326166c4d15709819a469a7b0c77f0bed1bbe06086ee9da73b4c7b057078c0619843115705aba25c060f281c4ac8703c4b2156bf807e0492b32c0cd04294e1e25283d90851195e31693870ffa21cc32b550387a658b2a3ec49b092a17528f6c60328f947463b382dea2131a5c16f4a5582ee2946074814e949f07c40a84a4d9f2217ba524c143031d29160168a43817642dc02f4977809e44241324967892212f21ebc77f11350d361a68a1887ab1d043b0434d8c9a0d34529839507aa292c1eb877d14a2193c7da8a4c87af19341a68a53072a3eba1eac39504b20d2438b871b0eba1d9c311434d92ce28bc32683d5149a19443298a4b14a2096434985c32af6188c1f1840b07f2101c38d8a4307ae15344bb839306990f5e7c088bd10964f9cb4d8a4687ab259c517864d23da292c32a8a5107aa29545258239048e095c1eb83b3148a25dc0368393149e2924b3290f18a86540a747d50d004a041c1a54a4fae0a0f44a868025082a04241a54a45a3a2292426d96b10dee0a7452782cd0842106ca8b8a45004a04b48788e971d3e1a2474751d18a9e5c021ebc6a12d7e295452788d311aa0ecc7c68883117e5c249698a4307c63dfc1eb896912ee3e8c52443d5945e0f548e88a432e123e0445d885508422914a03812d04560e4c4bb56bf8d4253c452a51d1945e5afc4bb91d12cc95afeb8383d6a3a31cc42a38f87117621548e884f1148e19a452a51d19f0e22ec7c489691492564452a43d5a3a21c6438d87132d7e290cb8483d4ad7f1c9c204934527f5474639891d114865c2cb8787150e8a29142a1854714925afc4bb570f88120fdca868a4b0e4e29541d997110d42293c7b382bd2e1e5c3611b970cae23192c21586f705220d22b85c40907ee54343938f8111763e24b858a5529e21a84325970f84f65c367bf871eae171d145228a552b22482c524858f29db160c26d94eca3a35c2419a83d58e4e0f54026834e87ab140c888841507aa4742b84c53f2ccb108452251d187c63e0445e884b23a23f6452251ed92ce28bc393864d04b2180c31283e308160fe4203950d14860d241a7839301fa25dc2a68f81117a212c28784e509ce1c7c3a28a4492cf47b4529838b0c9a1d0c8c5901d0096259c52883332cca292c3278a4d08360a04ac390f1070147b6199838723da5c2452651ed870e0ccc3a38281070247b420d834904ae43c4ac349678716259ab84c65123da292aa42c4e70a7e521428657078e3a4772b82c4db08790f5e08d851a869b1a4c12c957b0b86188c1a683d7009a041c012570382424072b80ca19066a47744bb82012032231443e85d70b1e16542cd8a4725aa29121f0c7190ae615dc1f0962ca60f4c1c3bc56ff8b02499ab7ec4a708a95bee38e87170a752a3e090926094b7296c4bf854912f126265328a8f0a96))))) (q (q (q (ReplayFast.packedGroup 6 0x3c8cb42138c5607a425586471c0a0bac46491bb015a384c0668dc326de084c708536f80ea12443d84213819a370c3238e050c5607a466a82131c1a4dbc6fe97d106b2383cb9387f323714dbe20d84210c8218ac9b783532e4e41343cc90af00be0554013814d01ea5672109c421019a18ec0f484ab19aa088c2e3843d0ad6084cbe8919f06e60542464c63b1c32191c70282eb0c560c247038073043e419c46487fd108e07a425584210b8e172c2f28e130da612442608e112faf117ca8b57d5811e07746fe85372c8605540bc97d3a15e370abe8c3d11bfa58b43238e052d7a382417586410c8a33542378e1301865f4c70681dd2fa15f4e0f4830f077e0cec38f856b28015f4670686471c0a0f4c0f48cd52fa65f44b1657d3a1a610bc6e157d18c820f4c202840108424dbcace80f50ad614029b7c15326de03cc8cf50d39bfa4b0c86957cfaf8e382abe6c3c51c195f2e1458e0aaf930a6470557c7839a5f1c700912102f603c40a88dff03b2383495fd15b257d5f1e0e781d51bfe385cbe2c537252918e61578e0a8c6b18e431a57c38102072abe0c54d0a9e2fe2bdfc69706465dfabdec52f0a6a08c273fc6c1057537767668ddd02c239fa720c16102ce05a472057bb99820f14662498994b62622bdcc58d09195edea67923caf6b05249a941a18b020682bd9c4eb2ca939cebd98e7308ca384abd9c46708c23842465c0bd1196259abd8c0b708c61244843d08700f15ebe24a92a0af5b013c20a530b81624c2a1e7c0490e461c941e7483588c2259c3448843106a112a1e7c3d3079d259e230896697b71db4392870f0ae22f6c6c957ab85f21ec2850c1d70c7a1f743f3813321420672950c0bd2541421e84384bcaf5311cca8b57a7875607b41d257a5841617c2bd1c1e904295e862779576af3f161c107922eaf3b0a0415c579b896e1772bccc4e70a7e1432bcbc38720395e562039190af27160c91c579187c64642b2ac4452caa157abc7c3230de95e3634e8fa0ac8f1d0cb23578b9c06184470757898b8e5e1e2bd8576af0b1a64310578384a250c2933c69724cd55f6abe9354a4d7123424483e3087e49aabc0d02d080213cca85546b8d36104ca35577f84a20b7abbbc76d0eca17dabb9c3e926a95d8e3698d3eaeb71c843938b2ea1df1d943b590eeadd319445035443a08604d29f1cbd5162e194c58d5297817a02ec6bf4db1a1b2192a138c21904e135be1e88414828b5ba40564095828a025494b85090e461c8439394431ade2be458e8b131b6210845978b25166617ec3cbc7330d4e184c3cb88809adf1c9c391854d132635bc4cc5297812a051439187210e4a1c9c4c88adb15d22b842a78adf1b6210845758ae715c617ec83e8e859186223c9e34db18d0648d26b7c7270e422684210936313351c2610c860185d609ba243ccd106b70a94661409580da055404a80fd031206441c6835b054a10c40a286710e121db43b285f7085a1804bbb8d351a96369428381d5090d1c263b687650bee03f40c487250e4e14243008adf0a0f51142838d388c031db438785371f924a549c385768a0f173c2e98db0879f11dc20a435b82aa05140368cd1005601843cf87e701fa06241ad853701fa5d8a1adcdbd2dba34fa0a0c42b0862369a04ad77301fa5d6cb5d806d02aa05142558537031a050428485072eee00ac03087990f421f1c3c780951b4e345c2158e852efa36cc04c808f1b3e453c9718dc127c6361204ac02b00c21e6482687c70ffe014c216843105320a941558d0f1b42357c6a58d7b01ba3a14b6d81352efa02f41ab821905d60254690835b1b324a7c13783a1229e18046b78da90e124a5c34483ceaeef33442168cc682835ddc015977701fa5d6c21096bb028205540a287230e4a1c9c030879b0f3e40f43f688290aaa57fc3a888bd11062b8c573810315c250e4008823aaefb0774742577780da03f4bad97730a6e0634b5d814102aa05146688cb5085a10c414c82a5055603746638ccb197a32ec66097770f864542bbbc21905d61c9439387f904da0d64662914f19a61b445735773aeb601b40aa81450e161c3c29d817b2ee636546618d93086200ac0308d8f0f3e17344148552aee714246ca842d1b155d6e39287272eb62b6abb5c0d305c95d6e10787212eb61c9ca23575b8e4e2bbaa14c0bd214948662319382a1db0624157818aa1cf5dec8684141828a439c0aa806d0d065b0c668802b00c21e643e3814121da02b40e681e51d0a345a876c1550eca1dac18f86f506120c341878d751ace0ae46cf919502f6345a0a0c14500da1a0cb6190e70eca1dac69f8141015a0c7c6c286f5078a0c3c6cf414181fa06240a09762a1cf1a0ca1450958eca1dac379909521cd051690c87230e421c9c8768421255a0514bb9975aaed31c8c39087252ed505160a2864d2ed15dbe2848ae8828b193421092ad2ece5dbca1497772ef61c3c07e876d0e221c9439381450a6e07bc07d9420828b50a4bbb977b0e161c3c3b687250e4e14ec0f5814528415dee385870f03d2079429d5777883a02b2bb3c76d0eca5d9c8f982090b6e4daabb3c76d0eca17c42fb85b91f214ab63268723255a1534bbb92352ece27ecbbcc65313fd5dde2a685492ee219444f752ad8c9a1c8c3929765246a5dd432892ad17f15dd65fd854f139d5dce58e864f165d) (q (ReplayFast.packedGroup 6 0xcc0c52f58d8e386a828d0510866370a828c0911c0a4bd405c8e0103ca078c0f38dfd1bfe38341ac980b20a2423431e800730531e7c0305821a08642bab6dc1e703e238040ae8dfca5e30244702941925e2385a97ad8211c2201d40488e052832385c97a8e1530164bc685787990f3a1f1c9788e0d03e207b46fe8dff0a464a94b6d5821a832602c85787990fae6082c0cd80b0122381402b81cd208201c46ff81eb03da6062c11c2f92f556086a8b8bcb08e2156c0e681ab1bfe15cc0ce871d01c60e9c0f88dfca5eb024c97a8799301642baa0cc0911c0a07340f981f503d237f4a0c8e0cb033434c70652f5a09a1f5c3e3809d0122381497a862b04de09cc00898211bfa0d6470681e703ea3804c0c8e16b043073405481eb03e637fc70b84971c220f648a2d14508b94bd63e38093012238140e698211c1a4bd470b81f303d237f4a0cd4191c0160860f381f103da07d47008dfd254a385c45284970a424e1c70852f5812602740488e05039a02a42c784971c220f649c390d303d64bd2c0ed2c31b850246c12980b271a0244c09c0bf0176418670090a91b85168e1e28e008123382c14b80911b86608cc108e170f3a014cc1487d70f8e60742d18e00812360a43e39061039a07c40f68dfd254a02440998e1b30264ac22d1c1cd03ca078c0f390511bfa37fc9528e0d076204cc038819d0b461ed2c14c799304a608e031938ca0c35f2c7019061271941460f281e31bfa41446ff50618cae370c0168353017601743cc87c7303e382c1b68dfd20c2608ac0fc1e703e207b4700981f1bf9609e24990b8b04307d40f49820b0173854961816903ca3802048d80b03ce3804048815d304b195c6e1580b8cae602c03898239bfe078cc10d81d1c01602e6e18e0d05f60734c05815d1c163804148828b03d238247018e17017600b424d90b8b017370c70682fb303a38040f181e91bfe385c24d9821005a380c144980b01763822c10c1e91c2e126c17d8055039a410405d938db0363822048c65703ea385c24d81ed1bfe370c05c809127196076c0d981cb03f23346ff581daf9a3822c0dc2911c15602e03881cd214f602c8534091815202846e1809105ea0bec1778e071c1a38249a781f103da07d47008dfd254a385c0ae82891c0600b402e87990f8e606689688a4a71b4bdc896c5231c291ad605692a906160c047038e051c1201cc10f912d01761ad49c6581785f2123c255849f094a1ae470b8e131c2202f49b785a1097d605605e90b8b027191c2908023301d6046323980f895a10a2c06c1f102a5602e01697f0b01312dc1025807908e1f42c02c0d322155e2e1e6844aa7770c3425686c2a34710d470c50a980d2195e14b8e0a80d301a470a427581861b4c4b3406980d210bc32b8e05019a12b48d18e0705e2087c9dd80ad221607a40f381e31bfa385c7068dff0a460d648548274a777195c70286391c320c0c70480c30da65f7410f82f11c1e380cbc5803b06324eec11f4657885e18e470c8e051c366014bee8656b00b18e470c86cf2fc5195e701978b0cad600e1558e0aa34712b4066934f06123834056910b05ee07a40f18dfd1c2e0d6495291a30f9e40ec9e497eea347468c70a512d8c5a44b470d46b7860a381c03982ff1c120c3470d805505ce02ac05380c3092a1b443dd87b3103e1f6435b86b90d121dcc7088e170b92156c2b78dff254a06723e6c073043e4e3213ac2750f9a4deaa54c6d129510dde6fe83771c19563e079958eb0031484b1750d7a1ae171abdeccd50922124c7088e172f7a4e1abffc14b1bf916be2908e011c2a06242e985371c2e124c0ea85aeaffb0ba415f57fb81761e6442090af02d2380495d84930b9a43fabfcc5371c2d430e24990c2afef02bc70992bb01a23804bfacdc31c2a05a485757f3892a384abc4d7890b915fc6705828b1c055fbebee8e02ac7b211442087cb2c795c9e03982f30f69019603297272fdb05ec705554b8fe609ca870c2eb05e238248708e0680cb0194034c4331c2501960be8143092212547088e1b07b24e1c03487470c8e0194aa5572783220db47028dc3028605541a98093091e33540c8837106ca0da470690af2c5e1e64315904d2e4d01a624984951c2e386c034916ca537427c94d57eb805a5f92bf4c4951c355f9e008826cafcb02f402f57e39c120aa470550ff818643fabf0c36d1c155f662539752ae2b0d9c70553c180e64f02b70ce07279b0e846ff516384e623048268003279911be237971490e715bc5e546b5811e18b483387fd103e1ad43448e112fb22f2a35ac3af0d9e18b417591630d6a125424d8e131c2e07d47e7821f1c0e0c1c8dd96e11c02370c439917104e521ce3fe904d10e61e6432d90af02d21e32befc6cf100e003c7e7480785d6015c40357ab8c5a2324bd557d9839a15a425897df257638040e781d52fb15f7e25292a91c0e087c7e757dd8546382a2b4c62d0136073470984a507b22f2cbed8e0d0ad24aa470390670ffa211c45c845f08ad5f6e0f081d92fb3385c2b78dfe8ad3384c1ec84a506261934316809b039a0bac1338cd52fb237fc0e781d703b638046fe8e170a6e15ac2b493872fb605340a8801906a6567413987fd07c2211c22f88b8afb703340bd82b8afb315bc70b81df03aa37f470080a323ea5f469f98e0aa32f45b470648c98006) (ReplayFast.packedGroup 6 0xd4c9584569842637fc07c80f700e6008400f8cd5094a15a4702982d0852201c29085a706a64ac470d849b10e6385a2d3c0f51bfa077485180db26da1f243e7863d20d220743cf83b9078a38048548dc30b4e41bc16245a78d6648fc70d4569894a084c6ff80f51bfa077403980552146036c0108359027220643da83b910e640d470b87f90b5218f49b641398f961fdc09c91430df5084e07a8dfd03ba036c2b4819d0ab660c406d80f51bfa07742b4819d214601cc2ad8fd10fba38141ac85a71c2e087c010821308521484836937b088e41e2109c62b113e386c10985a29fa312ac2528e170aba38423eec07303261f74403c0f51bfa077402a90a30f6a1e7470582970516370c89e8e028fbb03d4010801f091e1f749588647067e57a421447dd9c361264c18456981ea37f40ee807300aa428c3ed87dd0f3a1f2c04f85691c0a201c1868e1b092a384c21584331c1e46e46e14807891e03d46fe8021003e01a405688070c8e386c24a97f6900f0a1c21483530a424dea2b4c7db0fee087c1d6c35904d903d685180db004203c46ff80710ad23f441d68e1b06060c347048e053026015c07a983f1c2e510485e8e1081eb0eb470d80f501e633548cf43ad8ad2201c70480f106020bf407983ac900f201c70291451b86014c0788dff0ad20c2c70683051c0e604c06d827f3072412a8a2c569100e381418591451c19201ec098fd101e237fc03888071c2e126cbc48dc32f8e18b48d157c7b0264e94bf757899fa203c46ff807121464df685c9823005e38642168e0e900f604c8518807092a384c21584330862383c6e18e190d9e42ee85b91b8900f604c7e8856901ea03cc01088071c1a42ec6e19145a152168a85dcfd101e237fc03890a30ad202ac0108537085218ac3d84807b02602ac05197df1c3218e44034fd18ad202ac05180f11bfe03d407980210136076c0e781d91c2e3804706916d2152386c403cdc300d2335435a85371c3218dc214456981e237fc07a80f3004201a466a982f1c0a4df405698371c363f4470890bb1c020354c028e09100e076c70b8537085215a431b8e18900f01a49be80ad2176380495d98371c36601470486d1092a02bcc178e0501e237fc0388806a1773f4470898371c3660cc0788dff039e3f44708806926fa02b4057982f1c0a015c03890a301b6008404f87dd22893f46c1b8e1b093201a49be80ad015e60bc702805701e237fc03880f32146036cbc48fd12176385abc4d8371c36126421f806926fa02b4057982f1c0a03c46ff80f52146036cbe397891c2d60de9be98371c1a03d40798cd5233e0e0abe3c05700e242ee0ed90baa6fb4df4830983aa6fb60dc706937d1c160da4be3537d894a03c46ff80712146123cc178e0500ae027c3ee80db1c224df42558e16b0830ebc1d3445d88ba115c2bf8572a8835104c07583f8a6e603ac1ec0af20c202b4c1dc49f1c2560e607980f10936126470b8e111fa24e1ac1bc0f1075e60d607983a6b0670084034848f092a115c2618e12b0632f2c708582fafc203d4079801f19aa0a1cc16c6430c921c7ac0fc0d121a1428ec0f90a31c360bbc9c6582b9c2e4df470850a3895a428a361c647064e1b0a851d81f05ce428ac0fc2e7003e01a470282f905d60bc470d8e091c0e607c16690db0d89607e70282f9095a386a870c2f91c3601a425190e0a57f05540348e15258605a47058e0106d24afc0a8581983c25f1c1b48e0cafa317342499061108e21c425d90ff08be38647d4842d0ab6383cbe885aaae4f370c2e6849320c25c9c70498191c3210b470790a52fa21e643d1886d108e16ac45b855b08be3ea2c0cd061215e129424990610f46211c25f86cb0d9a3eac70d57279b86173424990612e4e383c2168e19215e430487f57279b86014c2e6849320c200bc852981f25421e7470697d10d961b44b938e1b2822381abe8c5cd20c2077c0ed81d503c237f46ff8e011c1a03c4be890a50f46211c97884a525c63824c0c8421303d5f460aa97d0b03f129401785cd09264a8436586d1226e386ac0cc0692fda0532c0bc1d52185207e31682f904de1ff4423881f302d602e24a90fd1c255ebe24a82fb0f695b6e43896318ba64184b188e170926075445a90ff09761b4470c845f1c363ea431d855b270e14842d556319c1e174cb6d84352c62370c70d802f02d21b44bd756db8ba6418470c86d32fae1302b18c1f909620c4c21a80d9283345b4be652f1a0c212c47088e73092212ea952c4ad00d20c0c87a5071860641c286ec0b9215705a402e505185ea58c2048c49503a2015483085d30d9a58f425f4069a0a2384c83080690926385c04894191b8502468288e1300d2124c70b81f51c1a07a48554069a0a2384c83080691c02024470681f103da07d46fe92a51c2e42848448e14812302446e18069215738041e297e2a143057c70a409180d238048288e1320c2024470290a100e2000c0068dff03d607b46fe8e0d02ba42ac8d650a180d238048288e1320c24bc40488e05039a50643d88e1705ee38340f881ed2db637f46ff92a5215e42843cf4069a0a2384c83092f1012238140e6806903c6079c6e18dff21ba3832830c0bd01824182978c62b0122381405480a725e2370c21a8e190c5a1b2470d52f1a5e2024470282f704d63834b6d9821303d4bc670a980b25e2))) (q (ReplayFast.packedGroup 6 0x14dc6fe86411c1a2034004812f22e24baa097c09b03ae201c6ff4009805e1e64826879b05d6604c0298307061e381c70d8073206a125443f8009025e1e1a320cdfd03ba434a2b4c7a3108e12442168e0f259e00bc46588b90d964bd209cd8031c3104d6c098e0920c2384c034805921fa023e6e198131c120bfc70283031c3618b417e8e0720ce1fe440d83011c1a02e4700808f2fda04c60488069029a052c29b8353218e385a047cdfd2586604c70482ff1c0a0c0470683590606386c31682fd1c0e419c82687990ff218f40479193026103e60298f7d0d82381c701807305e600b482040f781ae41c207ad3ab1c09024e3f2879d21b9024607a8dfd00aa024c66a8091026a381407b8dff03ae428c03880f90f661f64324864301b6008400c801f00d25764a5a982d09fe06747e88bcb0b9260aa07cc091026a381413f8069307903de07b80f9305904d609c8dc3012218ac09a80f51bfa0d642b48e0d011e075c0958dff0742381c89d90668ad303d46fe813506b2383485180910c56024c09c8dc30ad201a43228e0921fa384c83093c10c82381a322c1391b86024c048862b2146604c46487b08c830e846ff80710f6115a618083071c12381cc0993c0827304d407a8dfd0ad20b140348091012603d46fe90a91c02074409c981f1c2641843158cd51c160aa415182af1c12380c70c93a52fbe01c470d8dff0c8a19047fd41398c560c0413f83071c12381470398130f99024e0498dc3026a03d46fe81390ad338341ac82c58cae381209cc0931b86123c034806b015a0c3c70d84332fe5024e07a92c30272024c8574139891e04d41a980f51bfa04e47098491092a124c7088e1b1c2e0b147028359034b453c7064139891e036c04d80f51bfa1e643e381330a4201a470a85231c2e04e426e85c682731e648268093091e01a405681391c0a0c2cb6f8e0d034a381a09cc0910c5604d407a8dfd00d20d648338e0d2552381a048c0f51bfa036c0108139085214840488e130866370c96185690136024c09990430f7115a601081390122384c2198dc30856383c01780f5258610a42908dfd01b615a470b81df026618f4c1445698122384c09c813501ea37f403485691c1243ec06b8e0d21b20d6470245698272024470984331b8610c470c80f51bfa01a4c09856903a207747008e0d257645b435a8e1a812304e407a8dfd214612c483086b31c2e02446e192c30df6026c0e881dd03ae38047068dff25c638243fe842d1c1e42943d18847101a12f422f93711ce5203636586d122ca386a403c02f20c2232c25e8e1108be4dc23fecdc320c2386485786d3216d1bee0108139085203d40488dc3258641842908dfd01b6169ec1081328123008409c84291c2a148407a8dfd2146036c8548435085e169c7008e191c1e07442e980910266386c3e892a5108e21c4704963125e11ace83084b1004204e421484fb0a4203d46fe80552146036c2c781df092615a46e190a9086a169c7008e191c2a14ec2f790552c7a22d42e7874111be194c4ac4569804204e4214852101ea37f485180db0d6604cc2b490548d6703d4961413981ea37f485180db091e12ac252849f1c2e384470981df00ea418409c905504271acc6fe413981ea37f4255912d1c2d04d607a8dfd2146036c09a848f0956129424f8e171c22384c0ef807520c244b4836413581ea04d431e879f0df6370c1098e050272382496187ce8fbb46e470747cfb02642ba3dcc42b2586429470742c581ea007c24a84931c36385c958833f10e65d4c07d413980d204e417f90d930160b12109c6fb1b8604d431e879f0f9e40ec85186c30426382404981388df704d43e88847215210cc2178e011c26383c70a85d325e25b6c7048139254a5fa2109d0a30426017a361d1b70427001c136413581ea37f4010806919aa1bec70686c3011e026c0ef81d103ae385c7008dff215203dc07c8dc30426381409a84290f72467c70992bb1c361f2621886b51c3104d607a8dfd01b6148496181348f7304e470490a3004201a466a84290c56467c1398e1b0ffa1b4442390d68427023c18582128d8703d46fe80db0d851bee07a8dfd01b60774361c1310d67169cc0e45a9919223022d3d0a92142380209cc0f51bfa015485180db0042169c18182ff06020bf470d8e051c1a381c0ee807302721ed48308e130862386431686fb207610cc3e78dc3258646b22d3c0f51bfa428c06d8069015a43d405780d31b8638040ae81d1026220342b4c63d00064a9a109c069015a03d46fe80db004233540ef81d103ae385c7008dff215215b407b8dc3305a10a429092c3288642ba0d2c1a51c12084c1dcd81b1c090b163618e1a842703d46fe81dd00e6015485183590426123c25584ad013e385c70d881b218d084e07a8dfd06b2087c0d28e0903ba01cc02a90a301b600840348139100620643da82c507721acc70d8303254a02b46e180d31c02057482241a581ea37f40ee807300aa428c06d8021042637fc2b48e110b4e38141ac85a902721ed41e28491092e38047098e17034a3e9a2d4c48f095612b43dc8e170b52386a2d3c2131bfe03e407b80f51bfa077402a801f19aa60b42d380ab091e12ac25682870f72385c70d83530b53207486345a799aa084c6ff80f701f260b42b48e1100e6008400f8429100e148424c85a71c36) (q (ReplayFast.packedGroup 6 0x36470992bb01ae38040c88e0906da0da41b883651c0a3834b1782eb03a618ac8b140d9812201a40a9814d00ca0d4c04780af014a025c6e18cd501b238240698e0103220a441b4837106ca3814706962f05ee074c31585a881b3025c258809100d2053404783132fda0362047c46f011e12ac1bb8e16811f025c6e1812f2586023c09c8e0508de04bc6fe81dd1c1a077c70b916d1c360b1470986d105d6604c85b8568825f04bc1628e13084e023c09c8e0505d6025c6e1809100d2054c0a6835302aa15a43cc904d206a09b41398e07000e18ac9c3914b015a384470783090896386a2b4c0971b861f3c047412f884215a4706846f058a384c21380971b86023c09c8e05302601a42d18dfd03be385c8b68e152586386c35a90af1c3210b409745a38ad2383429082c51c26109c09c8e05011e604c04b8dc30a6e385470b92bf0b9a5c9c32b8e11108a12ec32492ce8ad311bc0ee81e10c7111be1628e13084e023c09c8e0505d6025c6e19813012201a42b48e0708de383c01783b7217223243cc8075001e18ac826886d1c224e1c13684a506a64aa470683591c1637f40a59121076616ba237c5691c0e109c04781391c0a0bac04b8dc33026014c034846f0f6a01d470884a5015a0c2470d85a30c5623222d1c1391c0a10b446f862d1c3115a6213808f0272381417580971b86604c02980730f6a11be04b8dc3011e04e432b8e04876f00bcbf242c5884e023c09c8e0505d6025c6e1981300a601a424f83b7015a0c247038073058a1ed43ce846e858b0edc24f8069015a0c3c70683091c0e04e470281e103b2074c1628e171bfe380481a87f32fa90ede2b48e1100ea386c24f8427011e04e470282eb012e370cc0980690862195c9be8e1911421b3c31686b50d720edc70645699c36109c04781391c0a0bac04b8dc3302615a470685a3270e10c470c86412f5614dc0f08e168b4704e40478e1b0ad238342138e0505d6025c6e198130c5623249be97db179515a624f8427012e370c03487c8884f023c09c8e0505d6025c6e1981300d2123c2138641258638349548e070ad2384c2d18e1b0856383c017805d08621e6470c904d0c5a419a2b4c5691c2e023c09c8e0505d6604c04b8dc3084e1904706849522da386a2d1c5691c2e023c09c8e0505d6604c04b8dc3084e19048cb4569811e04e470282eb3026025c6e184270c82383403484930936125c7098e1b1c220c3c82b4427812e370c04781391c0a02440348427029605341a985371c2e124c24d84971c26386c70890570612381c81a904d0f3211be8dc842b1c1d109e047809100d201940a985371c2e124c24d8e131c36448c7068e0b02f6168a182c353012201a40aa812b2ffd0b160ee8dfd06a65f3a09cc139061a386c04784271c261b4424a83051c0e01cc1858e0d05ce604c04b8dc3012201a42378e03044a0b1470b80f90c56108414281531bfa077435b42c5812e370c029809103c2609c43f802710820b12237c02d0436017c3cc87ff057d109e09c83051c0e0c3470d808f3026025c6e197c91c321b3cbe58e0320b21bec344880b1c221e7423787dc827304e4709806921a10dde3618e0a8273023c18980692f9238640568377012e370c0479813012201a432384ab094a109c70d8e171c220a0413d8153027215a237dc2e906311b0ec0c813983be37f2047ce09011e04e2225c4b11ce6232c1e697e50d461e64413844a826b45f4bf24131843200b4bf2823f0fe21e82047c3b9011e01a431690e91c35023e1dc86c31c36025c034813521be02b4703808f0602419c70687f9209a206c3cc80971b8642bc0aa8131258504d617c80971b8601a4055813521fa12ac2528e131c2e3844366936f103e076c0f0821f1bfe38341d08e06826b025c09a8dc28d8701a48744639aff237f2162c02507a20f6470789671c21025ebf197dd012e386c70182c50c723864c0982191f9d025e04b8e1301a201a424f80ad2152380418797cc812f0b1404b8dfd2152380404883c51c1a382c0be8800812f1b0c04b90a91c02074417580570c72386436998132186385c03586fb092a506470d46fb85d6015c7d64097a15238040e882eb00ae604c31c8e1900ea025c0078e1107b2129470a815f21fe2114b1e87f70a42450413746c3a15238042e98e1486ef38243699813095a129470d8e1106ee08941168e03256e381a1bbc4a51c2212ac70b84ad1c36604c048828706ee15a4c12437783be07841bb456980a601d4177848f295242e4967802707a2009207cd81b0956014c0348e090ad210a429b8dfd25861f3c3ce86c301f202b2361d06106160c141868e0d1c0e386c0ee80732f5d15a61e88e0f005e0f6470884ab20c2017c46586d30da2386470d830d0ad11b0670497152f9903e6360809100d2382470580f902aa443496140f98f321ffc04886c31c1a1bec6fe836d112a03e40e98e008df71e643ff86c31c1a1f1c0528cd503ba03e41a9836f06c6600409b40f9815e028c07c82872f7a4aec2d146c381460d9c1438f7d042e5ff470346c1afe200b4359c0af00bd0dd61178375050d195e1759813012201a43ce87f7215e1b0c0aa92c306a6052a324d0ff085a3862322ce190c76386a097ce0f005e12c402c880d1196384421e80098f46211c3cc87c705d6604c0349387085a148470797d11c2e) (ReplayFast.packedGroup 6 0x134421f946086ab15b418282710e2e0d542d291dd15f90d5629f90191176215427387290e2e1e342938355116617f44288c5a8b470f8c21f91ae8ad31d14138830508de1c5c38a82c50ad115b63a283b88ad31d1439487170ad229ac4ed8c23210215b4577456984e21d14b389019060a1c5c2b485a514f22bf442597990adb03f4903456989ce22ec42a87290e2e149c096885113d111be3948bdd07722fac23789cb0a8e3e1caea866888df1c5c225d1dd15bd0ee638b871505890c163a38305146d0dde29f951886cb0d3c1f196c0860b1d1c1828b6b04e20d9483e88bd1096230c3a28b530e520ddc5a2853f2a322ce434e8b6f07724b645b883e329c90dde3a3871508960f8c1bb444b8e8e0c145b583650e524b645b74427875e3e321dcd27306265bc21b8c3e324a50c16138836520fa22f442587470e8a2d4c389871529b6198c59c830507722d121b2c7470e2a0d941b88b6b0773101c1bbc51b02422ae21b8c7470caa2dc41dc84df09961d145a9871506ca47bc4d58f8711763e241b887470e8a2d4c138871706ee40841d783a7074a05160cf8144877309c43a3874516a61c541b291ef1356151c32a8b7106e2193451b83230dee1a8435d901f06ef163c2d2833116c10dc61b287470e2a536c5b5865516e21344200851b219a048451043658c9a1d1c3a28b5304e21c4c3858b450a7e406445e884b060a2ce4a6d8b6b0caa2dc459c84d10d2a406445e888316de0d9404590cd06460b941f1823925a50d9659c83218d2a5b2a182c4e70a7e142c1f183e916d6188434d8a3684e32c5418287150e8a30e413887290e2e1d4c45e884b2b1203f4090979918050b1691082c524590c1658a87150e8a30e4138874716ea3e04640830518061c543a28c3904e21ca438b88bd11060c84645865506ca4c8464343658caa139c1388239069e03f496343218e8a30e460184e7064232041f183e9177613448668a908643212c2858c02860b1d1461c8715064222f44418304864309c49e143058e2a1c5c58a8121069e08e428d83e325a6321a162d6592bdd09c629f8547180647bc4fc422583ea171a109c25d02460d3a0d2c0251efe04e61fd851a826f1a7407340f98d3a518207ac71b0e260df206cc69b04aa47b204cc49303c221fa04bc30f2539024606e83590ff5023e3b481ca80d30c0c8d0400f8182461a004c0091c0a606c03440099c16003c17b8e0d05f2386c04790e11c2600246fe80971b860244700815d013a026405780d91c0600b402d879f0f461f9c42380f5229e385c2e888b530124e0a07ac00f001237f404b8dc3012238040ae808f015e0364701805b0f3241343e382f71c1a02640528cd506a60dac1b0813704e21484315962e81b3003c175829d1c11024604780d300d3382400782ed1c1a0ba470382ef1c360bac70297151f29003e004808f015e025c6e1800f01b201a495d8493092a024470b8e1b1c0a19040d240699c0201a470480d9011e0f148ad8e0c80d30364007809b001237f404780af0146025c6e1806901ae034cc058e131c02386c249809102ba385c702914f2756383206cc00f06a60364702809b001237f404780af012e370c961904481b3023c0488e132576035c3608e008123025c6e18493092a385c70d864701f1003e00780d9058a1e643ff80091bfa075c6ff80f50122381410981391c120e8470397f1025f086cbfe40d981ea02447028213011e02bc04b90a71b85024604b8dc30122380c10c808f015e03d406c8799209a09b409787ff044a3824bfe8e0704de00246fe821307424e740eb8dfe825f0244701821901b21e64826826d01ea023c05780971b86014c182821310fd03660488e03012e370c01680d88123002404b8dc32586089470480f5042604bc16287990f464134423808f001237f40e88e012576077c70b81d71bfe03d405280971b86024466a856d0642383c40386d30da219144064321809e0f440128217045209bc29a862b22950b1604780af012e5f4a097c12f011d089607a8139042701cc03896e0827300246fe808f01a638040e8812f815e025c6e18053216903d60048dfd011e02bc04b8dc31c1a07740978e0901a638040ae80f5271a04be1e08e0c81b31acc0474065844a4a6a007c2130013023c04b8dc30012034c700800f02d23852007c0d9209a023c004806519aa04bc1a987490272381419090351c0e0cec00782f91c363fb4299871e801f04e470280d9209a04bc1a990351c0e023c00480650e920b140698e01015e025c6e18053231a09b4701800f053a21fc47d81cf27990b16047800901ae384c03284932ff104e6bf0812f80120ee4034809102960364436808f0012034c70080d71c26019429080af0146025c6e185371c2a064470b81d525d20a741df8e031c1a0ed41d9918c81b31e64047800901a6380405780972fe9002603285371c2e385404b8dc31c120364702808f015e195c422812f1c26124c2e684bb097e192487f92cf0da2383c70c8e111c360edc31d8008825f382404780d51c02382c1e28e0d06d2456a06cc09100d20364bf0814a81b33824032808f0146025c6e1806919aa050c29985390a6e38541188e17050e4ac4315863f1c36386424d82ef2ff61b3c41986b90ee60efc7064065812201a40a9814d00ca05541a9808f015e029404b8dc319aa)))) (q (q (ReplayFast.packedGroup 6 0x1a9c590907d117a21949de83af29b20cec1d385870326069c1ef8b0325ba2b921efc74705020cec8728385074e0e940788e0d2c8507de0fb83c120763ec45948a2720de2b4c596877f16560f7c06c8b190caa208455f901d277a22f442588cb0b4a0ddc58188fd15c9208681d877f16563ec45948a27165a41bc1ef80d91632195483e833b08422bd4a8b8569285e2c0a1efcb29164219043538f8e83ef3b1c81d8b2d0efe2cac3958fb103ee0f2441088bf1ff61d420fbc1f91d8e3ec4594903b165a1dfc595872b0ed2289c1ef8b0303ee0cec55f901d11763e24a3387791642169446541f7a0761da43bf8b2b1d8e3ec45948a2707be2c0c596872b0bde12c436c86a7164207dc55f89cb203907de7d88b2920762cb43bf8b2b0e563b1c3b48a2707be2c0c2f784b10db21a9c59081f7133a29342a388ca949b40644e5c5691197108457a41f7944e07dc46583bb14990f7ea91942f2856069c91082c913960f7c01248cb83ee40ec59687690eca0e9c1d28193034e0b24581922515ea1d240a1960d0a763eec46584f9296a5b7c08895d69d8f0f0c81d8b2d075e536419d83a703260e947d88b2920de2b4c3bf8b2b0ed2069c0d18b031d8e406445e88c30ad2212c432879315ea383457284e927ce471442884612b413b1e81d8b2d075e536419d83a7034e2c0c0cf81a3074a1dfc595876920f22674a0d820f1d8e2b9429f8af509ba1324b6f960c9d8f3ffc08a851f15ea072c2d2847d05a23b1a83cc3af29b20cec1d2877f16561da42a6854715ca383457a5071a5aa2c0a837c4cf144e433481d876720da2c641f1840115ca40ec3bf8b2b1f622ca432a8b2d0e5641bca0d899ca0df1534ba7506d8806418633e945ca0b319f45dd5057a9b62b4a7f1d58b05c91b663bb8fe30db140ee7d88b29207619347fd8b2b0eb64156389873f1642193c58c9749144d40ee927905716562cb47d88b290e561d4481d88c30f26415436d86d50d42161c2f685f1144e0c4c1048f910ce20b1c13f8311077610ccb545057a252415681d8b2d1642415c82a8b2aa0af3ec459487330ea2230c3c995b0a0ab3ec45948b2d0d4e1ccc70a935929b1412e35387331c2941161cc8762a083160c2f6503f8d3a1dc281dc4b12abd3fee7fd8b28a043128c04b495d8a8e257280ecb290e621d447fdc6550c82289c06c8b189fa340645964fcfa83e5e627d8c4db1f625582403c725100d3ec626d85870f0217dc3c08fb10d0638427d8c697144d3eb67008f7d07493e9e7d38ca50d5a32aa7d3c6a50d4e328a7d0cca9195e1a8c6564f998bfe1ab43184f958b02069cb074e738d2e0954a9291012a55386e5f4854d13cd38662fd94c32de64f1a70bc6a5258a4d5270ad32f0da9384e35386449c235d7c37e4e0f8b12145a160c07305813836392874909de560cb9b8517260642fa705d4ad1e59382606982149c0f069c7e94e058d26188a701cec11d1605746f44e0186160a1a6ffd481110137f62fd87ce9bbb044c9184dd3806a0fbcb88807a9b87153c80c4cd5887e565263ac5432785317662e81c7034e50348b68c750ece13742fb4c8783a2081263ac30f03ea31740e381a7281a12bcb8f9233239a5dda62ec5810b0e5032373c6e70dc21dc262cc16522a1314e0b196aa97d71df4bc74bbb88065cc25bad353028e4b5a59cc11d02161822548c347256529e63528ef48127024cb6e4a3782ca1bbc81f915093d3037c3df49cb838e01140e249678096011c0e4495980a60bac82048f181de53da465c5b7093e17ba464d10107060e92460c39523c122e68ff825f08950e2e1c5901c915713fc27e824e9143165493f489f8b2a4bf42b0489598be3232419c77d11e1207e1c99430903b1cd4aa49433250623640ab93a2903747fc3124819896e1b52406c6950f023e62403c78123951d1608e874490031a5c12994f48ffb047492247fbad8e55ec8ff933d2c051fe609f833b29811fcea86834e8fbb4c7c31247cf87d2184a3e6c6030cc658fa246c76909191f263aa816b0fa623123dcc3230d2e44ba3d8c72b0e5e30b4396842118dd1e1e12896a08e8b097492246c1a7d61b042a6854f17b91ca6bb897748df7129c96f46c1a7d61b0461b46c3899e3ec2360d3eb0a962f9a35cc59118a51ade613859b18b11ad662e965118e9195e32b89f713aa14f44f246b383de433a32bc6572ce2272a32bc549289519264dc89bb0a9227122b1c4452516158a322c64f0bf622aa320cb210ca62ca231ccdd31bb9189e27797448b5f0ce4085924a8b530cec162456d88025c8a225c69b0c4d0c163898715242909c62b683050e8a1c5413891ef2a0d09c622582710e2a1c5c3a282c515fa169427590ca8adb4764182456989d65a8a225c7170e8a0c1457791f104a229aa1aac71523dd0c163a287170e2a0b142b4835504e21d1438b830517f254ec2b69018860b15a438b83050a7e151c225430584e2406445d8f890ad20c1406c954314f115b65fc96a518ad15a63a28355185e036453543558e8a1ca438b8355117a1d4c2b48bdd2ce2477457745698e521d4c38b853f1f0e112e22589ca88df038c84e43558e8a09c4182846f10ca220c39f870b0e2e15a42b6835514d6308c2d785a9174630cca048239069e2bba2d4c69d0b523e822d7c11315dd16a634e808b0b1a07240c98783238a) (q (ReplayFast.packedGroup 6 0x293404f8b2b03ee2c3c3208ae50a92240c48287b50db63894a4b901186aa2c8404f8b2b03ee2c3c3208ae50a925e6c82b4e25920a240c3da87b30f4e1b6c526809f165607dc587864115ca152458c8e25096212dc5698755117a3fee5138fdd9632293404f8b2b03ee2c3c3208ae50a923ecea7392589c4b0d545908a4d013e2cac0fb8b0f0c822b942a485dd144e21e4aab807f0ce22b4c0458e248db707dc5878201133a1e741aa8b21149a027c59581f7161e19045728549215e19c40368dfa86ab0d547d945f389ce47ea1aac3e3013e2cac52681f7161e1904572854926be230c3c985f30db62b4c51383c706aa433236dd35f11861e4c25b86da9f67027c5958a4d03ee2c3c3208ae50a924d7c461888f117a212c2858703278e2cb22f9c1f7161e027c595864115ca1524526935f118a21f4bcd8ad30bba12c42f946ab862a1aac36b4a4d8d96027c7fd8b2a90f71a84adc46418d96027c595887b0c9a190432a8b190c06101cb0c824904b63dfc7ee487b90f62bd45268f7b9ffe2672526c87b15ea027c59581f7161e08042a78755118a21f4bcd901090f7027c59581f7161e150c397874f118623143c9887d10f62b4c25b85dd0db70f1c36d487b813e2cac39781f7161e150c04f8b2b0e9e231443e81f7161e21ec2ee8a2703f208049428115133921ee258887a8ef70c4c1aac4b10db5027e5268b2106aa07dc5878b2d0e661dec57a885b16521afc353809f0b1e3dd62ca9070813f027c7ba477b949a2c84596873306aa07dc587859b013e1dec59486bf0d4e3dd23bdc1f7161e166c5268b210e66289c1aa877d0ef61a5cb7f867f2a7e2b4c8ce8b03109621945728fd910ae3dec84583e308c22c640c9939724921c6cc204a4d8e7e29348938b28949b4074ad248cb8d2e467243bd78d01cd19b68168715224d0d561aa8af510b619b44ce8399165207dc58788cb16060d5457a87410ec22cb42ca867b16322934ad28b208cdb2ca44658b0306aa2bd43a081f7161e08042a58ae522d62b4c25b8b2d203a16547d9876110ee19b47c4915ea03b0e3c80e48cb86aa2bd40fb8b0f165a216c59488cb133a152c572916b0afa49c4569979507c612dc58c8e1320ff108459048cb86aa2bd442d8b290e824e641c8901c86ab07dc587853d15ca0d542a2968713390d560fb8b0f0a8a267429e8ae5160641fc56988cb06aa449a465cb2d03ee2c3c59484b71196234c46c886510fa422c7d9819303f2400e2c59002a0ff07dc5878545133a14f4b368ae48f9304b43e45079a0fe4f0a837c73720ab16549cb501d965a07dc587901d0b1e40ee2cd8595206341c457a501d965a1b2c55f920b11aa236445f887d206226741cc901d165540c60fb8b0f040259ec57285d70bb2151425b8af5202345ac5694627873256922edcae515ea139c39781f7161e152490645278b1e2cb4395809e8773452c21e409f813e07dc2ed85210b7e0ee4594852715ca13c42be86268773176c0fb85210b7e027c4ce901116560ee4893501183ee2c3c763c5451c333e1c462887d2da521ee20085f3a19a289a293c4e703ee2c3c4ce85450a4e1754a45887a8a4f07dc58784b715a6289c100901101fa490a04fc1f70bb614842df809f1652149c59581f7161e150c9e188c510fa17540fb8b0f0a864f0c45d8855096e2b4c475957f15c9149e04f8b2903ee176c29085bf161e232c46988d9109621f429384b70be62b4a465cb2d03ee2c3cb269075164253641c895a48be707dc587968715ca14f493c85d701fa07e49428a268a4f07dc29085bf161e5a1c572853d0ba9027e341815503ee176c29085bf161e2cb448189050be6449c595854321e24f0c80f88bd1176231417d884b10aa21f4b438ae509ce494c96497990baa51f429381d301ba00e406090f3013d17ce2ed8b2d0e26232c57285f310662caa2f9c1f7161e14f43658903120a43c492993c3203e4b241f188bd118a0bec0e993a1109621f458c83770baa51f42f948cb83ee14842df857d0e2a189e938902d07ee58b42bb81ef2be9176e2ed899d15ea189c4658e1916563b1c0fb8b0f0a9240127ddc4090a353b1e7638a269f6353641c68fb09d8f189c46581f7161e2cb41918ec69f630ebc19d92289d8f406480f88c50d4221f48fe86f68bb7289c0fb8b0f1196189c57a8b2d0646176c5958e198efa226a2edc2010a9e406480f88c50d4221f437b84b10bb5232e341862795ea2cb459488cb163238645958ec70c9a189c3318b208c4f07dc58794c30d4e235c81887930a922b94313881915a53b1e70c8b2b16522cb40fb8b0f08422c8432086a7206215242a78ae5133a48ec2778407021204648ff8fdc9c331d0470c8eb18cf6553a70ccb29165a386433d8b212986236443e899d0e8207dc587875b0ed20804bca967915c938663a087230cc2180c212852f0eb61d9cb8393cb0e3e013caec4283850608da465cb29149a232c5904e0d8d3a49a2526cb2d08ff193c70c41f787be2cac9578fb116520f7c5958b2d0e7e2c8435386bf0e8207dc57a8743157e11fc3428eb10ec604b41cc899c88ff0f7c5958fb11652193482a83df16561934b76447988f258b20fbc58703ee07cc52683df08fe2caa526d29522d2054410781c4939719f43fd43df87be2cb2410d2cb0ea10f7e7d88ffb1f622ca40fb858f14fe) (ReplayFast.packedGroup 6 0x54ba192c08b1c1a0c74192858d250a0724a3284c701f2129c9229572a58f1e04a4a52c581d20532961d58f02991f262a387c8a5074a0c1a752bf824247c438e851aa57704848f8871d0a314abe957834ea56f15047ec52af8e3a5012928c57d24a14a9eb76871528094a961d794eaa53b41343cc91b6a4a7194c929529b84a24912941c71d0a3949fe12891f0a4e71c8c34d85e2a4db0484af252538e5a494a934c6a3013d494e35188208c2f1c0c30b524f8d364d0a91fc3b324e9208e41183c8a087410c320523b8226313291cd6d51d3548c619a94eaa43703f4bcc521581fa4c5a906c6a30da9481e2fd864f0c2547f62c1922ea3db151c80c51d987461c7a8e6c4032f09388633c84070eb61d9c3b48e209d631d0475851cb8cf2586c33c875b0e2618928d1c6a32343443436a519f80425e5c8a996a080fb118c03e4195a7aa06528cbc76b0eca1bca793c6cd0da63c9a890d4d522422bf27b7c7650eda17b2770cee10ba63dba8c9c699275d387e03780751c3d461e2b584a72c5540ee397903a9d4b160c28f46c19efe147232bc6c10cad3a4e7438ea5078a3a4a1f9c50900720fca8c1c71f22e313fc8b8517d841e161c0e2517189fa00928b1c1d10ddd457e24a86d1097d45162fb81e90bd9450e39692cc98a33e0c6448c510a7a30728a0c2d32dcd169e0b085a69fe314fc7f8513b8952115a849c0712125065e0388196a25b148c32050bb817642ea890cb150b4a2bba88ed58119014436230868a9f173e047c594f09db3443476c85cd2bcd44362e795e6a1f704140e150f389ee14ea5aecafb0a7e2baa4d4d0f316ba26d429f89a896bb15042a68b5ca1e7269c5a08547169d3c867b686cf1e4143ae6548caf0c9e3282646cc210a963232870d5d912c943665508aab0c9e2a6286bc02b0172058c02e50d380e60ba43da4fa78ede1d9c8134fa19f4e3e8285ec69b0cea42f49d9933ca1a31c7427984f52b0e47c2867c3e92a4e1f3a865c7170e36192a863c08b0d3a542a861c7330b2a1de285fc0d9164d39162dc97b49b97372c0b08e449b8b057c6e250bd8c4247fc1308628a09f533c827482b80e2157424b882aa16f0914a4f504f8e92413cbdb50b589de25a2854c84b262d429e7c492e4a14b1534aee50a39912152c60e50a189aa1bf284ec67b2e91422614b838485e70bdc1798ef6a0ff0c6c875507184aa5152836c6f508761be282dc0f33019415e27585a50a4940ee398872b16bd31de960873d1725233e46783c31fbd046662f8c768213042408c80248db7073c36d4f998e663e625f5c68117d5314e0e78c52a06300bc049502f8d26551a1d6c2f70759408639a9548a03b1c94bd0501580e65d0257ac1e923051eb600f8af4846b183c11a40e18c1e03820ecc1d90f59404634e906c90671a04419500b8c8e4eea034c0d700d140161c997829ff75d94bb44fdd80525c920bcc1792e113f4624e926c9f6312a4a264f7b82b65b8a7bac6832d011ce63a68738920b1a544824e7f8efe520a724c4ef2e6d389606a90209bc71d249c24b2d86825782595c4a72cb52ca619f9592964312bc9ed4b19892a5a12587c73f205d2c0e0f493f695eb0064ada444d866a1132334c7350cd12b4e0ad8de28e731cac39c4a4d8a9259c24cec33d2b1924163be900a920739fc15c46b38ade1aca3fdc04b20291b6e05982048c83075cb8e45db804210640a7437986f20f6a2eac5850bee1d9c241459d8f961fdcbf391ac8b3307b4954459782be422205ac0b520b601e22c9c5830efe17b2293c11f021a182225ac5850d32133c201848286ab1e04aa041fdac22186a0fbc3e90a925d3a04fc09f165607dc5878b2d0a4e40ec04f8b2b03ee2c3c0fe85430a92153c57a8f7b15c907f659681fd03ee2c3c2eb809f1c922caa0fec09f165607dc5878201133a0d5459684b503fa164c7d888ce8b272cb404f8b2b096a149c0fb8f75161d12d659684b5013e2cac0fb8b0f15ea166c2ed41fd83fa2c6404f8b2b0ca241fa25ac09f165607dc5878201133a3ffc57a8355165a166c1e1878c83fb07dc5878201133a07f457282038b16045491c41fd84062bd40fe8b290d2607dc587809f1656140c2ed858f0b222c0cb4f86750ff5080e1aa84211642080c45d8f8903ee2c3c100899d1ffe2b9425a884b03fa2ca404f8b2b165a149c2c9921b157e5364b5c90708b27139438c94b10a1512d61aa809f165622f47e8435583ee2c3c100899d013e2cac2a18549200a2bd2101c09f16561cb43a941fd840612d40fe85970b2607e41aa86da8b2f293404f8b2b03ee2c3c3208ae50a92534c0fb8b0f120a12dc56984b11ff507f604f8b2b03ee2c3c3208ae50a9207f42c98905096212dc56985970bae289c7ee88788b2f07dc587858f0b2e167481845939206404225ac09f165607dc587864115ca152425a89030baa163c2cc859320612416526809f165607dc587864115ca1524513890509730f1ca4c4203813e2cac0fb8b0f0c822b942a484b90406240c2ee4355862a0d545138905949a027c59581f7161e190457285490eaa505c45e84b1096e3f745694355813e07dc3208ae50d961c8c513869b06aa13a4581858122390d5604f8b2b03ee2c3c3208ae50a9229341aa8b210eaa22f4425869b29ae142a481ca4d013e2cac0fb8b0f0c822b942a494968db7))) (q (q (ReplayFast.packedGroup 6 0xcfa213ce1b0a7e151c4eb433f8b0e47cc91740f5884e03d4a068aee81eb0cfc3ca8427083603d43a38281281a541c4cb8adf23da510483b88bb0d423aec7c693b715f9109e3ca833f01ea149ca06950715b6510462386a1084d149e295833f8a4e0cfca068afa8a4f503458a433f867e279c07a8c75118a21f420d8747281a2bac4d1872520ee0804b1b8b0909e22674293871e867f106c32683790e8e0a041c6833f00da5e7415b83232b0e28b2526c58f19a914ae32682810a86406445d88551f121cac87890210b360ebc35090cb0a55279e5268c390a9e279a526c5432b9114aebab81270a5503d63ca864d01ea0e1c6238361075e1d1c1408a4d1e323e343c686a12242192c38c82c49e33293457d89a3162a0804814907901fa55348904c4785021d1c84247f7883e02b23cac79506f103d6a0683790f2a293420d82810e8e18ac36583530c9a3c0c07a8f192f3a0bac0338273299e1fdc1c0880b02f23b3405f831881eb19341408323143a28b407a8a208f2b19341c6806d2f3a143e19180e689f307d4056437986f213e432a865117aa1e1c54f437988421d343ca84f917aa0e1c19986550ca2311c8b78a071f0e22f4425854706f2497cbcb97030692467c51e80fd023a3044123908109ce0ddc636850f178245c422883e3099e5a2c8df516f8f2a45bc27c50ad9f2210f23cac4f90f2a1954a068af68f2b1e5414084f90caa1934a06899f1f0e22ec7c4899f0a8e1cbc3a3833b210a2cc41d78ebb0eee1e3458286a10b1e192c38c92208f2b42b41bcc4f90ca219543ca8379140e320c62384f90caa19447c388bd10962f54bcb80fd024249e4608437989f21e548b7437584fa09e41ba8379004945be1c48bd481eb139c2cd85430e8e03d283bc58b0e3a533c292c409240103d6292871b01ea0e041d781272e75149639587470c961a842929077274d1e568b78795285550c62cd8e18a857503427c865505021d1ca1894410d4250aaa20c58b05021d1c326864b28671c642938518a86313e432a941f2032231443e8ae716222bdc4cf859b2cf550aea0f8f8d075e4212a0fd41f186a151c4fa541f8a9e150c4f1516f89f21954a068b308f2b0e34326806d05020adc3a3833f083642dc07344f9a2de1e54a0f942b1922327c7f789ff09f230248e38b1a89f315343a48b1b06665e5c1c3810b01fa13e451e542b8ca6507c64a941f0ca61e548b78fef13f65404630872b285630148e38b16a857420458b80fd2f2d507e210916ea833013c15a541787ee25a282bc72f20ad043e0878024a6f3151c29f89cc867f0cfcb59516fa2de1e549bc8c3f282e27fc7c388bd10962c6cbcb83872e0603f498a8c08a82f0e2458d53798e72194c61d8c950ca64de463084eb0b4a505c4fd8f8706762142a0bc20f071a01b40c880fd022a40a460253798ca64de44fd8f8711763e249da83af1292502a9bcc65307122c5a8b7d16f281a2c6a8b7c795215a45bca0682810e8e4de484283af282e3e3435283dea82f151c578505790aa415a9bcd40d163d45bea068998a20f252404f5085867642141d350ad871a083c14087470c9a106c0368191031e5e7415b8111020a04fca678609004a43943258227061e107c87e916f015a17bc0d382228f2b1e5463e865318f250345855085ac860e123cad085220e0e244ff979702423024a0b879489f313e439687270ea6420445d8c651f124de464b96052159505ea0b8c9e8f2b421488397970242302407e838913fe1e5461f541784021cac964858f0b2a4b54632540d8e8e0e24199919f070e0a041be83810842581a4cec72509e2267428d840908020fdcb4d5153875e43c2883cb1b210b421432997970f0e5a848a9841b15251e563ca93148d83043436050858ca62c5c883838d210a153c2a1940ca10b2c7c140833b283242141009416a8330ebc1d397570842590a883c653162e441c3a3833b050254c41d794190a92153c2a189cd13ba162cba8852724555066a0b8201163e42167c690190d9e4212a0bca0321e2503621089dca20f54c41d78281220e1d1c19d83810276193420d806d056e42dc54d90f114d92ca65949626a81323c4abb53f789f24fe29f5c8bb1f1222f444b8a7929ba25229edc8bb1f1222f444b920b0b1e50aca1782bd087e472404f50f3834e0cd491892cf03ea2592850c695214116c62d890f2a7ab1e0426a85850bed4f3e09090d128094f36045858d038d1e460968790a5fb163497e53cb805a4f3a6facea31bea057476a53bba37638429d7c8cb01cd4a0e2a1936e8a3b147494184f509e609741258024a75707940a84e2da7564ebc23184611c594ebe79984671c5d4eae7188f3f08ca3cd20d2c58b011607240d18745248a092c0d253a5824231323bdc77b21994e8e19a927ea74309ec9c5539d832206341038152a73330acb82539782425e5a9c6c1ed2bd51e563ca8c74a70b4fc4070537dac860dfa94dc0fd25354dbe2c89078a39f1cbc29f91cea6db0da45275359811647ea9a9c2bd06264cfa997c113250922261f481f70dfe1c044448612a63f555ca2c52fd811646bc0e4843f2b514bd611c881ea5e31a7404582e297d71a5c5f552ebada248b2974c71d24594b960648328a5bf08e496bc0fd24894b4e2be83e0a59f1d1496650fb834643ea966d42b24420b248b852cb823a) (ReplayFast.packedGroup 6 0x4aec28c84f5049d207e12c881ea5931cac3bb519384b2464a943c3b3129149f6258941aa4530ecc7b350a18f024282900d60b14f5474e1ff946ea0c302941944ffd86060aca739caef2f322b7a303c2bb06ce0ad2124c2590c0d03d612480f5080e162c32690572b32145a524c9692b32415a1b8c58b2f2909261248e7301ea0dc43298ffd1c3229245714ffd81ea38641b88653049203d47fe906086e339cc07a83711c322b9a1b8c0f51c3203d4739824916622bdc1b88a28a0c32bcc5938a2506e30dc47b44ffd849239cc52480f49ed31a6c8304a49ab7219343a38281095a5c7cae690e51ff91f763568f8c89ab4cf431243df8ece1352124ce7301ea108435f82490fba29243299201245215348e98e1922a60f7c5938ad116021a942228f68a45303d42108a490ca6386457152019c32266a524c0f51ce61f7412484210d7e38641ef8ae71662267ca5c854d23a6454c5248f69aa2e3da28f6c33b2521474e3a48699096a272c0a385b0a2a7545c8d547dd81ea39cc21087dd04b20954514865314491f7607a84210fba454c32996a10c9a2eec302809f161a2b4459395c31602289434d87ad1395454e7398249209e5a8473980f50c9a2eec3ee860522a61a6c31489cb07c62b9c5888b310f5a2c1452494b6a2a739cc514504faeda2ffc2a789d294932b5404f844516091f7607a864d0c4a1c8ca3d87dc8493050c1c6874901ea1c8c3268a4904b609247f7806d2d76063c478853b083a10640f494cf209e17149ad91bb0c3a10f2524c38d0c9a01b415b827d149141c612d8249004904267bf8108896b2f2c25a4ffd8c061d1c391864b083e3ff282bc6250c521c64ba547dd8c9a4cf49d980e68c0f193431287dd0c0a181c0875041814602ac2714ffd8e8e5adcb8f92c32ead39ce07a86931ce63b1e391923282130424a024e7381ea19340738e6786461a4c838842b0dee12b47394e1984b25a826f7c5490a7e2e8a6e1d80f0de5315e4ec8f50850b1d1c35e82850c9530c6601854317d129beb169572911737bc73381631d99136626c84c70159143e712818886f301ac1dc43758c1a4cca07ac0f50a1e0dd41bc84db0f0241041aa872527e2160c8a2833b23ae222a287c0f506ea1c941bc864d0e9213bc99190b50f7247f41fb81af20ee4bfa07ac37906ea03d432687b914de5e7c2878c2715360de41ba979f0c9a1ee452e8a232f2e03f44c09019117a212c98a8a6c984f4de4bae8bde94df0de41ba864d0f7203d4328979f0a1e03841c4c38917c2151c4e7450f8b0e136c32687810bda45142db90f70dee0e0c88092868713153429f89de86eb0dd42878389272e2c2a287c38906ea143c9cb8b1e8a1f0e241ba837914de143c9cb8af11332166c763450f8e4a1d242874a6f87120dd41c68ffd1ffe29bc551c54315e129be1c48fff071a0dd4b4385bf2a0a3d421c4ca6f0e5a0dd45518c2719022fe4617953b071227bc7c388bb1f12415c62b93b5075e1ddc3568c7a87130dd461383891615309e55183751862309c5018c0d18863e1c58f88bd2f2e212cb4b4c2798620dd45519479184e2734a188bde984f0dd45378aa328f230c46e1859b184e38644cc4c27870e309a6e1c9dd15e208041c38787089a3b32618c37518620e2458f4c3186ea2a8ca3c8dc317be4f0c87888bb075e415c6184dc386760e34537872d06ea0e24578806d030e0ebc1d393b50326474c57f4c2789ce166c3968c4d01fa49f493c41878b36139ca66925b201a03f4093818695470dd45518c2716152a8e1ba8aa3184e2c7a551caa314de1cb41ba8c2713322b8410092c90b1e165496a8afe98634ed45f64c278f0e039a551c0f524020de2544c9ef0a922732537c37501ea2c5c3c38a9286eb03d43288375164e1e1c551450f89de4ebc2c5876724564644292810d07ee51bc3fd80e726024c0c8f643758ca203d41ba8b0d0f0e2a221bac3750ca203d42878c270a9e29ba613ca6f0402370c462887d24c630c42eb858f0b3623f46134c3194de08046e188c510fa498cac1916b0b1648ac0908b01034e4b4a537d3971335143e19d87291862143c1008dc3118a21f49318a6f17de2f848a994ea94df1cac964859b14de1e1c5794c318e520cec3a4850f0402370c462887d24c630c45f78ae309ee069c393878725fd30c639592c90b1e4b54580878714f9143e4cd878713050dd61ba865101ea0e24593437586f203d4900838d0ca20dd49148c310a7e143a914c38d0a8615245f08ffd15e50dd607a83750ca20e24586450f97f63ff4586437586f203d4900864d071a01b41c492290e4a0454add91ef031a102427a83750a1e0ae2914c72b0ca203d4579859b15c61e341e192c8a4030cec1c69229083a311c9c08f74949301b41c68a49083a47d28f6c1b505c546fe0509436a33f01240e5516f8f02410283cc72509e21c7a814c7251efe567278cc409087a00fc28f4ebb8996137c0564e1b87c63f62280c41b0a0260b266ad47117f131d616482de988f0eec1de80ac98731dac3b286fc82470ccc1b4814d01d20d2a087c123021d2c862e381ef0aed26762c594328f2b0cec9be83a689ab1dbc2fb43558f02193434a84d506aa38449ea45b98ede1da437a40f5884203d2295c5b90b7a2c82293c5271322151c56d45278a7e15344c940f586f2107c07a84db2d62)) (q (ReplayFast.packedGroup 6 0x161c107945103224c6e94a966e994f096419c83930691327e64f8651194d4c060d38964a513325c6488c9f23d31ab47c5510192da476c4b050e1a89e027a19cc71b066e0ce499e966285af0b5c9444249880e092280fc14f14a213d4a024ff1add227fa3eec18f0fba60327f0c2c9046d128e2518f7e8f9b096c3e64c839fe22f942a689e2935f26bc2a4854f134d31f663e865119053e7e55c854915652e0e07a8b7b0ca22e0a15dc30d05753e362a4853f15dd2f565ea8b1a9ce72d542a389ac9b932bdc2a3899e9adf2d1c29f8b5498af302429f8c3e985b1a9464a4b7f880e3da25b2d13509e625a23eec19101d2063a251c2c927410d3607a8b4d0caa2d1a15dc4a30d89054e1a6815327460aea280c4072c2d0aee1a683230576054c34b80f50e9a1934400850118611e361758a428d9307b482e45758812012c28f435186a251ba280c2451efe25ac08690b706a30fdcb7a42bb869a054c400899d05760b24122827b068208da15dc41b28dd06a626880f906464cfc37b95712201054e0a9834d09a243341fa80f501f219342c683231c1a55c412281a9216d054e1a6864d06a20aec0a9869701ea0c8c12897bf0dee0b9488080a920ba50540da924486a30aec0a9834d01ea193419182512f7e3df41a84311a62e5e646164145a82a05148f442bb869a054c12897bf248a0b2499141a980420064b49915b0351070e02581c28353008400c81a903460d0c87083ab03ce0b4c0e34153869a03d43a6864d1002081c0a984df00d63dd48a09380840f0c8c34b80d904aa30c20a9c34d100219343dc83230d2e03d43a681530dee1a841038c310472140418882ba8a031934a258d6f241d0aee07a95d305761d4a188d2cd034e12bc8a7910107510aee45d8f890622027c7c582ba862303d45bf94312e7a2d943288b62840f0d34191864d02a61bdc40087b90e9a0c44103914100da4c02188c34d0646193437b86bb2a2e1402103c6a1013e081c11c82bb203e108489042bb96122bac56c94e3163d081e07a874d0c9a191cb734153869a19343dc82bb02a6443c3288b0b0a922b820a9c153069a19343a680f50d2e0c8c15d8c31048a20043dc820708325a6a103c0f52ba612c410383af0622027c2ba8651161a2c9c2ca8b008aeb2c7c3ee8b16840f1064b494153869a0aec26581530b0219343a680f50d2e0c8c61888010f724b342e381f5040d054e326834d0f720aec07a8a9d0e9a1a5c1918c31096215d40a983af22420c467f0878d1629054e34b8323099602b416382e10b8e06a41d483a502a606d40dc81b10e221dc4372831105160a340c58dc918ad15d605380f5153a1d4c45e884b0c9a1d341a68697064630c426584b10f721b242dc8207271a03f48908fe11ce5081e0cf80f50e9a19340d483a90aea07240e38207256530c6b738f7d05bd0aee210834d0996545c15d85018b0206ac7cf42bb8c9a0d343dc8f8d0e9a195c26588011f3e081c15d8245186207c428094509863067c98d4501820a556215dc74d0c9a0d343dc865700da2d5c191869701ea5b9c16f82bb057a140435093970a2b30c42a48514a72f027c89095671de914063a6864d069a1ee432b8207033e16fc19186970dea16e43b2966f038a51a4082839d0a013e36265834d1f3e10847c64f9f864603d43a6864d015a1af413f82c721965b9c20d83ab034642da7c6c0f5069a40ec32688010646067c9cb83af03ea079c966940d28565e9c15e82d3038e16e435087531f1a22f444b8f9ea857106caec540da72e07d41a68801259a079c1d7819f06461a5c16f839d08660d34191869705be0af43a6864d01ea5b9c81d82bb0ea622f444b940d0d423e347cfc09f15b23e7c584540d8c9a0d343a680f507360c8c34b86f50b721d940e281050a014e5e0cf834d10024c6e20d95de900302144005141887a106c20a45759efa45020d5c1ab263615d438e9658a63706ac2bb41a980420064af195df058e06a4056425d84ba045c922516f8ca2277266ac13d28a12d5ea9d8cd4953b1cb45ab49af935615345a246b78d6e1654a57434d869a16de39183898d265b2a1a6c34d0b1603d432680e709b61e048b791fd1e324514a0681a7035e5004a024355824243444b5434da72e0d341aa942b2f3e51021aac34d01c22a6a1a6d39701ea1d34326944301ce136c3c0858728aa4ab42f6922f06aa45142c789af069a194461385b723e643dc37b838306120c348f483a52e7e5b9c1cd871d0e2e0d0c13282b9003a01021a6c389241654044698a7d10ca0d3454e8a5f09d24c6a4d7c0f5135e50dc2a68651168d51569cb80e1203222f445d88971f124df419a8a9525222a4aa18c0f52861512e39486511511510ebcf80e6a88351043288c0d0a9a280aa20cc150a9a282aa1bc0f5169215344d74b7f81ea2dfc3288b86a86731e42a789faa8632db43288b6aa857505c3288c0d0a923202a0bcc150a923212887d10f15c52a26be08a88a81b259438e94172bb14e9e20483f72a190d2e7ff811523de13d49ce411d823a095c123834aa72f039c26d96b1083e0cfa9bec0e114450d4621982b4823b0d241a8811d2a194de6965834e86974b2ca86834aa647106c96553018842195a969c3350456478c1d252bb9d761bda702c69304b254f4702871b04c52d5e397873116ad093e2c581212d06) (ReplayFast.packedGroup 6 0x1b0e1fa86c29517326c61e856918c528f6bd39568935340ec3a68c83084e26a49438a68930f013420a48b19dba0f147b147cda57e4e9c8f8475382b23aaa302cebd1cfa3b744588dfa88eb17dc32b4377825a2a2a138c3932a1a28f2087c40907ee043c7bf940484933c9c790415384e2054c07a864d0e9a09241bb8a2904aa4eccba480d920223da434d87190e361814203933d18623eb457387ad034637641d582d108ea01b408290fb2b5e0ada23ac74d0736267c15b854d086e3bac7a48f411c6600ccbd84377849209c407a864d0ca60ddc1018475144a4eccba490111ed218141f1933d020a1eb43a9820f19aa4e023a9cae3161a2af4b0a8b0088eb536c06c80e70b0e083c2109381020a272c3b38fa70be2137426495352692069c2e443778ca60924138815301ea19343a6839b06ee289412a93b31ed21a6c618831b050e10bc15b43778f9a50ac06c84752c32106c1bb447581b2180c1fc837708ea3f4c0d1933c88eb09ec15982b7046e0bf4035832886ef56ac838424984e2054c07a864d0492329c12c8339069e03f41bb826302163a3c40d8a6307c62e44a52854d130d0dde13882590c9a0ce41a780fd194e0924329826302163a3c40d83e306ee11d432980f52ba61d4c45e884b0a260d345a444759306153452f43778c9a09c419c8259069e042c131881b07c63a3c07e8ca7049203d4210903b257a1d4c45e884b0a2628c41a6ca611f16299a138c34d04e2054c1bb8bd51bba054c1bb834d1fe2054c1bb834d01ea09c45ea93cf2ec215345c18b912512194454f825121e64914b118c6c86ef03d41388153069a2e4454b8a2906ee48541078ae708422dc457b853f0ea622f442588652f325b5c23a437782a60d3454b8a2901ea09c45c8842118522b9c6418b710ea622f4425886515ee11d4bcc837701fa490c56a4c2981ea2b044cf874d0736182457b4b7182a60d3458d4a9784e2377407a8271279e054c1a684211722320c4d980e104a249143a980fd117a22ec462884b102a21543e989e32f322d344e9812d02d604b41e18a8bae420d7a4f1cb9113c62f9484090f3185126ce4ff8c09187e3e1c45e8a971096094496b9314869b0d340a993e3069a195413880f514461084578872f136648541078ae10a7e1d4c45e884b2f3203f48be49b381ea19541a68abb15e226642a3809f1f162c7a304d01f12b90d3613886530caa03d41a68b7728160cd48ee89fb279e30142a68f8b19290d3632a827102a603d4304900504a24f3c210924501fa26cc4d6834d1f9e2d524d9c655184e1cc43a988bd109626ccbcc8c071f1630324d9cc27187a1c7e7c58c428c13195407a833523ba108451c8271279e19546138a9509473e2c54d421384a2491419a858304264d1425185170c120fdc087833784f63f82138c15301ea09c419b8ac104e203d40a9833716e210444d9854f1706039c1aa8251069a491407e9209084259ec5ad858f0b224b3c5b3433784e203d432a8abb01ea1954138865316ee104454589ad16d6054c073820104a20cdc922834d01fa4824210979b16aa2cec7c384e70d3a4d62138c27102a61c7c073900527c51c7e1388ecd0e3e054c94d80e6a5fb0f8c97e529b8e62401490a8b1115ce15243a988bd118a212c432887d084211d493c80fd2f322bda93cc581272a49040fc80850bae163c966447588ea143428580fd07c60fa456a92fd16094856add91ef08120fdc27a90b709451c7e76681530e3e2c6a7d1d34712913b3638f865501ce09c458584210caa027c5788543278622f4462884b10ca21f463e8ae109ce3f64bcc83e301fa3b3457f9395248607e4bcd8ace9d9b164497e9423159d31f6b36968717f32b3c9948afe8e3f09c4208d00501cd09c60a98271082231f47f88fa3117a2314425887d0e3e2fe49f14c618b1648ac8c88525021a0fdcaec90b7004a0b241d58bff836a0b725fcc65102a63fc463e854f066a039c93f82512ec24914b3d80fd0b1e4c5c9678c6c8e3f054c13893e302a610441388ff118fa3e8c462887d0fa622f4425854f01ea0cd4073927f25361c7a208c2710caa194c58b86530caa09c44fd94331f0222ec42a8c79082230ecaf98c61118a21f43e988bd10960cd4073954d24fe03f47bc441184e2054c32a865328663e0445e884b27c61954329943301ea0cd4073968f24fe09446308c05242a4912138c27102a603d43a6839b17fe10448278b11133e08042108bf915ed10460a9827117fe1cc421084110ea6231443e8b11133e2bdc632c2010bae4dbc2c788fd16092ffe13880f50caa2c2c21089990a9e1d341cd820115e22fe676693ab12b909c6393873102a62fe41aa904f01ce094419a924501fa2ce43a988bd118a212c3e9887d04e210845ff89d32f32278a5ffc2010bae05ac2c7812d259e2f9498b8c288e3f0cd44ff8c091ef24c5cb478c6484e309c45ff949d0e3d2fe6398865501ce094419b8a890ea622f4462884b0fa621f42108bf9248a03f47bc89cd24f227727bcc2010bae05ac2c7812d259e2f7c612d31718492fe65fc8c2f1ce74b5cbcc4337a4fe4afc9a2833708123de2208d41f0caa1042545c4211ce510465458410a72f1a94810538d93fa59245014f8b8d4a3e2a6eec393041e3772747d3b30b5e4cf445c4a3d9d1e007c51e517da8a24a548be538180da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f418842638e62054cabe83e304c61a54268858d0d634e1c241426382a63e0445e955711763e2444b8ba7066a4a445d74129866a1a0c094826317bd04a6341873102a659d4abe80e1025206a45ca412987ca08e44948727248a4e1407e812882df04e47c088bd0e62054c3a6839b02de14a457886af8cfa3d4a294c89702a659d42fe957d2aae08e41f18ac903f726a4070416f8272005c56d41399f02230c3c988bd112e220c00b815303f6048c0b781390a52139c7c088bd10961abc19cc2590672486c1a746af9f0222f444b873102a61abc46f89fb2cea17f4abe955707ce0fb445983e3137e0cbc196860504691abe0a993e906560cbc19686af13fe450c9298981057a0c4c12893392cbe0eaa357c5ff1f0222f444b873102a659d4abe91db2aae0f9c1f683e301c2181611c89a9047623748cc4529939e274c2ff914324a625e415e831304a24464bbf89b90d36468c9aa89cc827314a43418f81117622f439881530c0a04e470289fa8c0b139c341815327d20cac1318f81117a212c45d873102a604e4bcc80fd248a09444c04529939e1a0c70281531f0222ec7c488bd112e273429493e90656170e94889d68b5f3aec37e452989ca13ac4e48727066a4e14162416f9f0222ec42a812d280e05ba134ce1b0b8505be0968f81117607ec09188550e62005c0a982690a523e0445d88150e0e0d7c1d784eb0c0a05bc2d74605a4622fca2d7d23117dd09a609681fb02a61a0c1348eab02a24a545278a5503ca22c430282a91e4909a63c28e9c83f71d341cd81fb09ce271c13489271f02230c4478153133e16bc33e888b1d3a266c39885ff0d464fa41ab86308b5f054c4cf8f8111861e4c4cd920d09623e0445e8897268210fc4b9899901f2555c4c742698e9a0e6c096815304d2222c74e426992ba16bc0a88a4f03ca0ab49d841fb924e005c0a989c713222b9c571816f825a3e0446287d311861e4c44787310bfe1ac435791430d46494c9068631062e015c1348805057e07ec40187c902de1e7401597e48b871a4c2e1426384b21a4c131953c938f1a0c4e349b382a24a5452897009117053c94a8a4f30691fc6351862e8b5f25740a88a5103ca222a10ec5c3081654f20ffc5af2179039633b9616802f005c2038f6902a6249c33e8b64802f07fc00b8b79124e2e0404f8f3724d9005e1aa874d073607fc4938a9d02a61d3c45e89b30fbe407c74d8abb00aa225c4418153264217f49aa91db00760f8c4b4927109ca13cc22d88b31e82087407283cd002e1fc411d49b383fe2aec07381ff124e2a740a9874f117a225c44193210bfa4d5411c83e313522af40a98927153a1d3c45e888326aa17f40ff8927153a054c3a788c30f2622f444b89c715621a0c8d18ac08c131a5c1918683186107fe49381530c1219f420381ff1ed2039a304c6091366039a5fbc3e324d926ce304858b124e2a743a689b327460e6c5fb81530e9e22ec7c4895d132e56444d14bf782a6264c57782011fbe163c47e91208c13249c3a693cf0736054c3ef8a9d0e9e22f4441809f02a63d4c5fb8609085a25a493884f308b63d044c7844513292fde5fb83e326aa2bc25fbc96924e213cc22d8f41159211145764b6581ce07fe2038b6520ae0a8c7a9416d825a1f240b681fb03fe42e2357c5ff0d5e18ba358c5ff0d625b3a5f6cf7f05924e2a5eed14326a6494a2c4c8eb0b11292e0588a4a867319f419c41a582420692444c54911112f56061915e97231cbc63b4b8381624522280c6750a011ee634187b896e3160492043058cf20c1257ac0d515e91eb601087ac953f01c470f4a9786e6416a048c057012120d62488834951700846f14959817625622c4c5892f01292e01a917e90df076c43749e982ce27a2007c1d5001d1206063848093c7035487347bf82ce1efa4e3c74d0736054c7a949b394a24e624d4d2f11fea46ba493c66502a619c43a6839b1ea523ee58f8abb1f162c6a433cad515623e2c56c478594a25b140a74665ac260ec2251c6652c310ec6210812282e303f40b8412384ae048c07341398bfa04e2188c9dd185e3de45aa421382a62ff45a5821313a1095e1289245066a2ce419b932282531cc401d8755118a21f43e988bb102a2f7449389c704023f7c2ee816b02e202f4249812b025260543c2929f076208741ae421384021f2209cc4e72d9a58e2091c21302464f3c95e41238246084c3938257101a04e44338235062226cc2518a3890cf19948c9413984ae0cd410990d123e2048409c8fd70d87068cac342578426048c9e780e10622054c12b86650c060964b319463248a0f8c07e8755117a212c2898a31069a298a12bc0e1066a29745258a3914da3e048e788bd10ce212cbcc80fd248a095c7eb8f9503264802188ca3b14e22a545308f810cca180c45e96631096386a091c3350e8e0a041c388fb07020ef409142138e4e4fc412887870426491407e833501b22ce419b92cb06221a7404586c2862343cc0a9903b0ea222ec7c489a9117a212c19a8a8b13c62a5c188948518492a5e5cc89cd181a2f7c5a3847b17d9278e879903b0ea222f4425833525b22a5c9f589e313864c542b48bf2952f40ec3a888bb10aa22f4425831113ae2d445f48bf7025a13ac2944a8b917a212c0a98a8b152e0c44a42931f17512a5e60d8be30ad22fc2403c697100d) (q (ReplayFast.packedGroup 6 0x4a6094816b8246285c0a981230eaa22f43a6839b02d61abc44b888302a62aec2fe935526420f8c11c89a915661f3c558416b82a61d341cd86af002e054c0918abb0b161d5445e88832f224d52091c12302de054c398874f11763e2445e884b002e05ac10986650622087412c80e702e20c84922950101fa4c5c63993c518d50c860a987310e9e22f4425834c843b054c398874f11763e24070833882d7084c38f821304a2199410e8017024605bc0a987310e9e22ec7c488bd109605ac0b88339263e0c847068313069a45742588fb2869b4914a8080fd262e31c219ccc97191e4f1464d4321979e2f1c9e28bd282e3305c0b88c0e82d70944332874d02d6093e393878310ed05ae0a987310e9e231443e824f02d627f464b8c7b2cba2efa0b5c1530e621d3c4638825118a21f43e988c3111e4c7c4e0891f178e24845da85fb25ae05aa127c9d1182e2e6cb2e8bfc843b4e8c109416f849e1c9c10e8389024608740b74311a38e039a127c21d0246289a10ec32302a61cc4091874f118a21f445e884b0e9a04e410982511c1a4e8c3dc821d248a43cc07e931702a6316c6318889176508764e88bfd183643cc100926317e1084e04f812382461cc400b815304261d3c45e884b043a1c7c127825901ce4914a8080fd06223e2c1a6931715090c465319317150109a635f8f54843b1d341cd81530d5e048a109c74d024616dc09cc67704aa036410e86088247048c09c866504262a4c8f48a9a8427048c0704139a6fa048e00b81531f02230c3c981230272199410992891f16325435194e117ba10fc1348819088a32048d58c6884db457492984b718f1084e09c82510cca048cbdf8f7d057a0c8c7c088bb1f1222f444b868304260ad2134cbc523d22ef2109c2130d4208ee21986f6842753c434685ff192904e6091815311f61d341cd92768247048c0a982130cca084c398931f0bfa3e0445e88970f0a04e411d8bcd1f162f2211dcf811186223c39891e90fe22f5a109c74d07361cc498f8f81117a225c3c2927710cd05b63f88ad4827305b43a741238272048c52e80e10247048c33281391f0222ec7c488bd112e084c6028335252230320b5c20102d6177409586330c5e0d6458c83c88427054c3328f810e6255f40b688bd112e1e142fe88bb1f12230c3c98335035230447c58c1483534a445d091a3183d05b6461825106465efc34b86831efa221c15982b50d4210cca1a4139824604a68aa801682474df40a9812315c21cc43a788c510fa22f444b888326aa26442fe87310f0a04a43dc8ae71f162baa094cac715be0804bcd85dd15ce12c488683231fd5048e00b81530e9a0e6c7a986830e621d3c45e88830b1646441f1935511f5005e00b8129027205b45a589b116b23e1c45e884b0246096413481a91695048e09c816d02522d6400b8b4b13623e1c45e884b02462e0454e815316f2555c59e826d02a60944706831306462e2441086a7171905b6094821314e2084c09c816d02a6048c54e81290e9e22f4425801706722982109c1390e3e05b20d4ce1b1ed105c69e28c1a82db04a40b6816f81c22a520b6c017025204e40918153153a1d3c45d8f8902de05b46228c4b278a313a0b6c017025204e40918153153a1d3c0b688bd04a208ea0b7c16d02a62a743a788c50fa622f412883232f7e1ee43418f7d056a3c3c02c888b1d560d5c1ac8f6302de0e744f08c33069e08040b8416f89ce04b44598a050bf627f20b6c153153a1d3c46287d311861e4c44788bd11060944603893113a22f8c60785fb248a03f410987b9182e1aac9039439007605b4354862e8273027c094c16f02a604e40918a9d0e9e22f4425812903520c44136c269046a09b2188c153153a1d3c45e884b145e555c134826d84b228e2134d245243628ca0d4c139035205bc0a98123153a1d3c45e88970252094438f826925e21e1415e8b7b29e62dda134ca9d04d21d3c11d88bc84d32a743a788c3111e22f41888b548477212c73941a982a604a409c812302de06a411d8727064108ee0a981290272048c0b781a91466054c0948139024605bc0d48683153a1d3c45e884b04d2054c54e874f117a28e4aab8a2e83531a0c54e825106465efc7be8ef31e1e3c9410c82eb04da1fd43f6823d04760fb4abe416f8272048c0948017169217fc0a98a9d0e9e230c3c988bd112e05bc5a68a310e3e2f745a38b35234655f20b7cb490bfe2a74341816f035228c20b7cb3514621a0c5a089a702a61d3c45e88970f720c8cbdf81ff168a0af45a38f25040212e4348957d07d64a0c41b413982522ad43a6839b02a61abc09c872f02a604a40b7937d0eaa22f444b8abb0f0b59d42fe957d04c708e40fdc3e3135105be3aa88bd1576555c55841398252005c559412982a6005c7c088bd1106225c4618793027205bc091812904c607ec33e82591f0222f442587fd248a03f4085881b07c6144a38fc2590cfa087634d821c83f71c7c0fd8c3f18762f7453641fb9f0222f444b873102a659d42fe957d04720f8c0fd471f9f02230c44788bd0e62054c188871f187d0c462fe955717561fc45d3426397ca2f842ff914324a6295c15e831304a24464bbf8b950d36468c9aa8bde825305bc0918139002e04a4393826303fe0e22131c0170272048c1318f81118a21f43e988bd109629b412887b9248a) (ReplayFast.packedGroup 6 0x2d72094cf8d15b6150c56f412387da048c09480170e62054c3a888bd10962b8457883e7af320c8607e9380824704a400b83ed0e62054c3a888bd02464e0407e979f0e620c847c58751117a212cbcc8aea82530fb439881530ea222f4425812907ce2c6c5858af115c20dc47ec937d096212dc1f190cd159d0f9e09483ed15e22b84585873102a61d4445e884b2f3203f427388c510fa2194073869724f253ec5fc412987da1cc40a98751117a005c0aa81232cea08e4abe803b07c6225c8ed85fd11763e24425937d135204a4ac88aeb09ce4c7c1f39799102223bc8a643ed802e0ec439881530ea222f443281150b16147c1f192d915e231f458543b1822a4e021b8c4b922b90d5687b86f8869b008c19190b70d2e31d2087cea5021e092c957432d847207da109c587041e47bc08a81cb038a579494a8413081a06247bf96af21da4eca0d4c81f002d05c634d89ca82df13c4ae393fc802f005c0d4816f1362151c2a6854f16b22d2c5b78583216a1084bca83e317024d8c5bc416f82e206a400b821313a215244f98a0f0e62054c3a888bb1f12027c4c2816f141a4f143328a0482e31cc40d48153002e1534109875111763e242a78bfd013e29843dc866502e1084e0d48355013d06a60d48213065a26b44c6871f12e90cb610981a9065a269c0a989b70e5617f496c87511f3a0f8c1f488bd0472269444b89a912e90cb610981a906aa263210ec5832f29084e00b854d0352084c10e8ab30e3e28c210ec1530352005c4d78b5120fa1cac5598a310f720872109c0170352151c2c5835504265e5455a4213802e0d542c581530352151c2a78213065a42d41f1832f95765ce4562432d8a8e2ad2109cb6b16a610848c88f3716d906a619681a90e62054c3a888bb1f12084c4c594f10d5a10844c142138352084c95e8016865b005c398854d02a61d4445d8f89117a225c10981a914360cd453392910cca297a109c21303520d544b942138352005c2a3854f04260cb42c19795002e06a42a3854f04260cb49e78a1c865b0dc4535421386aa0d320d4c2130e3e0ec40d4873102a61d4445d8f89002e084c1aa87b907da0cb49c689fe865b1cc43a888bd112e17f48ed92d91f3a0fa41f1803b07ce1414459832f065a18121f6c9d7250e274a1d8c1a90e62054c3a888bb1f1222f444b874d002e084c1aa871f151217f496c8f9d07c608e44d4864907d20cd41d885c3139d06a6109871f0e62084c0a9801707da161c2a6875111763e241aa872727de06a46049287181906a60a9873125b20f8c3a888bd112e17f47ce82391352084c00b854d07da161c45d8f8911861e4c1aa8727066a4fbc1d881a9182a52eca7843ed866a005c1aa854f0a9a054c3a888bb1f1222f444b83b117f64a4460142138e62005c0a9874d07361d4445d8f8907da084c29389a329e21ab42d9c421133514a64c88549132d084e39881530ea222ec7c4858b0a5216cc4cc8213133e4a1c4d145b382a61d4445e889710ca17f496c8f9d07c608e4af290b512d249c44d48a51132613cc4ca845b131e5cd422285231d2d14a63988751117a220ca8384ef0a2e101c1f1935513310fb62948723002e1cc40a9875111760fb428085870a9a3e249f78aeb250e2b9a294c153002e0fb43a6839b0a021534398875111763e2445e88970a4e2b84a8085fd25b23e7456e8aeb07c608e41d9920b129226a42c78ae7158e55cc9f884451b1914062a7854d15bd0fb600b858b069a0fb4203979312d2047c38c96f5049a112a1f6d7952a0d0d360a980170b160fb42a387310ea222ec7c488bd112e220c3a6839b0fbe0d3485a8e4908420f8c1fb93552bb22c7c9488b16869b1cc40a98751117a219480f8af1159223dc47c85fd069a4b647ce8707065e0cb41f1803b07ca25a4938878909e62bb43ed845b088a3e5c9558e9687db153c3988751117a220ca8384ef0a2e0f8c9aa8b0a869b1d4445e85fd25b222cc1f1834c87d70b24af143898c0640721abc7ad034e5082190c74f117a225c514832115cd0d3627289688673054c398874f117a225c5738b1b06434c7c3c28ad486233f1cab9424f823e04348ff42138b1619d428090bd080e4ecc13086c082d7433472a80f882532b7c98f8acc824714a456d40178246005c0b581290cca2e04109871f1475084e3968b8902a61d544618793117a220c5bc9439240e08e41f1926d16964c7c59e8a3b03ef1dec706416b8246005c3a6816b027228ea0b5c123002e2de451d83230246005c0a981290cca09440b78b811c1a2dbc3968b3d03ee4d8c5fb8b4a8253048c55f80178246005c0a9816b0cca04a4109824f04b216cc45e884b238e540492280fd14624c5c51a424f8246084c0708a388427084c00b816b0252199409182510e3e054c2d995d3117a212c8e39501248a03f410e931716ce2d8c9f58b68843b2d345a393eb16a1084e0b5812902de048c0709091147105be39393f08253039c0b78129024605ac332801702a61d3438f8251066a093cb47924501fa1d5445e88c31096225c3c98213262e14345b08b63166e1c040fb4213969a57fc5a48b47166a5bdcabe416f81ce04a4091816b0cca054c12881ff06461a5c1728e0d0b6622ec7c488bd1096574c19a90f3248a03f40da83a7075e05bc98b8b6116c607dc59b416f968a2d245a890c31685))) (q (ReplayFast.packedGroup 6 0x23c07f811717122dbc00b815303fa2d647ff8b4b1112092c5bc41fd896e054c397854306e1045e07f808f03fa2cf400b85b701fe023c0fe8b3d09a21a545b78017022e3ffc5a5854902a62de40d48113171a4d2c45e88831476022c866832523f60f8c11c861683fb023c07f8153002e045c7ff8b4b16de22245bc82710353023c07f8abe822f03fc0478b590e5e023c07f815316de150c3a788bd1106005c08b8b4b040604548f795bb16f21c741f181fd013d045e397808f01fe054c5b785430e9e22f44258fd907c6045c26890cd1475045e07f809f011e03fc0a98b6f167a22245bc8271002d03fe0d4808f142e0cb407f8117099e53e208bc32d01b2023c13180ff022e054cae98751117a225c8a98ac115622af4b228ab684c7005cbcf80fe822f045c0d4c1a90659045e08b80ff011e005c0a9826284273ffc109432d82a6005c04780ff022e0cbc196834f081a054c00b808f01fe045c197832d07fa0d3e1a7900514710d3e107858702260fb40e287010e562d440c98b3f2ee62204a8088631f2e1ec2196c32d065e03fc0478017069e10363048a3887fb182411a432d865e045c07f808f002e05540a9834f167635bc3aa88bd041e044c441884b10ca4e54196434f865e005c0a9834f07db17f497a8f9c865f054c0478117065e2aec50b84130e562b12197cabb065e2acc1f3c3e91561098e13188bd28ea1d42131c84b15660f9c55a4117802e03fc7ff83b081ff03fc208801681ff045c28280fe840f2acc10394fd156d045e08b808f1f3e098a08bc11701fd098e07f808f02a61d5445e889711062aec07385fd04c64d52138c6af01cd03fe07f81a904e103fe1f6808f1f3e023c55c8153011e1d54462887d117a219442580e707da09c400b81550e9a0ff45588ab324f203fc55b43fd81ce03f455993170c662ada1f6c3ed04e10d3e3328a9c84e3039c00b900504e10cb61968b4701fe2d8a196d321064308e49224271811e054c1388abb15662ae44448ab084e3005c7ff808f02a640ec55a8ab9158a150c2cd88ce811f1034047426d9106212c30987030a2109762c081a707c1092e40f809e811f023c04f419591064964196861482db0c84a4241458a7e4c7a08bd66d002d023e00b8145103e045c047873102a609b20a2c0172c2605b4360811782da404408b4123a62e4f9c07e92fc822f05b40478153002e1a743a681170c121e0c9d641178e621d4420988bb1f122c6cb248b1e811f005c0b685b7002e05b40ca816d02a6048c00b8731082612e47ff808b0b1a1a5410381170e4e489c08996732cae09740479245049605ac26386ed028a4d3c99f411795c22c2ca7e8afe820f0d3c08b810711720ff4138434f84be1a741a786d50e36580236ac25f069e1fcc38d946c865b0f8c19646c1846a288a354c4ef1c1d170e2fe92d904c7098c990420789ee48b490e968e832b12e4073416d802e05b40ca8207041e044c8d99245008e0234051915b1ff109b63a888bb1f1228b4b248a28840f005c0b681950d521cc40a98a2d145209b43a84195802e065440f812302da1aa40ca873102a61d4445d8f892a021b0439881530ea222ec7c488bd112e081ca78964901b24382103cb31161211149a090be832b081c0a9801702463ffc35481950e621d4445d8f890b861b0656c964915a9170e398875111763e2445e88832ee6170cb248b1a832b065456346a982da5e7c00b45c38e621d4445e88832ee62c7a2afc2bd06265442136c8bb1f12230c3c986a504da58ca19cc6a5118629fc3c9826d8b1e49f436a416d81ce005c802873102da005c0918fff02a61d4445e889710ca1d3419c826d0c66036488785ff0abe152457e84e9088a582c45995510d21157e56e84452a722baa19ccac70a922b32136c7310ea222f444181950a925dcc58541958e621d4445e889711e62b842fe92d91f3a00ec1f2826d032a2b72136d3db15d505b60b680e6832b111480982f482db005c802816c81ff13a498b93e72c1611142af803901be076c0ca80fe82db05b409186a9002d05b600b81231ffe1cc40a986c10672170c0b68421024505b67c088c510fa230c447873104da2b449b0816c84db4c7c1368b0b078e5e6a360c01702461cc40a986c10842054c3bd8ad123d22b623bdc731263e2c5c8f48b1e8d830c8c34b8fff0e9a2b84b3a86830472108461846af8226491a355d0db2eaa02b2354cf690cfa102c1fc93b32d2118ce3d6869b0e464e4485e87828c13083c99744138bfa3e7411c92d907c61d4445e88971351048e091840dac26005a17ad1db1f36472417a961c840f401400b411b823615b2091c2070246005c30482130c121cc40a9875111763e24209853f2f3e103457b4609840604a2302cb970a862e5225cc20f27a9081e10384b902a6005c3028731270203f43a888bd10962874bcc8a1a8c0b005c09182070d364e0408289ca840f081c0918505a022039a103c0e70246081c25c873102a61d4445e884b1ed20f8c2e18fd915de2b242828af68b872b7c563850515cd16de33a840309a2483a103c1230cea1d3410380e68a0b12dc1b844b982460fb610180168247005c0a983ed024612e4578853f15c112e63988751117a225c44185fd25b23e741f18239097214fc3e78ac91352287225cc7310ea222ec7c4841382525e7c573840dac92) (q (ReplayFast.packedGroup 6 0x2ee208ec58d218d042e08e967f023a0e5419a822b189a23041288397021605b208ec2511c321e1c08e8349046a2a620dbd3770915047612b8335045631348f091dd02160474153816d2612039a0b6c66501cd047612b8335023a1c9c153816d0e920f6a0b6c257054e0d2419a91e104560964626810b01fa091c8ee93a50e4e11347eb80e71c0e0c6c1bd81b70c6605b41dd84e1270a1e0423a416d94ea05b2357c4ab077119963a1877f0eba0a3cb134653880e19f482b416d82da2aaa319cc0b178631045008c991926319c22293150bfe213c424889110c61a44aae960a8c634e4c6eb462f87d22a32263c3e312d1117600d828687fb302c2a58c7e82db29945508a5302da2a621a4c3490f0e09421c9c02511e203a429d43498692386400b43878bf2480a1a4c25104ae5c0c12b83492c26194c95e437b866608ac123831b25a609f41bd434984a2095cb81866504a20ccc12b8349048e5e5c07e80f501c2381c1c388bd10960ff21c3d34b26be32521c1c5fb0c61095e1c3825188ba0e4c12b97bf1efa094434b832305ca491419a81b512ca0e9c05483830d0608ee11d82b488bb095c07387810b0e1c9cb658393066a117446486df095e17b222ec25701ce161c3c0868309b61bdc2f69145095643da1c9c2a707260cd412b83950e4e005c22e82510646200434b93f1098e43cc93f924505ca2ce40dd94090cae16fc08c8edb078e3c8a22ec2570cd60cd4393863301ce5b2c3c0845d0d7a1aec36f86e1147a4d9c8f182b5059a3fb4b2c806b1659117612b80e70f02136c7ba841f2d6202b4a9a93668637029c16697a684af095c1538395002e11746578b8f19563e8465294f10bfe234c44b8aab2c4a0c6a22ec017054e0e5422e82590cfa2eec38f82571f422abc19a8017154218bc399877711a6225c5538a5329e655b415e84450756069c541462f876628fa263c2c90635117612b8017054e0e547d084c706360af422e8cab194a32745c78caf0e6648a222ec2a7072a095c263831b057a005c7d086af08ba32b46548ca1172617fc77a873b1132223431746af854e0e5412b84c706360b2415e80171f421abc35a864f0e660944922801727461d1408586b7171629e47b388970782507235bc64f0bf61ccc1d993c51ece38544698c190962220c3e7816b17a11ad65c28ca30e6e48a2357cc9919262df42ff964920725cca18dc251248a0cd451e83ab06362ffa263c01715561abc00b8aaf002e2a842fd864f154e28fcb2488d311ae220c44b879326aa08d48d18a5283e330ac4b281f1074d095e12b82a7098e0d147eb841b0d851abe00b8a98898f0cd492280e7120218cc263806b248a2ce419a841b083e10cc96585ef2cb22cb2263c335248a24042108671056a035c26385050bde48c420f85c88ccf199c0b4815f1ba9199e6ef81611d0118ce13f8fe7147917ce6419292898f456c8cd40d781ae466cafe8328897341fc15a4485a9de504a153c7270be6161c15393ef089a48ba1a7d1710ae50a9e2f987270c660cd41158c4d023a47840ca86530e964ddc84f8fd7036a1214626833523c208ac31991e7047209642f98195002e12e47d082471c0e1afc32993a5098e240431c82a71eb611745e08a7501c20d3c64c46538832047225cc4b9136a0ecc50a46439ea63b3c0af8e9c8c67106c08e45f3866a4784073423d847a17cc32a8c128c2f02aca8443fd94ba4c5c53d424387fa52eca5f423d980a30343538c08800f08f400382428c27028c05286c68c130c0c1944485899e12121fecc1f2926306a1f6c3fd07d917cebb08c1c8af315eca9144b994222824b948a0088bb12e487542718ae615e43b782712aa611722dbc64f142116c63bf875e8b2302ac83045118d0240da282c0a701420ca2263cc2b22620e9a25ccc9f0ca6195464a447b8a9a27e2238c6a31859104eaf885728823323450a440da14628421b8c64306e10ff635b8c6f0b2231221f6c6b71909046662f88950232164462a43d38a8e153c5d143b19cfa1d4c6fd4371a9664fdc012434f96fa310423d8c66865f1574611432d9e0605847454325b02a42e40588e3086433b746fd815d1d5509c6238952084d300ac014800884c712842f8424b9882319c2d28ca0849309247bb8f250da23daa109c6a50d463122103c2070425088e39a894911a6212c95b4213986a322c2d286b4840f594435c86b483fb4e3caf941a99f4209a20cac6850ec505be2c183d7085a46420b6c64f0bf6433a0a1c749028616c20a2c67d080e292208dd065249a088c2f741178b0625a43c084db29da4514a0041139886151c501410789e205bc1e9857681ff1cb43959416811f1cbc3958666802f023c07f8017020e044c0d486091475044e07f808f002e044c5bc881f0351044e07f808f002e045c7ff8b4b167a041c1f4979f171206a4089959b06424b6a08bc0ff011e041c5c6801702a62d6408b821302da2d2a08bc0ff011e2d6459e81072b36005c0a98b79028a0ec45a5410781ce045c07f808f03fa2cf400b810701fe023c0fe8b3d022e1a645b7801702362d647ff8153040d045e04780ff16de005c08d8b591ffe2d2c0fe8b3d022e2e245bc80e70a92054c34e875529f622f446187030f26065208dc08f01fe2dbc2a181530e5e1d3c0fe8b3d002e06a451d869d0116046c2f98b4a83fb) (ReplayFast.packedGroup 6 0x38c320819d0a4226be2ad85be935b054c7c749ab81fa07e4093818a934f56e400b46df8d5a1b7a4bac38f2a611fee0a9945a86bb1cdc7d1835c8c4f054cb3040658c4e19bc27a871d0e321c5439296ed2662162c3ad88ef1fee1d9c0e4819f042a382405186c501ce2c3c03282e488f725d44d78b4f0a962dca208c47b0821091e1238b9e8dcf0bac9e446e3a13e1fea246c7670919072e0e581c701d65afa330c6612e8d0cfe00b8747067d1b7637186dc867f162c19f8517133a005c27981170dce40a440080e68dcf045c27a834d01cd0cfe00b82810cd6267432584ad050a0f44204842f28de0cfc2c587250dce0ad412280e6934b2ec42d28ba4930b057c0b08de49307079c7044981844e042c13247f18fe2530a4bfc711075525ee27387330b3614f4a469020903b14f42cd84e7103925e64d08b130a962ba24bac9af136924a6493902b0891249e2488461116d247e017805d285202e476142db85b60d22363d3310c26526c36349019b9e39044808ad302ca3742480ce411b8a371a47dc9f9076626aa47cd3010b91199e3338df491ef4d5c6e5816702b63752460c1cb118207221d8c3b102b6059c6ed48f3ac9e0e9a478ce93078a05746f548ef8a36147c38a87690eb5097e925825f0e36112a474ce531bc2056474145b18e8616c231cc0e90c71039682c80e491bb160420948118e2a2042178c01f00320992160c05705810a0e16482828583087c17882c0849f101c1278620919f470417248c78b2a402498b48b99172498a460c1e31c1122e6803931691671d1486643ff8b0604247bf83ff0a2d22c62c185f6913f4e1caca448989b2122244acff3262d222e399900c90ef19e4b2340ffacda5a1c07f480389b61e04401486789d2227a401c80323f9168e70b85a3298d213e34192ba906b4ddc22d482b83620b822d7c6830b5d20861a8881b823e3eea408c7190e3a2ca2402c68507a9200e70894ec8ffb37fc90344cd8d2e1e0419d86fd0dea133446447f3965e193c59247f1a0d6481a3e9cb13288e2ba23c3cbd907d2308209fc13f0416063a2bec57d0f0d1f261a680248f1342dc5f6478789e2104a3c2c33b0ad118166f786048f07012c132477ba972027a3bbc6ed09111dbe164973e8ebf1c742924051810a094c0338409023e014207fd5bb022a3ffc20480fe8ebb161c8134753a2b64d3a3a2c08b0b1a4a143a281c6810f021c20297b88e9f068c1d5447b88f657ea269c4d320451d2e615853a8e8b03ac9cd4529a9fe4e6ca8545018a0214a239ec0e9284119263a690a50c911c7e1d3834328411b8684b93f303891b7e93d90a711011b0e3cd80608d831694bd94387a16a0e1c9ae46ab917a230c44b87932341199634193368c171c744b4434f8b020d3a083c57d020d0cde305833685ef0d6417b42838c160a0a331c52117210c161828e20830f1cd40c343778e7a0dda304c4ef18c1167608596e68a2b042c5144513821644fa048c1db105500de01b809089470304c0b444d879a20d219bc341066d0d5e2c78ed885ef0bdc2ce427d91d2027a0a3c58106ad04eeb2c85c682631a948d0411b95a20fa45714117a4e2045a07dc0e501b203ea07fc20f023646ca07dc01701ca54942518663050256e42fa842f0c120ad2072c13b01ca101c33240e582763da409d801701f604c4072810b02a605c400f87ad0d6e0ebc1de80ff0ea222ec7c481471f06441c28a41478e92051c27d94d081f704ec7b4813b01ca005c19d815307c605c400f81a30d6e0eac1d782bd0cfa5d1c38c85f9089a03f407d83691ea5039609d8131002e1d34a3180e52d3242f438c871b0e261eb413e86b703460ef47de8657028e534213ec131027642f43d69699002e054c3aa88bd109603941f194630e361c6485e86750d361adc0d183af077a0eec3558ebb1f7a4cc4191902f0dee1da43509049038a3e3c07e85132bce300a09dc0e70263194c085827d027604c400b85271ed21a6c39185870ee2102c0b8801f034613ec35b8b75083a311c2f38fc28277005c09d827d8c6604c400b810b02a61d3436186c114ea0cec39187492c3e1c6497f8e45034647fc33e8067087a42b406b827d05691b0e098874d0d8629d4205801706761c8c3a486df0e3247fc0d192fe8dbf005c3a486c308160fe419d858702161c8ca5a947b2736592c0cf89cb04f21d9c11b82cb07420a9c9b58b0307091b0e00b810b02a61b067f787390ea20cec3608a2c8263005c08581530d863da400b815302161b0c3078171003e1adc1de83bb1f2210bc2168dfb1ea63bcc7b5836702623c3a09dc587041e05c419d81a3020a04ec7c980fa8dab04448cf46c3867628b43aa86c191763e2445e8897144e4a44512426384c617da127c719049e146a35ed7872a0615ca141c33d05051ae62e39653095e1be235bc40b07f25a4a35ad46b23a519962c5844b049e4f4a319c6931d8d11a6234889c88f7152423d44e19192436c37b444d8eaa22f442588970a26090c3468f8f18350f6e2bd8572872f0284aaa4395810253a212bc2571c850dee0508ed68693259cb0742d7808e0b5a19ac6970d550c6e2228618854f3e442fb4247848e2ee212cd51b1815095e12b854f0a8625ea12bc97f0a8e29aa128cebf1d1205746f342478a7a2eb2115c4cf1f49042e08583352b7e09420b6cc0107d2)))) (q (q (ReplayFast.packedGroup 6 0x19041cf8eb2941b000c1b9915a898302940518efb0982389c5068ec1019a4b8477c82ed141e07745044a1182ce06bc72f4a0f9bd200a403780af2171283677d8a051bd2033c1e28ef8941314dc7454a0583a6130471380d11e0200a478185d30c6b4374297c79f0fce438a260c0c9018e3be41e28ec080070344780800313ae389c06480c71df23b045028efd141214bc2608535878a3bea297cd5b092a12447848eff0a5e14d423b9368898328244eb8e27140a3bf40248f03098237a40638ec102d2034478085d301923be400180af1ab6283486e92a10f461b2c36886d3108e3c2478384bb22ca117c97d8634941b0014504852113ae389c0638ec1098237a47818003015e14dc74581d10b4d28265028efd1e0613046f489d71c4e031c760816901a23c040648ef900060f448c4862b085a3c1c36980630f42217c1e2865b1df603d48ad4a059e0613046f489d71c4e031c760816901a23c042e980c91df2000c1f1891f0f46211c5ea89271e123bfc1ec83c51df6456ca0191890c7610f24ebc4c11bd23c0c00180a113ae055419681671cbe14dc96249d793ae13049858de89407124477f49d780060344780845f08c6119c77f95031df9274e06891a91e0113060628e2701a23c042178efd08ce3c0c0668ec10ba6033c77c80af23521ebc42384c10da610d478348419d665c6477f400381a23c0478280030f771734781405580aa275c77f4055819a37a401480d11e02124c9c180d11e02029422f84672b963bf2001c0d11e023c14249800300aa3bfc1ec89d31c4e03140648de91df20bbc3dd8f09108a44ec3ce84771081274e78280d11e02124c4e987a90f5e1e7442387bb1df2034c0678a0293a73c1400180551dfe0f644e98de9019e033477c8ec105de0ba47848ef72276117c5e5943b27ba15fc7738e5f2e5e52824e9c0d11e02124c5028ef901a6274a502c7bb108a1e747ee49d39d82274c3cf87e713ff5b7478149d393fe3b0202ac0d11e02124c02a884510861e743d389d31df2032406980cf1c4e280e7608de913ff00a486e8f0293a7034478082ed05d23bec4e98e2723523bf47ee89f3885e37a24e9cef701a23c040628de92fd63b9c1698fd490830edc77e405581a23c0405784bb08c611847138efd019227cc77c400381a23c04782849300aa389c06280c9018e3be43dd8de91d82034478080af13a2014c42288410f3a003c001805c8f77034478080af097e2f5487f86cb1e123c1c31d861280ab03447808f05092602bc03789d31d1601540ef887f0f76210443884bb08be118c77f8fa90ab616ac4fec5231e05274e0688f011e0a124c05780a50146274c76080cd300a37a477c802900be4e0c3d18467108e3bf44f9d0ff13c310b478349d79bd200a40688f01092648624e9c06f01a23c04782849313ae274c00749d781a23c040578799108212ec2338efd1e0610bc6f480292155274e029806b1bd127460b48f0281a33c0c05780d10196389c06a8ec11bd200a48bb90dc939f3b046f48e0302c6411c72f49c999fa1dc22d1c5fd011649ac25885a2938f042c5704979a2e2528c01248f184aa03ea450c0f5277914762c581210a391fce3b4876701025dacbe144c3858e0b820b5c69d0986021c0b54675898603e2127c675049d1dee0858b248ebf166c7e590208bbf042c04f44d5807a44cc2ef43638ade5bf213bc6af2abd046e4cc89a31c26267a072c291052e0a2c1b1827701ca0e641c784d50235088e1eb822286cf2c443278b0a844739fc26786ae8237042c1b388a11efa1d7c58b8b23144a2af41d98ae322320b7c08d8767013e088c95c8af28ebf042c1b38f7d0ca60ecc3af822f0d7e1dec1438e0105ce3bbc78f8a451bf11d7e7be8267278a235411788171f5a0cac7ed46539576193c56044d581ca0e3c14582991efa08bc7d6871b06861352072c10b06c6039414c87f30a9d09de085836301ca0a2c13b86530a9d09de1c78f7d0b1608bc1a8875f1f5908be13b822f147922864cc899b0c9e267a1b3cb271662193c58f436385320a2c1b18291071e216c7be910906cd18262a0853d132d0dbe3be8693246d0d9e1b384db01cd0d9e4db86f686c7039414888a106c6042c3048a2a86c7042c072829105160d8c26f84cb14561a5c16f8f7d2dbe0d9c0cf938886c72284392829105321bdc4db84ad06c60dbcb1748a1821603944788b1d164a2ccc39982910516027c3568a2b0f721a5c58982df057a3df47b3838d06ce4ed41e1897911422c1a478c29901ca1fce3f980e505220a2c0858a2b0d363da416f86b706ce3df23f9c10b276628aa2a7c7f3163913364cd8201161903960728251871a005a072c10b099a2c9c133874d01ca2c7c396828b02a61d44461888f07061a84148829705320e6c4d1836706da09442a788f11f0a2cc2478c10b24d22c9a2a7c6a10e5a054c3a888c510fa153c9348b308a9f268c58a854f23f21bda072c28b01c913360a9872b02160a4414b828b0532099c3a888c3111e005c1c6836706c60db42668f99013d1336085899b04a213340728b16899b042c3958751118a21f445e8897013e23c458683a5057a3f9c77a84cd297123c62a7926329d62c02128c1f911e208041288e93279637da4e0c74d01ea0e6a4dcc07322e526de9588023302126d68b08c5c93631f8c3ec87e50f96) (q (ReplayFast.packedGroup 6 0x229429185bf1e0901668b593731d16005478188eb1f723c14291810b1325005602c8ec1048237a478181671cbe06bc13a8ef900b23b041208de9065a079400a8f0105b6132400182d925523bdc17485e51e0a172c78181671cbe4dcc290911f01da389c058805302aa356c7598e4d01223bfc545822a85b3005478080591d820b6c2f28f05099e172c13a8ef9048237a41968f0302ce397c9b98521223e03b471380b100a63beca1682ed05b10b6e001815500b23b041208de9234e0cb213ac0591d8209046f4832d03ca0054780800304ea133c26490df25c6005478080591d82179478285cb048237a41968f0302ce397c9b98521223e03b471380b100a63beca1682f305b3274c1ed8fa91d66024477f427580b23b041208de9065a0554a1e4241802a08f62198f0083b30b5c15b40ed81da016476081b10376397c0df81551e06056cb828e8a81db016476081bb1cbe06fc0d880151e02356c2f5911b0bc63c0c16d81671bd200f421d82d90565005600a80591d8205546ad80ed007a10bc21a8efd1e063c1c0dd8e5f02b6142474581e5036206fcaf28eb301be05e43b181d902a2053440880f500422f9c11e84ab0bce1dc488b84790aed08f678283db17ea169461041d98ec6172c7598f070962000c6ad8521084214e420e85330a6e254c8858f050bda124c43787810aba3bfc7d490cd096a08f42898ffd1e1103b600a80591d8203b40dd8e5e81e7185c97140ed81da37a2068c42f1df901f6827840c802b005477e842f00f9020e05b908680fb389c05b8de9005245dcbf240159c4e00546f483b700fa1e6a00ac4351e0e020c713829f002a3b9a062c49509263c24b5e8f04802b1844233803523521ea43f7882d07e2005412040839e0e389c23380b71df21b4c0628eb301a2020c25e40d18922124c77f80c990e63c12062c6d308ce02dc02c8ec10006020c13a943f097a3bfc784848f0926025c7828efb0df60c240ec8ef68107210c03ec7a72351016602c8a1480b7119c6e9405980b2397c0b28f0280b327446f481551ab603a408596bf0b1610bc28b95c51022569a02ac10b024900c602981d50926434c3ce90b08007275c71380c91df203146f480311e0a015476081d501a23c042e88493015e01643f287e90fce1e74423901521fe3bdc7838003123e016c02e8efd1dce009c30f82d31301000e00189d71c4e031402a80a102aa0cec4e7405993ae389c02c80c91df203140188f0500aa3b040ea80d11e02174400180af014208141e281551df60dcc4e7405581061ea405080a3014a470471380cd1bd200a402a80d11e0202bc8d4807d00f63bf477f845f26fd020e0418e5f0142028c05291c11c4e03346f4879d22ea03b60b38f02810700c478281af1d66076c00180a1014602948e08e2700de03346f4802901a63be40688f0100623c14249832505da0ba477d839d1ded01562ad80d11e0200c478287bb01063b0406680ed1c4e00c402a8f048107034478080311e0a124c00180af014217440ea80f31df6020c745837b0b5621c43f4820502be3c0a1bdc03113fa3c120a5c4672d2a46a2079c0311e0a03cc1e28ef9019e27fc6f440f380623c140ea80d11e02174424987e10fd221b442385ad116a1dcc36585f51e1103b60688f0100623c142498003015e028406480c71df23b042e880590a6a020e07981d5152e0dcc290814b0b56055443887e9040901660688f0100623c140638ec10ba203140578e8b1c06321c3f2879d141101062ad8448806300c477e8a0d1d820344780805901063acc0188efd000613045068ec10082034478080af1bd2284448f91810f321e7c71387d70fce03241028ef90b960f141bd8efb0ab62a5c0ce80e31d15020e0188efd000613045068ec100821c6c38b871d01a23c040578d5b01da37a45088053123e46043ce8e270192020c77c91d926e23bdc77f849121a503b60188efd141a3b040688f0100b3033c0628ef91c4e119c8d487af108e50fc78489b50a6900c678180591bd203b41e8803081db0344780852f141a3b0400184c10082174c02c8de9018a459c713404183a6074477d8a971d1500c60628e2700061c5c38e8d5b006600c47738e5f01da0102297ca0d1d821304001871b0e2e02846ad815502be4b0c7454059941a3b040688f0100b228445028e8b03a214bc7814a3198a63aca502c00309822a5c77d8a0d140a3b02508ca0d0982000c38d87170142356c0aa92c31c05283626080030e361c5c0508d5b019a37a450680a5014602848e08e27019a283e8bc8de8941b0554961832c93a7284478144c181a23c0429084c11dfa28344e98de928521e643cf87c70fce14dc7818e8b141e190477d8eb32efa077472f8a31146706bc7604a318ba6438a4e9ca0d09823bf40688f01015e03140668e271d8214dc7818e8b0ba6274c3d58a2f8fce321a506ca0d019a3b0429b8a159e06057c7454a0d9bd214dc19644c18982027404d842d0a6e3c0c2178de9065a3c1c0688f01014a02840518de9141a3b048e092e11c4e3be401486d3148528366f480d11e0214be2e9852f141342c46f444c19e061304001842f1bd228240b4832d02ce3b041b9911f1cbd28262608de9141228347608a0f0c7a1e7c8584a0f8a42283c0014a0d8a42000c05280a10146470471391750f321f1c5068e8b141f) (ReplayFast.packedGroup 6 0x1e7c7839429086a37a2020c02f21b9001600280411c4e05d400a80931dfa052c78081bb1d8206d475981cf0b96030410287e9108e06640bf8fa90976118477f4199802a024c77e814b1e02010471381bb1d8206d475981cf000a172c06082050fca1e74a148de90fc61f642ad92712e360dcc745417f8922545c77f4175802a024c0a58f010082389c0dd8ec1036a3acc0e780050b96030410287e30fb217540cc855b1795052e0498efd0082389c0dd8ec1036a3acc0e780050b9600542198de9005e02e48ab40938856024a04dc4371bd1024e4f980411c4e06ec0498ec080ab117c23b8a030975010602080459bd200548bc404181a2010405b80b104563c02020cf0307c600142c38d5b00823a2c02280551bd20dcc0ba90b5203e204428b40559d6600d400285cb002a0164525917508be3bfc3cf87e70db63b049b98e4d1f5101160d78ec100823a2c01a80050b960054001804508be01ec3d587e7040a07540e98f051df612ac62397c4808b06bc7608035000a172c00a8003008a01ec3d287ab104e1f9c102809b03aa074c7828efb09564dc42cc916d1dfe4cecbc5404588ce119478080451dfd010601a80050b96005402085231e0a01540d78ec1190e1f8c3d3807b08be11949b88efe80ab3acc01a8055220a01ea02ac01508ce3c042198a0e808300d400a80410f5646a403d8f0108be119477f8fa90ab6011475981d708dd01169b881af1e0a3b04818822a808300142e580150c7a1f9c3208c8714663aca002c015000a010477e8055008a117c2398e27006a08ac02cd1750162423a022c00500aa127402c80451d8206f40a5817f021653fc22b414b893a000c2718d5b275101160208efd000a015424e800309c601140fc84331f523c0c6f4858120623c149b881c6826704a43e940458d96001402a849d00823bf46ad804503824a8c3b886ed0dca3be478482ef217608aa062c06d0cad015678180411dfa016402a83731bd200bc062805900aa0dcc6f4879f0fce04cc0f981e51e0a5b747604133800a016402a83730082127c0998e271bd23bf40dd8ec120623c1429b85c68267016402a8373008237a477e8eff002a292a076c2e70159015600284311e063a2c00280550a42148c78284331bd23bfc0208efd00b200545258e27038206ec0da818f0cae22bcb1d876080ab00142198e8b1dfe01546f440c59bd20054030405580823bf401780151496389c0dd81b51d823acc82190dc808310ac002c0591e023c0c0208efd009a03142e98ec1000a03a40b98054800b3a2c78080411dfa031478185d31d8204cc0028f05095603b4290932a82670054259842f1bd24c2c12040c5800a3c140208efd1e0201646ad813305b63a2c0a5842d085e031415c42db809a03a40b9911f26e604943a48333231614c4371414b800a3c14099814b0a4209d6255932a829704cc076c0051e0a07a40208efd1e020054001842f095637a405e80ad05ce4bdc0764133800a3c1402c8ec102660dcc1968e8a826737a47808ec1000a3c140208efd029604cc713414b8182005401491750f361e7c3d387e700f64ad436d845f108104ce6f480939e063c040da8eb3039e4562002cf031e0201640028e8b06e637a409980931d8104ce00180051d1605cc8d3409383aa4562002cf011e0600540ef852305b637a40a587c704ea04cc760800501250b6e02080d0829700540a54275802a1f1c89680ec829702f486240419e063c0402c80411e0a09d4760814b1d160dcc8188de88297030424985cd02963acc0718596829706d40a58e2684eb03b40208f051e063c0413a8e8b0a46124c2e6801503b644b43e888710b56156c2ae8bcb1dfd09d602c837304e9010600180411d8207a416d817f04290b6e0208ec11e0209d613a8de880830f8c7818f0100b200546ad85d305b63a2c0f983731bd210f4a148fc90a6e1e643cf855b104e45a43f3892900823bfc75983d9270e15ac36d86371c4e0114a67437381d200fc0ba805485b70b6c6f4832d80da07447818f0100b2005408596bf01d61bbc4d88eb285b73c0478185d301820054a148a2f0f3d010625586b303de3bfc02085c084eb00540dd91811c4d03b60d78eb280b33c0c02c8f0101da09d416d8efd24e2005421a8de928521e8c4238325124e3bfc9c38fa90c76117c7848495116d0c962e985cd1d823c142558fb685b710b4076427581da10b4ae240ed822a3c1c78180591e02005400182db064a101c196842f04ea03b41b985d30b9a3b04bd18f0486e727bc4fb8655067e507a076cf071e0600541dc86af01da02a478292c50a463a2a13acfb504ea1abc44f432d87aa016416d8325080e3c1c7818f01002a108419695171dfe118c71381bb1d82174c4f789f10ca227da196c9bd138a19444df43259e063c0400a8efd24e23ea477f84611376174c2e68ec11e0a07a425595c50b810b6e8b588eb04e90b6616c977914010b6632885b680b3045421580591dfe0b64938827485b33bf41e68503002a46440e08e27006a11941f788310f4645d41154275802a16fc4ec8f0480b3016424e842b24e21154011801d2b0909060dd8e2681234bdc7454059822a016476084011ab63bf4707927109de03bc408814f1d160244115c4331bd103b64ef916f13c90246781845f0a0600bc86e87990f361f1c40983ef0026))) (q (q (ReplayFast.packedGroup 6 0x36e2006cbdf13ba152c617400b86ae3b84af3400581460c0c6d84003800600540028e5f001a3bfc0058ec1002637a401580391dfa10ac1e8842d1e0202f402e879b207a010422f84631c4e41940df804903623acc06f81010a06105402c93b31e0a25e402a405980723bf42158f01001a3bfc02084631c4e002c76081b11d66004c6f480bd0aba090202ac00b1d82010422f80391dfa10ac780800d1dfe118c71383d1009200540098de9000a397c01580bd00ba1e6c81e81b11d66037c0808503082a12043d18847085a3c1c2488f03000607a425585e7015a05d47e482e70a7a0242020c015002637a40028e5f005600e477e842b1e0202f402e87a3108e003477f8491085a3c1c781800b1d8212ec25e85cd1e0a07a402c4039800a397c0098de90056005436180051cbe3c0c2848015002637a40068eff079a00ac0058ec1102640f41f784651c4e06c40499150802710bc78184331e02003477f80051cbe005477e8039079a118428483ef106e20bc2ad8829086a3c1c0a985590aaa172c29083248017002c0208f010ba203040068eff092e001472f80131dfa00e41e684610976211441696d91e05004e020800b1e0217440ea80051cbe10bc78180131bd10106781800d1dfe01d402a8efd0016125c0ea805b008208aa02dc22b05ce002c02d80051cbe000c24f8f031ef63a2c056800d1dfe07acb7581d680b718f43cf819880ab3c0c00581d5000a397c2e7809b002700ac31a400b801a3bfc00584911e02004c2158efc80273c140068eff001612647848f03000a397c0098de9005643743cd8813091e000c28483cd07de11046298eb303de05fc0564013801a3bfc00584910479002e02a8f0900263bec0e98f031e0a003477f8075000a397c001800b1bd200ac05c90dd01da1e6c3cf82ed05e61e9c3f38ef9284a03c40a681ef1c4e174c75982d11e0227a423e8efc8017015478480131df63c0c782800d1dfe001472f80030166002c02d82ed05e63be4a12829f03de3b9c75980df017e0ab421b8f071dfa18441e68c5907e620c43e240bf800a397c78280551e12000c0098efb0166002c02d82f3284a07bc75980df03a63c0c7808a3701a1002e781800d1dfe001472f800b08663c042178efd0a12118406440b39e0a12bc78181f9000a397c00a8d5b018202cc05f8f011c4e3be401e80f70dd20ab489981f31e0e0a7c0c5843709aa3b9c3148efd25f218442b685091399016e0098efb1e06074c0068eff00ea1ecc3d3887f0fc203c471387b5105a00541e286ef1df23c0415684371e0e016c77e40f1800a44ac72f40ed80a603b202ac0131df60bec0e98f03001a3bfc03a80051cbe01546f48053005602e4076c8ad21b9015606880131df60bec0e98f03001a3bfc03a80051cbe14240208de900aa002c0648461047903260068eff079a001472f8039002a0fbc41787c3020101560068eff00ea3c0c0098efb03a60bec0208de900aa030411e405b801a3bfc1e680051cbe142401c83f307de184422f82d71dcd01560068eff00ea074c17d80411bd20f340028e5f0a1200e400a87b50f661f04416906907de117c2328e27007a0f148a88ef900224b9c8288ef68083014c05c88ad0081004e7818f0503f2001400181f5002612849548ef700aa3bf402d8de90322014c05c80410f3a45b478489b9039e07447598e8b01e2311c8bd409381be3aca02dc43300250156009809b000a397c0158f0500263c0c86e87990ffe07d400184a125523bdc006916d21f24cec17382c280273c0c782800d1dfe001472f801500063c0400980c10ba6389c8b68f0900b637a4015814b21ba4a8477e87990f461b4402487ff108e3be402a92e705ae3bdc773821b20a1016e78080c11e0a000c8b68f0903ea003477f84ab015a4aa41808ef71df21b4422680d080b3000c36986cd1df23f047844045964216fa006c05901a20f64252800d1d66016c78281db000a397c06f80451c4e3c0c00a83e30a124544af287bd0f8a1f1c3eb88611ef60674745855b08aa11cc78085cd146e154c76085210b4a024c601405980b63c140228e27087e016419681d91e01016e0228e271e06001472f80ed00b6142406440ed808a389c0028e5f007203260de8efc80b7001472f800d1d66037c00a93d71796156c0028e5f001a3acc06f819a801b032416d8f01008a389c78180051cbe00542e681b11d8207541ec80c1040a1f943e58f7b1d1607ac0068efd08ee5452006c0c10b9a00540ea82050fca1f043f0843f000a397c0018c590016003402d80ed001d0cb66f480bd00b10b6e02297a91c4d01160228433002507662398431086637a405d81d91df101667818eff000a397c6f4802b002a016478085cd092601743d188472fae12ea120cde91e063c040028e5f002a00ac02e87990f8e3dec74581d70f46211c2e6849302ea27820ebc0051cbe07940f58a311d8101666f49517000a397c015801508be11cc02c8e26816f0bbc36780b48027004c022405b894a3bfa009c42f1e023bf400a80051cbe3c0c8d487a90f8202dc28491510026016a0dec4772a05066600290d71cbd05fe181830f0a6a3be20bac003097e43fc3668ef921d23c220a6c01503e607a47458c871d81052ea1490c1124d024e0f28f03000a397c2848015041e05340a880db0b6245444ea87c301ea) (ReplayFast.packedGroup 6 0xc7426141fda40e22047c493c483b719cc1b741d9ac521b5a0b7cb0702de2be20ebd269165d066e0858b06833307f4b1b416f83322b5a08dc33b0ad227aa02dc693049d01560a683108093042c003c19b0092001c4cf89a3060a5c3c3428999131a0ecc02a899703b2263c8b58401205a075c38a84b10eb61234045897280ab0124182816f040a076a024c007134601244c78055133206f44d0811b00b61d040ed4055809201544d080fb04aa25ca02ac973134619f4b23898d076601244c7869b01b20954ba4899b246e1c6c04f877f2ada0154222968f132901260cd89a300920154102c58511ce133c73f899b0b1e08144cc869908061ac2102c007133e11fc4d140498336268c00382050efe01244cc840328be039a102c19b2b5a226c4cc864d1346001c4cf809f01da25ca02dc00713461a14b768048800f268c10d8205000e01540de805b1341081610d89a30336087410281db00a908763be86330ce6226c02a421b9346086c0cd8007131e0c144cc81db000e0874115421b8cda066a003c85b000d01564c8899713265c2c30484e70436066c3be867f00aa2664119850b109654fc34b80e684671cd41f4898f120a1a8481088d510b255fa02ac9930d2654fc4258fd907c64cd44cd8055013e12c4356875e8437267c10d89911326265c11981bd00922682119c99929b6266c353897a843726444c98609132e263c25b81cf0ebd012608d898f0436264c4cb8049075e0ecc4c68743071e1e52024c99124ea01244b9421b8236263c4cf8685132e226cb878767131a0ecc4b980490436403c46b88db11b2209443e83c90bb20c4c36986d1110e027a10dc58f0b2a4b544ca411b933e265c25b860f13220fa408d899b04361084115421b875e086a115c993132e06f44d0907511a6212c42b899103b2267c3be93ae843b06f44d091270e860ecc4c641d9837a26844cb84b703b2075cb8583af1fca266c10dc3b312ea2632102c1bd10b626820edc9991346263c4c988e71336076c4c88203133e1ee44b9420387d217ec327879683b726644cd85fb1346263c2c181db133e1a9c04f86c1132a13c493892610d7a0f8c08d84b1035e3d820edc67f10061a5c4b941d983b2076c4cb41d983b226542ca8fe50b65076e30786cb216a0f5c1f1811b0cde266a0ecc60f0d9649c41f1811b0b65075e4c9907511b221f439a85cb2e1617641e386d9039f1a9404f41bd8e9a066a0d5c585207d066e4d18007800e26820ccd735013d0646b2086228317027c3568b3282ff1784ab0416b859655d20a6c16b029a1e0407341758ee21c441d2416b829a1a540b581a712fe5b2a0b5c57f0d2a05ac0a6817f0ee254cc22781750e223f4c165965909b21a54a24835482ff15bc3b887272ae505d634a816b08a2113c2bf817f02ea16d487b90a082eb05340b5857f0d2a11440bf97d902ea08cc227818b21361084b2c8412831705340b5857f0d2a11440bf8175059608ccb2c84d882ff54dc1384175859a573ca29416b8d2a15fc0ba414d82d61a542bf814d02eb1dc4387922c829b1d940b5808b0299022617291d101120b24012416b82d65f64228844f0ade15fc9e681e921b6383499f8967058e57648f984d90d06138421088dc82d7052c2bf95230ae21c3c27e814d01121f220a6c57f03561a549ef8777098613620a5c10b2ae5048e0d386a514f23e6c15e843f01ef4ba41d540f1858e05aa076c6a50b1a1a742d140df82162b02068c5450b3659da059c10b1569028e21b89028137404447840919452026c0484093a022131400b409181462b9c58d809315ee14fc39793c3117a220c42588972a32024456a409396361084591951f117a028c5738b1b02a6108459185fb11061f3c56a872d0125028e51480a31636026e04d88f08147028c57b95c508420f8c9b18b228147028c58885432786231443e80b318ca267a059d6350e5e0322051c583014602cc58d80d124be3724acb83e3019103460598b1b216a0f8c598872b0193027c060c15325b102ce10e80a304063722051c0a3160a02cc00b80c109e20cec94c40c181462c145989019117a225c45d8f8916460304aca9605013d030621f9539013d02ce0518b0509e202cc5608f8111763e24598920b017f163c91040b396362cc407a80a3160a13c405985f90bf62c8c3a3833b20f102ce263952881472cc40518b1b2032005c07a88bd11060cec1c3856915ed028e04d80fb16624064514824d04c20ffc4cf80a315ee42d430e86b48137026c59840a39176215433487851581026e0a9907d117a225c441872b013e026c58d85c30a29026e8088a288127225c441809182a6027c2e18a2880b7161434a893c800f25cc0a9907d11763e2445e88971106005c04f833b00b6001c990899901b24a444cd405b8bfa17fc4cc80d91335001e00b815320fa22ec7c488bd112e027c00386a100b5001e11c80170676054c83e88c3111e22f444b8353013e02441d783b5074a0af4049899b0d5a3e6477a93c927da001a049c74705021084842409182a641f445d8f890e56027c4a489ad133e1ab4191899b0cd60a0411d405ba5921a3402cc3af25190156349924907ba370a024c58d03f21d14045869d235e22cc2698fe32b16071c24e82e3033e437a020c4e902450076011801d04c900e69f1854e802b042c56f40138cae)) (q (ReplayFast.packedGroup 6 0x2494490934d034e245a0dcc1b90e420d543b843578216159c9a143558216159a1a6c07500de01cc90f91d4867b042c48443398402498a199c10b144109b61f4888904da0162159c2b324a10c8667b8ced0da233fa12bc63111d106a621081a883af426417241a984ae042cae2840702420c840eb880704ae3ffc09082db2b8a45ac28185cb0a42005c0d48fa10d7e1dec2a8885d108a454cacf8f47085a10ac2178f5b1e9e37cc32780bd092212fa0ebd5c503ae1a5c090840907ee13bc4b5821d021a57641648129147a06d410241d784ae042cae2840707c645ac090805903ae0c8600b8b1c83af093400b877b15ae12dc0eb864484af571420483f709de1c943a092b90ece1da4915821d003e091498182e3036a04a20dec10b163904a601295d92e990486090824504390486ae283f709de206c9ec810d004a09e427795c502425ed4216841d085e12e2090d5c502421d2429b838503ea10b420e842f20fe181a090c33d0439042619089850211046e3b780e6822f33bc3b8411583d23efa089d2c10cc63152087d3ab2e2617c2084cddb02d23a1a083c01f00321834a5a40c1854a0a7437b408f8182041c00b808f0b06083c8f796872b76400c0cf84f30daa04240b58f912802506a083c1070a7e042c572810b011e041c29f80c102a62bac19c979f15cd041e085808f0182054c04f81070f022bdc19c8b5c820f027c0838af1011e030410785870be2163c57d979f29222bda083c08f0182207c3198153013e2d7419c8090811f023c0858128811f030408a810b01ce023c2b688f1020d023e08580c102aa57941f1808f0191041e5518b0a8183045c1aa81450182044c1aa85830bbe041c00b81f7117a21943ef811b0f9a0484199810f0aea1464b078a7b09ca064c4288f971349046e0fb8af10a8e046a08bc10b2a0d03062ef825706aa045c0608153069a06f2166c3c1135906f60878afb0a8e06f2087c121021d095e08380c104ae151c4be8a731315095e0a98a77143a1cac9f5907c822f1d3412b80c10bfa041c0a989e70e5641f4352949125b222f446189d9112e1e4c07691a107a503061aa81530182279c83e88bd11060b34a8340c18e9a0304085824c81830d5408b80c1067e1ce208bc3e3022d0d560858526820f041c3a68657084e0d542bd8153069a17cc3c084db0bda005c2c793b727790d3683e88bb1f121cacb3083c11291041e938834d034e041a1aaca69151e027a1a6c34d11d6109c395874d02a641f445e8883112e0d5461385c314e90d563a6901114e90d364758a6886730ce483e43458216016219bc10b00710b6616c8a0713f60cb632a877a864b013c289431d8efa1a5c340951c8623499cab985812ccd03de0d380f685f7027c0a9932085e7042c57142db82160e6a16bc0f50ea10b363e693a524da04841a283648587166c29e8a1284db220c13692df0c350ace27893112442540c92180e684e30ecc91f925b13565cea02ac05514dd088e473822284cf180c3304261803e0d32127c245066d09360488b2e84835f041fe423b8f2208ae38395a2843700b494e86e683ef03d483e41db84aa076a0ecc5ff2639016602c8b0d0842027c1198b11162a1a940ec8b0b04562b3411d8ab903ee086a11dcb150476027c1198b1103b22c2cb2488d3112e048a11dc09f04562b3457e8445162a08cc5888aef22424a2cb9a422b94421a74045858904662c4402c8b0d144203645858b1504562ae412088d3112e08ec091809e8477288402c8b0d04662c4411d80d9161619545898b1504562ae412088d3002a1cfc3268afd0ec20e64020860908422bba120d649013d01064258865008108ae115823a83ef19540fb423d81da027a11dcb1504662c44510809f202203b4585423380b22c347fb8a2100b22c3458a823b15de1cd404f81d9161617f41198b128477027c0ec8b0b0bfa288402c8b0d162a216c589872b0467054c83e87fb019222f411c83e31106225c11989a9159908ce3e7833f0029076602c8b0d01b2288202cc05903b208ae07a81f796261934b2341d9957201643268a2102a62c4c0ec81f706ce1a5c3be889b2dfe44820fbc15316262c543268a2103ee08ac588889111ae4f120ecc05915722c5490588d510b2205c469889702a62c4c1d9873b0c9a08ac1b381d90efa001c44d8aef06be04b4383852c8457054c589864d14424ecc84e945f013e1c6c0fb8b1129e60af43a7933c83ef09541b741d990660d9a02cc1d91626005c31581d916263d7c45e8897162a027c2ff86ad0d1a01647c741d9962a18ac1158b1103ee4f14a338ab90676027c948889711520f040ec41f7962a08ac58886a70e66234c46a88d7110622343c981f704662c2ca1c83830dae08e413383130d0a0e3c159423391ae1e4c4698897162a08ac58886a70c56288434d809f0bfe1a342af81d883ef2c541158b110466005455c81f71616235c3c986a70c56288433c93b30476102c1fc933d0dae0f1c35b81a32bb2185c89b88f31dc908eea2f8a2083ef0ecc46b879311a6220c51093ff240e37f411c83e303ee2b32119cb1504562c44b878ab9278a23544468305161617ec9e3422b8efa288441988cb000e216c5778a210d2e2c5400a84e70c125bfc89095a32a8a2ae210ec4ef1041086eb878b1304361cac58a421b8bfa1d4435580c8840b) (ReplayFast.packedGroup 6 0x3ee0a9865a80fb0b6403e944b0482193c3bd409381263c6c3698f4e81271b343678f1680eb309c62040739f3629343ba4071a6ca4c4a037c073028606cc4908071117a20ec03781ff126101c60d981070126005a037c1430366248403a806f10764974432807112d203ea038c1b300e201d427284f10aca252a07dc073028606cc4908107002e054c4aa88ed111203ec4988755024222f4432893f09e216a20d9c073020e054c8ed8899117e22143aa9355011e0f8c0dc95c5036506e6083815300e6476c44c888526aa0f8c00b88bf0eaa023c0fb889d10d6050c0388075216a454c103414380e6041c00b815300e201d42ef91db1132227445f888510d607dc16b875526aa023c1f186a9036624dc8e2854d0f62050c47041b3820e06cc2a4834481f7041c00b808f0a920484498409383ee25ba039c07312be024c80888ec8127041c039895f01f609544764073820e005c0a9807100ea01bc0498899113a22fc41f886b03ee0b5c3aa89630e021cb404788df29b624940398f9712e2253c8ea915312b5024e083801704ce237c04981b923ee21ec4b1409384ce237c04982c704be01ce08380170e8e054c03a806f00e61c8c30195250cbe0a1419d8311106a3c4c71e82d323c50c4634986030cbe0644abc95250e46041c00b874702a601d4039833b2532427c8c188ab14de089c78942c78126041c00b826711be01c403a807312c2248c4b880fb03ee1a4445e870310ca3e5c4a6833b253222ac4834093820e005c13388df00e201d4163896112e207dc45e88650676024c4a691c524aa24cc1c489408127024c08342c7820e005c13388df00ea01cc18885f90dfe0b5c45e8865067a0b1c350868e867b01c403a8963029a251c8e29255125a560c49d431180ea01cc34842c7934e041a133c07500e617fc348425f821623fa103c94f238a24da0ffc07500de495a0dcc10700ea01cca2b81f68367042c47a4107820e0cf209bc10d0251041e1ab810b020e2392088c4732499041e0dc810702222f2c03a806f00e638a454f82c7033e19d2088c1b900ea01bc133813702220e447174111837201bc03a813700e638a454f83a11c6e067c08381110b1e06cc2e285bf06de12840d483551c720e1c25b83b3122906ce7e29126822306e40378075026e01cc7148a9f074238dc71d81110352162c9338206822304dc03a806f037238ec0398e2905922a7c1d08e37033e099c08381b324ce07fc10384232d22044412f8773095a38fa0d9c13700ea01bc0dc80731c522a7c1d08e3703660c42103c107040e0e0c1b283b3121d099e0838fa9037201bc03a80731c522a7c1d08e3704ce4cc4188c3c31c45099e0dc806f00ea2a7c0398e29074238dc0cf810703fe499c86d81b31c560f1471141ff80de01d40398e29289a171471f8e3b0ee60e0c4b841379f52041e0dc807100de01cc2c081a716e22a7c0e38e1d05920b1c08387ad026e4cc4ae59271034e2a7c038807300de387416482c7020e042c5b881a7153e16040e3807100e601bc70e82c9058e1eb409b856729fe58b41334137a3ea04442298024820f16040d381c716e21c8409b9011089e11448fa92cb03fe099c99581e9237602b43a0902326ea108408342678b02069c0e38b712d3e15cc959871d05ca4b8c1d341ff835207062c081c727fa07a42be41b98372022c038807504ce1df434b88cb24ce5bfc0e0825f03fe0c4448d8919122e4844434889123b62482188c367069907fe3be8697011601c403a80730ce607fc1888eb505a648da1b3c07100ea01bc1b38945002a47141f4926486cf01d4037836712560fa4235883910ea476c4a5436780e201d4037921110d220f4448846b23b60fa4498434d92a20d9c1c588fe84bf01c403a806f129e249449b91c510d220f423583e307d2242c12f896284cf06e4045834d04ce0dec1c1c07100ea256c4a789250706477c0d48839294e24da1bdc1b9069a099c045807100ea01cc1b2894512aa0dbc91185a506f622721b2c0750736245c9a6892084cf01c403a895712e22534908859510d221ac44888d92416245419d938907560ebc16991012186099c46f434d83720d94045834d12e2021403a92cd0f5a25b42c781292aca106c46f434d810a022c2c092cd0f5a0f842c7812909fa55ac879890b00ea01cc1a68921121a1cdc1d99472869b477c1a688392956244a1b2c58103720214045807500e6255c4ad8365259a0f844aa91870d4a488cab58891121e235ca7843658aee13fc27e81288373069c0dc877d011601d41b2858f0b7e06a41b78355070e0e6c4b695650842237a1cdc07100ea01bc8ea834d1072485c4a5438780e201d40378971129e24dc8ea91eb25b90dbe038891912aa255c4ad856312890d961b281b90efa01c403a807306de25544ab895b128a488c352889d0f160dee4358939238a06a400a436f836a022c390807100ea01bc1aa836f0e8206a41bd8971129e24dc8ea91eb23890dee1bd894b069a25321bdc1a3010a01c403a8073242216544348f11107a224416983a307420b248ef91012d2647fc84f844a86df0e0c1bd836f0716241a1c1c07100ea01bc4b8894f128647548f5908a86df0dbc1bdc07500de47541a6883910c624fa1b7c071129a2454ad9894086cf01c4488892d155a251a1b2c08b034e3ea21aac0751246))))) (q (q (q (ReplayFast.packedGroup 6 0x2ac3bd830300060a241498d4719860a1c75d82151b1e172cbf580bd218209aa18fc72700710c0e31684ad1b2d02b617f80ac826b01a43b6870b0e221c3c0f381e903ca078c1bf8d930ae60824168409d83421c8414882db013a034c38587111c125a741b381e707090276104809d000a107c8f9409d8e420f4c3bd81a1052208242e582db06a60aa414e8135063e0f54181809d197a18b41f88cd321ee3eaa181cd430c5a0c0c6aa409d817a5fac3cc87a3209a211c04e43d59ac218b46da83038606432218fc4db050d0276135848f013a125487b8fab279235a2135c7210e461c9c25f86cb007104d61f08cd104d600b436590f7063e3aec2478db3017a04d21e9c069064d004e390872500250ade0078798834301a403681a1056e5b0c255876d0e421c3c20f84a5095a15c419381191f4236fa193c08f0627054c6dc42b78152029405584c90fee1abc7b741a1834248d44f6876d0e221d9415b907f2cb25e9215bc7110a0a466c86f83a483431c8439381a120fe0adc51580690e4e1c3c89083018b52005a15bc1a100d20c042e382b7002d0c060d0907f07a50bf69f08cf0856f0e346c941a18e1606841c687f883430284053806d02aa01a43b6870f056e0a4414e81a125c646140fa81ed0ae60b440fa81ed039a34f468a8ccf1a4a42c40719146834305540d080690e2259643888d9d199e35946a8802d04320e9c03092950f32345482683ac834301a4387858f03420b4639082fc856f028405380690eda1c8438782b725c251942b982fd06010ade0368069056e0b42180c7112cb2364a17ec01702310b46388818f03d60e9a15bc06d0fb9052615b8d0a800b1c3438580ab000901a621082fd02921c8403482ab0d7e0b4217fc711060257f217ec06902920a5415582ff2ece1c4400b902505fa364217fc70b0e220c041ea42fd8e4a1c8c3908a890e52413c2088325002d0bc63928a5a84d71c8435f826a85a33e846cb42b799860574698414980d20524143c7270e461c8401c4149829201a4390841d1f5609ae7d08dc0829301a439381530d7e3704143826b02a61afc6e0872302920bfc647414982a60bf415e87250d7e370412183130eda1dac00b82d7117a220c44b814926aa5dcc8e483e3056e10fc24582d125c90a1e03481530d7e370418987271aea0a1c04f872305e20bfe2388c9085e31c941218153002e0b5c45e88832ee60adc0a98687002e0b5c45e88830c2a08e49aa83e3112e26a483142b7979a189c5e442878e4e09ae0a486ad0d462cc20a4c727013d01a6034826b0292033c18f83fc84d70ab40a4406982920ab40a4828705520adc00b828702920aa415b80a90e421dec19186cb0e42000c6ca80570c5a365c0348d8f147e09ac1788d0b06b236248a792e31b260d1c69842f18a421c941b981f6856f1c2c38895f882930a1c38587110e420bfc1f983dd0ef6012415b823907b644e41788cd1064e02a40a48d17070a05749718d3e864f0c7c1ff42f185fe0a1c39083f307ba1dec02482b704720f6c89c831f05e232f419383ffa1ee43f42569196864f1c2c38880a902920e1468292e302ba34aa178c2ff050e1c841f983dd0ef6012415b823907b644e4193831f05e205241fed0fd21290fc62568cd285e31c841ee877b0c5a0a1c17f832707e6012415b823907b644e41a983230d9614843858711070a0bc46698cb500d245b42568ccb199e43dc97181ed197232dc45a980726f50bc614387110e160bfc39083f307ba1dec02482b704720f6c89c8385064e0c8c36582f11a3201a48b684ad1a22345497197eb1a021e8c42388b485e30a1c388870b05fe1c841f983dd0ef6012415b823907b644e41c2831f0eca1dac0ae82f10de635040f390fc85e30a1c388870b05fe1c841f983dd0ef6012415b823907b644e41c283270e1e45b429d42b786461c2c38883e1056e44e414e8cbb1a8618b46aa84ad21ee0524681838502ba079c69442b78a421c8c3928727056e0bc495981f687bb0a1c1f983dd07e10fce15082ab07b50fc60a983e19aa60a746ca43dd850e0bfc193831f0e221c3c11c83db22720aac1a980f51ace33441ee9095232e14acbda43dd9b721ba44f18dc11a7e0be405c816923190f6e34182b687ab0df400b42ff85fe0c8c3908727002e28aa1e9c7270e4228aa17fc2870e225882143c29305fe0a4419383d307aa0a1a1e9c52107b60f4c20e90f687b7007c00d87250e4e04940fb43d58e221c3c20e80ad2f6a05240fa923c87a75decb53407180e24c321dac59509d24c1a1cdd34301cd0e46352838b9132235447143898216288a1c3c10b16150e0e0858afe86f719f4ba442478c0a091a1b7c699125d06de84f81b686cf4cc488541db8c66076c07343658cee399a1abc14d165655ca1aac10b15e50d3633d9044864b193c2fd8e8505af042c19280f520fa521c16b4325884203d40858f5e84531c9411483250f06146a037c06f12b1003e037800e806f01bc01b409980de02621a3c06f09450d1603790b8867b01bc58c431180de21fa0fbc1f71b210b662578224858f185c112428597b22eb45cf925b1771099e0858b0084bf042c50f42559d4a50141fb90772d1a1c64b56420782365a4a0ffc10b161107de04a8cee83730d4c16d411195220d1c48e4047808e04420d9c16322f1050e36581078c56) (q (ReplayFast.packedGroup 6 0x36146a980bb008e03542f284e308be017c3cd87a7102650ec6708fd11b5a0f341f7876d0eca1dac6dc8509009706ec4e44047886234fc0028d85078a367a00ec0ad198e00ec65d400988560074326849f00f202f41c6804b008e002407e87230e421c9c01c83af0eda1c3438587110eca1dac210864b02ea0e9c18492952eb1012e14580bc808f02f4145800900f2055400e864d017a012c0bd806301a63fec1c68103020a148420c8537027a025485b8db71a76358c0ea80051b0202ec015805700c21e6417581b325e6337c0238daa820b44d4010980c820704d46cc40d38eda10841c6931a80c71db46628ccd06d20254290931a8097002403c801d009603f43268d5f1aba018c7fd85091ac5018e386870b0205012e00480fd00f20074326870d0e16018c686810300963432031c00900f2055400e864d000a034c6bc8cc51b32018c3cc87c7209a04147fd81358a12366a082c0fd0e1a1c2c315864b20ce35b46cd818906123dec06a81151b39034e00480fd00f20074326870d0e16034c081c50f0c95034e0048079003a012e7fd80fd0e42062424f80d5012e054c3bd862d1b7614246d440098e420074391831f00f2055400e864d017a00143b687230e1a1c2c3b287210e4a106c210828b0c9600240bb8181009633046c08d091a5e356405c93e11af2034c2f881051b05012e03c80bd003a106c1458009030205dc386870b0c9a192c210876d0e461d9439087250096333465a8cb90206034c2f88ccf020b314403485cf0a46195461b410399720014bdd40d38eda1d9418781f5054e0b62025c079017a007420d828b001206040bb804b0e1a1c2c326864b084218ac0aa80630f321e7c82687e701a6040c09a8227020a009209ac0bb000a1dac1708d711aae341c69680cb0c024f840e880111ada169c8b685231ae5040e83383c71a55034e05d818102ee012c0aa87230e421c943938265042e18046b18d051a56321c2e5813280131c34385864d0c9618ac0aa8005196633b46798ce923721e643cd904d0f4e419c67591e5000a33b41698009261646d422f913b19e901e6069801d017a00143908725199a36046d180bb005e46e43cd87a7020633e41458a911ac603a4689807919be0b6c0dd8353114634ea081c02f0e461c8419b862b0842040c68981590091040e0028d810eda0a2c4d98d6306a6033a069c01d017a1c4424f804901a6040c659809502b6148465a964326da0e9a081c0050eda1c8c38587110e421c943b5828b1522044407480eb196a0e540af8cb903760b849a7838505b5034e02480050e4a0584069828b152203a46848d0505d6040a069c04902d2059c0b0876d0e461c84392870f19e6338c672802f03ca04d409f86570be6590c9d585e50ae6034c67d864f049504fe39187210e4e108401c413581ea4ab421081508207040c405879d00c646e40b08d0e820702ec38587110e420c6436782db070a01240b081691a323894680401d817a00143b687650e4a1dac218814119a236146dc802f003a27248db87990f361e9c0818a9101d2345c0b0804882071f1c8268103000a36140bb8d170516359c0c08d3f11460d4c05d815527c2367c0e882eb00a604d43208d27036a2e0c67041358a42148c9c38dbd1b5a453c8e18dc0820700146c281771a2e0a2c6b381811a7e228c1a980bb02aa4f846cf82eb0e1a1c2c315864b04de00444528523229e36f200ec43119a200146c280bb028200bc6dc80bd0e461c9c2848167012a017429087990f36413481e8135003a0a2c89a8d670c560bac1378011020504d62188cd1028200bc0028d85017636e40b3805d0f3e20a43cd88130f4e02542908509093e04d489a9387079636b41f791b508be338406584e30b960c9c2ac4135800a10c46dc814119a2361405d841b0f7e036c85b40d3800a33b41a9836d019e33a205ec0bd0856362a067c2eb2a9646da05ec0bd000a35dc6618d9705de00bc2188d950d9e290a05ec00508620aec15c40ad805e00b46a5406996ae0962002c2ff000a02b403682ab017a01a4067872500d21c8439381331b21033e3b687650be2121409f82a6817b02b40aa800500d21c2c38882ab0d0601b433882950542330c0018d47043200b40308799209a02f46c490e5075a342c94a83a6817b03cc1a993c90d7e0be46cb40ad815a001403482ad0556330c6c880490eda1d943b5816102ce342c9b98116815b001415582ad198601a43b687650ed61c9c05e8117015a052400340bd9a621c9c04ec163000d00160d0809d000a0aa40248069017a32e40699643019d034e00282a9017a027465c81a1009201a4b9580ad019f32d40af8ccc817b068404e804900d202f406780ad1a02058469d40cf8eda33940e281592c86340205ec1a1013a0124034876d02ba058c05e81c52c86338a05ec1a1013a01240b4815d00d2344c056c76d0e4a1c9cb21873c800b02740d08005015a01246618d310eda1d94392876b0e4e05240b181eb0e7a045a056c0690eda1d943908725086611d46c840058e4206846ca809d00d2001406980bd019e0a4c00181350ef60c0c056413582a63652069c1a10091001604e81a100d2001405e8048800b001420f90f4817b34c43b687650ed6330c0a48163258a045a04ec0d3013a04d4056841f01a602740d08721026a36540a980ad091e) (ReplayFast.packedGroup 6 0x12c31584210ce2192c20f8013056a359c01589c90422025c013402b8e4200ac0dc80ce809700e402386d10da6003c002800900024a5c00e872100961afc6b4807b1aa901fe390807b8372086a025c76d0eca1dac1528d671b8201ec3cc8fdd00be3384015804a80f70bac152805300f636f4249809921260c446cf8d2703be4fcc68b407ba09a0a94257913906a640d4a078d74804f1c2c38887210e4a1c9c95980e92d6a0b6a007c047000a0024000929700720074385871105620ae4326867100f6363c00186d105d6365c01387990f361f1c3d3800f0162364c8b2837d00fe06ec8a48cda80ff1db43b2876b022e030c03f93aa8163124c05840c380061c2c3888d0b070203740ac91ad1b12079c82e400f804e002400e80390002011c00282b90ce2014c00740278012007401c8001008e001415882b90c9a19c403d92970eda1d94392876b0e4e3f7402f90af19b6009c0158117024a06ec31c40b180a6424c1888d1f03be06bc685964300ff14840fb407b800a4a5c0aa90af0f3241343ff81550472014c39187210e4e0c540078d8f00061b446cb807f00f61dec13986010e6208847ce8b1680ff27b41058f6f284a35ac10f82be80f71b4439187250e4e01ec8398ae116160f042a49033163d01ee390872714562c4c8bc84b719b6022c56b400f862a1e646c78d310da2003c1e28d971b2645946c4402d8e461c943938027005600bc014802d19d2357c66b8d43024a06d408893cd2221015e01488d08003000403f8cb300f6002466587650e421d746618181071a333465c85d3002e3222000c07f196601ec0008cc70072007465e82eb00ae002466580c30e4a1c9ca7f80b1199e040466984950196117c2308467199232c4b7e8363261e06ec2ad8cb701b603a4ba1819682030024665801d197a015c01c82eb0002331c03d807f19661c940588ccf19861c2c3888721199a10f42f986710a6e459403140cb80f600e400e8cbd05d60024b728cca8163124c1a38cb9037632c42338035010501fe03d8001198e1c843928ccd0a12025460e8521011d01ee0048ccb00721b4c66886710da21afc6694063870a44e2000c009199600e400086d301623342000c03900c6032c658801d197a0bac0048ccb01861c8c392831910121e9c03f82450002117c23191112dde3322000c0050ed6032c0048ccb0072030c0318cb1003a32f4175831910121e9c407884700fe0b84b72807b287e12440008cd3199218aca08407f8e4e1c8c392897708be01fa065c063090e002466583cf199212440318039003a32f417587230e4a1b4cb72845f07a25eb2058c35b00c70074002842d056900e600480051afe330494b80390f3e1f9c03180b11aee012400281770302360468491631a5d02c60028ced001235fc66092970162032c00480051afe330494b80630eca1d743908727162600146bb802b00721e6c81e81031a1203740808d810a7a0252081c00502f636042e98d2e8197005c002838d1aed02c60318048815b14fc04a406380721e6c3d3800500c633b40b38d8080c7055400287230e4a1c9ca7f806319b200a48d4807b1af6117c4c3406382aa1c943938005261e06ec0748d2f02ba342201cc0050e461c9439383b71af644f47ee805f215e351466c802b02aa33b46bb811129fe022c4c3401d803a002439187210e4e018c05680391b6502b614c8d8e80c7032c14c80ad000a018c00e87230e421c9c0588f7d0c0e0db401c800500124a5c0298d851aa6367c68b802d05da077419e8dc1282236b424883448163032c14c8005003a1dac05682df020602c403141038e461c840a990d8816300146c28d5301621afc6e040cb815a0014031801d1aee351c05886bf1b2d02b6002828b1aee0a2c1478d9502a601e6369975a80c7007403c828719a10076031801d001202b431f86471b6637040588d5305163652058c02d0da20bbc52140ad803a02b2031c01d000a19c46c2401d803a0014031828b1aed0076058800500c633040048d7f0c563514bf587a10502217c00e40b1800a018c0048d7f0d9a191c6c340638012011c36786d30c8e36d2023c7210e4e093200ec0170cb5002600287230e421c9400480470c9a10ac00e8cc1199a02c415a80cb0c8e108466986cf18ae327200ec0470856002400e80050e461c8439381031b0235146bd861100c61e8442f80390c56034a081c0470c9a002400282b5001210ac00e80bb008e017c3d0885f019618ac32381070d9e35546d4861101a7054c32c40cb850e011a05ec64f065902c665d8611198d011e24f8047086236e2023c0bd0162011c0048005086210ac6c28d53003a02ec02f87990f361f1c82687a70e12359c0658d7520a6402c0698dc10d1236b2065c30b1aa600146c281030196420c6704103a1f246149a785991b7a345c084912d1a4d034e00284311b0a545cbd4845f2876338205ec009085600740588431000a361405d805f0f321ffc31580471aa600146c28607056a3df40978d74816310c466840ad99a201e614c8cc280c7001402f90dd00c2018c6978167037633b2023c047001210c40028d851b3e0ad41e2827f0c8e34fc8dd8078808f011c35f8009086201e60028cd11b0a354c6cf8dbd1b8202ec01682ed03c2126c1a24063800a02ec0588cd8808f12840048005085600742188da719a2))) (q (ReplayFast.packedGroup 6 0x24013802f1b5e511402c402f8e4a14242838014805b00043b687650ed61c9c4e084351391009e39280270a0e005401580ad19e500ae2178000804f00046d18439062500763b687650be1003e007800100da36440098d950002001439187210e4a195c2108433187201f2009c435000100460368000801f0024000876d0eca1dac2fb91450bda0334a12916d02e90026219800180021a0c00280091982003c25580010e161c443b287210e4a1dac37e86f5225e137c00e8047199a32d46628031197a0e141ac847b02aa0ae41e28cb903d25cb40c08013197d002600784ab000200143b2876b004e002426f842b08621bd40158047002236646bd8d0f017605849f08d5f061a4eec1e28d348023009c0048431005600140168d0902c2003c255800109be1dac3b286f5008e35e401780610f321f1c82680391ab246b400883ac807300e40044031800a00043b58765006100b600784ab0002002426f80050ed61d9421886f5005a011e18784f8805b00240168039800200143b58765086200c686a86f4805b00043658031005a3572018c02f00021b2c3c6402b800200143b587650dea137c0078d811a2602ec8b68d9b078a34ec8dd8af5061a05549f08d62804f000400290ef003b003c29b81f3000200143b2876b09b61ae2009d1951965003e0098009000200143b2876b085610c437a800f003a0c3c0138d0f1b4a35ec6d181df0a4602ec75d85a703da038c6904027800a1dac3b284310dea0c3c385870f0a76132c26884db09be1db404b8ebb039a07b42b98fa9004e360c6848d811a5e34746be85230b9e0cba013c4d10eda1c3c2b98fa9005e1c2c29d80050ed61d9421886f523721e643e380271a2636dc69d8dab1a46057424b88cd00de0d4c4db8d62804f1c9426d87210e4e04ca00ec70b0e1e003c29d80090856000426884db004e1c8c3908725005600c46868d991b36148c034801d048e0fa41c6801717cd00c6385870f001e14ec00080050ed61d9400484310dea10ac01380130062343c6bd8da30176058400e93e1071a26dc6af4031800200240098431001e00ac0f0870b0e1e14ec26884db00a6001439187210e4a00bc0188db91a2e3614291816100d2091c05d82ed07d201745f480150f32167c188403180020024007802b0e161c3c29d84d109b6001439187210e4a00c46848d810a4601a412383e902a62f9a018c01300021b2c016c2ed217500ae385870f0a761c9426d87210e4e04cc6db400f800200143b58765001210c437a84db09be009c891800f1b0636741e2802d1a79003e00080090026009c26f84db000a1dac3b284310dea00ac007802d1a65003e00086cb0012004c01384df09b600143b5876508621bd40158031005e003c6c082ed1485003e00080090862136c26f8027001e00b469f400f80260004002800909a2136c26f8027001e00b4697400f805e078409386cb01760bb48dc83450f42125c42f8143007205ec0078d37012a14849c340398e461c8439284112896167c0b6865c806310ac69a802d82f6469a015c42b000a00ac6bd9123078a3662015c0052062360489183c51b35009e0048001000a1d943b580271aee00ac69884df08621bd489183c51b1100ae0008009004e36440f280d50eda1d9439087250ed6136c268821502e6045c0fb8521085610c46c58d950a12054ca8b8bdb1841009e385870f0a76364c6858013001200046c88161003a063c0c681bb19b645d43cc87c7225a06bc68f401380121c2c3878ccf002632d4666853b0a4602546598001003a1c8426d8cc3030232e42e78251186d004e0048013199a001400087210e4a1dac393801d0a42025465980e9261e4acc17284db13110076390872509b6195a009ccc3199e00243b687650e4a05ec0bb8ccd197217c465985cf002a14242158cc6801f003c0c081771a01003e672817b19c50026000800521dd0006002870b0e421c94393870f001200e40008053252e011c007801302aa42bc3cc802702f60c54016801d0a7604cc6d78d131b6e124c0ef8310803b002400e80010026003c013818102f6011c016838d02aa005c01582750e42148421080950d7e3e846dd402d802600243b2875c8057001494b8ce90642338c8a782fc804f001400e802b0012004c01c8001252e0554857879b0fda0f1c013402b801e00240238039054a0f1cbb18d38804f34ac9778d288027003c0238009000200e400e8013004e00b4390802b1a5601ec694402d8e4e0a9401686d3013a34fa016cd390057058c02440278026003c02380050012000494b8039003a1db439187250e4e009c152802b19ee4acc088958b01d60b4c4bf402b8eda1c8c3b287250ed61c9c36986d11a7e27246b38dc125660444ac580e905a6020468b8d7527a205740188d9f22da36f2013c013001e011c002800900024a5c01c801d0e4a1c9c15a8671004e00b46a18ce900be1e643cd87d70f4e420c66b930f036a03a468d92ab1a09009e17580270da201fc6948d5500560f146a4402b9a52014c3b686e122ca340c6a882b72165009e390802b1ac1004e0138039001200740098d61001e00043918721066e36cc152802b80f63532013c009003a004c6b0800f000200e43158027005633da013c005252e06ec02b8cdc8027003c023800100720074002876d0e1a1c2c3b2876b0da6) (q (ReplayFast.packedGroup 6 0x33e00b82d7117a220c08582fb0472225c04f80c50bfa03d40fd9354819b15c400840cba7fa0042062c10b002e054c0628a1b05ae22f44418a27046a5dcc50c40c58216004c07380ff01962874066833b018a475c00840cd81961d340858a1705b6407c4ae89728197042ca808011018b28b40a9907d02a622f4441932d01ce42d450e860b0ad1030e0f392e3119d02c600096be815b069c2c0969f11fa508204ed39500210266207946e812f042c57340959e723ccc2ae8eb680ff129c112407d912e220c2fe813126a901ee4738354800300041ba407980021b7203ac0010eed01be000970c80d300041b84063800252f2030c00127f10176000978c80af00049ad405380024cca025c0012465011e00093b8807b00049fd4039800208c2018c0010dd900be00086ea805b000484f401d8002178a00cc4ab0089004e00988eb0021004e3ef84010ab6039c08e805100460d42008c10b005a2adc00e8aff00220c1433c81ff15ba1cdc1d980130e823ac41eb95ad000e01643b387690402152cabd89cb201a006401084fb0b1e14ec1c993988027007457f8011060a2b740168ab703fe0ecc5768013000e04b4b9d8059249e287a009caed005a2adc0ff801d15fe00441828add005e004c02c402f802200741a68afe803b042c00e8ab7005b5c3c008401d8216287c085802d15960074582801103fe0ecc39b8353013e1a94b248f6711a6235c15e88970f263e6c2218031074a28f4bd386172e3e0c2c017805911ce2c0432796f703f900be17386a51ece172c25b96092082171436c864f1ee23c3418b802e80631a94b2488d3112e3e6c221868511b221f446b87930e6e0ecc7b3810b06561c5cb768059096e582436c864f078e0c5c17485d906ba00be2d093c0805b042c008858d0d3a022c9a18059005a0d0c0188007005e06a429488c103920e8c99f4031803a042c5828011006207fa016c01d02162c1400881ff005a00c61cc823d0022193cad28b00805b042c008869d26860164003802d005f07fc1d98aed22421e442a2822a805b042c008869d26860164003820106a607c400e8b0503fe0ecc39b874103522b742a5900d0b1e027c000869d011616340db86a5023a0e2c1f1853b109a4f9200ec0010022097c933877d2f1a1a5c8ce81ff02160c745f5832315ba2b2c25886a107d253c4469883b112e11b403b827d2649004e1cc8270802307fc0cd80170022004c1b2801c80571a5c04582050b1a0cec244819f077a0e9a00ec33b03360b5c45d8f89117a225c2ef9291003a099a013c3c3291d00761c185df03360b5c45e8897110603d43958011067e170c00e977302162b2a00ec10b15b9004e00085df03360b5c45d8f89117a225c44180f500220cecb6580e7101a1a4c523929114f65dcc53e833f14b100460cd825f01360e0c0cd81ff0e56005c16b88c30f2622f444b81530022177c0858b052df22b2a008c19b03fe1cac12f801705ae22f444b888302a6170c2ef400f800206aa004c43d0772105c20a400582162c7a000c00108660004036800f0eda1d94390872500260014210841f002211d48f98656800b00040098009000a1d943b586f900da00ac00787230e4200746c38da91b6a37046cb86d3255a0a8c64e86111aa9007600787250002004c0368009000a1d943b586f90e423e8412192ad0a9a361482f8db2801f002400080050eca1dac836800f00120004391870d0e161c846dc8d91052e192c19b401180121c3438596c8801f00041578d908013000400782a30022002400087210e4a1c9c00e8027086a10bcbb78da6804f0074016800e803b00440048001086610bc00e802f0c9a00143b2876b0dfa1c843928509004e30746a286d31a9900be32680050eca1dac37e80091af601e46d040278e461c8439285090c22302a00ec64d000a1d943b586fd0e461c846c080271a9d00460048001000a1c8c3b287210ed6004400e8d811a9e36e4219842f0dfa009e6d78da30da6184464e401d801e0abc0004011801e000415780050e421c943b58011003a0b940138a7500021c9c392806b001e0a5cb5f80e9003e53fc01f870b0e220e4c8b68062804f1dac002801d05ca0044004876d0e461d9439087251392262453a912f0842436200ec7210012004402480050e461c943b5802b004e00bc00e8ce70c22302c1208541225e01d421086be803b000401e876d0e161d9439087250e4e53fc0dd96bf06e6007c00e83930be2195a017c0010eda1d94392876b139206ec1b98d3f02be345a013c0010e4a33cc0dd83731a6a057c6874009801e0024013402d805a0002004c02f0062003c00080090546061400287210e4a1dac32b82f12ef60b9416f84ad06124702018c00108663dba017c6a10b1e00bc0a98a7e805f00143b5800f0002002415180cd03d2509416f81850e4a00bc4c5854d14cd00be0078027800200240c28727055e27046dc4009801e00043b68009004e03f40178011038a0074b2182af0a4202546dc402f801e000407a806d227100b61578db8804f003c000802702fa060ca28402780120004007876d0eca1c943b5801d22720abc07a83731391007600780010e161c444da908922710026007801d00121c94000876d0e161c84393870f0022072c01681b506e60abc2b9853b018a36e46db80f505a1002607e801d0e4e) (ReplayFast.packedGroup 6 0x7d42ce834f1f5a01a400881090226041c01686a10dee16e425881c501fa04a42228469262500b62fe8f672caa018a014c7b90d2e0b94040805b0d060d9400b83a1060e00741df83350b5e213c07886070ed245b425486bb015a5744a1080b101360044888836b00de0fa404a401d86460d9400b802903ce1a5c00e810b005a0d8401782e105ca177c02d83a10472013c0248215054a035409386fd01361da4ae8811100de03f42a59318809f00a41c6802c805f00b41dd801d0052042c1b281e7010206fc8e080850116085402d81851d7610740048079109d00b6014810b003a0d9400b81e7075e1a5c16d8261100206040bd83bf0c2e0c3c183830b040a4cfc88481bf03620a94060968d075612c486581190bbe545c2fd911501ee5bec08e8074801345040044029805e00741d78029061e0c1c1dd969d0dee442409c923b0c9a08e400b866b0232177c36f8060805300bc00e81e70d2e026404b82152662031c061869705c20e748ad810b06ca016c093809b00523f348df825d00ad00a62ef86cb2ae60cc40088029020e1d24716804f005a1052014cf431e9637c471a8447088a00a40414097803a00bc91d81e7041a47d430b833b024e02641d785df00b604c4099942f002210740838f43088a0414064809700c6091c0c34133a2da213a098c6fb2ae5049e1ab80f88133079c00e808f80da5992017c01d03ce035410a806d0d2e023c1858205037e00bc15c408f83ce3aea00ec7810d2e011c00e817e80eb004408381130212595404b824720aa018a02dc6970b1606a402d808b029a16fcab991af00ea075c04c405b8136023c0d4805b002e08cc2ef85fd019e044c09381a711fa0accb4381c1058e06ec02482db0752080476492ed07823b12093c5df0022041c2758445231e0cac093408f80b6177c00b85fd026206a419d808f020e049e00885df024e018404d886910d61cd4222889111b21de49478690826306a406740898d3a42dc83f8088825f23f40084017802e06f2094c0170509044e00b8112824f005c0b7411d802e062a08cc0170ef5045e00b87868223005c5894109802e558a083c0170231041600b8aa88207005c5434101802e28aa07fc0170cb903d600b8556819f005c57c40c9802e2e7a04dc01715ad025e00b8bb88123005c561406f802e2ba2031c01717b1018600b8b3280a3005c59981cf04990106b4f8010804f13c400840178082162c013805100c2005c1a8801f00460914164816b0252543c12a8f91035e06d41ef82e280c301840088041004e2dfc009801705ae0cec031806f012d01860208027035213c41804027804e042c5118041028a039a020c0410122042c04d8a2c8083010403040918082009c00280618216024404f86a5059a189a020c0410b0e1e040238027008218cc1c440418216016401380c9138e00142a49019117a22ec46288971f1221f4067880104c2027c0208017159e0ceca6f91ed00220b0c58b91710f5a018457840cf8216009c51140c98136039a062c8192c12509a04bc027000901be45f80270b2a15a4ab78a4100de06a45d28445187901be603844517310106013814d002e004416b833b005622f445f843f06ae0104ab781a51819018e1c38027802e0b5c45e888301ea018c06280970472009c064871d01fe018a013c01705ae22f444b8063019213c4008871d0e321c5401380c50bfa4c4c15e805100dd025e04b861a80df3dfc13c806e8193005c031921301ea0b5c45e888307c6042c9aa809e804f033c03180270caa005c16b833b117a22fc44180c92642040411c91f115b103260678063018a06a45d4872f002e0b5c45e88830676009c06480ff847247c404f40c980c6031496d809787c6147417d4027804e033c04b408f89e20b12013c15320fa22f444180cf00c603140138807179e4d541f1851d0121009e0678063018a06a4047815320fa231443e80ff17562edc01380c881ff005c83e88bb1f1222f444b80cf00c603140d48103020a228407f858f23da565419f83ec820b033c03180c50352005c081833b20fa22ec7c488bd112e21941d79389074a064c15e810523da3bd43b9833f034e0d548008010820b2ea45da908b26220042081c103075e4e249fa814a820741f445e888300c6033c06288a10b1e55cc07f935507c6147207fcba921e22ed2064cbab21e22eda031c017019e03fc16b8063019222fc085833b013e024456c81018e560e42064c2d7117a220c07a87cf0dfe0fa408580c8812f042c56c406380c6033c07f8b9d17421cac16b88bf06760e445cd406381fe025c03180110216027c08582d7117a225c0918aea80c70cec16b88bd112e219444180f50202018c49a8c1b0bfa4d54222931300760f9415e82f5075613b4adb406384720cec06282d711861e4c45e80f5064a01f42b48c0f17c60a0c031937915c9040619d82d7117a220c07a932124f6303c60d856908422f8a07fc10b01fe08e416b88bd11060bea07fc0c5019e1a5c08580f10f720c8c17280ff0202005416b88c510fa004457580070a020ce207fc0c5019e200408580fe82030cec0a381bb2a9903fe19d810101fe00443d681252a99040616b88bd01ea09b207fc2d7118a21f43248ad900b20ce4003409987f60262078c323071a199206dc19f0346022c34e933f03ae03c2020c5490081)))) (q (q (ReplayFast.packedGroup 6 0x144440280172b4a59f403686850e2610f41dc938707a202ac05289030652427407c9111130e4e72020c06d069500ae008807f00ad009e00b810b100a0654039809b016a019c035802726625a74a32932b008200cc065812500221c74af64027802e009c0ca880500e6026c0254027802e009c0ca880500e6026c08580cb008200cca104027802e3b2c01380b5032a2014039809b005608942e38f2b039a07bc0f98eb91d32038c0274027802e5c3c00b8195100a01cc04d802700963ae2013c01700e600ac30b8f2b004e399440280a902a23a6406e81d3016a065404d804f833a1f6c1e282f71e2e0a4c0014027802e02d40338195100a01cc04d810b0206185c02781250066012c01380e9025d013e010804f2bbd040eb87801681d3129c02b40b5802e06544028073013602d2056d1bf0066012c056871e816b005c34288052b4a1d847d786af0e2a4e1c3b480cc80e7005c34288052cfa01b4ad2970f1f5e1c541dc86af270e1da405480cd282601cc0d79688813700ac05b809a8057005c0158ded02aa201405a80e91d3205847a440e9802e5c3c9d540b5805637b40818eca8057005c085802b1d9605547a4815f02ca3a6473280e92d7e00e4b878a508057005c015874302aa00d4b32817903ce0cec1bf4035832a005a015c017032a05e474c802b037639940ad8f48805738c40158035085e3cd2015ce3102aa59940f38f2b020a000c14d828d05263d347748f1700560bb405a8f4f0d96191c3634105802e0554b3281e71e5607a47a581791d320d642888f492b4a148c363947f100a2d7a081c1691e91040600b88e70d0a029426e837881ef0e3c00b408180660202056c0ad135e00cc02583a70e3a015a078c67b002d03b602583a6819f2bdc598806f158103260858b22818f3a7c7ac85231ea903167aa85cf1eb1030e4f88a0b0b360d5205bc0b726a227e205bc5a5016d03061aa8b6d0b362e1a05fc5450a82005205ec009283210f205bc59513b502c6337801680531a1400bc017005102b604c86fa813726bc7a54099814e406a04bc73525024c5204ac541112a19a2031c1f500c502463699204810707ac0f1818e8103012c0084039821600e40d4810080eb07a4031403990b606a408583050e8201d427792b90ed208a48c8842d085e08749828039056a1414552973e80eb042cb8781210201016e02d962d0066004200fc67d003e01d44b2871b06860d0499e8625083241c203ac01f0cfa042c0738965028a1c7438d834306824cf4312834900ea096c092820f00d1007e08580e706763f4c0a2801b003e05acb078f910eba049203cc0a10412067c9a440698be2098c0344077aa26004203ad51700ad005e085801680e73cfc7a5855d1d7101c612282b505ba09e47be406f8a8a166c1d9823a80d3156c2e440638ab61712030c55b08b1016e2ad845a802315cc00840578aee004202ac5bb002101462de8010809f06b4008404b834e0042019c581002100be27b8010803b08b400e402d81fa0ec2015c033016d007613c822e802f005c00e824c802f00ac04d801700220184365802d00de177c028804b2912046421080ce8057005c00880610bbe00ac02c84cf179603e200bc5df00ae00bc04d8061009e005c009805500dd015e017809b00c2013c00b80bd01da177a017c45f00ae018408c804f002e026c016820300dd00b604d80610d96013c00b85df00a217f40d480cf0e6a1b040088057005e046405e802d114e031402c405780ae13c4127882080af013c00b806100de177c02ac421019e1cd427385fd02462264448889311ae0cac9528948809f007412680d92022018408c85df0bfe1a9c04d804f019e1b04008805511ae4e5ca6180590b1e15e40b840558d4e17fc3608011112254e4a79843f057a03da027c5df02321a9c04d804f0022012c0d4806e809f046427b804f087e48b2027c0bf2ac9012e2ff873303b2111427488992cd25324ab6402bab86026c34e934d087e46bc045842b264d00760308697003a012c02c805b00de013c975801100560ea41d2819306762ab4048402b803a013c97580110d2e012c02d806f00b2177c1b280170bfa018415e802b01221cdc1d983b520f60caca65402b803a013c97580110d2e012c02d806f00b2177c1b280170bfa01849c4802b032601c404d404f87b20152017cf8910ea01ca016c4f10c9e25a41f1939f0fe222042c788752b2a10fc9a085de8053042c080401d803a1ee4085805a803b00a434b952d0472042c0168029003a0ebc2ef8365002e00bc08c80570326069c027801080af177c02b801100c255b4222809a80af17f407b8581087e071cab6807700c6045c30c402f805a00a4017951701ed00be016810b0472177c1b28017002200bc0c9804f80de026c274862e805f00a400e83ab005e02140e1404986861d3a017c0110bbe0d9400b85fd0f7208e40168029075e1a5c195833b2bb20c8c1708077005e109400881070206044c983402f8bfa018c08b831a805b042c01487b9003a4f3499f805d073e1bc409340298646042c1d0801d279a1a0c2ef8365002e17f41ce83a1060e1ee400e83af0d2e00a416981c70ed2162c2c085b90b5e1bf435080a9077a12c4464842100e900a640086830bbe0d9400b85fd073a0b241d082bd0f7200741d7869705ca01dc02d8029077a) (q (ReplayFast.packedGroup 6 0xd41cb80a1014e040c0148023021201b40418903279a0ca200ac02900761c540658769006a04bc0058027002e0424094810b018e3d4c0208093002a0bcc064859b0189031e014803b0e2a032c3b4812f0016009c08580c70083010456d40c7805200ec38b8035025e002c0138023002e0424094810b0126005406382f301923d5c069c4a1027503260628ae71fca2b82063c5cf0b363b3c60a80c5983e193c4e34093805200ec38a80cb0ed2002c01380418856145a00cc0b90be1002e097810b006a01640948103005212c400c80930082008c084800b1da6185c89b8099000618b40628ed0813300747004041820612c402097130252042401a8099058e006401480231e5a3b247058f2f1d2a3cc40af86cd13e9024e00c802901961da40948035020612c40208109019226cc04982c701323cbc3668f30812704a408480c906aa024c35f80c68127040c2588041005200d401181090252024c3668642812712c450389f10d9a002a00cc019075e00a401d87170206042409483a51efa10bc8a582b9059e164200cc02900761c540658769006a04249c3809300320332049c1290052040c258804101961d9c3b48109270e120c01d86bf0e2a145c21e83af006a008c00b89af01a604440498f3b1eb63d140059113220504461d7810b16623ca44e180bf07662d6a049c9af0962024c366829f1dda3cf47688f590c22174c88e40d38216576c7a98f550d9a2cc204cc09924dd008e0148022814713d4279878901cd023e88f9398811b456c8d2404982365cfc16591f28047034c08b80cb0ece00ec38b8023009204241d383a503c63df404782ce8093456c30b934f01e620ac479402381a6039a00bc109025203c400b80cb0076034c3b387132af60dec3108191239a0fe499e80230082023499896930ea60122046c0170252042407880d300761c4c1bd80cb0ece18848e68023008204940c886230ed2042c051915b011a562a051c0f10076032c38987670c4255ec35b404f8c5a0302011d0412b7a028a00dc02300360fac09a811b0d3e135c08840418082013a09ec58b007210a48a584f30a2d04e62c581c707420b74073401790ee005a09ac39b002d04ce0ed801682632c3c00b406580ca005a097c805002d04a62888016824f4a9c00b4125860a005a091d24f002d048695c8016823b164c00b411997d6005a08bd647002d044e933801682233d8400b4109ab4a005a083d6ed002d04161eb801681ff4d0c00b40fb91ce005a07cc85b002d03d644d801681d344a400b40e39fee005a06ed127002d034e3b1801681973ebc00b40bd8eb6005a05dc759002d02e63bf8016816b1d5c00b40af8e86005a055c741002d01ee39f801680bf1df400b403b8ec2005a01bc01711361aba006c01707ae01ea004c017004e00341518e5d052e398410c80291cf2002442d842f084239c401d8611047e1fac82693bf015500360068017001239d4014841d015e398c6e680bb07ae009c1cc90af00be058401b82691c8e0794b4e91c0801b005c0578e63004e00341458e6105d60024014842110b6373405d8e790f421e3c18c86cf01571afc73d400d801200a421080af1cf2034c15a4009802e00243428e788013005c00480270732042c32680ab054610bc72e88ef1ce2472c3088e75001a02fc4cc40ab802e193400480af1cc6009c1c7839901560ee499886171ca60f1473540ab802e107c31580af1cc6373405d8027071e0e6473a80b51fee391c0b090af0f42217c07d86cf1cf626dc73093e12e3e39aa004c009004e0a5c73082a31cba08641578e79085e39c4308803b01561fd43f6823e8157005c00488e7004e0a5c73082a31cba08641578e79015e0e3c1cc93bf1cf6603c25685db1c8e0eb4735830f298a44da004c0170d0a005c0578e63004e0e3c1cc92a70446239c06583b9017a0024055845c815f005c01382ab055202bc3bf83d7225209da057c017004e0aac73c82911cc20a7472e821905520e3c1cc80af0f321e7c3e3904d10524efc73d80b90a4212b406e8e47075a39ac97182570c821b2472540dd8a423734a1e85371ca639d473b80370b9e03d205cc017004e0aa46e6838f073202d400b80270522398414e8e5d015e1e64826821905520e6472383ad1cd602e44c182568173005c013838f015e1e643e38e470522398414e8e5d043241341d68e6b1cea185c1128aa51cee07b48968e4a815f02bc01382a91b9a0a7489e8e5c815f005c01382911cc20a7472e8219055237341cc80af0172394ca1e93312d3a4694a328e471cd6392c84681611ce9034e0728026819739e46e680bb0c1e39d421e83f9016a391c0b090af0f42217c06980ff0c561b3cc078e7a816b39d401393ab2e264db472980371cee17bc73585cf11f502a61cc8016814b012c1d5409b802e064c1d785cb0c2e2acc025859500c65ae491288d315b621943a0853b09ca1582039c8c7156601fc837403782d2059c72940218216016400b877f004e0e3c039807f22524ae41d980170d0a009c1cc8007071e2af405985411ed60394785862d1eda603c2568021079653fc1dc814f1cea0a8c75480371de101de025807680ff0ecc5594073802e1dfc95c8017004e0e64003838f0efe44a4342875b0e2e161c2f69145021e01ac7ae8ea102b639aca7f918880d7185c47c404f802e) (ReplayFast.packedGroup 6 0x42c081801b013e006401795c101722bdc4a488d311ae1e4c007812315922bc403e864f001900be5628afb00262bac015c541262a212440a885506ed006604f802300322b1457d854109ce04b4286885307861f5200cc0b9001e00643528023075e0ecc00f8ab5012e52242c7801d806601da00cc3b301bd0006000801b0216016408180230a960ebc0aa8009003222e400e8b308047004c03f8aea803b0554081810b075e046c00c800900b2007425884b7003e1a7404390cd07ea5a4a00fcfe915b1007600980590bba01cc43c90a915d50066009802e8013080402c40018216016410080130002040c30b971f02aa02348ad810b00b2027c00d8009003e0064031801d15d6152c98b88531096209443c8edd01220f2200ec6a51dc50066009808d0066007400c804b005603bc987401f8026055402c8b3115ce033c2a588b900390026b8f809d250a396472d806100c6138c7288e57001211142ca86cd17ad005e36786cd0109000600981550216007ca7f801b0002005c01d93310851005e0098103003e006c085800101160554a7f966b0cce00fcb4940018026042c081815501ea008c0008c2b002d000600980ab0216055433396bf084200042178f688047042c08181af223e00741d380232df5007e009810b00b2027c0aa8e6d017e152c1008ae715d62b6c72786a508421b1c737401b8a2a042c009801f1446286c08180310c9e00e45168059142e1cdc0aa854b04020ecc45c900d0036013a01cc0fb144900c607381050062150450e4031820e02bc0828e7d01163aac50e812d142d007e085801f020a039a00fc103142e28740098a2d00de016405c81070e260dbc50d80ff012a161c0258079003d00be076871d0102007405640258206285a00ec01302421da401780110096015402891bd00ae2594a7f83430112016a008c02f02421da4008401b805e00cc2c780108033012c01981c6802302ac3a5801080270074074801b0026009400d8583009a48bc01481070e2e00741318019007a596483f80d68027017c4b483f70026160c2928029024e013401e81b5026e4932012c01b0b0601349178013024a00a401e805f12d210dc00e919d104201c434f401b80360134014801d233a00940218351017a0d0408d871300ca014c041823702720b54073402580be484a00dc05f0052007401c858b017a145c29280af07ee006c01283b88037017c2c5851707ee007401480bd015e149400d80258c2e081a00dc01b0052162c00e80bd015e009403680a7008e1c5c51e8fd70062024a036c01d005202f438b80af12c9009600e8029017a1c5c0578013072e259200dc05f0b16145c1fb801d005202f405785190a4a004c092804d01d6009403684e322b6006a036c01d275d017e014801d0e2a02f2026c58b003a013428b8715005202f201ec8b1003b01ec1fb840902061da403a806d0c2e04f400e85192bb2043401e401d820601b430b813d00f60fdc204805f0e3213d4012801d2e3e04c2036c07b07ee1024036407b8ed2147c08f87690a2e01ec05c80b7087a020c05140b78ed2145c27984f501720094009810300be0e5c82083bf023502161008823240900de02f92c709b651dc0428036816b1a8408c8a168163001c57b854109ce568c2c785a5010102a635685de8143165404e40998076184c18486c7022a46c405c955e8127040c01492d0811f152c02c404d806a01341fb8039007610a42168127266101361fb803900760134214842b23120474998400381ca000a045ca5500050216a1a800281070a5c001407b8176000a03ac0b500050196154800280a70a8c001404d8302000a01dc0b1007501260f383be8077000c054807b017a02e4998969d00761da40718049133a013428c806509e60214a37827b2e2d013603d80bd017201240dd9331133a5a7401d876701c61b1420d804c809300ec085807b017a02e408193312d3a1d9c0718049037606bca7f86c5009a1c6c479404d800601ec029864b216e0a44172404980f602f405c969d266200ec081808d0092013403a87f328ca1da40e480850836081a03ac00301b20a8c1299140809b02e43b4808b219a013446080db03910136085804d00e90126001807b017a02e4081808d26625a7401d87690ece038caad80d50026022ca3281c9021653fc02482e525e20a4403a8405235e3ec486583a680eb53fc036c0b9040d012612982068077000c07b80e3007600d403d80bd0172023499887690026556c78c804906a100ee0858a1b02061084085803b03f228b450b804fa47e2872022c0b90ed2023a020c19310ce012a01dc07b017a02e419940358152000a013cac107662cc2011d33100e9005e3b4873d2249005650e800b8066044a001c00b004e127c00a80231ea200a47a98017020600d40978109025200ec89b8a4f01323d5474d80030c5a0d54060812d018500ee00a80231ea200a47a9801700761c5c0818035025e042409481f1074a3df4a0792390006013c7aa4023805200ec38a80cb0ed200d4097800b004e0424250938700890056014803b0e2e00d4097800b004e034c0858109025e00d400a80410046005c281802900761c5406587690016009c24f938708520334a7f80b71e72142473440418a0602fc2a58aee8047002c2158026802f040c097802300da504c00580270252))) (q (q (ReplayFast.packedGroup 5 0xc081802b00b20ebc07e80cf001e00441d98afa802301640aa820100320664998932b0039003e5628ab50402034404f400380260034001810315662ad42a084e7001e285c0098ab301720174091809f003e57dc55d400f8206000c07d8107157a1c4c329837b142d000e00683af000203f40aa83530b0e26cc007801115f604b407d8b270006005c04e400382aa041c38b8eab074a000c04c8e8d0c5a3ab200bc587017207140cf806880230ecc006400f876600ba006c00102aa003c008803b0036005c08387150062008435f802f02b6041c38b815506a64eac01280330a82142400687fd143a048c5784033802602e401d8ae30b0e082405485ed00d63a9a012c02f020e1c542f485e5004a00ec9c380cc804b17940aa8353275600ec01280130a82169457180a91d5d00be0098aeb0a822bea012c4b1001a0094825402182aa003c00d8017020e1c54018871706a60404008803b0042185c079804903ce4d3c89b830b00d600bc124403180262cc40588ae6805f05541a993ab007600bc7b98eab1eee3c9478a8f0f093604b40958213062e0b02017c15506a64eac017812d004900be74886cf1d590096006864f0049008600980170b960554008800f06a6006c9d5800101fa23dc7b18ea300ca04b478e8afb15ee0034369864f0042009650e927315e1005e0aa8011001e0d4c00d803b00b200ac04686c7019e3d8c00b8f64803700440aa800f06a6000407e810501ea023402288f70832019c1034011802605540078353000203f4008810501ea01643b4801b011e05940ad8aeb224a4e6404d8e808037004407a810500b2003c1a9800101fa4494210801b1662080476e8ed5002e1b2476f401b82aa03f41a987692732449402c87370036055c2668ea301521b247564011801e00040088059004a00ae009808f017e2b6a012c0fd0402006457d87370037028480640198402066404e4011801e0d4c00080fd02aa02e42c38011021e2402008c0b90b0e1eda007c001001e040c009805901fa05545628ab30402152c93a8a17156a004480685d711161c0443c8abd109600ec06c850b250a0f9c55d401180b2163c2ca8010801f00940828019001e040c55a401982062b12007c013001e040c559400f813e1cd4007894902062b02007c54111a6212c0078103156254640918aba801f02e402e40018026006c081810b013e00040828019005e57040078ac115662ad480b8948801f004c00081050216040c00d809f003200bcae080b900562b9c56d86a51292234c46a8897102e0d7c382832b001e1a2c3468ac7088a0af4052402b800204140858103003600640158001020a) (ReplayFast.packedGroup 2 0x2acc05a881c801300a400080fb01ba136c01b87172ac212bc4644003826603c4000c0350216001c085800d0206009c0048003001a040c0118001075e041402c854b01fa055407a87670ed24e6400780410346272c00284190842081c59380670c9e00b2007c3a7237a5bea004c003020a0022001c00d0002)) (q (ReplayFast.packedGroup 1 0x8040068005158a2bec017819900160382006c013006a001c02c82010206570400680b315b60ecc2a5900d0b2a0052006c013006a001c02c810300de) (ReplayFast.packedGroup 0 0x10b000600d40818029000e000407c800900b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43275 : (runProg 6 (evenMask 217) (s43275,get4 s43275 0) p43275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h78 h84 h93 h96 h99 h100 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s43275 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u32 Z777 32),Z4892,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1749 100),Z5772,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2521 57),Z6886,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u78 Z287 78),Z3775,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z952 84),(R Z5289 u22 22),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1969,(R Z5842 u127 127),Z1969,Z1969⟩,⟨(R u84 Z2710 84),Z7193,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4295 u26 26),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1163 71),(R Z5392 u26 26),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2131,Z6174,Z2131,Z2131⟩,⟨(R u57 Z2940 57),(R Z7592 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z584,(R Z4778 u22 22),Z584,Z584⟩,⟨Z1391,(R Z5499 u117 117),Z1391,Z1391⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6518 u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z827 1),(R (R Z5201 u22 22) u26 26),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 (R u99 Z1799 99) 100),(R Z5788 u127 127),(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨Z2607,(R Z6928 u108 108),Z2607,Z2607⟩⟩,⟨⟨(R u71 Z320 71),Z3821,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1009 84),(R Z5305 u22 22),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2012 71),(R Z5862 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2825,Z7260,Z2825,Z2825⟩⟩,⟨⟨(R u78 Z485 78),(R Z4539 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u84 Z1220 84),(R (R Z5408 u26 26) u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2189,Z6262,Z2189,Z2189⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7723 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4797 u26 26),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u93 Z1487 93),(R Z5716 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2411,Z6610,Z2411,Z2411⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z5221 u22 22) u127 127),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1873,Z5805,Z1873,Z1873⟩,⟨(R u99 Z2651 99),Z7038,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z343 7),Z3861,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1046 u22 22),(R Z5324 u26 26),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2056 u36 36),Z5986,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7413 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z526,Z4611,Z526,Z526⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5464,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2246,Z6346,Z2246,Z2246⟩,⟨(R u121 Z3047 121),(R (R Z7755 u28 28) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4855 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 (R u30 Z1608 30) 32),Z5740,(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2449,Z6710,Z2449,Z2449⟩,Z3415⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3732,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z909,(R (R Z5273 u22 22) u117 117),Z909,Z909⟩,⟨Z1925,Z5823,Z1925,Z1925⟩,⟨Z2694,Z7102,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z395 1),(R Z4047 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1126 u94 94),(R Z5376 u26 26),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2076,Z6094,Z2076,Z2076⟩,⟨Z2908,Z7486,Z2908,Z2908⟩⟩,⟨⟨Z555,Z4683,Z555,Z555⟩,⟨Z1368,Z5481,Z1368,Z1368⟩,⟨(R (R Z2318 u46 46) u61 61),Z6430,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3121 u108 108),(R Z7791 u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4872 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1704 65),Z5756,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2484,Z6788,Z2484,Z2484⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z788 78),Z4896,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u100 Z1753 100),Z5776,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2547 121),Z6890,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,Z3782,Z292,Z292⟩,⟨(R u84 Z997 84),(R Z5293 u22 22),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1974,Z5850,Z1974,Z1974⟩,⟨Z2735,Z7213,Z2735,Z2735⟩⟩,⟨⟨Z470,(R Z4307 u26 26),Z470,Z470⟩,⟨(R u71 Z1171 71),(R (R Z5396 u26 26) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2151,Z6190,Z2151,Z2151⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7596 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4782 u22 22),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1423,(R Z5503 u117 117),Z1423,Z1423⟩,⟨(R u126 Z2391 126),(R Z6534 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3629,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R (R Z5205 u22 22) u26 26),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5793,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2612,Z6976,Z2612,Z2612⟩⟩,⟨⟨(R u71 Z331 71),Z3827,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1013 84),(R (R (R Z5309 u22 22) u117 117) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2019 71),(R Z5868 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2831,(R Z7283 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z496,Z4555,Z496,Z496⟩,⟨(R Z1232 u96 96),(R (R Z5412 u26 26) u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2213 u35 35),Z6294,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3018,(R Z7733 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u93 Z637 93),Z4804,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5721 u117 117),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2418,Z6626,Z2418,Z2418⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3707,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z894 84),(R Z5261 u22 22),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1893,(R Z5810 u127 127),Z1893,Z1893⟩,⟨(R u99 Z2659 99),(R Z7049 u108 108),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨(R u71 Z363 71),Z3866,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1054 93),(R Z5364 u26 26),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u100 Z2061 100),Z6006,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7444 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z538,Z4631,Z538,Z538⟩,⟨(R Z1336 u94 94),Z5468,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2254,Z6366,Z2254,Z2254⟩,⟨(R u121 Z3060 121),(R (R Z7759 u28 28) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z4860,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5744,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R Z2453 u127 127),(R Z6738 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3424⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3738,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z932,(R Z5277 u22 22),Z932,Z932⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5827 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u100 Z2698 100),(R Z7134 u28 28),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4223 u22 22),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1132 7),(R Z5380 u26 26),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z6118,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2914,(R Z7526 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z564,Z4703,Z564,Z564⟩,⟨Z1373,(R Z5487 u127 127),Z1373,Z1373⟩,⟨Z2323,Z6446,Z2323,Z2323⟩,⟨(R u126 Z3202 126),(R Z7839 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4876,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,(R Z5760 u127 127),Z1729,Z1729⟩,⟨Z2495,(R Z6808 u28 28),Z2495,Z2495⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3559,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u78 Z799 78),Z4901,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1757,Z5780,Z1757,Z1757⟩,⟨Z2576,Z6895,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z305 7),Z3799,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1001 84),(R (R Z5297 u22 22) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1981 7),Z5854,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7244 u108 108),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z477 78),Z4347,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1177,(R Z5400 u26 26),Z1177,Z1177⟩,⟨(R (R Z2161 u46 46) u58 58),Z6214,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),Z7675,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4789 u26 26),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1430,(R Z5507 u127 127),Z1430,Z1430⟩,⟨Z2402,(R (R Z6554 u28 28) u108 108),Z2402,Z2402⟩,Z3333⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),(R Z5212 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 (R u99 Z1850 99) 100),Z5797,(R u100 (R u99 Z1850 99) 100),(R u100 (R u99 Z1850 99) 100)⟩,⟨Z2635,(R Z6996 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z335 7),Z3833,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1017 84),(R Z5316 u26 26),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2030,Z5954,Z2030,Z2030⟩,⟨Z2838,Z7292,Z2838,Z2838⟩⟩,⟨⟨Z514,(R Z4575 u117 117),Z514,Z514⟩,⟨(R (R Z1256 u26 26) u29 29),(R (R Z5416 u26 26) u127 127),(R (R Z1256 u26 26) u29 29),(R (R Z1256 u26 26) u29 29)⟩,⟨Z2228,(R Z6310 u28 28),Z2228,Z2228⟩,⟨(R u57 Z3022 57),(R Z7740 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4809 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u32 Z1558 32),Z5726,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2428,Z6678,Z2428,Z2428⟩,Z3382⟩⟩,⟨⟨⟨Z87,Z3713,Z87,Z87⟩,⟨(R u84 Z901 84),(R Z5265 u22 22),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1902,Z5814,Z1902,Z1902⟩,⟨Z2668,Z7076,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z367 71),Z3881,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,(R Z5368 u26 26),Z1105,Z1105⟩,⟨(R u100 Z2068 100),Z6022,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2888,(R Z7452 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R Z544 u67 67),Z4651,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R Z1340 u94 94),(R Z5472 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2263 u36 36),Z6390,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7763 u28 28) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4864 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5748 u117 117),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2463,Z6749,Z2463,Z2463⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5281 u22 22) u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1952,(R Z5832 u117 117),Z1952,Z1952⟩,⟨(R u100 (R u84 Z2702 84) 100),Z7147,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4271 u26 26),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1141 7),(R Z5384 u26 26),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6134,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2924,(R Z7557 u108 108),Z2924,Z2924⟩⟩,⟨⟨(R Z572 u28 28),(R Z4727 u127 127),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1377,Z5491,Z1377,Z1377⟩,⟨(R Z2342 u125 125),(R Z6478 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7847,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4884,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1735 u36 36),(R Z5764 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2503 u108 108),(R Z6845 u28 28),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3609,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R (R Z5197 u22 22) u26 26),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 (R u99 Z1793 99) 100),(R Z5784 u117 117),(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6899,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z314 7),Z3805,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1005 84),(R Z5301 u22 22),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1993 7),(R Z5858 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2815 126),(R Z7252 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z481,Z4527,Z481,Z481⟩,⟨(R (R Z1205 u20 20) u22 22),(R (R Z5404 u26 26) u117 117),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2185 u108 108),Z6230,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z2961 121),(R (R Z7693 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z4793 u26 26),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨(R u84 Z1440 84),Z5711,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2406,Z6570,Z2406,Z2406⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R Z5216 u22 22),Z864,Z864⟩,⟨(R u100 Z1860 100),(R Z5801 u127 127),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2644,Z7022,Z2644,Z2644⟩⟩,⟨⟨(R u7 Z339 7),Z3854,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1021 84),(R Z5320 u26 26),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2050,Z5970,Z2050,Z2050⟩,⟨Z2850,(R Z7357 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z519,Z4595,Z519,Z519⟩,⟨(R u121 Z1271 121),Z5457,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u99 Z2235 99),Z6330,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u57 Z3032 57),(R Z7745 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4849,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1579 u29 29),Z5736,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2434,(R Z6694 u108 108),Z2434,Z2434⟩,Z3388⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨(R u84 Z905 84),(R Z5269 u22 22),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z5818,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2690 u20 20) u36 36),Z7080,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨Z386,Z3885,Z386,Z386⟩,⟨Z1118,(R (R Z5372 u26 26) u127 127),Z1118,Z1118⟩,⟨Z2072,Z6058,Z2072,Z2072⟩,⟨(R (R Z2902 u54 54) u64 64),Z7481,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z548,Z4667,Z548,Z548⟩,⟨Z1358,(R Z5477 u117 117),Z1358,Z1358⟩,⟨(R Z2268 u36 36),Z6406,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨Z3115,(R Z7767 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u7 Z719 7),Z4868,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5752 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6760 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3443⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),Z3759,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R u84 Z945 84),(R Z5285 u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1960,Z5838,Z1960,Z1960⟩,⟨(R u100 Z2706 100),Z7165,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4279 u26 26),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1148 7),(R Z5388 u26 26),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R Z6154 u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2928,(R Z7578 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z577,(R Z4774 u22 22),Z577,Z577⟩,⟨Z1387,(R Z5495 u117 117),Z1387,Z1387⟩,⟨(R Z2347 u125 125),Z6498,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7852,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z758,(R Z4888 u127 127),Z758,Z758⟩,⟨(R u100 Z1741 100),Z5768,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2507,Z6855,Z2507,Z2507⟩,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z778 32),(R Z4893 u127 127),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u100 Z1750 100),(R Z5773 u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2535 121),Z6887,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z288 78),Z3776,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z958,(R Z5290 u22 22),Z958,Z958⟩,⟨Z1971,Z5844,Z1971,Z1971⟩,⟨(R u100 (R u84 Z2711 84) 100),Z7197,(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4297 u26 26) u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u71 Z1165 71),(R (R Z5393 u26 26) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z6178,Z2136,Z2136⟩,⟨(R u57 Z2945 57),(R (R Z7593 u28 28) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z586,(R Z4779 u22 22),Z586,Z586⟩,⟨Z1392,Z5500,Z1392,Z1392⟩,⟨(R u126 Z2386 126),Z6522,(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3618,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z828 1),(R (R Z5202 u22 22) u26 26),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u99 Z1802 99),Z5789,(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2608,Z6940,Z2608,Z2608⟩⟩,⟨⟨(R u71 Z321 71),Z3823,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1010 84),(R (R Z5306 u22 22) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2013 71),(R Z5864 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2826,(R Z7261 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z486,Z4543,Z486,Z486⟩,⟨(R u84 Z1221 84),(R Z5409 u26 26),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2196,(R Z6278 u108 108),Z2196,Z2196⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7727 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R (R Z4798 u26 26) u127 127),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u93 Z1490 93),Z5718,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2412,(R Z6614 u108 108),Z2412,Z2412⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z890 u20 20) u22 22) u26 26),(R Z5258 u22 22),(R (R (R Z890 u20 20) u22 22) u26 26),(R (R (R Z890 u20 20) u22 22) u26 26)⟩,⟨Z1874,(R Z5806 u127 127),Z1874,Z1874⟩,⟨(R u99 Z2655 99),(R Z7043 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z344 7),Z3862,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1047 u22 22) u29 29),(R Z5325 u26 26),(R (R Z1047 u22 22) u29 29),(R (R Z1047 u22 22) u29 29)⟩,⟨(R u100 Z2057 100),(R Z5990 u28 28),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z2874 u117 117),Z7418,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z529,(R Z4619 u127 127),Z529,Z529⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5465,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2248,Z6350,Z2248,Z2248⟩,⟨(R u121 Z3048 121),(R Z7756 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4856,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u32 (R u30 Z1609 30) 32),Z5741,(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨(R Z2450 u127 127),Z6713,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3417⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3733,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z910,(R Z5274 u22 22),Z910,Z910⟩,⟨Z1928,(R Z5824 u117 117),Z1928,Z1928⟩,⟨(R u100 Z2695 100),Z7123,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4189 u22 22) u26 26),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1127 u94 94),(R Z5377 u26 26),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2080,Z6102,Z2080,Z2080⟩,⟨Z2909,Z7487,Z2909,Z2909⟩⟩,⟨⟨Z557,(R Z4691 u127 127),Z557,Z557⟩,⟨Z1369,Z5482,Z1369,Z1369⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6434 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R Z3123 u108 108),(R Z7792 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u71 Z733 71),Z4873,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1712,(R Z5757 u117 117),Z1712,Z1712⟩,⟨Z2488,(R Z6789 u108 108),Z2488,Z2488⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3547,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z791,(R Z4897 u127 127),Z791,Z791⟩,⟨(R u100 Z1754 100),Z5777,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2548 121),(R Z6891 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u78 Z293 78),Z3784,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z998 84),(R (R Z5294 u22 22) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1975,(R Z5851 u127 127),Z1975,Z1975⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7217 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4311 u26 26) u127 127),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u71 Z1172 71),(R Z5397 u26 26),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6194 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2949 121),(R Z7623 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4783 u22 22) u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1424,(R Z5504 u117 117),Z1424,Z1424⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6538 u28 28),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3633,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R (R Z5206 u22 22) u26 26),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 (R u99 Z1845 99) 100),Z5794,(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,⟨Z2613,Z6986,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z332 71),Z3828,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1014 84),(R Z5310 u22 22),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5869 u117 117),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2832,(R Z7288 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z499,Z4559,Z499,Z499⟩,⟨Z1235,(R (R Z5413 u26 26) u117 117),Z1235,Z1235⟩,⟨(R Z2214 u35 35),Z6298,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u57 Z3019 57),(R Z7736 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4806,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5722,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2423,(R Z6658 u108 108),Z2423,Z2423⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3708,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z895,(R Z5262 u22 22),Z895,Z895⟩,⟨Z1894,(R Z5811 u117 117),Z1894,Z1894⟩,⟨Z2661,Z7063,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z364 71),Z3868,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1060 93),(R Z5365 u26 26),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u100 Z2062 100),Z6010,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2878,(R Z7448 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R Z540 u67 67),(R Z4635 u117 117),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨(R Z1337 u94 94),(R Z5469 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2255,Z6370,Z2255,Z2255⟩,⟨(R Z3069 u127 127),(R Z7760 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4861,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1659,Z5745,Z1659,Z1659⟩,⟨Z2454,Z6739,Z2454,Z2454⟩,Z3425⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3739,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z935,(R Z5278 u22 22),Z935,Z935⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5828 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u84 Z2699 84),Z7140,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4235 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1135 7),(R (R Z5381 u26 26) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),Z6122,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2916,(R (R Z7527 u28 28) u108 108),Z2916,Z2916⟩⟩,⟨⟨(R Z569 u28 28),(R Z4707 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1374,Z5488,Z1374,Z1374⟩,⟨Z2332,(R Z6454 u28 28),Z2332,Z2332⟩,⟨(R u126 Z3204 126),(R Z7844 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4877,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1731,Z5761,Z1731,Z1731⟩,⟨Z2500,Z6837,Z2500,Z2500⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3560,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z802,(R Z4902 u127 127),Z802,Z802⟩,⟨Z1758,Z5781,Z1758,Z1758⟩,⟨(R (R Z2581 u54 54) u58 58),Z6896,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z306 7),Z3800,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1002 84),(R Z5298 u22 22),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1986 7),Z5855,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),Z7246,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4355 u117 117),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1182,(R Z5401 u26 26),Z1182,Z1182⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6218 u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2955 121),Z7676,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,(R Z4790 u26 26),Z599,Z599⟩,⟨(R u84 Z1434 84),(R Z5508 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2403,(R Z6558 u28 28),Z2403,Z2403⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R Z5213 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 (R u99 Z1851 99) 100),(R Z5798 u117 117),(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,⟨(R Z2637 u35 35),(R (R Z6997 u28 28) u108 108),(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u7 Z336 7),Z3835,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1018 84),(R Z5317 u26 26),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2032,Z5958,Z2032,Z2032⟩,⟨Z2839,(R Z7322 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z515,Z4579,Z515,Z515⟩,⟨(R u121 Z1265 121),(R (R Z5417 u26 26) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u99 Z2230 99),Z6314,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u57 Z3029 57),(R Z7742 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4810,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1560 32),(R Z5728 u117 117),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2429,Z6682,Z2429,Z2429⟩,Z3384⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3715,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z902 84),(R Z5266 u22 22),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1908,(R Z5815 u127 127),Z1908,Z1908⟩,⟨Z2671,Z7077,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z368 71),Z3882,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,(R (R Z5369 u26 26) u117 117),Z1108,Z1108⟩,⟨(R u100 Z2069 100),Z6026,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2897,Z7456,Z2897,Z2897⟩⟩,⟨⟨(R Z545 u67 67),Z4655,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1341,Z5474,Z1341,Z1341⟩,⟨(R Z2264 u36 36),Z6394,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7764 u28 28) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4865,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),(R (R Z5749 u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2472,(R Z6754 u28 28),Z2472,Z2472⟩,Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3756,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z942 u20 20),(R Z5282 u22 22),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1954,(R (R Z5834 u117 117) u127 127),Z1954,Z1954⟩,⟨Z2703,Z7158,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z427 65),(R Z4273 u26 26),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1143 7),(R Z5385 u26 26),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6138,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2925,(R Z7562 u108 108),Z2925,Z2925⟩⟩,⟨⟨Z573,(R (R Z4768 u22 22) u26 26),Z573,Z573⟩,⟨Z1379,Z5492,Z1379,Z1379⟩,⟨(R Z2344 u125 125),Z6482,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3231,(R Z7849 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z749 71),(R Z4885 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1736 u36 36),Z5765,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2504,(R Z6847 u28 28),Z2504,Z2504⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3610,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R (R Z5198 u22 22) u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 (R u99 Z1794 99) 100),(R (R Z5785 u117 117) u127 127),(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6900,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),Z3806,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1006 84),(R (R Z5302 u22 22) u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1997 7),(R (R Z5859 u117 117) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z2816 126),(R (R Z7253 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z482,Z4531,Z482,Z482⟩,⟨(R u84 Z1209 84),(R Z5405 u26 26),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2186 u108 108),Z6242,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z2962 121),(R Z7696 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z624 u14 14) u29 29),(R Z4794 u26 26),(R (R Z624 u14 14) u29 29),(R (R Z624 u14 14) u29 29)⟩,⟨(R Z1443 u96 96),(R Z5713 u117 117),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2407,(R Z6586 u108 108),Z2407,Z2407⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z5218 u22 22) u117 117),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u100 Z1863 100),Z5802,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u99 Z2645 99),Z7024,(R u99 Z2645 99),(R u99 Z2645 99)⟩⟩,⟨⟨(R u7 Z340 7),Z3858,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1022 84),(R Z5321 u26 26),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z2052 u36 36),Z5974,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2857,(R (R Z7358 u28 28) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z522,Z4599,Z522,Z522⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5458,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2238 u108 108),(R Z6334 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u57 Z3033 57),(R Z7746 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4852,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u93 Z1590 93),(R Z5737 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2438,(R Z6698 u108 108),Z2438,Z2438⟩,Z3390⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3722,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z906 84),(R Z5270 u22 22),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5819 u117 117),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2691 u20 20) u36 36),Z7081,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨Z387,Z3886,Z387,Z387⟩,⟨Z1121,(R Z5373 u26 26),Z1121,Z1121⟩,⟨(R u100 Z2073 100),(R Z6062 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7483 u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z550,(R Z4671 u127 127),Z550,Z550⟩,⟨Z1361,Z5478,Z1361,Z1361⟩,⟨Z2295,(R Z6410 u28 28),Z2295,Z2295⟩,⟨(R Z3118 u108 108),(R Z7768 u28 28),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z720 7),Z4869,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5753,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2479 u64 64),Z6762,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3445⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3760,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z947 84),(R Z5286 u22 22),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1962,(R Z5839 u117 117),Z1962,Z1962⟩,⟨(R u84 Z2707 84),Z7166,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z436,(R Z4283 u26 26),Z436,Z436⟩,⟨(R u7 Z1149 7),(R (R Z5389 u26 26) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),Z6158,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2929,(R Z7588 u28 28),Z2929,Z2929⟩⟩,⟨⟨Z578,(R Z4775 u22 22),Z578,Z578⟩,⟨Z1388,Z5496,Z1388,Z1388⟩,⟨(R u126 Z2377 126),Z6502,(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u32 Z764 32),Z4889,(R u32 Z764 32),(R u32 Z764 32)⟩,⟨Z1743,Z5769,Z1743,Z1743⟩,⟨(R u57 Z2509 57),(R Z6879 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z780 u14 14),(R Z4894 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u100 Z1751 100),Z5774,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2541 121),Z6888,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u78 Z290 78),Z3778,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z961,(R (R Z5291 u22 22) u127 127),Z961,Z961⟩,⟨Z1972,(R Z5846 u127 127),Z1972,Z1972⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z7198 u108 108),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4299 u26 26) u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u71 Z1167 71),(R Z5394 u26 26),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2138,Z6182,Z2138,Z2138⟩,⟨(R u57 Z2946 57),(R Z7594 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z589,(R (R Z4780 u22 22) u117 117),Z589,Z589⟩,⟨Z1393,Z5501,Z1393,Z1393⟩,⟨(R u126 Z2388 126),Z6526,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3317⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3619,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z840 65),(R (R Z5203 u22 22) u26 26),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1805 99),Z5790,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨Z2610,Z6944,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z322 71),Z3825,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1011 84),(R (R Z5307 u22 22) u117 117),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5866,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2827,Z7263,Z2827,Z2827⟩⟩,⟨⟨Z490,(R Z4551 u127 127),Z490,Z490⟩,⟨Z1224,(R Z5410 u26 26),Z1224,Z1224⟩,⟨(R Z2210 u35 35),Z6282,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7728 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4802,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5719,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2413,Z6618,Z2413,Z2413⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),(R Z5259 u22 22),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1879,(R Z5807 u117 117),Z1879,Z1879⟩,⟨(R u99 Z2656 99),Z7044,(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 Z361 71),Z3863,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1049 u29 29),(R (R Z5326 u26 26) u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2058,Z5994,Z2058,Z2058⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7434 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z532,Z4623,Z532,Z532⟩,⟨Z1316,Z5466,Z1316,Z1316⟩,⟨Z2249,Z6358,Z2249,Z2249⟩,⟨(R u121 Z3058 121),(R Z7757 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z4857,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R u32 Z1614 32),(R Z5742 u127 127),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2451 u127 127),Z6731,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3420⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3735,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z915,(R Z5275 u22 22),Z915,Z915⟩,⟨Z1931,Z5825,Z1931,Z1931⟩,⟨(R u84 Z2696 84),(R Z7132 u28 28),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4191 u22 22) u26 26),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1128 u94 94),(R (R Z5378 u26 26) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨Z2912,Z7488,Z2912,Z2912⟩⟩,⟨⟨Z559,(R Z4695 u117 117),Z559,Z559⟩,⟨Z1370,Z5483,Z1370,Z1370⟩,⟨(R (R Z2320 u46 46) u61 61),Z6438,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u126 Z3200 126),(R Z7793 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4874,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1718,Z5758,Z1718,Z1718⟩,⟨Z2489,Z6791,Z2489,Z2489⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z795 78),(R Z4898 u117 117),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1755,(R Z5778 u127 127),Z1755,Z1755⟩,⟨(R Z2556 u117 117),Z6892,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R Z296 u69 69),Z3787,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z999 84),(R Z5295 u22 22),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1976,(R Z5852 u127 127),Z1976,Z1976⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7223 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u78 Z473 78),Z4327,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u71 Z1174 71),(R Z5398 u26 26),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6198,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2951 121),Z7626,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4784 u26 26),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u84 Z1428 84),(R (R Z5505 u117 117) u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6546 u28 28),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R (R Z5207 u22 22) u26 26) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 (R u99 Z1847 99) 100),(R Z5795 u127 127),(R u100 (R u99 Z1847 99) 100),(R u100 (R u99 Z1847 99) 100)⟩,⟨Z2620,(R Z6993 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3829,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u84 Z1015 84),(R (R Z5311 u22 22) u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z5871 u117 117) u127 127),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2836,(R Z7289 u108 108),Z2836,Z2836⟩⟩,⟨⟨Z503,Z4567,Z503,Z503⟩,⟨(R u57 Z1250 57),(R (R (R Z5414 u26 26) u117 117) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2215 u35 35),Z6302,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u57 Z3020 57),(R (R Z7737 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4807,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5723,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2425,Z6666,Z2425,Z2425⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3710,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,(R Z5263 u22 22),Z897,Z897⟩,⟨Z1898,(R Z5812 u117 117),Z1898,Z1898⟩,⟨Z2666,(R Z7072 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 Z365 71),Z3875,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5366 u26 26),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2064,(R Z6014 u108 108),Z2064,Z2064⟩,⟨Z2884,(R (R Z7449 u28 28) u108 108),Z2884,Z2884⟩⟩,⟨⟨(R Z541 u67 67),Z4639,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨Z1338,Z5470,Z1338,Z1338⟩,⟨Z2258,Z6382,Z2258,Z2258⟩,⟨Z3071,(R Z7761 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z705,Z4862,Z705,Z705⟩,⟨(R u1 Z1666 1),(R Z5746 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2459,Z6743,Z2459,Z2459⟩,Z3427⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3750,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z938 u20 20),(R Z5279 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5829,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u100 Z2700 100),(R Z7141 u108 108),(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4239 u22 22) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1137 7),(R Z5382 u26 26),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),Z6126,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2920,(R Z7530 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R Z570 u28 28),(R Z4711 u117 117),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1375,Z5489,Z1375,Z1375⟩,⟨Z2334,Z6458,Z2334,Z2334⟩,⟨(R u126 Z3205 126),(R Z7845 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4882 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1732,Z5762,Z1732,Z1732⟩,⟨(R Z2501 u108 108),(R Z6843 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3572,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z809 u96 96),(R Z4903 u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1763,(R Z5782 u127 127),Z1763,Z1763⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6897 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z308 7),Z3801,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1003 84),(R (R Z5299 u22 22) u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1987 7),(R Z5856 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z2812 126),(R Z7248 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u78 Z479 78),Z4359,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u32 Z1191 32),(R (R Z5402 u26 26) u127 127),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2171,Z6222,Z2171,Z2171⟩,⟨(R u121 Z2956 121),(R Z7683 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4791 u26 26),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u84 Z1435 84),Z5708,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2404,(R Z6562 u28 28),Z2404,Z2404⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z5214 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 (R u99 Z1854 99) 100),Z5799,(R u100 (R u99 Z1854 99) 100),(R u100 (R u99 Z1854 99) 100)⟩,⟨Z2640,(R Z6998 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u7 Z337 7),Z3837,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1019 84),(R Z5318 u26 26),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2038,Z5962,Z2038,Z2038⟩,⟨Z2847,Z7337,Z2847,Z2847⟩⟩,⟨⟨Z517,(R Z4585 u127 127),Z517,Z517⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5454,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u99 Z2232 99),Z6318,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u57 Z3030 57),(R Z7743 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4811,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1562 32),(R Z5734 u117 117),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2431,Z6686,Z2431,Z2431⟩,Z3385⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3716,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z903 84),(R (R Z5267 u22 22) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1919 u69 69),(R Z5816 u127 127),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2677,(R Z7078 u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z369 71),Z3883,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1112,(R Z5370 u26 26),Z1112,Z1112⟩,⟨Z2070,Z6030,Z2070,Z2070⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7457 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z546,(R Z4659 u117 117),Z546,Z546⟩,⟨Z1353,Z5475,Z1353,Z1353⟩,⟨(R Z2266 u36 36),Z6398,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7765 u28 28) u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z4866,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1694 65),Z5750,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6755,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3757,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z943,(R Z5283 u22 22),Z943,Z943⟩,⟨Z1956,(R Z5836 u127 127),Z1956,Z1956⟩,⟨(R u100 Z2704 100),(R Z7163 u108 108),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4275 u26 26),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1145 7),(R (R Z5386 u26 26) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6146,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2926,Z7565,Z2926,Z2926⟩⟩,⟨⟨Z574,(R Z4769 u22 22),Z574,Z574⟩,⟨Z1381,(R Z5493 u127 127),Z1381,Z1381⟩,⟨(R Z2345 u125 125),Z6486,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7850 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z751 71),Z4886,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1739 100),Z5766,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2505 u108 108),(R Z6852 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3611,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z819 1),(R (R Z5199 u22 22) u26 26),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u100 (R u99 Z1796 99) 100),Z5786,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨Z2596,Z6920,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z316 7),Z3808,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1007 84),(R (R Z5303 u22 22) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2007 71),Z5860,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2818 126),(R Z7255 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4535,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1212,(R Z5406 u26 26),Z1212,Z1212⟩,⟨Z2187,Z6250,Z2187,Z2187⟩,⟨(R u121 Z2963 121),(R Z7701 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4795 u26 26) u117 117),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1484 93),Z5714,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2408,Z6590,Z2408,Z2408⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5219 u22 22),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5803 u117 117),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u99 Z2647 99),Z7025,(R u99 Z2647 99),(R u99 Z2647 99)⟩⟩,⟨⟨(R u7 Z341 7),Z3859,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1023,(R Z5322 u26 26),Z1023,Z1023⟩,⟨(R Z2053 u36 36),Z5978,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2858,(R Z7393 u108 108),Z2858,Z2858⟩⟩,⟨⟨Z523,Z4603,Z523,Z523⟩,⟨(R u121 Z1276 121),(R Z5460 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2243,Z6338,Z2243,Z2243⟩,⟨(R u57 Z3034 57),(R Z7747 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z691 78),Z4853,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u93 Z1591 93),Z5738,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2440,Z6702,Z2440,Z2440⟩,Z3412⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3727,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z907,(R Z5271 u22 22),Z907,Z907⟩,⟨(R (R Z1923 u69 69) u117 117),Z5820,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7090,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z389 1),Z4005,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1123 u94 94),(R Z5374 u26 26),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u100 Z2074 100),Z6082,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2905,(R Z7484 u108 108),Z2905,Z2905⟩⟩,⟨⟨Z551,Z4675,Z551,Z551⟩,⟨(R Z1363 u28 28),Z5479,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z6414,Z2310,Z2310⟩,⟨Z3119,(R Z7787 u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u7 Z722 7),Z4870,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5754,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6783 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3446⟩⟩,⟨⟨⟨(R Z270 u22 22),Z3762,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z948 84),(R Z5287 u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1963,Z5840,Z1963,Z1963⟩,⟨(R u100 (R u84 Z2708 84) 100),(R Z7168 u108 108),(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z440,(R Z4287 u26 26),Z440,Z440⟩,⟨(R u71 Z1158 71),(R Z5390 u26 26),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z6162,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2930,(R Z7589 u28 28),Z2930,Z2930⟩⟩,⟨⟨Z580,(R Z4776 u22 22),Z580,Z580⟩,⟨Z1389,Z5497,Z1389,Z1389⟩,⟨(R u126 Z2380 126),Z6510,(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u32 Z768 32),(R Z4890 u117 117),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨Z1744,(R Z5770 u117 117),Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z6884,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z785 78),Z4895,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u100 Z1752 100),(R Z5775 u117 117),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2542 121),Z6889,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u78 Z291 78),Z3780,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z969 u67 67),(R Z5292 u22 22),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1973,(R (R Z5849 u117 117) u127 127),Z1973,Z1973⟩,⟨Z2732,Z7200,Z2732,Z2732⟩⟩,⟨⟨Z469,(R Z4303 u26 26),Z469,Z469⟩,⟨(R u71 Z1169 71),(R Z5395 u26 26),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2140,Z6186,Z2140,Z2140⟩,⟨(R u57 Z2947 57),(R Z7595 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z593,(R Z4781 u22 22),Z593,Z593⟩,⟨(R u84 Z1422 84),(R Z5502 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6530,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3319⟩⟩,⟨⟨⟨Z35,Z3620,Z35,Z35⟩,⟨(R u65 Z843 65),(R (R (R Z5204 u22 22) u26 26) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1808 99),Z5791,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2611,(R Z6961 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u71 Z330 71),Z3826,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1012 84),(R (R Z5308 u22 22) u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2018 71),(R Z5867 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2830,Z7264,Z2830,Z2830⟩⟩,⟨⟨Z493,Z4553,Z493,Z493⟩,⟨(R u84 Z1227 84),(R (R Z5411 u26 26) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2212,Z6286,Z2212,Z2212⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7729 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4803,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5720,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2415,Z6622,Z2415,Z2415⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z892 84),(R Z5260 u22 22),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1885,Z5808,Z1885,Z1885⟩,⟨(R u99 Z2658 99),Z7048,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z362 71),Z3864,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1051 93),(R Z5363 u26 26),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2059,Z5998,Z2059,Z2059⟩,⟨(R Z2876 u127 127),Z7441,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z535,Z4627,Z535,Z535⟩,⟨Z1328,Z5467,Z1328,Z1328⟩,⟨Z2252,(R Z6362 u28 28),Z2252,Z2252⟩,⟨(R u121 Z3059 121),(R Z7758 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4859,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z5743 u117 117),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R Z2452 u127 127),Z6733,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3422⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3737,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z917,(R (R Z5276 u22 22) u127 127),Z917,Z917⟩,⟨Z1937,Z5826,Z1937,Z1937⟩,⟨Z2697,(R (R Z7133 u28 28) u108 108),Z2697,Z2697⟩⟩,⟨⟨(R u1 Z404 1),(R Z4221 u22 22),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1129,(R Z5379 u26 26),Z1129,Z1129⟩,⟨(R u57 Z2086 57),Z6114,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2913,(R Z7491 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z561,Z4699,Z561,Z561⟩,⟨Z1372,Z5485,Z1372,Z1372⟩,⟨(R Z2321 u61 61),Z6442,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3201 126),Z7816,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z739 71),(R Z4875 u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1720,Z5759,Z1720,Z1720⟩,⟨Z2490,Z6804,Z2490,Z2490⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3551,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z797 78),(R (R Z4900 u117 117) u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1756,(R Z5779 u117 117),Z1756,Z1756⟩,⟨Z2560,Z6893,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),Z3789,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1000 84),(R Z5296 u22 22),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1977,(R Z5853 u117 117),Z1977,Z1977⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7228 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z476,Z4343,Z476,Z476⟩,⟨(R u71 Z1175 71),(R (R Z5399 u26 26) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2160 u58 58),Z6202,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2952 121),(R Z7628 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4788 u26 26),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1429 84),Z5506,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2401,(R Z6550 u28 28),Z2401,Z2401⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3637,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R Z5211 u22 22),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 (R u99 Z1848 99) 100),Z5796,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R Z2634 u35 35),(R Z6995 u28 28),(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨Z334,Z3830,Z334,Z334⟩,⟨(R u84 Z1016 84),(R (R Z5312 u22 22) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2023 71),(R Z5872 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2837,Z7291,Z2837,Z2837⟩⟩,⟨⟨Z505,Z4571,Z505,Z505⟩,⟨(R u57 Z1251 57),(R Z5415 u26 26),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u99 Z2226 99),Z6306,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u57 Z3021 57),(R Z7739 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4808,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1553,(R Z5724 u127 127),Z1553,Z1553⟩,⟨Z2426,(R Z6674 u108 108),Z2426,Z2426⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3712,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,(R (R Z5264 u22 22) u117 117),Z899,Z899⟩,⟨Z1899,(R (R Z5813 u117 117) u127 127),Z1899,Z1899⟩,⟨Z2667,Z7073,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z366 71),Z3880,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,(R Z5367 u26 26),Z1103,Z1103⟩,⟨(R u100 Z2067 100),Z6018,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2885,(R Z7451 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R Z543 u67 67),(R Z4647 u127 127),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R Z1339 u94 94),Z5471,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2261,(R Z6386 u108 108),Z2261,Z2261⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7762 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4863,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1680 u35 35),(R Z5747 u117 117),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2461,(R Z6744 u108 108),Z2461,Z2461⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3752,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),(R Z5280 u22 22),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1951,(R Z5831 u127 127),Z1951,Z1951⟩,⟨(R u84 Z2701 84),Z7144,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4269 u26 26),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1139 7),(R Z5383 u26 26),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2112 121),(R Z6130 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2921,Z7538,Z2921,Z2921⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4719 u117 117) u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1376,(R Z5490 u117 117),Z1376,Z1376⟩,⟨Z2336,Z6462,Z2336,Z2336⟩,⟨(R u126 Z3207 126),Z7846,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4883,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1734 u36 36),Z5763,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2502 u108 108),(R (R Z6844 u28 28) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5193 u22 22) u26 26),Z811,Z811⟩,⟨(R u100 (R u99 Z1792 99) 100),(R Z5783 u117 117),(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,⟨(R Z2584 u58 58),Z6898,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z310 7),Z3803,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1004 84),(R Z5300 u22 22),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1992 7),(R Z5857 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2813 126),(R Z7251 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z480,Z4523,Z480,Z480⟩,⟨(R u32 Z1202 32),(R Z5403 u26 26),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2183 u108 108),Z6226,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z2957 121),(R Z7692 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z621 u14 14),(R Z4792 u26 26),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1436,Z5710,Z1436,Z1436⟩,⟨Z2405,(R Z6566 u28 28),Z2405,Z2405⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3665,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,(R Z5215 u22 22),Z859,Z859⟩,⟨(R u100 Z1857 100),Z5800,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u99 Z2642 99),Z7003,(R u99 Z2642 99),(R u99 Z2642 99)⟩⟩,⟨⟨(R u7 Z338 7),Z3840,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1020 84),(R Z5319 u26 26),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2044,Z5966,Z2044,Z2044⟩,⟨Z2848,(R Z7354 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z518,(R Z4587 u127 127),Z518,Z518⟩,⟨(R u121 Z1270 121),Z5456,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u99 Z2233 99),Z6326,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u57 Z3031 57),(R (R Z7744 u28 28) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4812 u127 127),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u32 Z1563 32),Z5735,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2432,(R Z6690 u108 108),Z2432,Z2432⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3718,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z904 84),(R Z5268 u22 22),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5817,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7079,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z370 71),Z3884,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1114,(R Z5371 u26 26),Z1114,Z1114⟩,⟨Z2071,Z6050,Z2071,Z2071⟩,⟨(R (R Z2900 u54 54) u64 64),Z7458,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z547,Z4663,Z547,Z547⟩,⟨Z1355,Z5476,Z1355,Z1355⟩,⟨(R Z2267 u36 36),Z6402,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3104,(R Z7766 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u7 Z716 7),(R Z4867 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),(R Z5751 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6759,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3441⟩⟩,⟨⟨⟨Z247,Z3758,Z247,Z247⟩,⟨(R u84 Z944 84),(R (R Z5284 u22 22) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1957,(R Z5837 u127 127),Z1957,Z1957⟩,⟨(R u84 Z2705 84),Z7164,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4277 u26 26),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1146 7),(R Z5387 u26 26),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2121 121),Z6150,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2927,(R Z7568 u28 28),Z2927,Z2927⟩⟩,⟨⟨Z575,(R Z4773 u22 22),Z575,Z575⟩,⟨Z1384,Z5494,Z1384,Z1384⟩,⟨(R Z2346 u125 125),(R Z6494 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7851 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z754,Z4887,Z754,Z754⟩,⟨(R u100 Z1740 100),(R Z5767 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2506 u108 108),Z6854,(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R (R Z5200 u22 22) u26 26),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 (R u99 Z1797 99) 100),(R Z5787 u127 127),(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨Z2602,Z6926,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z317 7),Z3818,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1008 84),(R Z5304 u22 22),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5861 u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R Z2821 u117 117),(R Z7256 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4537 u117 117),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1215 84),(R (R Z5407 u26 26) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2188 u108 108),(R Z6254 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7704,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z4796 u26 26),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u93 Z1485 93),Z5715,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2409,Z6594,Z2409,Z2409⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5220 u22 22),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1871,Z5804,Z1871,Z1871⟩,⟨(R u99 Z2649 99),Z7026,(R u99 Z2649 99),(R u99 Z2649 99)⟩⟩,⟨⟨(R u7 Z342 7),Z3860,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1044 u22 22) u29 29),(R (R Z5323 u26 26) u117 117),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R Z2055 u36 36),Z5982,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7409,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z525,(R Z4607 u117 117),Z525,Z525⟩,⟨(R u121 Z1277 121),(R Z5463 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,Z6342,Z2245,Z2245⟩,⟨(R u121 Z3046 121),(R Z7754 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4854,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5739 u117 117),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2448 u127 127),Z6706,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3413⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3729,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z908,(R Z5272 u22 22),Z908,Z908⟩,⟨Z1924,Z5821,Z1924,Z1924⟩,⟨Z2693,(R Z7097 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u1 Z392 1),Z4031,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1124 u94 94),(R Z5375 u26 26),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2075 100),(R Z6086 u108 108),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2907,(R Z7485 u108 108),Z2907,Z2907⟩⟩,⟨⟨Z553,(R Z4679 u117 117),Z553,Z553⟩,⟨(R Z1364 u28 28),(R Z5480 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6418,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R Z3120 u108 108),Z7788,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z723 7),Z4871,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1703 65),Z5755,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2482,Z6784,Z2482,Z2482⟩,Z3447⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u22 22),Z3763,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u84 Z950 84),(R (R Z5288 u22 22) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1966,Z5841,Z1966,Z1966⟩,⟨(R u100 Z2709 100),(R Z7192 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4291 u26 26),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨(R u71 Z1161 71),(R Z5391 u26 26),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z6166,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2939 57),(R Z7591 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z583,(R Z4777 u22 22),Z583,Z583⟩,⟨Z1390,(R Z5498 u127 127),Z1390,Z1390⟩,⟨(R u126 Z2382 126),Z6514,(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u32 Z775 32),Z4891,(R u32 Z775 32),(R u32 Z775 32)⟩,⟨Z1746,Z5771,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6885,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3517⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43275 ok43275)
