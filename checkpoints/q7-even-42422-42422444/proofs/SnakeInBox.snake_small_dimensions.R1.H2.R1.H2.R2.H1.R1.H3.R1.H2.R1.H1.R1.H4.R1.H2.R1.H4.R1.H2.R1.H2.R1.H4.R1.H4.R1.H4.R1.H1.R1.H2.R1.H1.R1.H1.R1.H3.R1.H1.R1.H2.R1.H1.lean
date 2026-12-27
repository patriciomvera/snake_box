import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s22339 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265096220299510841420) (lf 155653) (lf 155653)) (node (lf 59926672416811) (lf 8560289168072744091736) (lf 59926672416811) (lf 59926672416811)) (lf 981901281160872082) (lf 3162439)) (node (node (lf 113261375897744) (lf 6051225687487578062860) (lf 113261375897744) (lf 113261375897744)) (lf 12550824083) (lf 6510338079) (lf 3383707)) (node (node (lf 10256632915856673923090) (lf 8781587009179482718228) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 4228341815) (lf 13503521126143398363182) (lf 8264952078723155656732)) (node (node (lf 6375596055) (lf 999903577189629984) (lf 6375596055) (lf 6375596055)) (lf 14698520779) (lf 3326217) (lf 7084360466799689891884))) (node (node (node (lf 2483101701) (lf 5460866824533992112136) (lf 2483101701) (lf 2483101701)) (lf 4228259887) (lf 5570617367) (lf 3375445)) (node (node (lf 14026940553) (lf 7305703363693911605260) (lf 14026940553) (lf 14026940553)) (lf 105015642841239) (lf 15101272273) (lf 1245208)) (node (node (lf 5972893719) (lf 7674638250666331865110) (lf 5972893719) (lf 5972893719)) (lf 860289795624386718) (lf 13577312605488510795824) (lf 131952938975276)) (node (node (lf 87046201075363972785569808) (lf 8191291207615796346916) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (lf 114912724033677) (lf 3293463) (lf 116560312827956))) (node (node (node (lf 145136608681988) (lf 7969885227341442498568) (lf 145136608681988) (lf 145136608681988)) (lf 16040452263) (lf 136354476007636) (lf 3228009)) (node (node (lf 14161240211) (lf 7305586274501646270484) (lf 14161240211) (lf 14161240211)) (lf 8120623129) (lf 131407277777095) (lf 105563317338136)) (node (node (lf 118757524684936) (lf 8781541974282720559126) (lf 118757524684936) (lf 118757524684936)) (lf 5033730115) (lf 16510501042) (lf 105565599039546)) (node (node (lf 12148056227) (lf 7674737344151785357360) (lf 12148056227) (lf 12148056227)) (lf 14966989007) (lf 3211559) (lf 9150449851752004452406))) (node (node (node (lf 918820095555379332) (lf 7305577262904345001996) (lf 918820095555379332) (lf 918820095555379332)) (lf 1080969475564880044) (lf 1843419) (lf 3375481)) (node (node (lf 117108525703317) (lf 7305676346494193844244) (lf 117108525703317) (lf 117108525703317)) (lf 855786745484361882) (lf 1621361844068098150) (lf 94568469331996)) (node (node (lf 15944730714125) (lf 7674737332057157451802) (lf 15944730714125) (lf 15944730714125)) (lf 14295801989) (lf 7449862207) (lf 1884262)) (node (node (lf 1400875) (lf 8781650082664010203198) (lf 1400875) (lf 1400875)) (lf 123709085556881) (lf 3522869) (lf 136352327729216)))) (node (node (node (node (lf 548883) (lf 8265123246295321624660) (lf 548883) (lf 548883)) (lf 97318390292645) (lf 119311307530437) (lf 3293511)) (node (node (lf 3288473613) (lf 738667307118886924) (lf 3288473613) (lf 3288473613)) (lf 93091568025196665124454420) (lf 123160269373598) (lf 3506559)) (node (node (lf 819742003801809042) (lf 792716001010778134) (lf 819742003801809042) (lf 819742003801809042)) (lf 106115691405495) (lf 132507192058063) (lf 7822284264148849655836)) (node (node (lf 14966579355) (lf 999906875724562464) (lf 14966579355) (lf 14966579355)) (lf 981897982156300482) (lf 3293453) (lf 9150422824656682041388))) (node (node (node (lf 9463472261) (lf 5534689829625983565832) (lf 9463472261) (lf 9463472261)) (lf 7449468971) (lf 6510288981) (lf 3539285)) (node (node (lf 1543675923) (lf 8781532961585907662860) (lf 1543675923) (lf 1543675923)) (lf 135802505322647) (lf 1900708) (lf 123155503644696)) (node (node (lf 2214797321) (lf 7305766419586253045782) (lf 2214797321) (lf 2214797321)) (lf 4362592289) (lf 132507192074417) (lf 1474612)) (node (node (lf 3422855203) (lf 7674737340853250474026) (lf 3422855203) (lf 3422855203)) (lf 5436465227) (lf 3277083) (lf 131953475846196))) (node (node (node (lf 9664798852) (lf 8191327221019652587528) (lf 9664798852) (lf 9664798852)) (lf 11215908654132681342992) (lf 136354476007576) (lf 3285391)) (node (node (lf 46731190542357) (lf 6125012668180596998164) (lf 46731190542357) (lf 46731190542357)) (lf 8120705049) (lf 128108608413863) (lf 112160387203096)) (node (node (lf 50031738740763) (lf 8191291199919214952470) (lf 50031738740763) (lf 50031738740763)) (lf 13624713411) (lf 16712130791) (lf 1572928)) (node (node (lf 810742502000967812) (lf 8781587024572645507120) (lf 810742502000967812) (lf 810742502000967812)) (lf 16040714443) (lf 3326247) (lf 105565599039546))) (node (node (node (lf 385041) (lf 8191020978444014092300) (lf 385041) (lf 385041)) (lf 1080969475564863632) (lf 1843413) (lf 3473785)) (node (node (lf 99516339626117) (lf 7674638249566820237332) (lf 99516339626117) (lf 99516339626117)) (lf 4094124061) (lf 136355549880550) (lf 119857237147676)) (node (node (lf 10537361549) (lf 8191327230915257237530) (lf 10537361549) (lf 10537361549)) (lf 127007486173379) (lf 210014103650366) (lf 123158993305676)) (node (node (lf 96218878664867) (lf 7674755370644922777670) (lf 96218878664867) (lf 96218878664867)) (lf 1008921229322190992) (lf 3391803) (lf 116561923440716)))) (node (node (node (node (lf 1597573) (lf 9150593983432754987092) (lf 1597573) (lf 1597573)) (lf 792728653582860428) (lf 117112149942421) (lf 3244363)) (node (node (lf 5435957257) (lf 882782497342226444) (lf 5435957257) (lf 5435957257)) (lf 99517749035156) (lf 1843297) (lf 85772107743256)) (node (node (lf 100066162565266) (lf 972859988789952534) (lf 100066162565266) (lf 100066162565266)) (lf 106115691372703) (lf 1974385) (lf 9150593952646429409308)) (node (node (lf 999903581552459926) (lf 999907975236206624) (lf 999903581552459926) (lf 999903581552459926)) (lf 42336231399437) (lf 3244303) (lf 7527091336166825705524))) (node (node (node (lf 11074117765) (lf 675614713043927048) (lf 11074117765) (lf 11074117765)) (lf 11879702699) (lf 6510288921) (lf 3359067)) (node (node (lf 10134659219) (lf 7969930265536739541004) (lf 10134659219) (lf 10134659219)) (lf 1107989974220161174) (lf 1892455) (lf 9150359763266782461976)) (node (node (lf 84122774184073) (lf 8781505945485701529622) (lf 84122774184073) (lf 84122774184073)) (lf 11806208975238779502624) (lf 132507124957360) (lf 123157382692916)) (node (node (lf 12013838499) (lf 8191327239711350259754) (lf 12013838499) (lf 12013838499)) (lf 5302214727) (lf 3178785) (lf 8486511179185817124916))) (node (node (node (lf 42334217805837) (lf 5682263784414951669772) (lf 42334217805837) (lf 42334217805837)) (lf 106114751783085) (lf 1558297154224275530) (lf 3408241)) (node (node (lf 83417800140907063963435012) (lf 747678904554356756) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34638576050203) (lf 135805189808295) (lf 126454038577176)) (node (node (lf 837756402579759250) (lf 738675003700281370) (lf 837756402579759250) (lf 837756402579759250)) (lf 14161633475) (lf 2039929) (lf 123158187999296)) (node (node (lf 1324114369164197927) (lf 7305793463174249873470) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1712209) (lf 3309867) (lf 9150449853951027707962))) (node (node (node (lf 647215) (lf 6493929530858903093260) (lf 647215) (lf 647215)) (lf 12282405043) (lf 1745053) (lf 3375485)) (node (node (lf 7822122132367603810436) (lf 8191237155624174780436) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4094074925) (lf 15973564586) (lf 6862963500321660567580)) (node (node (lf 2214846491) (lf 936845484885409824) (lf 2214846491) (lf 2214846491)) (lf 15436726471) (lf 3350935) (lf 131955623329876)) (node (node (lf 12550774955) (lf 8781587036667273412678) (lf 12550774955) (lf 12550774955)) (lf 1728595) (lf 3309887) (lf 123159530176596)))) (node (node (node (node (lf 106663500726404) (lf 666609718516678668) (lf 106663500726404) (lf 106663500726404)) (lf 96768634421388) (lf 6376071239) (lf 3211601)) (node (node (lf 9731940489) (lf 1071933684510359564) (lf 9731940489) (lf 9731940489)) (lf 4228309015) (lf 1585320401457315920) (lf 94568200896536)) (node (node (lf 18143619768329) (lf 7305676347593705472022) (lf 18143619768329) (lf 18143619768329)) (lf 864796144299327662) (lf 62129722695761) (lf 112161729380396)) (node (node (lf 53330676293657) (lf 1071971067906097184) (lf 53330676293657) (lf 53330676293657)) (lf 114912724082885) (lf 3227925) (lf 7822284277342989189172))) (node (node (node (lf 13221798021) (lf 972852292208558088) (lf 13221798021) (lf 13221798021)) (lf 11745452199) (lf 66526426865689) (lf 3440993)) (node (node (lf 10403111059) (lf 8560262104693537964044) (lf 10403111059) (lf 10403111059)) (lf 3691421721) (lf 57731273252903) (lf 9150395792063801491480)) (node (node (lf 84122707067016) (lf 8191237156723686408214) (lf 84122707067016) (lf 84122707067016)) (lf 12953567408) (lf 1666395640378834994) (lf 1490998)) (node (node (lf 801734203301724323) (lf 8191210149419573297200) (lf 801734203301724323) (lf 801734203301724323)) (lf 7449731143) (lf 3293473) (lf 105565330604086))) (node (node (node (lf 95118293082253) (lf 6272559594774731063308) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607917) (lf 122610245066907) (lf 3359091)) (node (node (lf 99516339626131) (lf 891794094777696276) (lf 99516339626131) (lf 99516339626131)) (lf 104466155454634) (lf 1108016365720617126) (lf 8043735262827291246616)) (node (node (lf 981886983952621714) (lf 891797393312579610) (lf 981886983952621714) (lf 981886983952621714)) (lf 13758931139) (lf 16712122584) (lf 1671244)) (node (node (lf 100067236438178) (lf 7969930293024530235454) (lf 100067236438178) (lf 100067236438178)) (lf 101553901350691461298487312) (lf 3244337) (lf 112163071557696))) (node (node (node (lf 1695889) (lf 7674521151578461880332) (lf 1695889) (lf 1695889)) (lf 12550856883) (lf 6510338139) (lf 3473789)) (node (node (lf 7822230220957885309060) (lf 8781541973183208931348) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35738356244535) (lf 7584194605) (lf 6862999529118679597084)) (node (node (lf 2080595991) (lf 882809985133166624) (lf 2080595991) (lf 2080595991)) (lf 1486230763086635074) (lf 3211529) (lf 136354475212896)) (node (node (lf 1417261) (lf 8191291228506517274698) (lf 1417261) (lf 1417261)) (lf 14295916739) (lf 3178821) (lf 136354072559706))))) (node (node (node (node (node (lf 286725) (lf 9150539935839179931724) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651596) (lf 8781650096957661364312) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12544308436063486623812) (lf 3211591)) (node (node (lf 1187857) (lf 6125012663782550487052) (lf 1187857) (lf 1187857)) (lf 6863008549520194945170) (lf 778331) (lf 3408255)) (node (node (lf 100615582834835) (lf 8191327227616722354196) (lf 100615582834835) (lf 100615582834835)) (lf 4228341807) (lf 16175194343) (lf 9150395794262824747036)) (node (node (lf 6375858207) (lf 1071961172301299744) (lf 6375858207) (lf 6375858207)) (lf 13893198019) (lf 3178765) (lf 98967589650476))) (node (node (node (lf 4630585349) (lf 5682227753418909384712) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 6375923735) (lf 3391829)) (node (node (lf 14027202705) (lf 7969786150348663422988) (lf 14027202705) (lf 14027202705)) (lf 100617327796375) (lf 123709958062288) (lf 112160387203096)) (node (node (lf 2214797333) (lf 7969786155846221561878) (lf 2214797333) (lf 2214797333)) (lf 1581121) (lf 13577312605488242360368) (lf 136350985551916)) (node (node (lf 1335331) (lf 8191210143922015158310) (lf 1335331) (lf 1335331)) (lf 13758931085) (lf 3326231) (lf 119858847760436))) (node (node (node (lf 145137145552900) (lf 8191246156226359771144) (lf 145137145552900) (lf 145137145552900)) (lf 16040583343) (lf 123159866671256) (lf 3309929)) (node (node (lf 7748434236364146507923) (lf 7674521155976508391444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4362510361) (lf 131407277777063) (lf 7822284261949826400280)) (node (node (lf 118757524668552) (lf 7674755344256643710998) (lf 118757524668552) (lf 118757524668552)) (lf 6644342851) (lf 991349) (lf 1523770)) (node (node (lf 12148121765) (lf 7969885249331675054128) (lf 12148121765) (lf 12148121765)) (lf 16040730831) (lf 3227943) (lf 116560447045686))) (node (node (node (lf 918828891648401540) (lf 7453151215494289850380) (lf 918828891648401540) (lf 918828891648401540)) (lf 1080961229026328720) (lf 1794261) (lf 3408249)) (node (node (lf 99516071190661) (lf 7010555462912068419604) (lf 99516071190661) (lf 99516071190661)) (lf 4362575931) (lf 16175145191) (lf 98966515908636)) (node (node (lf 18143888187405) (lf 7969885237237047148570) (lf 18143888187405) (lf 18143888187405)) (lf 954875284410613892) (lf 25636487262) (lf 1966192)) (node (node (lf 1342097980676988962) (lf 8781541999571487998020) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 132505178579089) (lf 3277113) (lf 8265060184905422045248)))) (node (node (node (node (lf 548899) (lf 9150566961834990714964) (lf 548899) (lf 548899)) (lf 97318390292621) (lf 119311307530389) (lf 3342663)) (node (node (lf 5435957261) (lf 747674506507845644) (lf 5435957261) (lf 5435957261)) (lf 99517816152213) (lf 1008928926708908190) (lf 3539327)) (node (node (lf 86871620378770) (lf 882787994900365334) (lf 86871620378770) (lf 86871620378770)) (lf 106115691405487) (lf 16040911055) (lf 136349911810076)) (node (node (lf 12819095703) (lf 1071964470836232224) (lf 12819095703) (lf 12819095703)) (lf 1679437) (lf 3326221) (lf 105564659515436))) (node (node (node (lf 10000343173) (lf 5682263782215928414216) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 8120901717) (lf 3359063)) (node (node (lf 1812111379) (lf 7674737324360576057356) (lf 1812111379) (lf 1812111379)) (lf 135801968320663) (lf 15570862244) (lf 131951596797976)) (node (node (lf 48930482233353) (lf 7674701301061115166742) (lf 48930482233353) (lf 48930482233353)) (lf 35738356162593) (lf 132507191877809) (lf 112162266251316)) (node (node (lf 2886000675) (lf 7969885246033140170794) (lf 2886000675) (lf 2886000675)) (lf 5436465223) (lf 3326235) (lf 136351522422836))) (node (node (node (lf 10201669764) (lf 8560262102494514708488) (lf 10201669764) (lf 10201669764)) (lf 11216124826914795126800) (lf 1117015867454554264) (lf 3309935)) (node (node (lf 46732801155093) (lf 7010456383720266088468) (lf 46732801155093) (lf 46732801155093)) (lf 1405158271735988248) (lf 135805726941383) (lf 116558433779736)) (node (node (lf 10404369013426501148690) (lf 8781587010278994346006) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 14161584323) (lf 16712130743) (lf 112163071557696)) (node (node (lf 1324087980348203042) (lf 8191327243009885143088) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 14966972615) (lf 3162411) (lf 7822284280641524072506))) (node (node (node (lf 647185) (lf 8559955859918876213260) (lf 647185) (lf 647185)) (lf 1466419) (lf 1843405) (lf 3506553)) (node (node (lf 117110136348821) (lf 7969786154746709934100) (lf 117110136348821) (lf 117110136348821)) (lf 4362575925) (lf 16040681643) (lf 123155772080156)) (node (node (lf 10537312397) (lf 855780690384781344) (lf 10537312397) (lf 10537312397)) (lf 13826056386) (lf 3187075) (lf 131955086458956)) (node (node (lf 11745468587) (lf 8781560015069509140550) (lf 11745468587) (lf 11745468587)) (lf 1080978823360118928) (lf 3162431) (lf 123158993305676)))) (node (node (node (node (lf 1335443) (lf 8486511200076538052698) (lf 1335443) (lf 1335443)) (lf 96768634470564) (lf 14564368581) (lf 3342667)) (node (node (lf 3288604689) (lf 891789696731185164) (lf 3288604689) (lf 3288604689)) (lf 12148048020) (lf 53332690018337) (lf 7526974227183351070744)) (node (node (lf 1253401) (lf 999881586956828694) (lf 1253401) (lf 1253401)) (lf 105015911309487) (lf 62129856913489) (lf 98967589650476)) (node (node (lf 35736342732825) (lf 1071965570347876384) (lf 35736342732825) (lf 35736342732825)) (lf 59928551710733) (lf 3260687) (lf 8264979113515059462196))) (node (node (node (lf 13221601413) (lf 7969669054559328321544) (lf 13221601413) (lf 13221601413)) (lf 11879702695) (lf 8120901657) (lf 3391835)) (node (node (lf 10403094675) (lf 8191291194421656813580) (lf 10403094675) (lf 10403094675)) (lf 1107986125593821334) (lf 57731273482311) (lf 98966247473176)) (node (node (lf 119307280507029) (lf 7305793441184017317910) (lf 119307280507029) (lf 119307280507029)) (lf 12953567408) (lf 132507124760752) (lf 131953475846196)) (node (node (lf 11476983971) (lf 7305766433879904206896) (lf 11476983971) (lf 11476983971)) (lf 6375989323) (lf 3211553) (lf 9150593965840568942644))) (node (node (node (lf 9887652997286160605188) (lf 666609712812425228) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 132503030849709) (lf 1558297154224275482) (lf 3457393)) (node (node (lf 86321931657363) (lf 792714901499150356) (lf 86321931657363) (lf 86321931657363)) (lf 11584834534455804051498) (lf 1108016365787996358) (lf 131951596797976)) (node (node (lf 981871590655615122) (lf 747682203089240090) (lf 981871590655615122) (lf 981871590655615122)) (lf 945866985711370435) (lf 1693419988130267224) (lf 126456722931776)) (node (node (lf 10847144912193109418018) (lf 7674737351848366751806) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 62128917192781) (lf 3457325) (lf 119859250413626))) (node (node (node (lf 1216014783430770704) (lf 7231799293808627335180) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 12550840499) (lf 1679517) (lf 3391869)) (node (node (lf 7822230220957885309074) (lf 8781532965983954173972) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4094074909) (lf 1654954) (lf 7084324429206577840156)) (node (node (lf 2214846487) (lf 972874282441244704) (lf 2214846487) (lf 2214846487)) (lf 126457663250626) (lf 3482023) (lf 136353669906516)) (node (node (lf 12550791339) (lf 8191327255104513048646) (lf 12550791339) (lf 12550791339)) (lf 696403) (lf 3350935) (lf 131955623329876)))) (node (node (node (node (lf 1089541) (lf 972854493178429452) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 6376071191) (lf 3244369)) (node (node (lf 11879456909) (lf 8191102043237306908684) (lf 11879456909) (lf 11879456909)) (lf 3691307031) (lf 1585320401457315872) (lf 98966247473176)) (node (node (lf 2214797335) (lf 7010555464011580047382) (lf 2214797335) (lf 2214797335)) (lf 864796144299327646) (lf 62129454063665) (lf 116559775957036)) (node (node (lf 87045020344130017658339344) (lf 999917870841004064) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 13758980293) (lf 3162391) (lf 8043645206227906461748))) (node (node (node (lf 1122313) (lf 999873890375434248) (lf 1122313) (lf 1122313)) (lf 12819226795) (lf 136904298930389) (lf 3490145)) (node (node (lf 12013723795) (lf 8781623033578455236620) (lf 12013723795) (lf 12013723795)) (lf 8120623157) (lf 61029808136231) (lf 7084369463003828371480)) (node (node (lf 972861642219094152) (lf 8781532967083465801750) (lf 972861642219094152) (lf 972861642219094152)) (lf 1581232) (lf 2023635) (lf 119858981978166)) (node (node (lf 1351717) (lf 8781505959779352690736) (lf 1351717) (lf 1351717)) (lf 7449862223) (lf 3178789) (lf 7822284278442500816950))) (node (node (node (lf 95118293049477) (lf 6493920523659648335884) (lf 95118293049477) (lf 95118293049477)) (lf 132503030833297) (lf 122610245001371) (lf 3424627)) (node (node (lf 117110136283283) (lf 936830091722489876) (lf 117110136283283) (lf 117110136283283)) (lf 104466155454618) (lf 1908841) (lf 9150539907251877609496)) (node (node (lf 1286173) (lf 972862187813208090) (lf 1286173) (lf 1286173)) (lf 14295802051) (lf 136905708339416) (lf 1736788)) (node (node (lf 126455515504802) (lf 8191291221909447508030) (lf 126455515504802) (lf 126455515504802)) (lf 12396716473473078771728) (lf 3309873) (lf 116561118134336))) (node (node (node (lf 1433759) (lf 7969669056758351577100) (lf 1433759) (lf 1433759)) (lf 12282388643) (lf 6510338139) (lf 3506557)) (node (node (lf 1237015) (lf 7674755343157132083220) (lf 1237015) (lf 1237015)) (lf 4362592315) (lf 7315497005) (lf 7084360458003596869660)) (node (node (lf 4228112411) (lf 891817184522125344) (lf 4228112411) (lf 4228112411)) (lf 1486237360290627659) (lf 3227913) (lf 136354877866086)) (node (node (lf 26941055131685) (lf 8191327260602071187536) (lf 26941055131685) (lf 26941055131685)) (lf 14295916691) (lf 3195205) (lf 131956428636256))))) (node (node (node (node (node (lf 548869) (lf 9150566957436944203852) (lf 548869) (lf 548869)) (lf 90673421238057828838834188) (lf 12544308436063486623764) (lf 3227975)) (node (node (lf 1140957193) (lf 7010456379322219577356) (lf 1140957193) (lf 1140957193)) (lf 1482805) (lf 123160269373646) (lf 3441023)) (node (node (lf 100615985504407) (lf 8781623037976501747732) (lf 100615985504407) (lf 100615985504407)) (lf 4228341791) (lf 16175194319) (lf 7084387479601361141788)) (node (node (lf 10671579287) (lf 891820483057057824) (lf 10671579287) (lf 10671579287)) (lf 14698537163) (lf 3195149) (lf 9150395803058917769260))) (node (node (node (lf 1409392645) (lf 630578716770140168) (lf 1409392645) (lf 1409392645)) (lf 3154468903) (lf 1540282755513466902) (lf 3424597)) (node (node (lf 936845489248239752) (lf 8781442889593360089100) (lf 936845489248239752) (lf 936845489248239752)) (lf 105015642742935) (lf 15637979301) (lf 116558433779736)) (node (node (lf 1677893641) (lf 8781442895090918227990) (lf 1677893641) (lf 1677893641)) (lf 4362592317) (lf 13577312604388730732592) (lf 100067638165556)) (node (node (lf 2617548835) (lf 8191327237512327004198) (lf 2617548835) (lf 2617548835)) (lf 936861435992506508) (lf 3195163) (lf 123157382692916))) (node (node (node (lf 145137145610249) (lf 7969930263337716285448) (lf 145137145610249) (lf 145137145610249)) (lf 1450033) (lf 1117015867454554264) (lf 3162479)) (node (node (lf 1220629) (lf 8781325800401094754324) (lf 1220629) (lf 1220629)) (lf 8120705077) (lf 135805324288199) (lf 8486367048604578218008)) (node (node (lf 1269787) (lf 8781559988681230073878) (lf 1269787) (lf 1269787)) (lf 5033746499) (lf 958549) (lf 116560715481146)) (node (node (lf 11611185285) (lf 8781541988576371720240) (lf 11611185285) (lf 11611185285)) (lf 13893198023) (lf 3260711) (lf 123157516910646))) (node (node (node (lf 918828892453732493) (lf 7674512144379207122956) (lf 918828892453732493) (lf 918828892453732493)) (lf 8855301943827497320592) (lf 1794253) (lf 3424633)) (node (node (lf 117108257235077) (lf 7231916391796985692180) (lf 117108257235077) (lf 117108257235077)) (lf 4094124085) (lf 16712016103) (lf 105563585773596)) (node (node (lf 10478020865789331144716) (lf 8781541976481743814682) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1630279) (lf 25636487230) (lf 2031736)) (node (node (lf 1342104577880981547) (lf 8191327254005001420868) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 132506252353681) (lf 3309881) (lf 9150539929242110165056)))) (node (node (node (node (lf 1204357) (lf 8486511196778003169364) (lf 1204357) (lf 1204357)) (lf 95119232770189) (lf 14295916741) (lf 3162443)) (node (node (lf 2214731785) (lf 792710503452639244) (lf 2214731785) (lf 2214731785)) (lf 12148162724) (lf 123160269275294) (lf 85772107743256)) (node (node (lf 100065759912082) (lf 891795194289324054) (lf 100065759912082) (lf 100065759912082)) (lf 106115691405471) (lf 16040911023) (lf 9150539909450900865052)) (node (node (lf 14966579351) (lf 936857579513495584) (lf 14966579351) (lf 14966579351)) (lf 44535388921925) (lf 3162383) (lf 7822284272944942678060))) (node (node (node (lf 11074084997) (lf 666607513789169672) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 5973385241) (lf 3424599)) (node (node (lf 1812127763) (lf 7969885229540465754124) (lf 1812127763) (lf 1812127763)) (lf 855784546461073558) (lf 1605796) (lf 136349643374616)) (node (node (lf 5972959257) (lf 7969849206241004863510) (lf 5972959257) (lf 5972959257)) (lf 4362575905) (lf 132506789224625) (lf 116560312827956)) (node (node (lf 11208532131) (lf 8781541985277836836906) (lf 11208532131) (lf 11208532131)) (lf 6376005711) (lf 3440925) (lf 9150503893848021368884))) (node (node (node (lf 10201727113) (lf 8781650052977196253192) (lf 10201727113) (lf 10201727113)) (lf 91882494649641645491191824) (lf 1794139) (lf 3342703)) (node (node (lf 46732801187861) (lf 7969687075554907602964) (lf 46732801187861) (lf 46732801187861)) (lf 1405189058732671000) (lf 135805726941351) (lf 119856968712216)) (node (node (lf 102815008792731) (lf 8191327228716233981974) (lf 102815008792731) (lf 102815008792731)) (lf 13624729795) (lf 16577781943) (lf 116561118134336)) (node (node (lf 1324114368627269666) (lf 8560262124484747264048) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 16040714439) (lf 3195179) (lf 8043645209526441345082))) (node (node (node (lf 385055) (lf 8781316788803793485836) (lf 385055) (lf 385055)) (lf 3691421747) (lf 1843357) (lf 3187075)) (node (node (lf 117110136283269) (lf 8781442893991406600212) (lf 117110136283269) (lf 117110136283269)) (lf 4362575917) (lf 1949898) (lf 136349911810076)) (node (node (lf 86321998758028) (lf 882802288551657504) (lf 86321998758028) (lf 86321998758028)) (lf 126457663250626) (lf 3252619) (lf 136353133035596)) (node (node (lf 102815948431523) (lf 7969930297422576746566) (lf 102815948431523) (lf 102815948431523)) (lf 1080987069898670224) (lf 3244351) (lf 131955086458956)))) (node (node (node (node (lf 1597587) (lf 9150593986731289870426) (lf 1597587) (lf 1597587)) (lf 96768634470540) (lf 14295802005) (lf 3490125)) (node (node (lf 5436088337) (lf 936825693675978764) (lf 5436088337) (lf 5436088337)) (lf 1499191) (lf 53332689952801) (lf 8855139800492854706200)) (node (node (lf 18143619768341) (lf 1071939182068498454) (lf 18143619768341) (lf 18143619768341)) (lf 105015911309471) (lf 62129856913457) (lf 105564659515436)) (node (node (lf 53328528777241) (lf 972891874627551264) (lf 53328528777241) (lf 53328528777241)) (lf 44535388872717) (lf 3293455) (lf 9150422829054728552500))) (node (node (node (lf 11074183301) (lf 8191029983444245594120) (lf 11074183301) (lf 11074183301)) (lf 12819243183) (lf 66526963769429) (lf 3318163)) (node (node (lf 12013707411) (lf 8781587004781436207116) (lf 12013707411) (lf 12013707411)) (lf 1107989974220062870) (lf 61029942616135) (lf 7527082313574408159256)) (node (node (lf 119307280507017) (lf 7453367393773962166294) (lf 119307280507017) (lf 119307280507017)) (lf 12953567408) (lf 1085498367650955440) (lf 136351522422836)) (node (node (lf 12013854883) (lf 7674701315354766327856) (lf 12013854883) (lf 12013854883)) (lf 7449731147) (lf 3244321) (lf 9150666023434607001652))) (node (node (node (lf 9887797112474236461060) (lf 6051198665889813790732) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 132504104607919) (lf 14967070923) (lf 3482023)) (node (node (lf 99516071190675) (lf 855765297221861396) (lf 99516071190675) (lf 99516071190675)) (lf 105015911276715) (lf 1108016365787996326) (lf 136349643374616)) (node (node (lf 981886983952629915) (lf 792718200034033690) (lf 981886983952629915) (lf 981886983952629915)) (lf 1613893) (lf 136905775456473) (lf 131954281152576)) (node (node (lf 100617059360931) (lf 7969885257028256448574) (lf 100617059360931) (lf 100617059360931)) (lf 12396644407632502292496) (lf 3178801) (lf 136351925076026))) (node (node (node (lf 1302673) (lf 7305586270103599759372) (lf 1302673) (lf 1302673)) (lf 12148170915) (lf 1008926177527169180) (lf 3416479)) (node (node (lf 7822230218758660702340) (lf 7674737328758622568468) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 4094009373) (lf 15973564586) (lf 94568469331996)) (node (node (lf 4228128799) (lf 999895880608120864) (lf 4228128799) (lf 4228128799)) (lf 1663051) (lf 3514795) (lf 123159932829786)) (node (node (lf 12550758563) (lf 8781623065464292442182) (lf 12550758563) (lf 12550758563)) (lf 6107603027) (lf 3522881) (lf 136353669906516)))) (node (node (node (node (lf 872488965) (lf 118755108257824) (lf 872488965) (lf 872488965)) (lf 3288719403) (lf 5973270551) (lf 3293521)) (node (node (lf 14026940557) (lf 7010555458514021908492) (lf 14026940557) (lf 14026940557)) (lf 34638307581975) (lf 1585320401054597152) (lf 100065759117336)) (node (node (lf 48930482233367) (lf 7231916392896497319958) (lf 48930482233367) (lf 48930482233367)) (lf 864796144299262110) (lf 13577312605488510992464) (lf 119858310889516)) (node (node (lf 87046200935750735069642768) (lf 1071975465952673824) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 112713566560397) (lf 3227927) (lf 9150449850652492824628))) (node (node (node (lf 1188963496839159812) (lf 8191102041038283653128) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 16040452267) (lf 136903762026649) (lf 3514795)) (node (node (lf 14161207443) (lf 675621310113693716) (lf 14161207443) (lf 14161207443)) (lf 4362526745) (lf 13208364209916567371814) (lf 100065759117336)) (node (node (lf 118757524684948) (lf 7674737329858134196246) (lf 118757524684948) (lf 118757524684948)) (lf 1597507) (lf 2023603) (lf 123157516910646)) (node (node (lf 1315075282931302404) (lf 7305793455477668479024) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 14027448523) (lf 3195173) (lf 8043645207327418089526))) (node (node (node (lf 112711552966797) (lf 7010429357724455305228) (lf 112711552966797) (lf 112711552966797)) (lf 132504104607889) (lf 120410684874907) (lf 3473779)) (node (node (lf 86321931657349) (lf 972858889278324756) (lf 86321931657349) (lf 86321931657349)) (lf 104466155389082) (lf 66528037642343) (lf 8265123213309972791320)) (node (node (lf 18143888236565) (lf 7305676349792728727578) (lf 18143888236565) (lf 18143888236565)) (lf 14295867589) (lf 16712007896) (lf 1785946)) (node (node (lf 126456052433063) (lf 8191327250706466537534) (lf 126456052433063) (lf 126456052433063)) (lf 123709085573325) (lf 3326257) (lf 123158187999296))) (node (node (node (lf 1695903) (lf 8191029985643268849676) (lf 1695903) (lf 1695903)) (lf 12282388627) (lf 794719) (lf 3539325)) (node (node (lf 3691192343) (lf 7969930269934786052116) (lf 3691192343) (lf 3691192343)) (lf 4362592311) (lf 1957999) (lf 98966515908636)) (node (node (lf 6375596059) (lf 936853181466918944) (lf 6375596059) (lf 6375596059)) (lf 1486237360290619458) (lf 3260681) (lf 136355548954736)) (node (node (lf 33538393350187) (lf 8560262142076933308496) (lf 33538393350187) (lf 33538393350187)) (lf 14698569923) (lf 3227973) (lf 136354475212896))))) (node (node (node (node (node (lf 286739) (lf 9150593979034708475980) (lf 286739) (lf 286739)) (lf 90673421238059478307602444) (lf 12544308436063486509076) (lf 3260743)) (node (node (lf 2214731789) (lf 7969687071156861091852) (lf 2214731789) (lf 2214731789)) (lf 3557072917) (lf 1008928926708908190) (lf 3473791)) (node (node (lf 100615985488019) (lf 7674539171474529533974) (lf 100615985488019) (lf 100615985488019)) (lf 96111964126363120197550110) (lf 16175194287) (lf 105563585773596)) (node (node (lf 12819095707) (lf 972885277557686304) (lf 12819095707) (lf 12819095707)) (lf 14698504387) (lf 3244301) (lf 7084387488397454164012))) (node (node (node (lf 4630618117) (lf 7969624018563054534664) (lf 4630618117) (lf 4630618117)) (lf 4228243499) (lf 1777753) (lf 3490133)) (node (node (lf 1204243) (lf 7969876222341210996748) (lf 1204243) (lf 1204243)) (lf 135802505322663) (lf 1900740) (lf 119856968712216)) (node (node (lf 5972893717) (lf 7231979443291280621590) (lf 5972893717) (lf 5972893717)) (lf 4362592305) (lf 132507192074449) (lf 105565196386356)) (node (node (lf 2885984291) (lf 7305703380186586021930) (lf 2885984291) (lf 2885984291)) (lf 1695823) (lf 3244315) (lf 126455917625396))) (node (node (node (lf 83572548509828) (lf 8191291192222633558024) (lf 83572548509828) (lf 83572548509828)) (lf 62126769446957) (lf 136354006204568) (lf 3244399)) (node (node (lf 29139004497941) (lf 6051225691885624573972) (lf 29139004497941) (lf 29139004497941)) (lf 8120606745) (lf 135805324288167) (lf 9150449835259330035736)) (node (node (lf 50031738724379) (lf 7969930271034297679894) (lf 50031738724379) (lf 50031738724379)) (lf 13356277955) (lf 958517) (lf 136351925076026)) (node (node (lf 12148056197) (lf 7969930285327948841008) (lf 12148056197) (lf 12148056197)) (lf 14966972619) (lf 3309863) (lf 136351656640566))) (node (node (node (lf 918828892453707908) (lf 7969660049559096819724) (lf 918828892453707908) (lf 918828892453707908)) (lf 1080969475564880016) (lf 1794205) (lf 3449251)) (node (node (lf 117110136316053) (lf 7305703368091958116372) (lf 117110136316053) (lf 117110136316053)) (lf 4094124077) (lf 16712081641) (lf 1277980)) (node (node (lf 10537361557) (lf 7969930273233320935450) (lf 10537361557) (lf 10537361557)) (lf 1468229558850871362) (lf 25636356158) (lf 116561923440716)) (node (node (lf 1342104577880973346) (lf 8781623064364780814404) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 1080987069898670284) (lf 3359035) (lf 8855446067257749012544)))) (node (node (node (node (lf 1335429) (lf 8855446078252865290324) (lf 1335429) (lf 1335429)) (lf 97318390243469) (lf 14295916693) (lf 3195211)) (node (node (lf 3288473609) (lf 855760899175350284) (lf 3288473609) (lf 3288473609)) (lf 12148162708) (lf 122610177917086) (lf 6641530511643681980440)) (node (node (lf 100066162573463) (lf 936831191234117654) (lf 100066162573463) (lf 100066162573463)) (lf 106115691372719) (lf 1080995317645164718) (lf 9150566931048665137180)) (node (node (lf 14966841503) (lf 972886377069330464) (lf 14966841503) (lf 14966841503)) (lf 44535388921869) (lf 3211535) (lf 8265006130714777223212))) (node (node (node (lf 13221568645) (lf 7969660047360073564168) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 8120967257) (lf 3490135)) (node (node (lf 3422740499) (lf 8781541968785162420236) (lf 3422740499) (lf 3422740499)) (lf 1107989974220161190) (lf 15570862244) (lf 94568200896536)) (node (node (lf 5972893705) (lf 8191210135125922136086) (lf 5972893705) (lf 5972893705)) (lf 4362477601) (lf 132507124957392) (lf 119858847760436)) (node (node (lf 11476967587) (lf 8781587021274110623786) (lf 11476967587) (lf 11476967587)) (lf 7449747535) (lf 3522845) (lf 9150539922645040398388))) (node (node (node (lf 1155085) (lf 5534689831825006821388) (lf 1155085) (lf 1155085)) (lf 11216124835161333678096) (lf 52232909840411) (lf 3375473)) (node (node (lf 46732801122309) (lf 738671705165398036) (lf 46732801122309) (lf 46732801122309)) (lf 1531963) (lf 131407143297191) (lf 123155503644696)) (node (node (lf 120407060603027) (lf 8781623039076013375510) (lf 120407060603027) (lf 120407060603027)) (lf 14161600707) (lf 136356019617974) (lf 119859653066816)) (node (node (lf 1324114369164140578) (lf 8781623053369664536624) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 16040845519) (lf 3244331) (lf 8265006138411358617658))) (node (node (node (lf 647199) (lf 675616912067182604) (lf 647199) (lf 647199)) (lf 3959857203) (lf 1745101) (lf 3219847)) (node (node (lf 6641530511650192507012) (lf 7305793440084505690132) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362575901) (lf 1949866) (lf 6641602571436743295004)) (node (node (lf 1302559) (lf 891809487940616224) (lf 1302559) (lf 1302559)) (lf 15436669122) (lf 3318163) (lf 123159530176596)) (node (node (lf 11611234467) (lf 8191291226307494019142) (lf 11611234467) (lf 11611234467)) (lf 1080987069898653840) (lf 3277119) (lf 136353133035596)))) (node (node (node (node (lf 1597603) (lf 9150666044325327929434) (lf 1597603) (lf 1597603)) (lf 95119165653132) (lf 972894631594852500) (lf 3178833)) (node (node (lf 5436219409) (lf 972854491231813644) (lf 5436219409) (lf 5436219409)) (lf 4228309031) (lf 53332287299617) (lf 9150287705672744402968)) (node (node (lf 1677910037) (lf 7969741119849947774998) (lf 1677910037) (lf 1677910037)) (lf 7084410014100092207262) (lf 62129856716849) (lf 1409068)) (node (node (lf 53330676293661) (lf 999913472794427424) (lf 53330676293661) (lf 53330676293661)) (lf 12249124497688531386380) (lf 3326223) (lf 105565196386356))) (node (node (node (lf 13221666949) (lf 693629111553441800) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 53332287332377) (lf 3408225)) (node (node (lf 14161191059) (lf 8191327223218675843084) (lf 14161191059) (lf 14161191059)) (lf 4362526773) (lf 61029942616103) (lf 8264952076524132401176)) (node (node (lf 119307280490633) (lf 7674728322658879438870) (lf 119307280490633) (lf 119307280490633)) (lf 1581246) (lf 132506722107568) (lf 105565330604086)) (node (node (lf 12013887651) (lf 7969849220534656024624) (lf 12013887651) (lf 12013887651)) (lf 6375989319) (lf 3277089) (lf 9150422830154240180278))) (node (node (node (lf 9887797121270329483268) (lf 6124985642184786214924) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766673) (lf 14967070875) (lf 3506545)) (node (node (lf 117108257235091) (lf 882786895388737556) (lf 117108257235091) (lf 117108257235091)) (lf 105015911211163) (lf 1108013067185733798) (lf 9150503878454858579992)) (node (node (lf 981886983818403986) (lf 855768595756744730) (lf 981886983818403986) (lf 981886983818403986)) (lf 1459208065340948484) (lf 16712122600) (lf 136352327729216)) (node (node (lf 127005875298467) (lf 8191246185913173721150) (lf 127005875298467) (lf 127005875298467)) (lf 12396716465226540220432) (lf 3211569) (lf 8486511182484352008250))) (node (node (node (lf 1433745) (lf 7453160222693544607756) (lf 1433745) (lf 1433745)) (lf 12148170899) (lf 1826911) (lf 3441021)) (node (node (lf 7822230220957683957892) (lf 7969885233938512265236) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1564735) (lf 7584194637) (lf 7822194192156302082076)) (node (node (lf 6375612447) (lf 1071953475719790624) (lf 6375612447) (lf 6375612447)) (lf 12175256455500821782594) (lf 3178761) (lf 136354072559706)) (node (node (lf 837765199746654370) (lf 8781650087062056714310) (lf 837765199746654370) (lf 837765199746654370)) (lf 745555) (lf 3547567) (lf 123159932829786)))) (node (node (node (node (lf 1409359877) (lf 122053643190304) (lf 1409359877) (lf 1409359877)) (lf 3288719399) (lf 6376022087) (lf 3342673)) (node (node (lf 11879456905) (lf 7231916387398939181068) (lf 11879456905) (lf 11879456905)) (lf 105015642841255) (lf 123710025179345) (lf 105563317338136)) (node (node (lf 1677910025) (lf 7305703369191469744150) (lf 1677910025) (lf 1677910025)) (lf 864796144030826654) (lf 13577312605488510992432) (lf 123156845821996)) (node (node (lf 87046201075363972919787536) (lf 7969930278730879074340) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 14027432133) (lf 3277079) (lf 112162266251316))) (node (node (node (lf 1188963496839159812) (lf 7969876220142187741192) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 12819226791) (lf 136904298930329) (lf 3457383)) (node (node (lf 12013756563) (lf 6493929535256949604372) (lf 12013756563) (lf 12013756563)) (lf 8120705079) (lf 135805726957799) (lf 9150422813661565763608)) (node (node (lf 972861642219094152) (lf 7969885235038023893014) (lf 972861642219094152) (lf 972861642219094152)) (lf 4765294659) (lf 1728691) (lf 136351656640566)) (node (node (lf 11611185315) (lf 7969876242132420296752) (lf 11611185315) (lf 11611185315)) (lf 14027448519) (lf 3162407) (lf 8265006136212335362102))) (node (node (node (lf 774704907479523460) (lf 7231790286609372577804) (lf 774704907479523460) (lf 774704907479523460)) (lf 864788446912544912) (lf 999919527894007962) (lf 3252619)) (node (node (lf 99516339658901) (lf 1071938082556870676) (lf 99516339658901) (lf 99516339658901)) (lf 102816283967642) (lf 197919610052710) (lf 9150593950447406153752)) (node (node (lf 18143888236557) (lf 7305703371390492999706) (lf 18143888236557) (lf 18143888236557)) (lf 13758931077) (lf 208914994790460) (lf 1835104)) (node (node (lf 1035927981531652258) (lf 8781623061066245931070) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 132505178595533) (lf 3375413) (lf 131954281152576))) (node (node (node (lf 1695919) (lf 8781325796003048243212) (lf 1695919) (lf 1695919)) (lf 12550824099) (lf 6510338079) (lf 3359103)) (node (node (lf 3691241495) (lf 8191291198819703324692) (lf 3691241495) (lf 3691241495)) (lf 4362592287) (lf 7584211047) (lf 8043591149838238384156)) (node (node (lf 4228112407) (lf 972881979022753824) (lf 4228112407) (lf 4228112407)) (lf 13758980291) (lf 3293449) (lf 6862999537914772619308)) (node (node (lf 26941055131661) (lf 8781623070961850581072) (lf 26941055131661) (lf 26941055131661)) (lf 14698569875) (lf 3260741) (lf 136355548954736))))))
set_option maxRecDepth 524288 in
private def p22339 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46454842ad855a14f415a467b83a219d655783668ce7024c543466f806e28c2336c3b11645199e10f8b0a8cbf05cc54a465b875a2a0232ac221155104560b981148c9b05cc577464b87560d9a144c5470511101e2a28406880b151420244038a8a100a324c6670cb518b6333862c8c8b19d433946418cbe19022ccc65f0b3118f63368afe8c1b19b432245f78cda18322fac5f70be917862fb85e08b5f17dc2d7463b8c7a18ea313c63d0c4d185631e86148c7f195431f45f38be6193230fc5f30c3d18d631a864a8c8718d432145e58c6a17922f1c6490bc516de32485b68b7b19bc2de455f8cfa157a33cc67b0abd19ce339855e8cbb19e42af45398cba14e255cc08d15712bd6168817b044e0c1a548c0ad152128ee1a68a3a95732ae401e45d38caa174a56cc22101260cac1244a7782f60a7456c436d802a0db22f8c6350be117b60478af88b8708ac0bd8af50b8629da2e3c29b0b8d170e2e1865f0bd9184e2f98612822b02a408a8100966700b45164287850e1cd2598c3cf1625173608180c28b2717340f34029813200a402440738b2601ca597c0a3165b0efc0404b2b81462ca61e08080964f003c02445bf8b7e015a300c51707ad17e62fc8600964b2a342bb4b238ae22c22569cad3033d2c861a2837c952f2a5c0394b1f844a29da58ec0a31635183e337860e963708c4040458d80e6163433685770082000c57d4b1984b6020258bc00500812c561528320962708cc04045fb8af219bc2fd8356962312441ed4b0f853a171a586c07904cd17e633685f906ad2c2e1278a4314ed2c261d48b07868a0d9a2c8c59100e52c1630b83d68b231644581c57b0081165e2cb807296030d242534a29892a28a257fc58d00e52bf6039858d0cda1754197824e95f729e40e64af9823e171a57bc52d04cd2bd6168830695e715ec2ec4af1804200f2577c119011a087c2e34aed804600fa554c32b049d2a0624a83da8b8f2aa431a85c70396001c0018a80955315fc2d08aa8952f2a5c0e845ef8c9217ba575c52d04c52ba60fc825e8ba318d42e84ae7831a042a2fec65f0bf9182e2f9860a8b7f16fc0394ae5835e07222c7c58f00e528a603983db14521632571c2370a5d2b8604d825e95732ae40cd4adf835a072256ec08500a62b6e01f857b0b0d2b66056810095af11e42294ad58d0617a633a85e895a72a842da4ad189ca155a02fc09b041e017a2b7c56f0c3d2b3e11981d8959b157c33186750ce52b2e17b83368aeb15d43134a6b846629aa564c6830c6719d431945958b2a01ca317c62f0c7a1a22311c6750c452b1e06f828e958b062c159468188fa159a338c6710abd19fe340867f0acd2b0e122833a95830f0c0404a8b8056012a2e6c073151617322e5c66d0b952afe016804a957b06ac25d81d29577197c2e14ab98b6a15ee32f857a8bcf1a042f34ab780fa0c82552c5cd154a092a2c2c66f0b09286e538824a8cb314e42af8a1b0cb12ad62b3855f143619fa33bc6770abd017e018805e953f19bc2e64a97953e170a2dfc58d0cda160a2b8c60b0adf01cc2b885968ad716fc2e3856b0ade15dc3048a968c0b1644039456d80e616342c8856b0ada15dc3028a97952e0102559c07306ce1644558c65f0c092abe2e386350c112ab60d581cc955702b454e4a21805a28822cec08f023e01cc2c685910ad615b42bb859d155300f40008100954f00b40244a9b953601ca552c66f0bad2a8e1de8080953b2a740394aa18cbe167254fc65f0b212a762c98a4102012a6e2ca8a99849a176e2b785da952f00141b3459b8cda166a54ac021011a0464537c03d00e629bc2bb45a98c9216a2549c103003129f653e85be952305e40804a8f8cda16fa2d2c66f0b492a363368600951719bc2c74a8981262a12543c32f0396066c2df866d0b612a160cd8a8380e629bc2d8459f8b3e19242e24a81820200f453fc59b14fb19b42bb4a7b8ade171a53cc5c700e615bc2ca4a778356072a53ac0b902b129ce1248a7180e61754537c66d0b1929b611f8a6b835a0762534c23f14cf06b40ed46538d0e147c2b9c5730ca529962b28a119422154a531c011002e072218dc02f14410c6618d807b063106d60da85408aeb15d43354a61832a126a52fc0df14bb09c41474a5b8a96156252aca550935296606f8a5784e60a3a52ac6230cea18da529c0e7051d196e32d85388c4b199c3124a518a92155a318c6810c61293e31886810cc118ae340862a949b097412a8080949708ec0fb4a498ac61474332c67f0d02193a31cc49907df1994333863887cf0f9c03c83ee948f003400a8362948b06c40d782de944b0d345124a438b7e19b42ea45eb8cda17aa520c6490b3d28fe1b684c50a8128f6139828c94770f141b54a398a5e14dc51bc237146b0f3c0404a33816e1002518c015069603dc1458540945f02c40784a2d813e0122515c601145319b430b4a27846e143a512c3c507110e661a4839894470efc244c34706d91216244807d09092886050804887330e641de8388943f0efc1b54a1d838e070400c4a1b8d0219c250cc1b303ed285e2af85d30caa19e250ac53f0a7606140c382b09427133c5044a118cc2283e340867e941b03040a94a0b87f20fec00c49e183861cca4ebc9e113ae12ec4d14a09836608e40ef4a0788f20fdc2284a05885e1d422a9c5430aa5) (ReplayFast.packedGroup 6 0x23c3334c0d82fa3032604c2c918112ce60458b3895d7028c5754b89804a2e2232dc0950cb51956049865498e30ec45904abd84522af21bbc3a906ed315e0c48c56988706246214c3d804a30f258ac18b16292abe0c78aae88b3062422c4b7f83122dfa50cc239143131be25d8c0a98db0f4c24c4c6b84f20aba30ac6150cad31a611981dc98cf2e3c0e74adb82322b6a632c08f181529f60e88a7d0079318e29f82b295bf00b456f4c2184e60b6a5a6c10f169a050a56cc1fb15b1302e5c78c2097f706940e5495b879e063c24548878356302a414c03501ed049e4438bfb12b5045e45e8833022e20ba090c8bd0242049c4144c618a9a134a26ec76509ba1d8256ec01d15b911660608458942328442b1437786820e341bb4c5f85be0c8262ec4c116d5316e1158297152d1176060845d02b13166094808d0079315e1e38c5588b6122a629c37f09d931460f88212989f08cc0ed4c4d885a10c42198810989700bc0234c4980220daa60ec4bb1839311e1fa8402969300945a44c45893e11342434c4388b6054a620c1c90959014e0438052987f10042a0488782c605744434c3d82c6021c02a4b4982c62d2261dc29d0c990f662b783d8987313fc17e856490570464046882a986f06ac57d4aad844a2ab261ac11d02e6067a415c15f10552c3e30785c095b708ac587483782e6213a416c01d14dd20ae00e8adb00a920962cd81009047208c416882102be20aa411c823104a058441b482382c605744114b8f8016000c5c745fb804617ec01f4c3387e6100a5c1c33f170520c609088309863046c4144c2f9062045c41648bd8252049408f88bc985b159c518ca310d1130ae2a585569853082412f4c27838612b2612c00f03b1308e27584d2970f05d45c345c7823e171a610c56b0399307e0d28c1d845a073260dcb030c353066017804a982f004400b8a0b082d17f62fe8610982b13245334b15847e2c521cec39d18270d241c44a8582ea0ca4542445988b20562608c1b503b1303e193824e981b113c0a54c0b844a074a604c2c30e692ed625484a700722ed2603c1eb09dd114623d84509347017410a492f8066019a439c43d0ab118ae3158424871f0e3c43c838d10e50e3e1c78391126d226e497829b134521f643e829b11353016131833a8cf319e424d4c03941e1592600c4fd0ac92ff628185309723233c0af88548c53178431449578cba15cc28e488f87622e42442c88517fa23540b0888e910b22144ab4bff8bca15fa5d8c29317432ccc19d4677974219da465cbb108052216465816311092ff60ae815f10b92fee0b0889697f308e40d981da97ef08cc5334bf58066018a0dbc1b70a812fce10e859497e30ecc31e4bef8456060c3024bed830e0b5c0a84beb879a0dc25f4c23104122f9e0d781f68cff19fc3304be5871e0e3442f44539592114a5f1c03501e919e631d867897c308ec0404bdf815202b44284bdd807200625edc54d0a812f6610e81a703f6078a5ebc3b9096a0d9a5eac07f00f22f4e59381da97a3145c1274bb9830a02e40884269878a2ee2130c26900ee09825e7c30904f20b625e6c23506412f2e1968bbe9793283c2b14bc7887e15725e2c3d314912f0e565862497830fcc21484048c4b0fcc3124a5587e610a423e8a5508092efe2148bbd88fa1a0424d8b9d8c761a22312c4290d021014312868481f3152c5ce40f381f200340794bbb84760c7a5dcc34d06e52ede019839d176b0d241b14bb389ce12a25d8c6270cf12ebe1f9862308052eb60e18290975709cc1484205942e08125d4c4a9094e00e41a58362974f0d742564ba583e20b7a5d1c63709312e863128404963308ec18e439787a613dc1cb425384a62c625cfc25906752e7627385568673096419c4b9b83e213ba566cacd0aa52e6613982d8972f0f041f280808c7f0ed431e4539801a072225ec4bd0c7e14e2029c19b168e014a5cac03300c12e4e2c2860297230d145c7c367164a010244ec223045e22725c6c025010e2e245c5c1150b36160a5c4c16300a52e1e110832b060d2e16011808f008117c6110832b0b2a17c4183405781120e4401380569707008c1b38b25007d2e060c280b902a12dfe22c8a0c96fb144c25a850096f7014c5a3819c96f3027c5bbc02f00912dd60458027072a015a552c1fb034e2a925b9c09f0099132e265854096e30d3c2a04593844e0b442c94b6f95020d8a5b6c1a515e229f40e54b6b879a0dca5b4c27105192bde0518af696cf0f2c1b94b65875a18f25b1c18b01012d8614d810096bf0a6c58f4317844a06ac30285951576174418b4b5d846e14a41314b5b852e2c7a5acc5790b7a06f25abc30d01012d5611a818f165528d60c78a3496a703c407c80b505192d462828080969f17cc2e44b4d816204425a5c01506d52d260ce8055168f16142d94b45839a002c1b34b43879e2c8a5a0c2a90542150259fc21f096e2cf628a8500946b090c51a459987960dc2068c05301a216642c34b3b85362a42137c26f05a52ce61ca8054966f125c0ce4b35868e0daa582c63d16092c8e121850e862f072c0f38295059e0c5a585c4b106e52bfe19f836695f3090c577c3cd01012a9610e8aa503c52abe121831e95532c7c2cf8a90952b166c5484a87813a0e840314a818696150253fc03d14fe2a42518c63b093119f655d8b1e856b)) (q (ReplayFast.packedGroup 6 0xb7402781eb03de13ac0c885df094e070c3c884cd0aae0a0c3b2879f858a1d223c8c34709ae15242a683128bbf07140e184a509ca130c25f84c100320d4c29f8313055e2b1418e439382b205b20c8c04f041a0b740e281c309d607bc0f584fd02b607e428781db00f201f41e183cf00320f3458c8191094e0d6c024846702b211b41c981130bbe30ac3c884dd89ba1d8a3c8c44119b21dd64258add1171177e14184510e910a0e0e18728832301f40e184a506a611cc29d853f07fa11b415784db02220a0c0c88451856e1ce20c8c19108fa1f243dc8301113506463ba848303210e4e07a816c85071cc43cb87a908fa1e7c45989f913b629241c982fd0f21013e27983c9009e129c1a4847308ce0e220c8c5470f7e1f3c3f387e306020b9427b8ab4809f013c10985290f69013e26d846d09e60f241ba84fd05ba070c0df84a5032232343c0850d098612fc233847108e60e2400a83510a820a0c3d187ad05ba11cc279837508a20c7403a8267042a013c2ef44518a8e0b740e1847309e6119c1c48015037e0d442a0828304d60f9c23881bb06ea177c2f082ad009e0854133807502b205b40628be3026633643f282810efa1f84192845105111e8e27e87a28f5b256c245818d05591e8e3d287a30f5a200e508839788fa1cc20c8c1bf0386136c23684f3079213f416e83970a1e076c27385270a520854238816902d60164014808103222d8c2208cd90276200c08b88050d5906460c8818d055a0c4a0c8c191062604142208cd91006178414088050fc20bec3a34805858e3372401c7310f3a11f4508461588f61fe21cbc46d09fa141c11b8215009e268c26d84f306ea1d7c3b183970eb1177e2ef85e10c2a0b143be83970ed918563aa83970e95178665187508bbf070c39889e10e560e5e1e984f70c2a0e5a2c9c1ab0b2511462ef85e10c62157c27b8807100a114440147cd8f9e1f3452787ca8fcb0b1465287550e821d2c21582e509ee2b323dac217042601643d9c23704cd0c4e5e28c9885bb119c23987e503e213bc27983c9071231d41a48351095a129c0e1831305ba139c64c47ad8f5a1ed466987b285bb07c427784f3079211cc1c483510692129c18984ad038631d43f282dd191a32621fac2fd07e90b762878b2300ee205c16e4c9999c21cd263ac7e503e213bc27983c907120d241a884ad094e070c5e2831383e209e464c8bdb05b20c4c59180810a52016410a4bc599be31d25abc2fd14c9205e0a68169010208dc10a4815902a201440b847d09ee2f123f2c1f109e613bc1e487e516ae0b740a6808104a20cca5abc30b16ad1f9602c825704291b0636087da8d8f1b1c3f24d0988563422360c42d0d81342621986c29a0f1fd421686d48d8f10b43634d0585e21e2a3cec79d18121ae2681c07700ea0c7a600c53d0ab10dbe1a3836e9587198c3418c010aa5147e561851e88a7120c1fb84530ac5340603c848e87c310fc2ac43dd87c20f740404c038a36286a317c62f084918ae315866095930b5c19b43f588f60fd456485668c9f300c3274ba388622e8a666cccd05860adc34e4cff802e100267ecb7106e5339667284a699f710c43654cf9885a1b3a67bc079091933d603e83e8996318dc3418cb099e7059c1474cf186522ad2677c0e9038e0a42676c4430ab932c623e8cb099d711f464447f387a61fca5ddc2df17760b6a674c2470a3d339e031809b0675339601c81c895af003c00b836287eb0fd456b4ce386b212b221bc4370da931d639282bf0e4d10de21b87fc8f4b1e9463a87a099c31cfc15b875699bf0b1415d87368243048408b4cdd858a1a7a465c3f31195336666c8429085e1fd266dccd9085210bc626cc4d0db533663f8842b0ff9335e08582ac8f3f0f4c3cf4cd58f060bb43cb46b388621aca669c3d3174509fe13f82da99a310cc367428192fe276424a89dc84ff09fc1408018999f08ac5b64ccd8d3e0ae439b4ccb887a15725d1c4791746281a664c4e50ab528c623e842f1462158a663cacb0ac933161848c6a8c2b185428e44d589ae1354661c3cd06d5298623e8a6099830c2419b4bc98ce213fc23e8bc8959b150c566478189c6129a31cc6390aa51bee3c086ef05da1bea65fc2eb05e60bc43794cb18ac632c424c487d80a221f265ec42310d132ee0078ace997311f42b14ae395c614da65bc54d0565232e2a288ca996b293419d4cb3832e064c35b4cb187a213f42974caf8062019a656c3510a81310600b80111881300626d8c010a5d1e0617a82ef0f0132ae13c830905b50816028820498830d246204ca986c612b2653c03100c13296162874c99470b143bc4ca189c612a2640c3bd1901327e13c8bda993b0b542a04c9b88fa19e264cc279062a0b6264bc48315690fbe24d83ef0aa52e8e3198ba2992b005400880f49927189c2014c918562323e0c280b902a5323627284a6991713945284c8989fe158a643c30d066911461fa8450949f0fd42288435149e154a642c0b10565320e04b8b0499030f242994b4d969a050263fc2570431189e313866b0aa531f61af8c7b838a12b263cc4ff0ac9235602481388d1f066434748d391a60c9c46a4c77816603da63ac4350f552dee0438b7a98e70634088459382f6164a5a4c0871691303e1108c0e97a3025c5e84b7d87722df22f6c21f0bd919b6048866c8ccf) (q (ReplayFast.packedGroup 6 0x272c11a825f00f2340c4dc8a5f0a71272e185846708e6268c4d8823104be01e44dc8a5915c926e600880390712129c29484ec93632e6440449a3895a12a429484ed09de0d241188389130301e412f430b88e20c2a4bac027167123563e5880b100d06c60d88ce49017141464084ec86172e7c1858473101622cc19d48b98ffa18943fa48b397d21f2c27785291769226e0c381588a732b944044503802614e2185cb9f08e6202c44d8273061613b42818a5702ce0cec6558529175215d2185ca5701b20cdc19d830b061a097450e83830101226e23984671016018c4048ae5006a2b240b6484b86920062405c0631006202c51e8392902f0d24256439388e6119c3db84ad0692291c654838901d20e4a405c47308ce018c40183370676205c40587b78f6e13b240bc47308ce202425684a905ae14a4276816d188200dc654439380fa0e4a3dbc7b7102b003c00b8ca8901731044048ca90712003c03f81f6901313bc2798505100f31041c4480384b20862031c063100611cc5cf833b01362fd4256480380c600c42398b9f19cd09be172826e8fcf0d441c447e5831602f4088406388e2018a3eec53f051d05a615982af0316042a031c06302d209cc0b5828e8fb713b41ba87fd0d021a0c3198a070ff11f163308a0f0ace1da63ee82c90db90ade27d876882d3018c15b82dd095a00c40e481691489018e23680628f1701d4680473b83f61e2a031c73b0f8a0adc25680310f96119c23980628f9b08fc0ed4727900a1c9a031c06300f20e223e5c4ed09e606bc3db473b88ce1cea21ac2bf08691ef642489b11396199c4d2473b802e1f1400882b7095a072425384db0f96018c03b807500f2026c3dd81f7091613bc27984fd06ea05ac52e8cd906031cec3f087cd1422299418087bc8e770b4c39d87778eee11ec3fe473b96ae1cea3e5c01706fe1f6a3dfc7d505f627723dec7bd08f61efa1fbc3f707e6202a3e2c2b7095a1b1e106804e856f11c415b87e70f9609cc3f286c68f871d6c312875e886b1f0c3e284350f8d1f96252816b05211f2e15b846d0fce2edc01980290e7a136c0b4880305b6110417b87e519b217843e58724900709e418947ad8a6e1eb429847e785ba0ada3f2c16b02851f7623e87508d8f1b1c3ee47b9943a1ed43dc47e38a9a1e763d5854085070a0c3ce47dd8a6e2b8c57047db8f6e13b23e9c47d05a51f462178cd08f9f154c33186231866329439647cb8aa6198450786808f930acc3e0c0bd0a811eee03b807506391ee606c828e8f6f13cc28381f68e7b13cc57284a8856f1cf415b47b584ea09dc00c47ab84f61eaa363c033150d0ade15b84ed09e6141c23981f7002e00cc363404f809e13ba3d6c3c307d11eae13e80188f4b0f041f447a38482076a3cec7d106021f023c8c47d0f2110de21b8c4c8bc3178439842b780ba0adc276873d88e22eda363c47106c50ade23380d283d7342436340d381a611b4282804f05ba07ac5d984e703862fa429b83e900ea2c642458c2b0e920b4c39d82b7072d1cee39d847b0e7907ae23880d308da141402784fd05ba07ac25384a903860834220879317d2291c1aa853707d201d40ac816d0f2e18843f047978bbe1d22310c0c50ee6101c3108a0f0f3615922efc2c50e5107ae069804f03c20b7426d852908da1e742ef8219038607ac3c9c14f0f4a17a6162876483d713f40f587e109fa28443cb847d0bc107ae0f587d505f60b8c2b286830bd209bc3d541eb94ca0bec0f58a108bbf11b426d820d005205ac14984fd19b2050c39287930bbd04ee082813a8f3b11b4220479394222994162847d05f61e4a360c53f055d07ae24187d2829f1f843ed84350fb9034e02781eb05ba034c254814f09ca143c03c807d079e099c58c846d0d810a06140879b864e0ca44b947918906202236ec47d09061b7239fc42919f51b06360847d0ebd1b063a482d385a60c9c197898085a726e41948974829f034c23984ad05a6053a2bac54f0a810b4e2388a46829f0b4c06984a909b612b41aa84fd05ba053c062831301be03ac2ba86be85a7119c02780d3095211cc25681ef0d820b4a392c75718121ab234dcc090d351b0613e800d09d2291c5058bda8d7f1d5c39f82bd0d5915d636f86c114ca154c2ba86be8dbf0b2434ec2bf0d391afe20387cb06021eea169c0d3095a053c01b84a9009e07bc27484bf0986142c26d84fd05ba00641ac835b150209c407a846d03d605ac10c826700ea2c6424582ad0266336439287e1102a120c4cd832913b90a0e17e82fb0f6d053e06984a9009e07bc25684e9097e136c0f084fd05ba0a0c02e805b0052053c52e846d00320d6c540826b0bbe30242208cd902861c9436f86bf0f3a11f417282d28e4b1f9440145df8f2e1e7c3f042d385f60b4c56a8568850707ac10c826700ea05b40c8c46702b1053e06982930625034e02781ef03d60b740e1820d03220a0c64582dd009e07ac0f781c3041a0644141850f03b601f458c83f5029e034c66687250e4e0af434d43f58a96177a0a7c04f041a05b402781eb0a1e01e40c8846d038a13f40a2814f017211c41fa88d519990a0e18982830a1e076c03e8b19055a02c405c816c816b02d405b854087eb070c3c887250e5a1cbc1fa87308f23114c3cd45df84fa0aba141c27d17b6030405b816c8323013c0e281ef0032) (ReplayFast.packedGroup 6 0x17cc2e88501096212ec42b84a510aa2f645becbf910b119065be86410f712ad61b38a11998a1822320c5170446025c5be824b05da12d41d588190c82186c323860507b60bfe508847f05fe2ad2320c517096a190426f4b7d844617543068b7c962f18242bf8b1717ad331632184de997f093c1978852994b0c6c42f4ca3893e123264cc5130a2a219442d8235165d306e25f854091f70c6c256483984d213ca418c28d14ba00d4078474585f61d121c8c3911072047c4884391825e20c21c6c38d11f60e44432438d872a0e3443149558122306c4aa4c8d879a1efc267801706e532061d5849707b531fe0088372985f02a454e4b91877618f24edc03701ed25561c689da827704ec21a48bd97f22fdc10b44538776197a0ccc453117a06640ca86e4917b1d440c986ea88a71aa434f81970d19051e0a38452824722f40918c2e88ab10fc242439b8736115459c449d87a61272464c3f308561012093c1271191254629e84d2919f22340b08954918f2e444634889911225440b088ce911705844454c7588c21232637c15f03393196558836698a30d8463d4c4d83e2314410b8c3d81360182618c1bf174d30465fc84ee98130bd43224bfd89b228ec2764bf5892a05dc0cf4be3977233145c043a187422e52381c70d01961c0a538c09714e12f4626c8bd1053e15025e8c23f18212f1605a80189733070c2544af3879e0f1c2764971812202344b8462f95e62bc22b3c62f0acd2e2e1f9868108fa10a431745fd88c211b40a9437986820de42fe83569107058c0ae88828d8314ec3604b89835a0a9411f81d896af0ee46374b47877e0dc2419c83310ad234605088cd943e004402448c990ce23340af88dc906723240af88d08ceb217c42b88610772069419f86748343021c0b18c3d168e0682096c11b025204b441941b7836e07da59cc3c718252cde0d984c303b52bce5798248965301d403e83ea8247048c45e8c30961b0a941994ae3875e0ee44554a71844629c43dc4ae1813e0cea56ec4bb15f52b4e0b98ad295ab05cc08d8ad395a60402539c21d03f629ca564c21d049d2b1623e86b69587025459b4a87836608e40ec4a59813e08cc1334539817214e2527c271006a0a3a524c57106ce002c57d4a45846e2c345134a1189f214024fcc3bb075e12624f0c0b10219077612081dc93bb062c08749db87520f5a4e5c7b500320354147462787e610ac313840481d703ac52e49b986220cca28fc6870ae6147a4d1c039109509fe13f80b90031260610f8c648c03025c300497f8392295c52548d58142063c59448178172310a404cb8b1879201e042801d14fd20161dc81a50ce91f861ba84ec8fb7033420347c584b214c23dfc4cf0f451ee61118bd08bdb0a6c2f646fb997e1bea3dbc08717111eb62a583e08be305d42f84673843e19ca33ac4bb0cea30723cdc5c50afa00f400181cc8f27095c12880808ed300dc52380f08e4f070c10c4725806e0d8a13bc277051d0cc6176824706611a6e0cb849a8cff19fc2a946218d4a0b1c396405980b231fa30ac4ef14321362245c103056511de29d853d018510de1ad84a686331e6c4db832f12fd0536012817500a5018e2668540809f11cc031814d009e070c10c84a9052614a4075831909d90c2e2a68a0b0f39013e238804e82cf076c15640d3837e12a2027c473009e11dc185814d00c60854233846d0e92034c2f0880b0a66059c58c848b0fa5013e23b830b029a119c2368749086e17843c9804f176a2fa426d84ad06aa304c03e83c716321f3c220847d0f7d11de16e814c81eb00dc07a443781a613b221ac7250e4e201434d43e9838e1ee21c9c27117b50c662568037102e32a2180c07f13010b7e118823709dd0a065f484ee83e72ed4276414f846207da0a6c14f03e607040a687db061611b4239847100c6202c3e58bb509b60a0466c84fd08ce0dd4236847105be0c0452f848508961b543f087fd0c2a06644cd430186ea11b4238846706321afc18080df18ae05b216fc46d08e2119c5088a6508ee0bdc1808a5f0ed10a0629984ef07d201dc0fb41f3829e053423880630725059e03a8cf4829f05343ed847308ce2354238814d0fb611cc233880b100e1eda0a6c7db061611b4239847108ce018c405814d04e633bc52b8ac7009603140b382db05be0bdc0a7831503e60f4466c828109b614c425384fd06aa15944ed8682850333643e287e10ffa1a04344863b093212740cc86dc83e7202c0528be0829f0bdc68187ad07d2136c29984fd03e6053c21a843683e7299435f414d8fb6202c239846700c6202440381f309da1cf4293814d08da11c4185879308e611c423684ad06aa119c3ed880b100e13b439e85271012121426d84fd0616018c3a485e105020bdc16b8a6502da1104310428188820a0229cc1850215053629c89a3006a05340b6473d89521cf44d8c039094d268e29c802d014a020245cc4e317f922ce215875a8fb711cc3ed847111660c2c239846713451f6e185846d08e611c423389a3139626c417b823504be01e468180a3137209e429c8a57018a059c16f87db09da14a4253835519b222e456189db8c46101c3ad47db88e20c2c2398bb509d6136c236847119b2119c3ed87c58f8a154a4d8c30b08ce11cc4d189b10462097c03c89b915ca09cc6798c2093970c2c23384731346)))) (q (q (ReplayFast.packedGroup 6 0x184443183670c0e2904080845d08462f7c52c825f10d206241e3825282cb3294432885302e6046c1d580951a9e215c14c832906ca02bc3038165154234ac42c81b300e608bc43687a3099a12c42618c23160e218a0b2c85302e604042118bdf10d201cc0c48221045e216c436809f166102be42980950756046c0b98819148216dc2f181011522066c16584230842029c00480af17be056c17988691886059443185ad0b5e1844324855f10d612cc28c8ab49a9f0a640d2822b14f2072a652cca503760d542564d4d8532213a6a5caa710a9320e5fd885495f309a44314aaf86e60d1c42f4a1b897212dc4308af910d9047603f807b0ac221a42468491093e214c433832b023a067a04bc23310b60904436821b012e0ebc28b8cf28cbf2a9c41045dd8a2e320a125c17302ea089e42782a510b9069e2678861098621ac041807900ea01dc0d38821014234cc432885310b60eac28d821d03f6286c12585dd0c3e256c6408866834f069c0418021008215dc2bc82270b7a216c0fd81bc844f028c432822707560ebc43084cf10d9089e42980a310ca020c03c80750b362a3401084b11a9621843258ccd001215f42db865f00da089c114885d10da13345dc884f0232108c0808869052a2abc24683230922067a5dcc2a502221f0605d87c08cbf197c31e884f02e205d4428885d054a2ee26a5c0a310ca008466684b10aee15fc54786431a86215c26784c910da21ac28984de9a87069c11281cc9623028c4328d470106027c41088531a86215c03b8b1110c235266a481da9623214c04f8821023205cc0518865010601e403a842315e221a42bb85810af618f430f8d2b045221744368b430a222c442464d49802e01e41b94d4787520eac6a2c86304d221826a1c173044a171a6a0c113023234fe084884e9a7b108c68a4a29875a28a269dc18f18eb31d42474d398b8e215a69bc4c917aa0dca69ac4b10972143c294886a9a67027c040481788da205a698c083008900ee01d81391946044c04180790bee2cd44308345164917de051886510a6020c03c807510be2f9457685770b0217dc30f837707aa11342488495090e21a2697c175044218f2592c367164a011257ac2a510ba09046518103020a044c14a83c90102020c4298af51a5b13ac42c4af5865205d41138073150a17bc0ad8af5060e214416781509a57089c3024ca38ce6050c339882100d601c41d38113052a328c43283ab07520ebc430886310da2cd4134885f0962133c57688570aee2a3c0e84ca38ce620840358071074e04140898a7d10c20edc651886894fb0a5459a8b4706d6217c258854d16e2008c1518a7d10ad19ce09a8672963b087c112885b163a2162694c3c3194519ce69488650ce6217415082a91a5621841dc8d03048621b2695cb71143d34a61d583a91a4f2184466ca3b10c519ce33980a1028519ce0a1885302060414089829500de0e9c19488cd10c20ec41db83b910c621a44368081048208f411b885710b2216c0d586730b86056c621885097bb2a045ee4d1d95e200f442a801b035a008c00c8a8110bd256e0b7817302e2213c42881350172042a308c095068a0ea4693885b166e3474308861b0c0a05d40bb817302e22174434884f10a202e44ad8c8115cf219c09a8ae692b70ea428b886d06fa1134647846d12b5349e1e883751a4b2de41d28be50eb134761d4834515620d9c2588095166e34944348177092a18f430b865b1a3a144428b807700f2143c4364d25966e0ea41a28ab106ce12c455d8d2502ea05cc0b8885d109e21445dc8295054a215c25d8bfb03962c7c4368855034621645a18a35005a25fc16b8b9f0f75349659b83a9012a18f42ea8245068a2ac41b384b1065e29c43a4824f10da0ccc2888b42966f086c10e821f0446216442b8b3710d9348e10f83ab012e01e41e783c910d2218c4298177092a18f430b8d1c9a43044c68fc32f033d34761d583d517ca108c20c8c4b1a37213c09a88669a33216c04b82230a2e2fe412581fb10b111fe23f83da9a2f00844474d158222213a689cb2700f2005c1b54d11946a32f2681c3b71a0621a2666c0910081183604b851b07b511fe3258b09199a218c23f860d10d130966128048942312d45088bd6997732ec024445d852a0c44184885308ba05cc08d8bdf0201343e08d885286830d045bb885e8017165c57d861300160df2323cc3710b2191c4108323065e216c11a809f152e2bec14d81a5109e21545b182090601191e31e8afb0aee000c62c42ff8a2e025c11684bb077220645248d0f0bb2186c32387b904960f6c17682fe9a1f12ec1dc8ab115760d9c686c00b1839342e04b822d16ad33d6049817719e934260508a349a070eac46a886499f7024c429445788ae216467d8aac88af063c16b885302e6213c22b8a749a030b240224cf58a2a12dc67a4cfb8b9217cc2804cf5843e33ce2ca86350a0133be4348ce782ee214a670c8650962087c2c683ab19bf28ec4304b39875216322f6c5ed109d18361d58cdf0c8e1834558861706ce1804005833f07162ce442f4cdf8446145c1d5850099bb21445a7c17110a52ce6320886b0446145c1d58b3908b62144252817b02f2215442e884f19ba215c25d8501169e073266ec517012e0a945528cd1950e2162666c33f10be190443582230a2e025c1d585970b2a) (q (ReplayFast.packedGroup 6 0x21941d5810710ae05bc4298095084621a40c7818910ba2f7c115829d153a044c08c8a111041167e3cd882100ea2a9c2548853020e215c50d885b043e024c2cf4a1b80fa01d429683ed08d62ca22cfc79b1042288442a8853020e215c2cf811b109e062c0c68aa910ba21a455d8a9117dd167e2cf88691522286a2cfc59f031a213a2cfc18910a2063c42e810710ae0a7453b859f16492a461db8a9110c12c9608388570f3620845108c8294371e6c4108a2110aa05bc0398595148229ec5548a1b109d2aa608388570316217414b8bfa94371e6c4108a2110aa041c42b816f14362f7c0c38d4f10b9286e083885702de2d823cdc10710ae1e6c42e818b030e2c1c42788511436290459d4a1b955221ac3cd885d031e21a45838853011a286c4308a9102de15f45788855164a01ca548c3bb076621b45488862964b041c42b807b044a087c5924a1b8f36286a59fc423109d1e6e554886b020e215c0b7807d00ea08ac5be884f031a21a4429808d167e1e6c42d852d06522e442d8819f09220fb25c8c16f17e218f443183bb076e21b44308a91869a31723cdcb3f16fa213c429808d031a21a4554886b02de01f403a832b0f36067c24883ed020e215c115816f0a22149c32a886d172217523cdcb3f16fa213c429808d031a21a40838857045605bc2d885b70c7a1e6c1db84b1152221825bec10710ae08ac0b78853011a171a592c85910b608245754aa995522b6e046885295532b6c083885702de2aa443084b9149208ac50dca1b10b92aa659f8aa8960f062c5be4aa9955221a456d807d160e2bb43f24b07820e215c2bb857b0b362fbc42e818b030e213c59d885095f311a45da4adb80d62aa443483b715b62182554c10710ae05bc0c6818f109e2aa442e4adb8766233256cc4eb10c52aa656d885295230ecc57c4a1b8316063c65e884e8c5f088c55441a7811e0c9c110862f060e07e40fd8859059e2862083c1a7020e20845488105142301d4026410790a604a40838853011a00f42be85b7034e214c0c68869031621740b7832908fa067a083c1a700f60084011885510be06b40ed81d90a9a0a8c0838bdc834f069c5fa884e8b4313240ed4453823e20820d3c853109e2084046811908a621b42d081ad0366215442c8021007a15fc2ed81a710ba286c56c8b2488a7208408c808d02de2c9c2298c250002008454e8855044608a4583885b14222162612cb3f02de02342298a7f14de2144117818710b92fd603a8bd310c2108c434818f10ba05946a54bd380fa01d46248048952301d403d8c248bcb21945108ca510a9168603d81db09861efc43084fd0d4221ac03d81d9052a05bc082884f084621a40c7818910ba21444298a9114361684550832d0bb617942da885b01260cbc32a82cd1a42146c5184b2590d62c9442d4b7d823e213a59fc12910a52c9e1dc83b51a4d114e14a807500f6076454381ad10b221541148b3108a62c9c4104b3185322172592c07509862d745fc8216960f286c4358821011a01ec60a8a6710c212c4261886d07722e0c52cc4a510bd286e42e8299143621b4410808d14b221540108a7f10a206244348423191a218252cca1b10da20840468a5910c2108c02288690aee06242cd82b510a11aee410885d0656088404686bb10aa008431781fb10b2284c5048861096213ac4478862943720840468a1b10a2062442e8ab58ac221a252cc1ad0f7d28d610482629437217450d8a5910c20ee451a4a5990ba286c51a83b514b2218a554c515049d29661a6807d06d51aee07d885d14d6216c199813906560a6435d4a35815a05bc14c8a9c943701f426d8229045e088c42c885d10b6062c0c7884f10d228442118861166a12aa508ca6b062a2fa23f2cb3510bd19660408be1043608fc11a885910ae216c0d58a1b039a17242f98b3e890308b41d383cb077e0f14434886510c6024459c848107b5114e0c7885308a621a20d3c1b310b206b442a8659099e069c68888608cb306cc42c81ad10aa005c5b58861084610744348867146a063c5888d290149191e0d98859035a215400b822910da16b451a8869084621842d7c4cf16d516b6114886d043a216c0d38b1089bf137c25881dc8abf062c08844df80d2137c42d8a6b1a2e215226fc34500e20d9c305858100d2087402288591412133408f884f162a1f9464e44b38966217426f885900e201a410d84db01462c4c59783c3077a21844368863096a0d141968821150e1466152884f023e2c92259c221045e12ca26fc21d045212ce42d886d01460f0c589441f8972319a196c09f009200b401784aa83530084666857f0c8606a44368513096a137a0d4c021199a160430f8577151a0f241e7886310d22c2420f84b30352099632d8852835301e40108ccd0afa16dc2bc85bd04662064288851910a61174191832d04ca19640fc81a903791176048812917e910861518541150202f45058400839f217c19f8a10815f059442e83ab015e215c11f84b117a612c4057885710a602540b9809f10b60cbc5398b7c815f214c08d81cf097612e4436886b0c22218c210809f10b6087c1978bfb015e1712210c3c9048602040c38851155234b20e7c1a510a602540b981cf0b8a02bc323832f084608b442d886910da027c51a4253854e0a7c2a08b7910be0cfc14a823f1a06027c429811b02e6) (ReplayFast.packedGroup 6 0x16946068b068997041c05c80bb017a002c42e8bd310c612c42658bdf10c12f4e2758bd30a812f7e08385930102020c2d78857017221442d583b1169f2d3c5244bd38552317a2c9c5930f831f04590cadb10411f063cd85e48b2702e44288b4f074e16bc42b80b910a216ac2ca86050b2e29ec558861302f621b42c983c510c212ec68683a706cd164e05c88510b560e9c2cb861309da05ee1d383cd079e0f2443088690b26218a005c0b910a216ac0bd87c116c2002c1d383cd079e0f242cb886110d2218c3098593889e2c82005c7c116c202e4428817b0b5e215c05e80bb0b56041c2c984b1099621845e9885918ea13ac4348863076e113c0054bd38b5606ac1688aad172317045b3ca9f03cd164e08380810f822d8405c88510b5e215c00a8b671722164c4314b91802a1f045c88b6b10c22d8405c88510b5605ec083808116ce165c3098345020e0df4226848e97231f045b080b910a216ac0bd85af10ae0054083808116ce165c309886917a6218c227837d068a2e425e9c8510b2713ac2c9885896cf2d9c43483b717232dac4304b67820e2dac43083ab10ca143c1f2848c96c3041c041879b01020f0c43247c1820e21b43e080830f36020443283c115691f0643687c1156a16bc42b80b910a205ec5b0801516ce2df643084bb18b52d861dc83b51a891f0643680b9002a041c3e0854d021e287c436885102f616ac03985a90b6e15844348af3022605ec0538107091e123422684910296214c17d819e9677005450fc3af0772219450f88608b5f02f405d85af05561502268c4d10a8116be00981d88b57086c00985ab0b5e0762594cd0f02012c0e43280a110a6208408c80448b5f2c0c43685af10c216ac083827d1652142c03180bd07fe213c2478cbc965316ac10d8b258026076a581c5ab0436004c0ec822310b608bc42e84fd0b5e21842d5807100da01a410d80a700260a5415282a7109e076c25884d316062084402825310c92c0e08f8b830202217c52084a50afa2bc442a45af8b5e218c1e28b4a8b5f16ac1ba8015160616bc4364b0389fa13b22d5c8570456217458185ab160f34ec43445ab90ae089442c822d10da13ac431822b10ba2c1c16b8851059e01c40538015089e30342d5861306fa0d146618860960f215c10f885b020e086c581822b10ba020411288590026292c12b8b189607215c57e886504562174116886d00d2086c0538107079e21a45818321063a0a5413e8853064612543e482a915aa213a581c22d10da0f2443183cd10c20d141e78869044a2164115885d00e2029c16782d710a2113c60685ab0c260df257ec22d10da041c1e18b1c958306cc00b8373078a13d2514c1771451120625b822d039a172430f848083a7004c0838d15075e1e6c2588aa903a6215c0d984c910b221ac114851319e5074e554822d075e1e6c0d1860515760a6c0e94aa982e6214a550c3af07722194325cb2f10c100260bf857b0f3634ac42c8577151a002431e822b10ae2fe425884cf0c96218201fc79b007d00160bf879b000a0004010810110aa168c5508bf70c1612c43258861099e2a0e4368a37875e08bc3024a2d8f360a5c58f8abb1a56256e0ba885291f70f34083889b846e34ca33ac8610cea21a420c84231a3519d642b8861034a307455d83b9045a214c1a788650f3619d4433895b0c0919d63cd885710c2069460e85c90c3e214c33a8c810a2e2de442d4805944223ea39dc237158119b6695885882570234095803e8c07339c3cd83b9045218f42bb86030cda12ec42b8bf7100919b611483b90f3615b2301c79b0b2e182c31e8577020e12c43258423000a213c01f81130216043c13e80bd17b51636191879b10a605dc541845c83cb08cc13181f909fa0d941e3858d10c62c243018a9f0c1e1cec263889b10b208a4638866d03ca0b3c182814910ba214422cc45917a1226e1e388631612182c2c0879b0412201642a802100811cee5fc81db0b3f21640d181e38452078a2c6c79b020e12c41bb88210b1a215c1198bf717f202040ed826310aa21641e781a303f20084436822903c62c0c2e7458d820e12ec51b886c86ef041c429861110c60f1c5898d3310ae08dc25d886c869f02841e0818910c2041c5108855069e216c5bc885f01022c4c19f823710ae2014436434f86360914510885501420f040c48853020e0204197834f10da19d411f83330e910d3e429832f048a2154684823d06662164108873a81270044516885b166e214c049834d10c60d1c42f834f002a041c432838d07521634433849707aa186430b860f0c7a34bc1bb817302e22174226884f10a216640888c9f1135163659b8853012616644ad84c110da145c57e418983120d341a3885f11a20e941c68758831b03ec09e418987960daa0b7c1070436088c699885a820f167c43281070752218c0c48cde820f041c410818917a62182083c59f10ca1e6c0c6810710ae05bc2c6822b10ba062c0c38b07109e214453bc0450aee166c59d4a1b94b221523cdc09510a50636258818910c201f41b84189820e215c0c4884f03162174115859f10ca214c04a879b10420eac60584bb10da167c4328189109e214c04a816f020e215c0c5885d045606344348a290a2201f403d8a118962143a3cdc189109e1e6c09a8a108f370624427818d10d2106443341898b3e))) (q (ReplayFast.packedGroup 6 0x1bc0398857012e217419580a7052a02e4248849f15a6067c43380010b6a15ec09540b9874e041c24640a79042046435d409790a620840398857074e041c023848d020e127c5cb88671686133c20e886080e701ac03780710b8d011e120824310ae30ec42e400b820e0054005884f008e21840398851012e0e9c1dc83b707620eac436886910c6219422d838918ae214c1ee8241046e090c42b885b10ba0d3c61d8820812f02e442b809710d2011c430800b109e041c20e8867023a1e6c67d80a710ca216c03f849f0b4e08dc118848710da216425d8887161e030a08ec00b109e2aa4005884f0172215c14d800b023a213a05cc0b9012e21a42d5823310b633ec005884f047e21740bf85970c26030c03f8107091d030e0398851008e2184226845b18e2218a05cc07310a2030400a800d002607643f181da814f041c041879b01020f0443240978016213c023842310c101ce053809710da01cc42b800b109e05e42d58107046e2d8405c8d330b8e208205cc09710da002c427804710c20f3c65e40a78016213c03988570536216c053885d012e21b4005884f008e21842118869079e34ea053c0a719f6025c436807310ae002c4278179008e21842d581070172163c15a860f08462164434817b010213ac431834506fa11343c540b9808e2184005884f020e0e9c1d5808110ca02844108c3b10a5029e67d809710da01cc42b800b109e05e402388610b56029c083807f048608f442e8859053a0b4405c82b502960edc226848f10d1025e03988570016213c0bc804710c216ac25d83b9012e0a6442d8cfb01860a7411d885c8533025c03f804710c201cc42b800b109e05e40538107046208d442c885d05a20a74211841d157a030c43488670b821e6c2d28865188a052a04bc0970016213c03988570536030a0a2cb0910c5030e02388610772002c42781790b5601cc42b84bb152d01ce0098073018633ec627885a8187051403980c30016213c1708239047e08cc42c885d10b60a6415a42e180e62c92061c04710c2002c0098107074e0ee41db886d10d209040ef808104fa030c1ff878a80e7051402388610016004c0838073047e025c0ec829504fa030c1ff82e1074e0edc040878b10d10b86005884f02f204762d580a71a1e2a7204bc04710c2002c427810701061e6c0408865078232f2039c00b028a11dc009807319f6025a039c00b028a11dc0098073012f216c567827d056101ce005884f09622174039886b098621b42c9804710c20ee40bc85ab0c7a16c404b841d10ce108c4348013056a216408e82cf03ee07e4579804710c20ee4005884f02f216ac08382fb1536145c246849f10c90ad6168811d8be2214a04bc1790466025c42d811d10c901ce42e8145008e2184005884f020e136c170824116c201cc1d383ab0102219458180a30142214c2bb885b1042166c15a8119052a1aea039c00b008e051426d82e104822d8442781790b56029c0398a410b262ca2170c47709a502fe1df8864808f011c005884f017e114a11dc2350476216c42c8cfb186d02fe17084d1008e0a54005884f0026133c2648acf150e0764436886b10b6216411f851519f621740bf80bf17e60be42ed8ac88b5321745f088588b4f002c42781070b4d134600a84d106e5169e5aa80a310ba2c4c14e885689a3011c14a800b109e004c03f81df08a70a6c42b404796960f2c434800b109e0e9c0c083bf10ca1e6c05385ab153a044c03c800d008e114a1b6c0410006072a05fc00b109e16ac0538013020e05fc05f885b09a2215c119836d1a66208442981190b262a74550886d099e076a2c9c00b1a9913461b6800b109e0a740d585ab002a169c2e781e6817f002c4278015017e215c14e836d0b5102fe05f836d87960f34434856110d902fe2c98851017e0304268836c8b4f2aec58588868b27029c005884f02fe164c0a5844f0b4e215c14e80150b530dcc25888870b8a17bc5c38852889f0f2c1e28869089e218a2d3c5ab0016213c0bf81e10b522fcc31a80150b4e21b41b684b109922cf443545a9802a0e9c27785a7899e0dca2c9c00b109e05fc2d585a905c201ca190c24109dd0b861d38b4a8173169c55d81ab053a072a005c00b05c221b412088570486217411e885916b6002c170886d0482215c05c88510486217411e885905a206ac2d58b9085c3002c170885b046a08c4119885d10b2215c19085c10b2612c414b88868b270c842e0800b05c2216c1198857046a217411888590b26218414b8abc8b27002c03f836c864302e4428800b05c2216c11a885d04622164168823310ae06ac2d58b6685c302e4428800b0642215c11f885d0472216416880bb05c2091419383330e81132e0118aae8643005450f8cfb0996002c05e80bb0b5600542ca8a7b06422174265800b00fe00541b58b7c864301fc03b823b10b206ac60e832110c1132e05c8cdc8643041c32c8a3f10d5002e429832110da2cec05c885102e2164c2658861002a2c2c2d581070b26020404185950c6a132c430832110da002c42e80bd017600542808541193221ac262837289970c8443681070b26020404185af10ae02e442885ab09760ee45a74321817a02ec2a085930996143c2888107017202ec05e800b10ba2f4c4318081010621442d580a705520c8418f82cf0646293442d824f0bae) (q (ReplayFast.packedGroup 6 0x2184049886b0106027c050885b10ca08740fd83ab1805030e049886b018612d443084b710ae12c40b280771a910596049886b018612c425a8861096e215c0acc04917aa31fa061c5e501862184049886b0c82216c04f851316ee073a061c0c302b2216c03c809316662ddc255415981860f144318853079621a40bb83bf10ca1254049886b0a261e6c1d3807904460f645bb8be48187041c061885702b2216c04f8b1282b3030c42b8d1310a60594434815910ba05d4195834f10ca0ebc538886482b3214c11f88d503b2219412583af02b105964298107077605dc2b0885d047e0204050886502b30cbc53840c382b221a406183bb012621ac429810719ea216c11a8d3282b3024c435816f10a6041c0ac806f02ea05c442e88511932115a0acc09310d605bc0ac885b19f614540b2800b0bb2175455d863f039a307c43181a310aa0d34016801882b305bc083809f163634cc42c823510ba0a5c55685c50bde1704307809f02b22ab42e08a9f03560bec0f341598016041c2e1830710a20b3c0ac844d08b6218c1da834106f9059667d8cbe815f087c1d584b90c1a186c5588abb1689024e40288650f36214c0b2884f02e602bc42d8b37031221b414d88610982317413480110126218c025886917e212542d88d208537214c0b2884f02361a84057885b166e0594427885302e62014432879b075618f42d8842310d20624436861110c60f240838d21092212320c4c0af10b60594427818910c20a6c20e88668537201417f88648313201443280af10b6214c0b2884f02e6046c197818910d212541bb85b90bb61ee2057c853100a21943cd8165109e05cc04f845310da0ebc5998049009a2154008813d015e218469b8857053608b453c8bfa815f20144328365015e19d2229c80510ca214c08388fb04362184308886286ef33ec68f421b8792226a0b2c00b020e042c09a886707da2184229800b020e0444085847710ca0fb443088530c22218c24f816510b62de442f809f0f3619cc1bb83c704a634cc10d8570893f214c083817702e221a442883c7102e315223bc3ed10c204d4433834f08a7106443443ed94760fb4468886487db218c1e881651a4a216a170c8530016125424b8ae710d10596429832f048a0cec3a440af86ca0fb409a884f02ca2ac405782ff10b5094e1d58afe815f0eac5bc809f166632ec42f8855052a0cfc057836682cb0fb409a884f020e0b84229885b1a66027c5998cbb17aa2154258816504a62172229c853026a213c0b983ab0f36088c30243ed87562dcc026804b08a6216c03b800f0c12088c28b81db0c6a12c428042ff90c20fb417f885687db214c11183ab0f360fb42ec85db1562114c09a884f02e61652229c3ab009a3064025807710be003c19f81db09620d9a1eec85307560f241e7886310d2184424a860d10d50db6430885706da21540d283dd10da307455d85d907db214c19787b886db087c3cd83a700f2002c08382ff10da0f3c4348ce70b2a18f453d85771a7a0a541b6865e87bb087c1e788690f360e9c69188210042339c2c843b190da0f3c434879b074e06b40d9885510b2087467385950ba22f62196c85b0a3633ec0ed81ad036621545528858844f06040c1822685f32fdc42a802105f20f341e2886d10c60cb4435851312aa0dbc42f432d9582168217cc249020e0202170c79b047e090442e886d02fe28da165c10704922c4a15ac48d10d10926429812918d22fdc42a802110a6028c4328083049600f42bd8bf91a8e21646958b11044d08ee1e8821f19f612c459c8ce110c50806511885e83fb08ec42d886b0a4e0f0c1e88107056a01dc050885310420be442b82e103fa2164100824902ee34a44344249852a087c094832f19f613f440c832d10be008c62c8ab90afa15fc2f185db0596092412782f309f2255a196c21f025233ec14a8b6d10aa06bc005803910960064431834710c20ec45088a968403216c429882110ae0cb4427800b020e04420fec23b10b621ac15a8853014220841e1852705f2215c196884f043e04a41978cfb001607f414a8c7310d22a440bb8a7314de21540118a5883fb08ec42d821f065e33ec27e83d110322c7c3338abb0bb2092410081fd12ad0cb614d864c85c30f0c29382b501420be442b885b10a60cbc005810710ce050c196885905c22c7c5af82951a7d0cb615a80a10786149c41082f910ae216c03b850f09621304430898107622b6217cc0770986143a15ac85b0786041c15a886705f20202170c21f19f60b8217cccfb0436090c11e824110ba216442b8297064e2c7c170cabb151e17642bb824903f621545108821025e011215ac52707860fb442d8cfb020e127c4348853152205dc15a88570102090c11e885d10b20a5c33e8d2a85a317b441042b5820e0a661208080847721ac29383c3014605ee1f5846b07d904ae14a811d03a2215a08ec2a50187158442e40438016041c085403f84660764152884f023e00fc43081db0962041c19f8023018621b455083670c16160402140c38962041c061807310c9030e3cd83ab0a3100fe11981d9054a213c14f81db0a9a12c400581070f7e16845b8886d10d60cb464c8821165e006408f8865003600fc05cccc50afd029e27e87e0812f0564428407381461cea035c10700d608dc595406b90a6208442d811900d6) (ReplayFast.packedGroup 6 0x12941e2851110be218c011895482570474432885b011a010c083812b0aee2a3c6a18c1f10b221b41e68b1a8257024c410879b0016041c5788113023e01ca08ec85b008221ac2968165011b0104435808d023a14b40bd411d811a041c08e8b1b10b104760f0811d10c62184432808d020e04ac42b829909e904ae0218b090c1229ec556411d90ca02340838b1310ae2184021812b10da34b41d5809310421e6c1128c0a818708c451a40af846230a2046c861008221ac03f8189011a02bc57b826710da2194095885709c622f2046c0430082024c41083230186215c429808d10ca04ac43683cf023a21a40be8606825708b40a2408d81262084429808d074e01fc005810703fa2cac57e886d10d205dc3028abb084634f4095884e828b024c410879b16ad04760fe83c9028a2192061c189117a010443584c310da131c0c4825903f2024c41080c310ca079443486030352216442e8a87054a2cfa061c07f020e2cac43480c3023906a6020886b012620840f28ab48313010402183a700fe21ac049882116ba098c43685110a5a21943cd856b171e307442b818910aa008466685770b022a3430f8b0907b6218c1e38869092a214a0c4c4e317ed05f62db845c82df008c0108a1a823b05bc2bb85cb02fa108c08e884e82fb2b3c543859e82df024c4108c5910a502e61e880b8813f044c039c10b109d010e0218857008221ac03980af10da12ec430809f10ca14b40b2c3bf02f5027e020886b00e602bc436804310ae12ec43084b104d2218c1da822d0126208400581070f3605941188b1b04be0f2c104886910aa06940108ce70c0a29bc55d809f03950596020886b00e602bc436804310ae12ec43084b104d213c205cc38d06f102be29487b280e7010c42b804110d601cc294852d04aa21b4432822d097621840838aa10126208404083cb0b1a21a2039c04310ae12c4020886b00e62d74131886d046212ec41c886080e70104021885704a201cc43281f90962024c41080af10c212ec43680b910aa082451380bf879213ca05cc1a500422d6466640af808212c4021885700e62194083826901020f2c05783cd10d902be43488630752024c410822d0b1901ce08381fd10da12ec325404389620104435823317ee2fe402188650a5a085c1314043896201044358bf910b2041c021886d046602040578861012620843018869078e13ca021c8bd16b901060498821020e0104258804310ae0b2c5fb8855015e218425a886d00e605ba057c2330126208417c80be8087010408384b7097221b4430823715dd0106057886d01262084083804110ae08b40b28b1b010221645908235155a21745478577008a044c021884f02fe0a745938a9680830104057886d09b6024c410810716260e9c05c886112a2062443283c1096621a40d48a6b10aa2b6c0be4109822604220d4c0931042089c56d856c8313024c410800b0f3605f442a8a6b035a15345ee885f04a6008c3058581199902e6119800b020e2cbc1b488650172006c00c81d703a502e604988210466041c59788650a2602e4666404181262084083804110ae0b2c1198bf710aa1f040be8861165e0be44324183836a076a0bec093104200844478863077a05be0d48864808302bc43680931042041c1168165163621645908aad151e15dc02088610772302a020c0931042132c0204165845a024c410810700fe0e9c3e08c0b10c22cbc1e583c510ca21a44318513167212040be81830356214442e885905ae2fa40d28854815f024c410810700e608dc43280810f360e9c1e683c910c2218c58486090c1629ec2c08165111e008442a8bf7015e215a0b2c10700e6219404988210792218c1e688611612182c2c0860914f60f3c43483a70f3602bc42b84cd0082030e04988210016008c010885f10aa29ac0d68bdd05462cfa057c0931042002c083841f008a027e14a8d4110a5024e08380c310da0594258809f0126216c11b816f0a120202049c5e5013e059425883ed10c2030c436809310d6041c1d5851b039a090404083c907ba218c30d834518c9027e0b280c310da02bc42b84cd012621ac04f885b0142219428d83ed10c20eac42981070312213c170860d0c3a176c32a81cf977221720c4c0af10ae024c435809f10b60284432851b07da21841d5808302ca12c4429800b02e60624306861b0c3a185c55885db06ce094c32a834510be217431e8863005e191c42541898142219403c8853020e124424a82b4815f0fb4430809310d6028443283ab013e216c04181650962214c10f81cf015d05961f68861012621ac429816510ae12e40c48083013e028442d8865015e087c1d581cf85c220dc524418987da2184049886b02ca215c25c80c310da214c0838189039a216c039823704362194040886307560f3c1a2886906ce28ac32d41cd90ae0fb4061886d020e073404083c306da21920e6c09310d60fb443084b9018621b4429823d0486216442e8aad148619520c4c3ed10c2024c435816510ae12e4061886d10a6041c288816f10b6146c43283c30102090c42e832b06661d4a0b7c3ed10c2030c4368853020e01cc11b821b04ce2194040886306461e6c1d583cf068a21a41b38177092a181c55885b70c36067c1ea811318962f920b2c0c310da214c12081dd17f21e8c533824b10b2003c42a804907da))))) (q (q (q (ReplayFast.packedGroup 6 0x214c08c800100e201b4041822f000a21b401e857700122092021c0010016041c115822510ba21640218851008f0b5c0c88bec8087008c4278003012620844298119010629da01fc0010442217410e8859044621b410f8857000601e42678a13053e0a9c67e40018002024c0238003014a00fc431804319bd00fe011884f01260ed41d9803e808f00040378023109e000c04180931042028c4328d39008621841d683af10d221b426785988087008c427809307560ee41db8865007f21b40358868807700ec01f885e8003008c42780931042047c011884f1552011c42b8023109e000c0418093104229bc0008021153a215414a8042808f008c42780030106024c410885302e6171a021c1ad0006010603b81d8807706b45ee40238006020c03b80931042002c08381110216044c651802310c200ec42d804110ae0a9415582a310ba34742bb85eb008621540d68bdd10be2e0c2588a668087044c14a80931042069c1258852808300ec01188610006024c020809f0149010601d885b043e024c410802310c2002c08381110216328c0018083181500ee01188610016041c088810b1946044c14a80030106024c410803b10ba0a9442b80450aee2a3c633800300f201dc25d8d3510d900ee00188530046218400581070222042c6518113052a020c049882102ea00ec42b822b16da215402084bb097221b443584a510be17dc57688630af613ac33640418006020c115885302ea2a5a01dc00310a605d404988210146219400581070222042c0898083049212c401d88631a622bd42bd8a828047002c08381110216328c089800300f2024c4108b35004602942fb88cc8047002c083810b02260444001808300f2024c41080a314fa216c5a38b1d044215340e78856800701cc430802300060f2c67740038086215c0118003109e05fc42e810717c2216404b8577151e2d7a001c08d10ca011c03988610082010c42b821f0016041c0888295012e15dc54781cb03a2000c25882690912218c05c885e812f0234432807310c2024c41080970fc9008e02380410086215c10f8093104233ec053885f00461642053c04700e62184020804310ae087c67d83470c0a01cc430836b1576010467d80470086215c10f807310c20f14431858f0b4a0f2c4348bf10baa023443283cd10da145c127832300fe029c42c81070186217418f8b19052a0b3c16b81cb10a2001c227814a818701040218857043e33ec0398861078a218c1e5886917e217540468865079a21b428b8c0e814f0234432804700e62184020804310ae087c049882119f6041c0d58c3717e6181425885d10af6025c42f834716d60dcc436807f14e2079c19182fb062e217204bc02319990236023807310c201040218857043e024c4108cfb020e0efc0468081047a216404b8605186e15ec2588b850401025e046807310c20efc08380810486029a046c07310c20424046886310da01cc43083bf020e030c0538be110b2010c42b81ab008e010410f800b155a17042e48a9f0c1e17cc0f38501059e14441f5838b06f611340a48096818701cc43083bf008e01040218857043e33ec083811d186e030c2d4411d80e62184084c4b1168d030e02380410086215c10f8093104233ec005810715f62a5c0018295053a29bc084884e814f256c42e408d80e6337a023c08d109e01040498821020e2c9c43680a710d20eb41d9886510c62a8c0238852814f2c9c436808d109e024c053806b10c9029e049882100de01cc43080410086215c1d48863047609a2046c00b020e029a039c00b020e01cc037808d014f042c651811080e7010c42b807310ca027c04988210082087c67d8c0a813f12ec25c81fd10d90236020804310ae024c168407386ca01040218857012620840838d0b06da21b40398859047a0202039c04310ae024c41080411a1621b41b2836d011a2174121807315522d8c42740738086215c0d583ab01262084020821f19f6002c083863d0c0a15dc55d80450396044c07e8072811b010c42b81ab0756024c4108041043e33ec0058107011a18f43028577157601140e58113053a01ca046c093104201040218857043e33ec005810702fe213c04681cb151e15dc022811302150236021829710ad010e02182390641010e083804310ca2a8c431809f011a218204fc04310ca041c596408d8086219404681fd014e21b2046c345008233ec0498821020e02041e1886d096a145458b8bd70bb6190c305862f09c21604680404380820914083804310d60204196886b0082146c1e88245011a218426785350ec5023625880410a36190443683cf079221a44318b091562186c13240438082010c430808d0962130c436809f012620840b78ccc813f145c1d58cfb0aee1604546861f08fd02360208245012620840838a6710aa0084666857f0bb634640ed83b10101010e0208cfb012620840058107099230542cc885510d200841d6804310da2b0411181df052a089c2ce809f14dd010e0838aee8083024c410885b008221ac046811d10ca010c42b823309920be2021c11d10ca216c0218107025621540618859155a170454f8145010208dc11a886d10ba0ebc51641458356089408e886510b60234049882100fe0e9c1e583cd10d221b40f1858d15d1030e08e886510b60234020886b012620840838b1b0186) (q (ReplayFast.packedGroup 6 0x109c012802d009201dc53381ad00821534050807900ea13b4038816105462504117892882c3109c14e83410a8101c60d6802d0082012403b8a670a9a2afc5c4829f064204f2036c42704f20a742a08a0b19b2015e3c584a2804b00942778053805a06b4020804900ee299c2a68adf04e20a7455f8a5f00ea28640298541141a0b6a029c02d009206b40208adf04e201dc533854d00e225fa012c06d005a012403b8a67157e06b40208c610962044c14a80a1166600a40fc802500a6015c110841d051205844ce813711be1294054898b03ce04020b0c029157e00b402480a1035a010414a81f9051201dc533854d0962058409b89df053e01c20b0c295094a05845c681151152079e0f385a282c30004479816104a50a264ff8999116a04dc5c6890080af10741a24053804a10741118025005a012403b8a67157e06b402081f90a9a0a54599802900a60a7c02b807105ad015e0168049035a01dc533804118c215345e88a0b053e0a7403c84e5088211ac3f384ec80a7088c117889d12d626dc5c6813711c5009655f81f900da2ccc029822f0446015c0128b89026a26da012c02d009201dc5338abf035a0104630854d02262ccc014892312362424438813717a222fc50584e5004a058c220849116f5015e0298223045e00b4024807714ce2afc0d6804103f21534599842700ae246c14f813d00e30c842764057844608bc0368abf022600b402480a1166600a45c48131113a26d44b588e3092e00940b18b7a80a700b40d680411666014c492897717122c344dd83290e91014e0168abf035a01040fc807100da2ccc014822100a6015c5c48b0d13060cbc3a44057805a012403b8a67157e06b4020854d096202840418029129621fc498829f17a204f40158321067a0d2c4a281450512015c49d4053822604d409b891510fe23140128163065e014a1a2c9cf114a25dc09b8b8d11d90d062478a0b0453128c66c421d843a271411489a6843b087411189ac865b0c1c5e8432782e605fc4be43218a820d44015431f862e10744f3839511750c5e4f18395115d0c1e50a829d025505e61d78179015a02ac54e809512dd0bfe241870e85f30cbc56a42e393da145c4e142d1867e0b42170c8b111fa2e344ca42d7914625cc5c688ea85a30ee455942cf88be11d2165c54d056b09c415842ab82b6310a153c29903550a762a0829b87fe0ff400c429986a20e4a0a2c38f028a21dc1ca89428513161c2c58ab10c3e0d9c1ea893f092e2432134cb8d11cd021e4e1896f12be228424b808684cb0eac1d783a913d5094620e89c4849f093c20e832b1381093e495841d13a5092e3be8723048e1d5a124c3af0a2e0f6a121c163150909062088a32847f20a44ed84ac847b152c439423b80760f245cd42398fbe1ffc16287a8846f0ca417b8327119e234a0accd370992005c0ac807703b505865c98b74810b02145ab404180820122015c02b1789034617286f081570ebc2ee4089804a02240ff80ab02c203420c2c16d08ce0612118c541051e02dc5ee422b843a1812113c7d10ffa10c436a41ef84fa17320dcc1ef0371089604e82188423076c5fc8233042103de00a801101ed032652389da818f089438180c9018e1eba112c6db0d2e033435c421f8a8a151c396421b8eaa1aac161873282cf01dc3dd816681cb18a414440bb8176157a06bc0d701ca0062043c171010d081e27c8ce8840b02546404201875e1802047c08f12e106160c28a74813b02741d041fd84fa1f220c7c18f1a0d067e23e87f6823705cc08d819e810f021c63741b5845a06d20fdc53b18c503f607e894683cf182c129410989ee04220f2c1d70371077e2a2867683bb042c3d6811081c303840a141d98c56154a0e9c5650cca1482053c545014d07460c38154839f139461541cd810a20b20dac3b9097619ea0d5c9cb01c629720d4c2f500a2285c10341a789f630220c8c4f309da08f4287418f8866062621586ca82fb1cfc67c87f082f7140c414406f84f20c240378caa82df300414641658a7e0fe41fd8a1d095a1044148415389fe194c2b4414b898607720a4c1490de60b8c378414985da0b9c3824145871e24d2096c00f002603c2095c0b302a50476279821707920e7208cc1f1042d04261e9851c820f071c5d540ef89ce26c45d940cb84b214da061c50716a102fe3da82908173293c5b440a7819219da051c015002203ba04fc0c901961bfa04bc0971226047c41d40978252046c41a40938a7614fc158408d80f6076a039cc930c4101be2a5806b8a720ac2022c12d0721010e17a84fb040900fe0c7848c807707c42794023870213ca005c09516c9002652e81c8800b00cc4254003817e143a000c023109e00145988005052a010c42b8023109e0004001800914d621542d68cd08013001414a804310ae024c41080010006216c0528223043a00fc436885910c207f450484df09b613346118862800b008c42780931042214c08c80010006020c0058107000a216c10e822110b2217402280470aee2a5442840058086215c0008023109e000c049882100160924002885d001221642d6822910aa21b453581ad099a0a7c01d4009800a217402188570046213c049882110a6046400180830016041c0d9804710a229fc00d802110aa08244bf40058006028c432804310ae008c42780931042) (ReplayFast.packedGroup 6 0x6b4020804900ee299c63084a5092e05d4005893317122742005c3950fda11ac3fd40078112109c01681ad00822afc599804900ee299c2a68c61094a00940898295010603ec003899312de26141d78517072a009c1eb8b0502f218640bf89590b0a25ec02a829f17a2056c183813c800f0224213802d005206b40208abf1666012403b8a670a9a3184252802502260a540418173092e046c003831f04a2278c47c8027016a0cbc17c8c35015a16cc2d889650b0a18f4005805504ca0aac4fb4007805200b40248083035a010414a8abf02260094599807714ce3184252811b0112125c0b980fb075e2a74555863d0b2a001c2c185b10c2e17445618c3502b6014c12488e680a700b40d680411666012403b8a6718c21294043805303f22dd419789bc810f00b401481ad1666021c10a81c8810f2afc0448427005a012403b8a67035a01042a68113166600a413882cb065a257404381ff03c50226012802d00922afc0508083166600a40448101022a051409b88ad1386263c4fa8173065e0b8c1d78a9b03f207fc02989aa828b0404044802d005206b40208abf0092009408982950142020c0a28893115e00040b98ae3185d051608a810101120094016804900ee299c55f81ad0082153408982950106051446c899301520ebc54e817f030225ec1108990828b04540808089005a00a40d68041157e2ccc024807714ce3184252802502260a540418173023623e447788e7075e0e5401385bf03f207fc02988e0823705cc0548809153a0ebc18b4115820202240168049157e06b4020829501422ccc01489c1115627b44c6813711ea2e340fc81ff00a626a2080c02d009201dc5338abf035a010463080291666020c05082950a9a0094252808902020454089811b112a22d400081730289046e016804900ee299c55f81ad00823184599808301420a542a68025094a0224080811509ca044c08d88db133202a41dc8a9d03020c9c110899682372afc08981ad005a010414a80490142020c5998173023627244748145877230ba08dc0fb157e04f408981ad005a010414a80490142020c03c80750052046c1dc828903f207fc02989ae823705cc31e8a9d084616c405488ff065e046c248844108c6121a08ac113026e271c4ff8995005602d41dc832f02e618f455585b112ce108c0cd89fb02b6310c5bf835282030eac0448025005a012403b8a67157e06b40208c610962044c0418b33005206ec0a281e7029a094c21186070c122ac452085b70bb6186c08081371176225c40d832f0a2e08040b9819b049a08ac021410189b6044c14a800109ca1e040548115020222640bf85170cfe1ffa0a6c1e7035a00a40168041157e2ccc024808300ee299c258802501120514089829500f201d44538891026e05320f3c1ad005200b40208abf16660124041807714ce12c40128089028a0eac2a68113052a01e403a81a103ce04dc0a688d701522a740bf818112f22624110c29f053a1e2a0a6c3ab02e618f454e84230b6202a40a688f083cf0eac4c381730c7a108c2d889e5029b1234248832f023505160a28137139e25cc4df817305a105160898295028a0004446889f03ce04520a2c3ab034225b44728173185d0226012802d009201dc5338abf035a010463084b101422ccc0148089029a051448488711242248c09b88bf094a058c48e89751726094a0a2c02d009201dc53381ad008231840128089029a12c40508029094a05144a5821d90fe24ec0d0c395004e0cfc2fc8252828b00b4024807714ce2afc0d6804118c20094044821d026e1394252814d0a9a044c050808300f200a41dc8221121e21e44618163065e2a14495829f17a20a745058441092211ac0d087e702890886044802d009201dc53381ad00823184012821d094a1e04272814d1666145c11082cb066608e2110c02d009201dc53381ad00823184252878109ca0094044814d0a9a028403c8029053e2f4414e8a0b088211ac3f381450fd908760a6802d009201dc53381ad00821534050808300f201d455f8029129e251c48883b90a2e04f4015832f043a0a7c0388a81074a05143ec8cb50fd90876165892d039205d40fc8a9a829b00b4024807714ce06b4020854d157e044c050808300f201d45998029171204c409a82a3161a0c6414e84a50f02123c0a6822f04860884458821d1175090e482821d11f908be4ca821d133908860b182211406277c4ff83ad150908861dc821d150a276210ec5170fbd05364e789731146271c4db88eb075e090a044cb33157e022448f813513850226016804900ee299c55f81ad008215340898029029a07e456f8053050a09c452f829d043a04c409a8c8f11ee22b44d5808912c5087643a81ff12310536012802d009202840418abf0052053449f8941121a21d449e81370a2e23043db832f153216220a6cabf02262ccc0148b89026204d418c88f7115a27544c78163029900960168abf035a010414a8b330052009410e805303f208bc1348321171204d44ea8221138509a61348223115e27d44c98b8d026e23e2134c9c312de228409b8268845f2ccc012802d009201dc53381ad008231842a680a100f201d421382d709ca13b403881610f560e1c2478341045e088c4d94341883627da16bc02d009201dc53381ad0082318427282d686432504111891e85af))) (q (ReplayFast.packedGroup 6 0x70c26d84a903762ed42a8804f0a86010e27981e10e2e1b9c02187588393136c25384a911662ea4064814316661d245a083188197154426d8441094e12a411b81408013136c00484370196036e5b48a5d01b62872065c05501961a840e48009043a2e7c26d84a70952140c231810b00fa304c39e421d89b602040908415094d002606580550aa2013c5cf81b115ae291c11c803901e200220e4c0cb0aa2112c20981b08197032c0e484db047206c411b81428197154402780cb00aa072410e822d03621044126422d89b62ea4126421d89b6087425384150279087626d8b9f1752093c5b48a5d01aa07041168bb5055a0c24188847502a2117c10e87a51471093e254817b027909365a083368393154426d84410133104c2534055813201540d5c6a105921d22040cabf183212ba02ac4db08de020425383590472015452e80b11439015626d80cb013211bc04084a704720d641af87ab00aa05cc1548336810302643e881ab0aa2013c040405580aa1e8c3e281c881030e2c26d80810172297413884651062012c24280b3094e0e8c0b08969129a22dc424882b133502065cf84db01e6129c1af8c19024212a428181c915ca01545e782ad061e0c4404081510a6e017c124c1270d2106ae04c855109b6112c1ae84a6813306c41ac835f0aa211bc220804f09b608e40d580990206287411f82370aa2090e2208142813308e409e809901aa287204cc13d08de05ec0a0804901322ccc003807700ea0ab410a81f1063908e626d84a8835706c426d81ab046f0c6c59985368357154402781b106b206ac5cf846f088205ec0a141ab838206aa117c47d0d3508b63e681e397ee0cd2040c3e307be02020d8c4db094d032e26d854d0f02328401c81b10aa2013c3c08ca103c608b406584db17520e4c21a422d8072153426d81b10072153426d8ad706c611041a384d7000e19bc005813e83c715440658781194200e42a6804f09b60d741ac844119b213543d581d7000e0a742428bdb084208b40f18199133508b63c08ca100720d642a684db09aa075c00c87ab0aa20d742208007016a0a74210813e81971e0465080390a9a136c06581b1886e13540eb830a8197032c3c08ca10072153426d836317520d1c26b8bdb07260a7c19c81b081971e0465080390a9a136c1ac84d503ae006405a8a5d03920e7c06541df85e603340ef419f87e611f42b38625018a03ec09c41498292067c17482f50f0d08ae29c82ac8453240c110c6dd058e0e5a10ec07519ed08165d7868284030d5461941ff820a0ab20f3c7910ac5078e51981170db906a6159817984e2042c058828e81db03b40bc406b84f201ac16d419f85de05220cec0b302ad060613c8309192232aa0bfc4fb035105e606d8018814f0fcc053417584fa122a0b9c1fd02d105c617d8bbc81cb0fcc06680e50809058e3a482bf0e7102b60568cd4815302a43f441618906067a0aec50b0a1a02020acc74901561ca20a6c73905821a820a2c0e714b904c615c87388137084c10b809b04cd046e0968290822b0bcc17a878282030af439c40ad85d63412055c2c30d4102a63f987f08143004c67f406780ce24bc01884ac811302c40854085845a021202ec05d0431021e13c831c810710ac6194071944e13ba036c0e705260cdc52e8a5301760cec599813880a70bcc0294055835a12a2028c8c71112058c0ae8880808311842348400804b01440004007805a012403c800702b22cd42534007835a00b4020804900ee299c2a68007098600941388231094d00960168049000e01dc53384c3035a0104615802480a71f6c06680e4804f08dc4424025805a06b4020804900ee299c0038b330986129c012854d004e2dbc14f833300571d242f48728804f00b40d68041009201dc53380070986129c0128abf0a9a002c1ac802b027a11ac220402586b60c2a005c2a3053a1082003c1ad005a0104024807714ce15342588abf0142020c03c8075166600a46308025094a0224029800700160eac20e821d004e24744858517040a28a430b89391a5e123c493829f0539009e12981a1156221c4437861b092e0922005c00b083a243a005c54d010601e403a800b091a1eb4036841d0962252c49b82d102ea05c44958459120d002e20c841d1291001e01680490112028403c8075000e26340058491092612344f7400b805a0124050800713e2263459989c100ee299c55f81ad008231840448053127a109c0898295010601e403a800b07760ed44f789e900e2274c247832b08b62b4c0568960801700b4024807714ce2afc0d6804118c2022402980a1000e24f44c68173004a1534089829501062ccc31e8a9d155616c40548961033a30d447a815b049e0a7c1964007805a012403b8a67035a0104630808900a600a459980250142020c0038875112622bc4508173092e2b8c2b78248800f00b4024807714ce2afc0d6804118c202240298b33094a00940038933072a24344a0800b092e02ac0134053884e00b40d68041157e012403b8a670a9a1294050807900ea04c41518103053a0064272848f182e08a2013c113123e26f409883951692239a005c007005a06b40208b33009201dc5338c61094a13943c0802702ea002c28b891f171226ca013c089005a012403b8a67035a01042a680a100f201d448682a302c1002e0038089005a) (q (ReplayFast.packedGroup 6 0x7040e3806708c608c423482e906e20d4c1ba848502c2047c3af87630eb21d741e98ba2823f1abc35e86c910fa1a4208dc6d30d921b3c66986cc822f007408b835b01b5045e00e8117094e09c4274816517b5045e1388a5d14b6152c13b4111828e1fe2087c14d0ec903c653481e2819712140b089f3140606d44d240b383820d6c11840858fba105a00fc01f025e047c49f894f010a21ea00fc12f023e245a00ec01d05d60b5c00ec0b309520cec00e825504b202cc00f82ed0196111c03840cb84a633b45f3846b021d02ce00f80b3023600745cf833b147a017a059c01f003a0cec29480b314ae0a02059c25d006a03c427384e3019602cc05a8be91956153a00fc01f0952007400f80bb01aa0cec19b81170a0a05fc2798111094d05fe1128be8822f0aac0f9401f803a007c1468a3d04ea2e7c19d805f8a52053c277401f81760cec19b80350a5213bc0d78be9139608941c184ec803b007400f82230959007e00e84a9003e007408b8292803f0074149833705ee099406287c2803b05fc00e801f04a6111c1398a5705da00d40788045016630845d282f7094e1da4232805e84a7295c676846b0ed2129a0bfc01d0676091452b80d5003e06ec0e182ab0dce1d6c38b87590a8a05fa0d0c83f108a21040d08826842728ec26084ec803f007c00e8a57022f031426d82fa803f007452b81c7003e0bb4109855500e1017e36986af09f2017a038c0450d41007e272801e803b007408b825305da01145cc801d094e0d54038818f0da61abc34886cb09f20bd446542538676045c129801d17d20aac0874117803a01c4220846b06762fa4087cbb509e501c65288c2b066e0cec1688be900e1032e0e18b5d09dd007619d801d17d2032c22384e9031e070c0e384ef05c60b7c13184bf00ea084c08781170d41032e1838a5b0386032a183c01d05da15540e38213054f048c350401d86762fa400e84e909e607040e182a70195007619b84e5003902ee05d833685f71d6c313876482df070c0b742f994d629b419a42d797420a4c07182d685df0aac1f342ed821a09c416541a984e21534157831104e215340d442d795c2012214fc4c5051f2dc400c425b8fea2f0c3fe41118382268a05dc28f017604e202fc6910d961abc36682f50a8a325a00fc33b066e007600e8a5b04b500760e081c7038608d413189cb002a01d4575805f04ca12942aa829f022204e414582d70a8211d41a883a48003007c00e800085d72a2c55f829285d301fc03c8c0485c72974144854d0169099619d87ad087e05bc599826485af15540e0829c85a301fc55b42cb851a0a3c01a8a2e853f2da452e8271038204cc19b87cd056508de2528237051909de2058540844709dc14940cb86760cdc5e68235019505de1e984f702121274636852513f2088c0bb8a88817f070c05f80e3184e0d6414f40bf8386338c0e18c7d017d0b0621587a0857f00a45bc82188557087450e84a8853f1ed4146429191921d32142c2ef05da1bda120ccb3050908a61738228830f0d2c12040218042316205dc2a10175047608e84ee808f061c023428984e220c2074c3e901d10a16347870084ef00dc5a9410d93c209dc08642018c46080213ec78d05ea1c22134c5411502104439240ed87f203b2132c33704b72d340c58140849f093c37782e70df1094e0a180b10281094641988831116254a074c28d052603a43da411b84ea046a127c2f505d21dfa11bc35b04ea03b2119c2330dbe0b0439b42338d3a1a7a118c7b501da0a3a08ac1150dea0bc437e422d85761ce2072c2f301c908a617a82f10df108961868cb4843b0d6425340c197f20302109c0b501e106c605e82b0815f135c1a384d480170d6c0574009801611a4004404389b610dc10e4003800613ba004c0090086136c253854d03622da40e08271046106c600480430e5206c411c84db094e00e42a6821306c60d1c26b80070e52002c112879f066e0a9409c422588da0322109c46b001506c616386a0801700240058042827701ec065c07504c503060ed82330425010e2a884dc8017136c09d80d3094e002c21b80ae8017136c09d84a71732153400485510882002c040804306b232541a38a8118c2135c15184fd02421b2436786d307a628c2021c5510882336426d813b0016020425481c51732034c021854d052a00643d587e3016a0a7405e80c1090a048411486dd12d2253442489fb003e024453f400b8aa2110409d84db0952071425380d30a9a032c1a384d7000e002c0a040cb8aa2110426d813b09520714069854d00321eac065413b827609c42a68b690382071c14e8bdb03622a041208a5c843b13540eb80af094d04ee2a684db0472298c26a81d719c902be1b0830a8087002426d84a7073e0f9a004c00908d2002426d804301a611ac5cf813b0a6e096c11c81c5015e06c4523884b09e504ee00480430aa2013c26d846b173e0f9410e8531044a070c55381b10192030c250813a844b0894257421d80120f940218b9f0a5608e405784ee80871544027854309b608742548bb50376010a10ec46b001107fe45b8849129a201c4b4415f916e25a40af899a83932fe43d184ee8357076c3d18c06827f0c440ff40cb82060acc0038055816a04fa004c009035601540a280090f2d015600481ab09b612a42a8804f00aa002422080cb0392) (ReplayFast.packedGroup 6 0x9f61ac835f0f5509de52d82758a960d84204835b0f39032e16f80ca814f029c3b942558ef21d5c12a877282e306643bc8757044e05c43a340b18a9a02c20f1c6ad0ef2078c3764181818614ba07ac30901ea15340c0406b84f201ac5e783090a9a2fe408d426f8d321c4c161871484d31a9c3a782c30e5d099634686e305861b920f0c5590266078212ac625065229520f0c27103c20ad20f7c42903de0c945e542538c8a07bc3418ceb0ea501ee0b48a6914ce0ac403d810a81571acc0558748825b1aa439882c30ea10236096808981121f34642816881130ac4157808d011107f62a5801303b607f2105ccc10415093e36d8811032a1c3211dc777120508e62218a5a80430f9c166801f0bc6265c4d088470afa0082119c50f09da0e2400b80ba846312143bb83e7010a089c22489fa845f0fd466b4229810a27f2111c50b17f9081e32782068417082c3c282e70f29082e17882e50f1108161028cb883df11f46788c9a823f040c08f81ee84071c4c163869883ef2b1435b8c6d0d6907d616481d0816332dc058816883cb1c7c11786e0816f15341388289059602dc65b82b1098613245e841e194d20aca0dcc6ab058e1cca035c30900d506ce045827b036606e20e6c06d04120cea086c10d09d9062e3b7877103161d9a0d1c0791969062e23e8c6c82ff1d2c16486a282f31b94164868c82bb062c0ae40a7885a029a0aec17913b9027601d823b0711015e5ca809d00ad026e04d80c080b307cc02c815d02fe08e423181a30aa217842a98661141e198c319847d0d0232e41f7832909fa13b41ba8a070e9d068e2ef8a0482ff11a40aec1f300b208cc256835500b207cc11c87ce823b01444428823199e0942070c2f70cfd0346127822905e60342045c27b03c901ce163872880b30954256807300b20d6c1b087ab023a109c3e8833b16f2022c2a682690285022e256833b16f20164039811d0fa2109c07084a90aa213a412a8059095a0d6c1b08073023a0cec2548b7908c60dbc16f824503e61ca4111852904b213b42778c11022a0dd460981e1074e05740fb81a3090a1f44089854303ea19c432e86310bce174c3a1817f04de0c0c1828203039a022c0b0884c811715844218847107a022c56e41f5885e094a0d3c04f09d1047608e8255095a01641ad8361081a1f8a08ec2390952154427485530cc6013c08e82590a86069a0aec30903ea09fc156411d8952154425684e9023a088c29984fd04720ccc17b8a64823b118c02c40f5979e32ac5fc8c8f055901662a8807319b201cc25684a904aa07cc2a8823103f20afc5cf84e904ca0b7402c8467023a082c2208a47052a057407a818504e905760a18141030e093202cc059095a08645db84ed13720572132c255095208c45cf84ad00e60cec12b8b95042e11d412b855109d2099419b427587ce048c00f82e1128d09961888be102ba0e14276425b898613b2118c4ad15ae095411c8cc10676053c19b84ef05ee06d627e8a6480e711a4039842708da12b40f9833b16f203240a18621013f10e4350407388d201ca041c6210aa6198c3118c47080e027c0414073836a12b4236833b04ae12a45bc846104aa2e7c08c835503e608e42a880c909d2153411883370622057426c8bd1162a0fc409c8072836b09542a8825b198212b425484610369096e254881504b506d62748ad7036a142c2868c1303ee13ca12dc33b1982017a12ac1f3045a1ca2129c2b70e3d069e38b8759034e1b9a11bc1f1023908ce3a482c50581046662680330231075638d84fb0ecd026e5fc81d5013508c62608a2509d908ae0eb81e5196e1b040828b18844b1d143a641f396d207ca111c527073213b20f9c01d02c5078e2188a6083a3232435241b589de13b40fb807f182505ce0eb8172835f287425641a984661afa0d0c0d501c600620bfc17f0e3d064610e80e882ff281c38e41778d2a05dc349416582ca1c8427d876a8107020c36c416589f213dc38c414d8876296a0a5c12f0959051e03e8154825f2a0461f411f83a20ab208dc22b05b5043e06184ee821b0f3c0c840fd8a7a2b1a06fc53f06a5036e142827c81972fa400140bb83ee000a05cc6a309f62b32036c37f09e5019e6098190803b00745d88066803b019c00e80df1515019e00e846d003a019c03680b388e2110a036c01d016601b452d810d00e101b6036801d08e211b452e80c504b6002417d406d8172007423880b3031e01b4236810d01d2005410e82ef029a02ec36a40b9803a02cc036810f16d2297405c82710386070406c84e903520a7c261854d066e0c2430a40bb8f8e021407e40b381be050a042c7ff0fde0f4c3fe406d803a019c03684e708e211b4676406d809e0072033c0df0175007e36986c907a61b3a00ec01d00da0bac00f84a90526007411b84ac803f007403384a7003e0074234806d01661124042828b081e032c2a087810a9d032e036846908920214207822708c614441918295090a1e0406d80f1067a045c1a980cb09d6058429487bc822f28ec5f584ec8167139c00fc01d003e019e01c80b2803f129c252801d00da045c08681c3023e13a40b281c1038e084c118835306fe0e1c1ba8067025e11a4274821309620594224822707ce02140d0811b0516306c00f412f950e052c277411f822e070c00e806d021a11bc17c84e502ca)))) (q (q (ReplayFast.packedGroup 6 0x10040e28033042200ee089829500ce2d0403f807904ce019438386eb00760b4a032c823011e047201dc4790dd1009600a854b004a0084005801918fa12b402580f7007604e40038aa705660ab413c87ba8077002c00a854b004231f4025802500ca09e4656803a80cb04142a584ad00da02ec0328b19055d019608b837f01bd01563e9870680971eac05c402586b209f41af80b8803308f42748c51086e006406b8103013204f200fc0070f760ab200ac159001700845cf800b0042012c00a8ad7018d00560258015039e15340058cd90882007c03980f700aa12b4253813d09b603ec0328be3010600a4599812706660bdc5fe81b50049020e00a854d0016073c220804b19b2007c03980f7028501562a68347027a015425284d705462a0202ac3e700a901ce03980b5047d01ce1f380210146071402ac059010a23f4143899e803f110466c832301e6027c05380090c4206e42a986690cd615cc31d807307ce007c0fb8177019a23f2025c0150a9a073c00580210882012c02a8083037e09ec048c4650295020e01080150016073c220804b00aa31f400c8359039a12b2032c007028501562a6810302ea015400382bf0959012e0e7844119b2008463e854d0096020c3d5817300c9020e04f80f307160cf410e846509b612140268083021e240c42480ab024a02442fd4065839e110466c802118fa1f8c00c83ff017a024c242804d05ee043c004867e804b1c445c5870c802f1db43be84f7012d0056005802501ee005400b80650042330408a80c1027e05440788ba1066e004400b8475053602b2078c4ad06920d2c08682ce818303c40604115804a0d642568cc10197032c19d402580ca002c010802509d2045407a8363094d03d627480f4822b13a42208cd9052a04540068103095204f42538c771742044c23283a3090a05840ff411581a6006407ac1c509510096032800b0042152c01280d1038a12b40648a5b1982003400781c5018204fc0a883370036109c61584db0aa2044c191829506aa00cc01782170432091412b8b1b08ea04e41c28b4109da0fc427e80f5022a148c3b141158ca2195c311863b0806062a07ac2cd17fe333441186e681a31eac1b180d0804b008463e854b00421eac01280d1818e02e600c810302ea1f34158402588ca30ac252854b0296009418781fc80cb002c2218a5b00ca029e04f81830c4618dc0f1408399b61114242810f0012020a032ca5b013e002409d400b88c6002a01fc2bf0285002e01f8021001606fc0d9400b8042314405c830b001610dc10983530706010e19b833b06221e4a01fc03f0042010c03280a6818f06fc25640b998a2282a053c4e901a610dc06b843701a63144051ca930279019601f802101ea010c27480d3086e035c21b80d3094e06ac6288409023e0062021c463007e0084242804d00ca15342248227008628040518ba700b208c2051cc51094a06fc18580a3182d019601f804d00ca1214274822708de28040048230813f04b43bc4065807e1122026c2210eed00fe010833706760c3c0e7803f0412000a012c1b10a8100860128797004a02e402c80210aa20194026804f08d205ec531850306762ccc09c846108020932032c02108da008466080d1004a002423488b301720594566404d804211b401280b9022a080c004804d159a019427d872a809b0094010809f08d21882012c025004205643d6802a804b00842368021004a013423480b90676029c256833714c6140c599817b008202b65a08138814f153452380c916f204e42308337054204ba04bc7350dda077c3b9404d804202e4234804d02f60324256404d812e0084012804d01720284660846908c20cdc09c810305520a84056814a81432a9c5bb84ac809b013404bc0210172028419d809704c50286660807900ee11841194097861e0cda026c0750345009604b80210416028406380f3014e11ac19d825d004a063c223804d11ba04a441740a782fa1ab405386ec814311a40104097804211b401087ad029a03cc07c81cf012e02842818abf062207741534097817200843d6814d01f2073c0378337061e025c25640b988d60082012c0250d61019616382f10171009636b80f3018e019401286968307111466d80f3018e2f0412788dc82fb1df427c872280430084015817d0ebe002421785530cc2283c565868082fb00843b2413b844e154c3308a0f02760b1c3d48ceb0f4d04ee3698ceb0da104b639882c70d51043e06380f3047502b653187cb01760e2409f807f00f22f9c08740ab844218e2010c75f004203e43b14021839e0084055821f015a1c5c3b084f91791042e24c8b9d191102ae11e823901f211c405540bb835a0722055c54b15a200840968021043609bc27c802104ca086c37d80ab021602ec0cb819517921b12085c021043602ac37d817d0886207412940ab88c602ac37d819904d2121423d881f0cf102ee2a2854704821e62010c1cf01f200846608337061e2f9c00140a1866604ec5fb822e804303e4010403f84ee12b2010c0210a9621cc6608337061e028401f854b0542040c0a540a1895a119404bcad7017500fe2a58003014207ec0db402194b6110c23182e9066e00fc19d8b730646154414a810b174e00840b0809680431b74010410b866e0c4403782e91646042c0098a4b09dd02860ed80a10305) (q (ReplayFast.packedGroup 6 0x5c0d080e7002608745d4401784e2070451e822a8027136c00080090a9a001c00580d501ce09c456880e303420a3c14c825b055e136417b84fd0eca22cc532400b801215340008271000e02c40eb800b16d200d414e8bdb030e129a005c00104e2002400380b10986075c5ed80ed016e03a414c84ec8013004c000800b14be2da41388a5d01b201ec2a580eb000600240f582c90311002652f8a5d0012031407585530cc6188c0e882c90521004e000800b14be2da41388a5d01b201ec2a5804f0002002c52f8b6904e2297406c807b0a9603ac0c780010016297c5b4827114ba036403d854b0006005c075824b04c2111c27484dd1399002e00080170032001c062801d0016004c00488b30036154c33186231191006e06d81d51599004e00987648017000400e80170016006465780070382004c073801b02fe11a400e80e700122afc13882270892118c010801f02360bdc0ae867f008a1b72010c5530cd618ec242817902920674566815f09f611f40f2878e8037070400b8469003a039c55f8caf04e205c41138449003e046c18a846302ba04ac2428777008a057c34b401988d6000400581c1000e004c23780190036068400480c519b2154c33186610c46283c23288c918a613f40f3401b8012007406282710596063c2238abf0aa6198c31181f5008a232436140198002004c003846f003a03142358254802f070c5b440138002001c2a5801304e202340f08b688027152c138814514ba02240e08b6880172da4000400794ba0002001c01d0003000c00087ad0056000c23680210006000419b800708d60cec0218469001612b4104850b09dd002e2a68b79019204e41528222800f0cec12b8337173e11a43d684e901ea129c024846b1752032405640018006002c001846d0002139421a80210006118403584e30a9a11a40c7844701e611ac00984ad038a001c1118042800f12b455f843508c20cdc19d8311054a30f40aa80068027129402c83f7002d00060018001001730ac21a806b08d611a4253846d01e60204615818f088e2ea421a8461148e015c0ab83371682001e0908248800300840008435173e13a2000c00308da056400180f9004201bc00080cb09590006230806f029a03cc2a581f9052a129460c846b15ae291c0608157066e05a415081230676095c5ca80010d21000e003802b039e001c0158c2b0006069c2a5855901f2006400380210006002c11a826705ba1eea005c0210006002c2a5801b0032031c3e68175002600a409b8215008e05b2009c00b000611cc07c843d084e0bdc009875e803700840018467001610f407c854b0032001c252809b057e05d400d823504ce01d4043812e8037152c02e821915ae016c025834b168205ac09c40198006069c00580070042000c2a580190ab212b42a5801b055a31ac09986c70309006e06381aa8033000c1aa8a5b01f211c4213875f0ec600563b0875b09fe0812005c159000f002c0108003002a153400c8441003611cc01284a9094e2ea40e28363015e0d1c0038c6102820a8c0314025804a0cec5bc8b330959009626d80030016008402780150032110466c801b08e60f9c2a682430282037407d833716820a841f88b6f018e0a74242816113f60764042401b8016006422080150a9a000c239801b094e02045d480af17b60a8c038401b8006002c00c847319b2136c0278467066e01340708230803311c400140158006002c010804f09d211c42208cd9002a0cec2538b79009e13a42398ba90952044c0ad81f9028213745a08775041e0cca00accd90882013c274809f08e60f9c26e813b0451002e0108003039e03e46158a5b09b6109c233800b08e20cec19b8cc108e6091412b82f70142004c00a85450ff61fac27b801902c2054a00cc7b10fae204c1728c96802b20343c88801101e13dc0a94013833e11f40548c2c801702cc52d40038016000c07c802a80070084001827b037e004c00580150a9a075c045816905660abc0f681e9020a0c7200ac0030042034c274854b0ab2008400180d309d2031c00a827515ad0056010800301a609ec0df8013186213a42a580908007000c2a680151992002c0154015802a000c0e78440802b0054005823d0055000e00580030055000641180010075000e2a585590006152c13c8021002a006c00c802518f60a7423a401f97f21f3416c4003801600542a5801b0042006400184ad038a012c07b8139003e2a9a001c021004a009c017820d194e01dc001402f803612b2013cb81002a04cc005854b084e006c0108019004a12b40dd81c5009611d41fe829d168209ac3738885044a0394394401b804a152c01080150032032400d855b094a00fa00dc0210016005400c8025148e152c013827917ba2dbc04d8033005e31ac10b8bed0035009e010800b002a006401280c9004e04e40b38b76804f005409a8b81004e008400a8019004a291c0d5803d0066006a01ec84b0536043422f401b8192044c0fc829500360714373803b9046094402881a5037a16ec2de8a8f0af2072c034803c804f005409a842708aa01941a5834900222e04010800b002a006401280c906aa152c0d580670a8213b45a0807904d62914030803b0376009c3b786eb00a61cc2013c055004e1d2201dc3e7007501965c0800b0042005400c8025148e03241f3854b01a2) (ReplayFast.packedGroup 5 0x200c393802a800b00142738009003a0092004c009000a139c00b84f315ca002e02c876480130014273800300120f942938029002e13b2004cb9f000a00240e1803e8013000c29984fd08da139c02c80230e161f542308110800f202c00e8c8700850016001833b0002000c253853708da12842ae846906c612a445c854f0cde004c18d814280070014004800b04b2310402284e709c614a400184ef001e00340a780010082006c16a85748007002400282591882001c001400b800a00fc02240078a5213bc00f8ae4800b0024236804509ce138c2948c11003a28ec003800f001a004401781af0ef6001401b810700be118400c8bad0736304c13882d10506275c44282fe800f011429484ef0012007427384e3008e07c413983010016001a023c0450a5213bc0048be9095a0d242348362808b2be4004c4f309da141429484a9094e2fa41048045149a1cf41398469148e17f4004404589da14a425484f304120b7c03a873d003a097a021c7cb14c60e2201fc4e7005500d6000874902021a82012c0250ec900be50e81f28053013c3938b95184d009e17e8738804b00040b14015802a00840134015804a00743948c8b0ec6009400a802f006a00a4350843f0ebd00a601d8761005e0c8c21384db005200f6350843d0eb500a627f8ceb0d0e15cc08486890c761a1431686830c4611f4136854707e62f046198029084a126c08580cf019a0d0c07f809506ae066c2db85fe806b1d8c00a84db007a00d43b0847d19d613fc34186850d0e188c316857302121d64237875b08520fcc5e08425018a063201ec763004a005401e875f08d61d6201ec4f709b600f427f8760807b147c663403b80021ce200ac027002a00d6350802f800204c2013c025003a1ca200acbc7199615742138a510ec6129c1aa80150ebd00960128729004e1d22014c4ff0c9212f4342829718f1009e0008450804b000439c800102c61d8c3a482bd0d421d94012875f087e0f842ae854905fa136c3b0816f09fe081c38b40258e9200943b082bd0d421d8c17e84ff18721a1c34585730bea009c26d8b990e2e091c27c833103a6065c1e986e703221d62013c20702121c5c05f8758804b00040b187490eca0af435087630a92156421e875b0a8a13945cc871709f207ba011c2dd03e212b411b80230231005e394801709ce00863b280010459006e000801a803f14a410484ee8037005c2738337062500661c4809d028d005e00c8b01002e0e2403c807d0301006625383bd1826005e2318bb4802700040d4400b8002153a004c0011775001e2358cad08c20e22001c46919510006004800104e2002c003800317b6))) (q (ReplayFast.packedGroup 2 0x2efc01e4009803a1d24003819703261d7c5e386a0800f009400e80210e51001601d801500060aec15c87650ebe139c2ae803d084e32c410084a6800711ac2308005001600e425380110006202c1c484ed0a4e0024077802d0062071c05280c3000e00aa005c00501de002a004c003000a0714256803301de) (q (ReplayFast.packedGroup 1 0x240008007002a11c4001855701fa33b2004c4e7002900060008005800a1ca2000c6e7000e00743a48001002a00d408984e7000600242ae875f004e) (ReplayFast.packedGroup 0 0x5000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22339 : (runProg 6 (evenMask 217) (s22339,get4 s22339 0) p22339).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h80 h84 h94 h100 h107 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4141 u20 20) u36 36) u84 84) u100 100)
  have u67 := (R (R (R (R Z4142 u20 20) u36 36) u84 84) u100 100)
  have u5 := (R (R (R (R Z4143 u20 20) u36 36) u84 84) u100 100)
  have u69 := (R (R (R (R Z4144 u20 20) u36 36) u84 84) u100 100)
  have u43 := (R (R (R (R (R Z5129 u20 20) u36 36) u84 84) u100 100) u107 107)
  have u63 := (R (R (R (R (R Z5137 u20 20) u36 36) u84 84) u100 100) u127 127)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s22339 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1080,Z7849,Z1080,Z1080⟩,(R Z2131 u107 107),Z3642⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6918,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u121 Z1280 121),(R u63 Z2411 63),Z3881⟩,⟨⟨(R Z514 u3 3),Z7166,(R Z514 u3 3),(R Z514 u3 3)⟩,(R u63 Z1566 63),(R Z2848 u53 53),Z4945⟩,⟨⟨(R u7 Z723 7),(R Z7458 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u117 Z1905 117),Z3359,Z5195⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6713,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1137 7),(R u43 Z2204 43),Z3707⟩,⟨⟨(R u71 Z367 71),Z6985,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1379,(R u110 Z2491 110),(R (R (R (R Z4756 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u28 Z556 28),Z7243,(R u28 Z556 28),(R u28 Z556 28)⟩,(R Z1605 u127 127),(R Z2902 u64 64),(R (R Z5070 u20 20) u84 84)⟩,⟨⟨Z784,Z7558,Z784,Z784⟩,Z1963,Z3428,(R (R Z5353 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z6865,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R u71 Z1174 71),(R (R Z2289 u100 100) u107 107),Z3795⟩,⟨⟨(R u65 Z431 65),Z7046,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u28 Z1404 28),Z2645,(R (R Z4826 u36 36) u100 100)⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z7277,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,(R u1 Z1666 1),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R u114 Z899 114),Z7713,(R u114 Z899 114),(R u114 Z899 114)⟩,(R u71 Z2012 71),Z3500,Z5441⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6894,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1230 u84 84),(R u126 (R u110 Z2377 110) 126),Z3858⟩,⟨⟨Z479,Z7111,Z479,Z479⟩,(R Z1499 u125 125),(R (R Z2691 u20 20) u36 36),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z657,Z7378,Z657,Z657⟩,(R u114 Z1758 114),(R u63 Z3231 63),(R (R (R (R Z5133 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z1023,Z7795,Z1023,Z1023⟩,Z2071,Z3570,(R (R Z5596 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5761,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1103,Z2164,Z3649⟩,⟨⟨(R u7 Z337 7),(R Z6932 u80 80),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1313,(R (R Z2450 u107 107) u127 127),Z3885⟩,⟨⟨(R Z540 u67 67),(R Z7191 u80 80),(R Z540 u67 67),(R Z540 u67 67)⟩,Z1580,Z2857,Z4981⟩,⟨⟨(R u71 Z746 71),(R Z7465 u80 80),(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1919 u69 69),Z3378,Z5233⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6731,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1145 7),(R u43 Z2243 43),Z3715⟩,⟨⟨(R u1 Z389 1),Z7015,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1386,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R Z4761 u20 20) u84 84)⟩,⟨⟨(R u28 Z563 28),Z7258,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u28 Z1612 28),Z2911,(R (R (R (R Z5076 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u1 Z819 1),Z7668,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u7 Z1981 7),Z3446,(R (R Z5360 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z6878,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,(R Z1203 u20 20),(R (R Z2293 u100 100) u107 107),Z3823⟩,⟨⟨Z453,Z7055,Z453,Z453⟩,(R u28 Z1413 28),Z2649,(R (R Z4838 u36 36) u100 100)⟩,⟨⟨Z615,Z7284,Z615,Z615⟩,(R u65 Z1692 65),(R u121 Z3046 121),(R (R (R (R Z5115 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R Z911 u84 84),Z7726,(R Z911 u84 84),(R Z911 u84 84)⟩,(R u71 Z2019 71),Z3506,(R (R Z5509 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6898,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1234 u84 84),(R u126 (R u110 Z2386 110) 126),Z3862⟩,⟨⟨Z483,Z7123,Z483,Z483⟩,(R u62 Z1510 62),(R (R Z2717 u84 84) u100 100),(R (R Z4913 u20 20) u84 84)⟩,⟨⟨(R u110 Z687 110),Z7392,(R u110 Z687 110),(R u110 Z687 110)⟩,Z1803,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5141 u20 20) u84 84)⟩,⟨⟨Z1050,Z7818,Z1050,Z1050⟩,(R Z2078 u100 100),Z3591,(R (R Z5653 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5772,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1123 u94 94),Z2171,Z3665⟩,⟨⟨(R u7 Z341 7),(R Z6938 u80 80),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1339 u94 94) u122 122),Z2454,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z7198 u80 80),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1585,Z2878,Z5040⟩,⟨⟨(R Z754 u80 80),(R Z7471 u80 80),(R Z754 u80 80),(R Z754 u80 80)⟩,Z1931,Z3385,Z5316⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6749 u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1158 71),(R u43 Z2249 43),Z3733⟩,⟨⟨(R u65 Z415 65),Z7027,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1390 u92 92),Z2613,Z4782⟩,⟨⟨Z574,Z7264,Z574,Z574⟩,(R Z1630 u64 64),(R (R Z2926 u118 118) u128 128),(R (R Z5081 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z7682,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1990 7),Z3469,Z5398⟩⟩,⟨⟨⟨Z267,Z6885,Z267,Z267⟩,Z1210,(R (R Z2316 u46 46) u61 61),Z3827⟩,⟨⟨Z461,(R Z7069 u80 80),Z461,Z461⟩,Z1461,Z2659,(R (R Z4844 u36 36) u100 100)⟩,⟨⟨(R Z646 u69 69),(R Z7293 u80 80),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u65 Z1703 65),Z3071,(R (R Z5120 u20 20) u84 84)⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z7769,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z2030,Z3524,Z5519⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6906,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u121 Z1265 121),(R u126 (R u110 Z2393 110) 126),Z3873⟩,⟨⟨Z488,Z7149,Z488,Z488⟩,(R u62 Z1518 62),(R (R (R u117 Z2769 117) u118 118) u125 125),Z4923⟩,⟨⟨(R u7 Z707 7),(R Z7439 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),Z3328,(R (R Z5154 u20 20) u84 84)⟩,⟨⟨(R u117 Z1058 117),Z7826,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2083,Z3611,(R (R Z5665 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6029,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1128 u94 94) u118 118),(R u43 Z2194 43),Z3690⟩,⟨⟨(R u71 Z361 71),(R Z6945 u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 Z1347 28),(R (R Z2475 u46 46) u64 64),(R (R Z4751 u20 20) u84 84)⟩,⟨⟨Z551,Z7231,Z551,Z551⟩,(R Z1601 u127 127),Z2890,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨Z777,(R Z7482 u80 80),Z777,Z777⟩,Z1951,Z3415,Z5342⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6789 u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1167 71),Z2258,Z3760⟩,⟨⟨(R u65 Z424 65),Z7032,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1397 28),Z2623,Z4797⟩,⟨⟨(R (R Z593 u80 80) u92 92),Z7269,(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R u57 Z2948 57) u59 59) u61 61),(R (R (R (R Z5090 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R Z859 u113 113),Z7702,(R Z859 u113 113),(R Z859 u113 113)⟩,(R u7 Z1996 7),Z3473,(R (R Z5431 u36 36) u100 100)⟩⟩,⟨⟨⟨Z287,Z6889,Z287,Z287⟩,Z1223,Z2334,Z3833⟩,⟨⟨Z472,(R Z7075 u80 80),Z472,Z472⟩,(R (R Z1495 u94 94) u125 125),(R Z2665 u113 113),Z4860⟩,⟨⟨(R Z651 u69 69),(R Z7300 u80 80),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u114 Z1744 114),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R (R Z5127 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z7787,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2054,Z3547,(R (R Z5587 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6912,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1274 121),(R u43 Z2402 43),Z3877⟩,⟨⟨Z492,Z7157,Z492,Z492⟩,Z1554,(R u62 Z2787 62),Z4938⟩,⟨⟨(R u7 Z716 7),(R Z7453 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1894 u5 5) u53 53),Z3352,(R (R Z5176 u20 20) u84 84)⟩,⟨⟨Z1076,Z7834,Z1076,Z1076⟩,(R u121 Z2117 121),Z3632,(R (R Z5685 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5715,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1100,Z7850,Z1100,Z1100⟩,(R Z2157 u46 46),Z3644⟩,⟨⟨Z334,Z6919,Z334,Z334⟩,Z1282,(R u63 (R u43 Z2413 43) 63),Z3882⟩,⟨⟨Z522,Z7167,Z522,Z522⟩,(R u63 Z1568 63),(R u117 Z2852 117),Z4950⟩,⟨⟨(R u7 Z725 7),(R Z7460 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u117 Z1909 117),Z3372,(R (R Z5196 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6715,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1139 7),(R u43 Z2207 43),Z3708⟩,⟨⟨(R u71 Z370 71),Z6988,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1381,(R (R Z2505 u80 80) u128 128),(R (R Z4757 u20 20) u84 84)⟩,⟨⟨(R u28 Z558 28),Z7244,(R u28 Z558 28),(R u28 Z558 28)⟩,Z1606,(R Z2903 u64 64),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨Z811,Z7602,Z811,Z811⟩,(R u110 Z1968 110),Z3430,(R (R Z5355 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),Z6866,(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,(R u71 Z1175 71),(R (R Z2290 u100 100) u107 107),Z3799⟩,⟨⟨Z436,Z7048,Z436,Z436⟩,(R u28 Z1406 28),Z2646,Z4828⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z7278,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,(R u1 Z1669 1),(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z5103 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u114 Z908 114),Z7714,(R u114 Z908 114),(R u114 Z908 114)⟩,(R u71 Z2013 71),Z3501,(R (R Z5444 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6895,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1231 u84 84),(R u126 (R u110 Z2380 110) 126),Z3859⟩,⟨⟨Z480,Z7119,Z480,Z480⟩,(R u62 Z1504 62),(R u114 Z2693 114),(R (R Z4905 u20 20) u84 84)⟩,⟨⟨Z663,Z7379,Z663,Z663⟩,(R Z1760 u100 100),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R (R (R Z5135 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R (R Z1046 u5 5) u53 53),Z7802,(R (R Z1046 u5 5) u53 53),(R (R Z1046 u5 5) u53 53)⟩,Z2072,Z3585,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5766,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1105,Z2166,Z3651⟩,⟨⟨(R u7 Z338 7),(R Z6933 u80 80),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1322,(R Z2451 u127 127),Z3886⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R Z7194 u80 80),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,Z1581,(R u117 Z2863 117),(R (R Z5000 u36 36) u100 100)⟩,⟨⟨(R u71 Z748 71),(R Z7467 u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1924,Z3380,(R (R Z5235 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6732,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1146 7),(R u43 Z2245 43),Z3716⟩,⟨⟨(R u1 Z392 1),Z7017,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1387,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R Z4765 u20 20) u84 84)⟩,⟨⟨Z564,Z7260,Z564,Z564⟩,Z1614,Z2914,(R (R Z5077 u20 20) u84 84)⟩,⟨⟨(R u1 Z823 1),Z7669,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1984 7),Z3449,(R (R Z5361 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),Z6879,(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,(R Z1205 u20 20),(R Z2294 u100 100),Z3824⟩,⟨⟨Z456,Z7059,Z456,Z456⟩,(R u28 (R Z1415 u20 20) 28),Z2656,(R (R Z4839 u36 36) u100 100)⟩,⟨⟨(R Z625 u5 5),Z7286,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u65 Z1694 65),(R u121 Z3048 121),(R (R Z5116 u20 20) u84 84)⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z7727,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u71 Z2021 71),Z3517,Z5511⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6899,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1235,(R u126 (R u110 Z2388 110) 126),Z3863⟩,⟨⟨Z485,Z7124,Z485,Z485⟩,(R u62 Z1513 62),(R u117 Z2761 117),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u110 Z696 110),(R Z7435 u80 80),(R u110 Z696 110),(R u110 Z696 110)⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),Z3318,(R (R Z5145 u20 20) u84 84)⟩,⟨⟨(R u117 Z1053 117),Z7822,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R Z2079 u100 100),Z3606,(R (R Z5656 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5818,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1124 u94 94) u118 118),(R u110 Z2173 110),Z3670⟩,⟨⟨(R u7 Z342 7),(R Z6939 u80 80),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2461,Z4740⟩,⟨⟨Z546,(R Z7199 u80 80),Z546,Z546⟩,Z1590,Z2884,(R (R Z5057 u20 20) u84 84)⟩,⟨⟨Z770,(R Z7473 u80 80),Z770,Z770⟩,Z1934,Z3386,Z5333⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6760,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1161 71),(R u43 Z2252 43),Z3735⟩,⟨⟨(R u65 Z418 65),Z7028,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1391 u92 92),Z2616,(R (R Z4787 u36 36) u100 100)⟩,⟨⟨Z576,Z7265,Z576,Z576⟩,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z2928 u118 118) u128 128),(R (R Z5085 u20 20) u84 84)⟩,⟨⟨(R u65 Z849 65),Z7698,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1992 7),Z3470,Z5401⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6886 u80 80),(R Z268 u5 5),(R Z268 u5 5)⟩,Z1212,(R (R Z2318 u46 46) u61 61),Z3829⟩,⟨⟨Z467,(R Z7071 u80 80),Z467,Z467⟩,(R Z1469 u61 61),(R Z2660 u113 113),(R (R Z4846 u36 36) u100 100)⟩,⟨⟨(R Z647 u69 69),(R Z7294 u80 80),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1706 u113 113),(R (R Z3092 u59 59) u64 64),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨(R Z943 u3 3),Z7777,(R Z943 u3 3),(R Z943 u3 3)⟩,Z2044,Z3531,(R (R Z5524 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6909,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R u121 Z1268 121),(R u126 (R u110 Z2394 110) 126),Z3874⟩,⟨⟨Z489,Z7151,Z489,Z489⟩,(R u62 Z1519 62),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z4924⟩,⟨⟨(R u7 Z710 7),(R Z7440 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1817 u67 67) u107 107),Z3335,(R (R Z5155 u20 20) u84 84)⟩,⟨⟨(R u117 Z1064 117),Z7827,(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u57 (R u43 Z2086 43) 57),Z3613,(R (R Z5669 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z6085,Z35,Z35⟩,Z1129,(R u43 Z2196 43),Z3691⟩,⟨⟨(R u71 Z363 71),Z6968,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1349 28),(R (R Z2477 u46 46) u64 64),(R (R Z4752 u20 20) u84 84)⟩,⟨⟨(R u28 Z552 28),Z7239,(R u28 Z552 28),(R u28 Z552 28)⟩,(R Z1602 u127 127),Z2897,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨Z779,(R Z7483 u80 80),Z779,Z779⟩,(R u110 Z1955 110),Z3422,Z5344⟩⟩,⟨⟨⟨Z141,(R Z6790 u80 80),Z141,Z141⟩,(R u71 Z1169 71),Z2280,Z3762⟩,⟨⟨(R u65 Z427 65),Z7033,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u28 Z1398 28),Z2632,Z4800⟩,⟨⟨(R Z594 u80 80),Z7271,(R Z594 u80 80),(R Z594 u80 80)⟩,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R u121 Z2956 121),(R (R Z5094 u20 20) u84 84)⟩,⟨⟨Z864,Z7704,Z864,Z864⟩,(R u7 Z1997 7),Z3488,Z5433⟩⟩,⟨⟨⟨Z290,Z6890,Z290,Z290⟩,Z1224,Z2336,Z3837⟩,⟨⟨Z476,(R Z7077 u80 80),Z476,Z476⟩,(R (R Z1496 u94 94) u125 125),Z2666,Z4866⟩,⟨⟨Z652,(R Z7303 u80 80),Z652,Z652⟩,(R u114 Z1746 114),(R (R Z3121 u92 92) u122 122),(R (R (R (R Z5128 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7788,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R Z2055 u36 36),Z3550,(R (R Z5588 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6913,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1276 121),(R u63 Z2404 63),Z3878⟩,⟨⟨Z493,Z7158,Z493,Z493⟩,(R u63 Z1557 63),(R u62 Z2792 62),Z4939⟩,⟨⟨(R u7 Z719 7),(R Z7454 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1895 u5 5) u53 53),Z3353,(R (R Z5185 u20 20) u84 84)⟩,⟨⟨Z1077,Z7843,Z1077,Z1077⟩,(R u121 Z2119 121),Z3633,(R (R Z5690 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5730,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1101,(R Z2159 u46 46),Z3645⟩,⟨⟨(R u7 Z335 7),Z6923,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1288,(R (R Z2448 u107 107) u127 127),Z3883⟩,⟨⟨Z525,Z7169,Z525,Z525⟩,(R u63 Z1569 63),(R u117 Z2854 117),Z4966⟩,⟨⟨(R u71 Z742 71),(R Z7461 u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u117 Z1911 117),Z3373,Z5206⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6716 u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1141 7),(R (R u43 Z2212 43) u59 59),Z3710⟩,⟨⟨(R Z386 u80 80),Z6991,(R Z386 u80 80),(R Z386 u80 80)⟩,Z1384,(R u114 Z2602 114),(R (R Z4758 u20 20) u84 84)⟩,⟨⟨(R u28 Z560 28),Z7247,(R u28 Z560 28),(R u28 Z560 28)⟩,(R u28 Z1607 28),(R Z2904 u64 64),(R (R Z5073 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z7627,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1973 u118 118),Z3443,(R (R Z5356 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z6874,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,Z1182,(R Z2291 u107 107),Z3818⟩,⟨⟨Z440,Z7052,Z440,Z440⟩,(R u28 Z1407 28),Z2647,Z4833⟩,⟨⟨Z599,Z7282,Z599,Z599⟩,(R u1 Z1672 1),(R u62 (R u57 Z2971 57) 62),(R (R Z5105 u20 20) u84 84)⟩,⟨⟨(R u114 Z909 114),Z7717,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u71 Z2016 71),Z3503,(R (R Z5447 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z6896,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1232,(R u126 (R u110 Z2382 110) 126),Z3860⟩,⟨⟨Z481,Z7120,Z481,Z481⟩,(R u62 Z1507 62),(R u114 Z2694 114),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R Z677 u46 46),Z7382,(R Z677 u46 46),(R Z677 u46 46)⟩,Z1765,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R (R (R Z5136 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R (R Z1047 u5 5) u53 53),Z7812,(R (R Z1047 u5 5) u53 53),(R (R Z1047 u5 5) u53 53)⟩,Z2076,Z3586,Z5615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5769,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1108,(R u110 Z2167 110),Z3661⟩,⟨⟨(R u7 Z339 7),(R Z6935 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z2452 u107 107) u127 127),(R (R Z4733 u20 20) u84 84)⟩,⟨⟨(R (R Z543 u67 67) u107 107),(R Z7195 u80 80),(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,Z1582,(R u117 Z2864 117),Z5019⟩,⟨⟨(R u71 Z749 71),(R Z7469 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1925,Z3382,Z5237⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6733 u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1148 7),(R u43 Z2246 43),Z3719⟩,⟨⟨(R u1 Z398 1),Z7018,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1388 u92 92),(R (R (R u114 (R Z2611 u113 113) 114) u118 118) u122 122),(R (R Z4766 u20 20) u84 84)⟩,⟨⟨(R u28 Z565 28),Z7261,(R u28 Z565 28),(R u28 Z565 28)⟩,(R u28 Z1618 28),Z2923,(R (R Z5078 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z7672,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1986 7),Z3454,Z5371⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),Z6882,(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,Z1206,Z2295,Z3825⟩,⟨⟨Z459,Z7064,Z459,Z459⟩,(R u28 (R Z1419 u20 20) 28),Z2657,(R (R Z4841 u36 36) u100 100)⟩,⟨⟨Z628,Z7287,Z628,Z628⟩,(R u65 Z1698 65),(R u121 Z3059 121),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z7728,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u71 Z2022 71),Z3519,Z5513⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6900,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u57 Z1239 57),(R u126 (R u110 Z2390 110) 126),Z3866⟩,⟨⟨Z486,Z7127,Z486,Z486⟩,(R u62 Z1515 62),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z7436 u80 80),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,(R (R Z1814 u67 67) u100 100),Z3322,(R (R Z5146 u20 20) u84 84)⟩,⟨⟨Z1054,Z7823,Z1054,Z1054⟩,(R Z2081 u100 100),Z3609,(R (R Z5660 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5821,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1126 u94 94) u118 118),(R u110 Z2180 110),Z3677⟩,⟨⟨(R u7 Z343 7),(R Z6941 u80 80),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1341,Z2463,Z4748⟩,⟨⟨Z547,(R Z7201 u80 80),Z547,Z547⟩,Z1591,Z2885,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z771,(R Z7479 u80 80),Z771,Z771⟩,Z1937,Z3388,Z5338⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6761,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1163 71),Z2254,Z3756⟩,⟨⟨(R u65 Z421 65),Z7030,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1392 u92 92),Z2619,Z4788⟩,⟨⟨Z581,Z7266,Z581,Z581⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2929 u128 128),(R (R Z5086 u20 20) u84 84)⟩,⟨⟨(R u65 Z851 65),Z7700,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1993 7),Z3471,Z5415⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6887,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1217,(R u110 Z2323 110),Z3830⟩,⟨⟨Z469,(R Z7073 u80 80),Z469,Z469⟩,Z1484,(R Z2661 u113 113),(R (R Z4847 u36 36) u100 100)⟩,⟨⟨(R Z649 u69 69),(R Z7296 u80 80),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1712,Z3105,(R (R Z5124 u20 20) u84 84)⟩,⟨⟨Z954,Z7778,Z954,Z954⟩,(R Z2052 u36 36),Z3545,(R (R Z5530 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6910,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1270 121),(R u110 Z2396 110),Z3875⟩,⟨⟨Z490,Z7153,Z490,Z490⟩,(R u62 Z1520 62),(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R Z4925 u36 36) u100 100)⟩,⟨⟨(R u7 Z713 7),(R Z7441 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1871,Z3337,(R (R Z5165 u20 20) u84 84)⟩,⟨⟨(R u117 Z1067 117),Z7829,(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R u57 Z2089 57),Z3619,(R (R Z5670 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6333 u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1132 7),(R u43 Z2198 43),Z3694⟩,⟨⟨(R u71 Z364 71),Z6983,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1358,(R (R Z2480 u46 46) u64 64),(R (R Z4753 u20 20) u84 84)⟩,⟨⟨Z553,Z7240,Z553,Z553⟩,(R Z1603 u127 127),(R Z2899 u64 64),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨Z780,(R Z7485 u80 80),Z780,Z780⟩,Z1957,Z3425,Z5350⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z6815,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u71 Z1171 71),Z2284,Z3763⟩,⟨⟨(R u65 Z428 65),(R Z7038 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u28 Z1400 28),(R Z2635 u59 59),(R (R Z4801 u36 36) u100 100)⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z7273,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,Z1659,(R u121 Z2957 121),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z7705,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,(R u71 Z2007 71),Z3489,Z5435⟩⟩,⟨⟨⟨Z293,Z6892,Z293,Z293⟩,Z1228,Z2339,Z3839⟩,⟨⟨Z477,(R Z7078 u80 80),Z477,Z477⟩,(R (R Z1497 u94 94) u125 125),Z2671,Z4876⟩,⟨⟨Z653,Z7336,Z653,Z653⟩,(R u114 Z1755 114),(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R (R Z5130 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z7791,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2058,Z3551,(R (R Z5591 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6914,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1277 121),(R u63 (R u43 Z2407 43) 63),Z3879⟩,⟨⟨(R u43 Z503 43),Z7163,(R u43 Z503 43),(R u43 Z503 43)⟩,(R u63 Z1560 63),Z2825,(R (R Z4940 u36 36) u100 100)⟩,⟨⟨(R u7 Z720 7),(R Z7456 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1897 u5 5) u53 53),Z3355,(R (R Z5190 u20 20) u84 84)⟩,⟨⟨Z1078,Z7844,Z1078,Z1078⟩,(R u121 Z2126 121),Z3635,(R (R Z5691 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5736,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1102,(R Z2162 u46 46),Z3647⟩,⟨⟨(R u7 Z336 7),Z6928,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u28 Z1302 28),(R Z2449 u107 107),Z3884⟩,⟨⟨Z531,Z7183,Z531,Z531⟩,Z1574,(R u117 Z2855 117),(R (R Z4979 u36 36) u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z7464 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u117 Z1914 117),Z3375,Z5222⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6727,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1143 7),Z2242,Z3713⟩,⟨⟨Z387,Z7012,Z387,Z387⟩,Z1385,(R (R (R u114 (R Z2607 u113 113) 114) u118 118) u122 122),(R (R Z4760 u20 20) u84 84)⟩,⟨⟨(R u28 Z562 28),Z7257,(R u28 Z562 28),(R u28 Z562 28)⟩,(R u28 Z1611 28),Z2910,(R (R Z5075 u20 20) u84 84)⟩,⟨⟨(R u1 Z817 1),Z7636,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1977,Z3445,(R (R Z5358 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z6875,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,Z1197,(R (R Z2292 u100 100) u107 107),Z3821⟩,⟨⟨Z452,Z7054,Z452,Z452⟩,(R u28 Z1410 28),Z2648,Z4836⟩,⟨⟨Z609,Z7283,Z609,Z609⟩,(R u65 Z1689 65),(R u62 (R u57 Z2972 57) 62),(R (R Z5113 u20 20) u84 84)⟩,⟨⟨(R u114 Z910 114),Z7723,(R u114 Z910 114),(R u114 Z910 114)⟩,(R u71 Z2018 71),Z3505,(R (R Z5452 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6897,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1233 u84 84),(R u126 (R u110 Z2384 110) 126),Z3861⟩,⟨⟨Z482,Z7121,Z482,Z482⟩,(R u62 Z1509 62),(R u114 Z2703 114),(R (R (R (R Z4909 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R u110 Z685 110),Z7388,(R u110 Z685 110),(R u110 Z685 110)⟩,(R (R Z1788 u3 3) u36 36),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z5138 u20 20) u84 84)⟩,⟨⟨(R (R Z1049 u5 5) u53 53),Z7814,(R (R Z1049 u5 5) u53 53),(R (R Z1049 u5 5) u53 53)⟩,(R Z2077 u100 100),Z3589,Z5635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5771,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1114,(R u110 Z2169 110),Z3663⟩,⟨⟨(R u7 Z340 7),(R Z6937 u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z2453 u107 107) u127 127),Z4735⟩,⟨⟨(R (R Z544 u67 67) u107 107),(R Z7197 u80 80),(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,Z1584,(R Z2876 u127 127),Z5034⟩,⟨⟨(R u71 Z751 71),(R Z7470 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1928,Z3384,Z5240⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6744,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1149 7),(R u43 Z2248 43),Z3722⟩,⟨⟨(R u1 Z401 1),Z7021,(R u1 Z401 1),(R u1 Z401 1)⟩,(R Z1389 u92 92),(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R Z4772 u36 36) u100 100)⟩,⟨⟨(R u28 Z566 28),Z7262,(R u28 Z566 28),(R u28 Z566 28)⟩,(R u28 Z1623 28),(R (R Z2925 u118 118) u128 128),(R (R Z5080 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),Z7681,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1987 7),Z3458,Z5380⟩⟩,⟨⟨⟨Z247,Z6884,Z247,Z247⟩,(R Z1207 u20 20),Z2310,Z3826⟩,⟨⟨Z460,(R Z7068 u80 80),Z460,Z460⟩,Z1447,Z2658,(R (R Z4842 u36 36) u100 100)⟩,⟨⟨Z632,Z7289,Z632,Z632⟩,(R u65 Z1700 65),(R (R Z3069 u107 107) u127 127),(R (R Z5119 u20 20) u84 84)⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z7729,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u71 Z2023 71),Z3521,Z5514⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6902 u80 80),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u57 Z1242 57),(R u126 (R u110 Z2391 110) 126),Z3868⟩,⟨⟨Z487,Z7145,Z487,Z487⟩,(R u62 Z1516 62),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z4921⟩,⟨⟨Z705,(R Z7437 u80 80),Z705,Z705⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),Z3326,(R (R Z5150 u20 20) u84 84)⟩,⟨⟨(R u117 Z1056 117),Z7824,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R Z2082 u100 100),Z3610,(R (R Z5661 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5835,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1127 u94 94) u118 118),(R Z2186 u122 122),Z3689⟩,⟨⟨(R u7 Z344 7),(R Z6942 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 Z1346 28),Z2472,Z4749⟩,⟨⟨(R u28 Z549 28),Z7223,(R u28 Z549 28),(R u28 Z549 28)⟩,Z1600,Z2888,(R (R (R (R Z5061 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨Z774,(R Z7480 u80 80),Z774,Z774⟩,(R Z1948 u46 46),Z3390,(R (R Z5340 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6764 u80 80),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1165 71),Z2255,Z3759⟩,⟨⟨(R u65 Z422 65),Z7031,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u28 Z1395 28),Z2620,Z4792⟩,⟨⟨Z587,Z7267,Z587,Z587⟩,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z2930 u118 118) u128 128),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z7701,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1995 7),Z3472,Z5429⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6888,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1222,(R u110 Z2325 110),Z3831⟩,⟨⟨Z470,(R Z7074 u80 80),Z470,Z470⟩,Z1487,(R Z2663 u113 113),Z4857⟩,⟨⟨(R Z650 u69 69),(R Z7298 u80 80),(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R Z1735 u36 36) u50 50),(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R Z5125 u20 20) u84 84)⟩,⟨⟨Z958,Z7779,Z958,Z958⟩,(R Z2053 u36 36),Z3546,Z5567⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6911,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1271 121),Z2401,Z3876⟩,⟨⟨Z491,Z7154,Z491,Z491⟩,Z1553,(R u62 Z2786 62),Z4927⟩,⟨⟨(R u7 Z714 7),(R Z7443 u80 80),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1893 u5 5),Z3351,(R (R Z5170 u20 20) u84 84)⟩,⟨⟨(R Z1070 u69 69),Z7831,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u57 (R u43 Z2095 43) 57),Z3620,(R (R Z5680 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6337 u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1135 7),(R u43 Z2200 43),Z3696⟩,⟨⟨(R u71 Z366 71),Z6984,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1378,Z2485,(R (R Z4755 u20 20) u84 84)⟩,⟨⟨(R u28 Z554 28),Z7241,(R u28 Z554 28),(R u28 Z554 28)⟩,(R Z1604 u127 127),(R Z2900 u64 64),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨Z783,Z7557,Z783,Z783⟩,(R u110 Z1961 110),Z3427,(R (R Z5352 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z6859,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R u71 Z1172 71),Z2287,Z3789⟩,⟨⟨(R u65 Z430 65),Z7042,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u28 Z1401 28),Z2644,Z4824⟩,⟨⟨(R Z596 u92 92),Z7274,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u1 Z1663 1),(R u121 Z2963 121),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R u114 Z897 114),Z7708,(R u114 Z897 114),(R u114 Z897 114)⟩,(R u71 Z2010 71),Z3498,Z5436⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6893,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1229 u84 84),(R Z2347 u125 125),Z3854⟩,⟨⟨Z478,(R Z7081 u80 80),Z478,Z478⟩,(R (R Z1498 u94 94) u125 125),(R (R (R Z2689 u20 20) u36 36) u50 50),Z4887⟩,⟨⟨Z654,Z7346,Z654,Z654⟩,(R u114 Z1757 114),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R (R (R Z5131 u20 20) u36 36) u84 84) u100 100)⟩,⟨⟨(R Z969 u67 67),Z7793,(R Z969 u67 67),(R Z969 u67 67)⟩,Z2059,Z3563,(R (R Z5595 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6916,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1279 121),(R u43 Z2408 43),Z3880⟩,⟨⟨(R u43 Z512 43),Z7164,(R u43 Z512 43),(R u43 Z512 43)⟩,(R u63 Z1563 63),(R u63 Z2830 63),Z4944⟩,⟨⟨(R u7 Z722 7),(R Z7457 u80 80),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u117 Z1903 117),Z3357,Z5194⟩,⟨⟨Z1079,Z7845,Z1079,Z1079⟩,(R u121 Z2128 121),Z3637,(R (R Z5705 u36 36) u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22339 ok22339)
