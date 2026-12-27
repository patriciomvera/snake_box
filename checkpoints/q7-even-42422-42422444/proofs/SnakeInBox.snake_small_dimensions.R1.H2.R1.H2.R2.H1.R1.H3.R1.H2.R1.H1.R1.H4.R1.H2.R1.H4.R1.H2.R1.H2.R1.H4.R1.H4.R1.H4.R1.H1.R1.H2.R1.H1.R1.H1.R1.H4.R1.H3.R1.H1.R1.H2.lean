import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s32328 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 126455917625396) (lf 12148056197) (lf 12148056197)) (node (lf 12249124497688531386436) (lf 909820591069544490) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 9076870068535266164902)) (node (node (lf 918828892453707908) (lf 3219847) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 792728653582860428) (lf 8265096208204882935862) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530437) (lf 7453160222693544607756) (lf 119311307530437) (lf 119311307530437)) (lf 1974385)) (node (node (lf 84022336846697872777953286) (lf 9150503878454858579992) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120623157) (lf 136353133035596) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930391) (lf 7969903251635556663322) (lf 136904298930391) (lf 136904298930391)) (lf 136905708339416)) (node (node (lf 18143888236557) (lf 7896026213243641315372) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295801989) (lf 9150593979034708475980) (lf 14295801989) (lf 14295801989)) (node (lf 1585320401457315872) (lf 7969885260326791331908) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277089))) (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 126456052375714) (lf 8265060178308352278580) (lf 126456052375714) (lf 126456052375714)) (node (lf 6376005711) (lf 7453151213295266594824) (lf 6376005711) (lf 6376005711)) (lf 2040041)) (node (node (lf 1204243) (lf 15435874315) (lf 1204243) (lf 1204243)) (node (lf 3959857203) (lf 12482838586) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 7674755338759085572108) (lf 52232641372183) (lf 52232641372183)) (lf 1085498367650955440)) (node (node (lf 18143619768329) (lf 7822194192156302082076) (lf 18143619768329) (lf 18143619768329)) (node (lf 102816351084699) (lf 128657491050586) (lf 102816351084699) (lf 102816351084699)) (node (lf 12765696389844703002698) (lf 7969930276531855818784) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 15973728446)) (node (node (lf 2214846491) (lf 117659287601196) (lf 2214846491) (lf 2214846491)) (node (lf 15436792007) (lf 8855491114249139077204) (lf 15436792007) (lf 15436792007)) (node (lf 1892579) (lf 8560226109981379395658) (lf 1892579) (lf 1892579)) (lf 3522861))) (node (node (node (lf 11074117765) (lf 3457383) (lf 11074117765) (lf 11074117765)) (node (lf 127555161325704) (lf 8855446060660679245876) (lf 127555161325704) (lf 127555161325704)) (node (lf 62127843418185) (lf 7674593206973476683784) (lf 62127843418185) (lf 62127843418185)) (lf 1062978719843958954)) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074901) (lf 7896161328929044070458) (lf 4094074901) (lf 4094074901)) (node (lf 135804653068439) (lf 7453376399873705295892) (lf 135804653068439) (lf 135804653068439)) (lf 2023635)) (node (node (lf 84122774184073) (lf 123155772080156) (lf 84122774184073) (lf 84122774184073)) (node (lf 174826577117214) (lf 1080976068271767624) (lf 174826577117214) (lf 174826577117214)) (node (lf 999919527894007962) (lf 7674737338654227218470) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326217)) (node (node (lf 10805813401) (lf 9150503889449974857772) (lf 10805813401) (lf 10805813401)) (node (lf 48933166948361) (lf 9150621011627589025888) (lf 48933166948361) (lf 48933166948361)) (lf 129757943185604) (lf 3359035))) (node (node (node (lf 1253513) (lf 3482023) (lf 1253513) (lf 1253513)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 5682263784414951669772) (lf 14430150867) (lf 14430150867)) (lf 1941709)) (node (node (lf 99516071190661) (lf 119856968712216) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307581975) (lf 13690830920) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 7453367393773962166294) (lf 66526426882121) (lf 66526426882121)) (lf 2040055)) (node (node (lf 50031738740763) (lf 9150593952646429409308) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 1117012562409111624) (lf 15235342531) (lf 15235342531)) (node (lf 53332690001951) (lf 8191264189316566958122) (lf 53332690001951) (lf 53332690001951)) (lf 3277079)) (node (node (lf 11476983971) (lf 9150666019036560490540) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 972854493581082636) (lf 120410282221763) (lf 120410282221763)) (lf 108203214782563847118569510) (lf 3227975)))) (node (node (node (node (lf 155659) (lf 3342673) (lf 155659) (lf 155659)) (node (lf 12148121765) (lf 918833285130944564) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082885) (lf 972881981371777086) (lf 114912724082885) (lf 114912724082885)) (lf 62129454243913)) (node (node (lf 1216014782356865030) (lf 3441021) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 1062946280693858444) (lf 8043744286519220420662) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237781) (lf 7969687071156861091852) (lf 121510599237781) (lf 121510599237781)) (lf 62129856716849)) (node (node (lf 84023517546408279781031942) (lf 9150548914451132366872) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 171531867439128) (lf 126458065109076) (lf 171531867439128) (lf 171531867439128)) (node (lf 123709622493337) (lf 7453250305681208459296) (lf 123709622493337) (lf 123709622493337)) (lf 1007725)) (node (node (lf 33537319477269) (lf 8855256905078282829868) (lf 33537319477269) (lf 33537319477269)) (node (lf 56630687899719) (lf 9150639015030982262860) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025179297) (lf 7969930296323065118788) (lf 123710025179297) (lf 123710025179297)) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 11879637129) (lf 8265096207105371308084) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 7453160220494521352200) (lf 7449731147) (lf 7449731147)) (lf 109412288176133265261412394)) (node (node (lf 10134659219) (lf 123151745351687) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215052822) (lf 8781559983183671934988) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 958515)) (node (node (lf 48929945346057) (lf 9150395794262824747036) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816283967642) (lf 128657893703776) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610379350219) (lf 7453340379872779288612) (lf 122610379350219) (lf 122610379350219)) (lf 3195139)) (node (node (lf 2080595991) (lf 128654404042796) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 9150566962934502342742) (lf 57729259987013) (lf 57729259987013)) (lf 15772475619) (lf 3260721))) (node (node (node (lf 13221798021) (lf 3391851) (lf 13221798021) (lf 13221798021)) (node (lf 10994520700901422022666) (lf 8855491096656953032756) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 12396716465226540220488) (lf 7305793433487435923464) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 7315742797)) (node (node (lf 46732801122309) (lf 9150395792063801491480) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148162724) (lf 8265105217603160948794) (lf 12148162724) (lf 12148162724)) (node (lf 9076798002144061571222) (lf 7969903248337021779988) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1728691)) (node (node (lf 119307280507017) (lf 136349911810076) (lf 119307280507017) (lf 119307280507017)) (node (lf 1597507) (lf 1008922871206674504) (lf 1597507) (lf 1597507)) (node (lf 14832853149) (lf 8191264187117543702566) (lf 14832853149) (lf 14832853149)) (lf 3260685)) (node (node (lf 123156108116120) (lf 9150539918246993887276) (lf 123156108116120) (lf 123156108116120)) (node (lf 57729796874249) (lf 9150639029324633423974) (lf 57729796874249) (lf 57729796874249)) (lf 129757942939812) (lf 3506491))) (node (node (node (lf 614411) (lf 3424627) (lf 614411) (lf 614411)) (node (lf 59926672416811) (lf 954863182198407222) (lf 59926672416811) (lf 59926672416811)) (node (lf 14698602707) (lf 6272559594774731063308) (lf 14698602707) (lf 14698602707)) (lf 62129856929895)) (node (node (lf 117108525670533) (lf 131951596797976) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 15033172040) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769429) (lf 7674755344256643710998) (lf 66526963769429) (lf 66526963769429)) (lf 2023655)) (node (node (lf 85232590957989897410068490) (lf 9150666010240467468316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 1117019159478976584) (lf 1613893) (lf 1613893)) (node (lf 12913148743045081579550) (lf 7453367408067613327408) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3195163)) (node (node (lf 15235113123) (lf 8486322028001467220020) (lf 15235113123) (lf 15235113123)) (node (lf 119860459299010) (lf 909809595953266710) (lf 119860459299010) (lf 119860459299010)) (lf 128108608413863) (lf 3408201)))) (node (node (node (node (lf 548883) (lf 3473749) (lf 548883) (lf 548883)) (node (lf 1324087979878400006) (lf 1008905279020531764) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 8707854109071898132676) (lf 972891876573773904) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1621361844068098120)) (node (node (lf 1712269) (lf 3383707) (lf 1712269) (lf 1712269)) (node (lf 167133284016172) (lf 8265123229802647207990) (lf 167133284016172) (lf 167133284016172)) (node (lf 990910679573217428) (lf 7453223273088327909388) (lf 990910679573217428) (lf 990910679573217428)) (lf 13577312605488510795824)) (node (node (lf 118209782145171) (lf 9150593950447406153752) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 119861129461846) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008925627905638552) (lf 7453367399271520305184) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 1933532)) (node (node (lf 10478020867438799912972) (lf 7527109346167288709164) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 98531217785703672605851654) (lf 8486466160781729382484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1013431976714764496) (lf 7969903275824812474438) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3326247))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 15637815461) (lf 8855401024664405458996) (lf 15637815461) (lf 15637815461)) (node (lf 100949364644900102929465414) (lf 7231844327605877866504) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 130307900137643)) (node (node (lf 10403111059) (lf 6346382606463792283672) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 131953878499386) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 7969687075554907602964) (lf 122610110881943) (lf 122610110881943)) (lf 974899)) (node (node (lf 1677893641) (lf 837755297430192156) (lf 1677893641) (lf 1677893641)) (node (lf 4094074925) (lf 131956831289446) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066955) (lf 8560262117887677497380) (lf 122610245066955) (lf 122610245066955)) (lf 3318163)) (node (node (lf 6375596055) (lf 1053936877918814252) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 9150666042126304673878) (lf 44535120453641) (lf 44535120453641)) (lf 15772442787) (lf 3424565))) (node (node (node (lf 581639) (lf 3244399) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 8264979114614571089974) (lf 129204227498147) (lf 129204227498147)) (node (lf 16174948557) (lf 7674737322161552801800) (lf 16174948557) (lf 16174948557)) (lf 7315497005)) (node (node (lf 99516071190675) (lf 7896026202248525037592) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 8634058113476532584506) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 7453178242589612261398) (lf 1777753) (lf 1777753)) (lf 958517)) (node (node (lf 972865490711134356) (lf 1116978477548503068) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5570617411) (lf 1117009263874179144) (lf 5570617411) (lf 5570617411)) (node (lf 14832804045) (lf 7453277332776530870314) (lf 14832804045) (lf 14832804045)) (lf 3244303)) (node (node (lf 2886000675) (lf 9150566939844758159404) (lf 2886000675) (lf 2886000675)) (node (lf 99135754527527676485861384) (lf 666609718516678668) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 65427989127207) (lf 3244351))) (node (node (node (lf 9887797112474035109892) (lf 3252619) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 26941055082509) (lf 1080963973643829302) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569875) (lf 7305577262904345001996) (lf 14698569875) (lf 14698569875)) (lf 1648379043718709326)) (node (node (lf 7822122132367603810436) (lf 963853888912949272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 16643981384) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 7969714100451206758426) (lf 66526426865689) (lf 66526426865689)) (lf 16577781943)) (node (node (lf 120409073868947) (lf 7822230229749414133804) (lf 120409073868947) (lf 120409073868947)) (node (lf 46734412128261) (lf 8634031101774372962380) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967070935) (lf 8191264192615101841456) (lf 14967070935) (lf 14967070935)) (lf 3391773)) (node (node (lf 11611185315) (lf 8264979113515059462196) (lf 11611185315) (lf 11611185315)) (node (lf 128657491845314) (lf 972862190162477082) (lf 128657491845314) (lf 128657491845314)) (lf 135805726941383) (lf 3195211)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 1116991671688036404) (lf 12282290339) (lf 12282290339)) (node (lf 8707854107422429315212) (lf 1071975466825269336) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175145191)) (node (node (lf 1450145) (lf 12214255623) (lf 1450145) (lf 1450145)) (node (lf 16174686381) (lf 9150593966940080570422) (lf 16174686381) (lf 16174686381)) (node (lf 1761367) (lf 7453340366678639755276) (lf 1761367) (lf 1761367)) (lf 132507192074449)) (node (node (lf 117659959230615) (lf 9150666008041444212760) (lf 117659959230615) (lf 117659959230615)) (node (lf 94905178115550791936065562) (lf 131955757547606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1117015867454554264) (lf 7969903254934091546656) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 16040845503)) (node (node (lf 990879889489084564) (lf 9150422824656682041388) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023044291) (lf 9150566961834990714964) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013430876934635680) (lf 8191327255104513048646) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3260715))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 127555161342116) (lf 8855419039062914973748) (lf 127555161342116) (lf 127555161342116)) (node (lf 53331750412361) (lf 7453223270889304653832) (lf 53331750412361) (lf 53331750412361)) (lf 129207851638955)) (node (node (lf 14161240211) (lf 6641602569237720039448) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 7896125300132025040954) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 7453250299084138692628) (lf 122609976631447) (lf 122609976631447)) (lf 811059)) (node (node (lf 48930482233353) (lf 112160655638556) (lf 48930482233353) (lf 48930482233353)) (node (lf 1432179320012849182) (lf 136355548954736) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 999920078253867210) (lf 7305793449980110340134) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211529)) (node (node (lf 1297054836638056472) (lf 7896125292435443646508) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 48933703852101) (lf 8855473103149164445786) (lf 48933703852101) (lf 48933703852101)) (lf 15235326117) (lf 3178809))) (node (node (node (lf 9740205143286557491204) (lf 3375473) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 128654404575394) (lf 116560447045686) (lf 128654404575394) (lf 128654404575394)) (node (lf 5839167571) (lf 8191264170624869285896) (lf 5839167571) (lf 5839167571)) (lf 15906726061)) (node (node (lf 117110136283283) (lf 10201137176) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309015) (lf 9150620990736868098106) (lf 4228309015) (lf 4228309015)) (node (lf 48934106603545) (lf 7453250300183650320406) (lf 48934106603545) (lf 48934106603545)) (lf 8121147447)) (node (node (lf 1269787) (lf 9150548916650155622428) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1080981565829988424) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 7969885246033140170794) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 11208532131) (lf 8855473077860397006892) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 909804098395127820) (lf 58829979623499) (lf 58829979623499)) (lf 65427854647335) (lf 3547567))) (node (node (node (lf 13758734477) (lf 3449251) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238057828838834188) (lf 8855355989767643299894) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12544308436063486623812) (lf 8191020978444014092300) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16175194347)) (node (node (lf 7822230220957885309060) (lf 1080947480969412632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1107986125593821334) (lf 123158993305676) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526426767385) (lf 7453277323980437848090) (lf 66526426767385) (lf 66526426767385)) (lf 8121032793)) (node (node (lf 981886983818403986) (lf 100067101294636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 14295802051) (lf 9150548943038434689100) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018337) (lf 7674755366246876266558) (lf 53332690018337) (lf 53332690018337)) (lf 3522845)) (node (node (lf 12148056227) (lf 116560312827956) (lf 12148056227) (lf 12148056227)) (node (lf 59928551710789) (lf 972867687720615972) (lf 59928551710789) (lf 59928551710789)) (lf 9076870068535266394310) (lf 3391821))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 1482917) (lf 128654940913716) (lf 1482917) (lf 1482917)) (node (lf 12249124497688531386380) (lf 909820591472197674) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 9076870067985174806694)) (node (node (lf 253963) (lf 3375485) (lf 253963) (lf 253963)) (node (lf 1062946280693907620) (lf 8486457137089800208438) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311307530389) (lf 7674521151578461880332) (lf 119311307530389) (lf 119311307530389)) (lf 62129856946257)) (node (node (lf 84023517438318590189256710) (lf 8265096191712208519192) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8120623129) (lf 117661971955796) (lf 8120623129) (lf 8120623129)) (node (lf 123709622509721) (lf 8560199061995336056858) (lf 123709622509721) (lf 123709622509721)) (lf 1007723)) (node (node (lf 33537319477275) (lf 8043600165833586163756) (lf 33537319477275) (lf 33537319477275)) (node (lf 954875284410613892) (lf 8855473095452583051340) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1585320401457250336) (lf 8560181070686570725444) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293473))) (node (node (node (lf 106663500726404) (lf 3440987) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879637157) (lf 8633995059783214399540) (lf 11879637157) (lf 11879637157)) (node (lf 7449747535) (lf 7969660047360073564168) (lf 7449747535) (lf 7449747535)) (lf 1925227)) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (node (lf 3959873587) (lf 112162668904506) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 7969903243938975268876) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1085497268139327664)) (node (node (lf 2214797335) (lf 8486276978811053899804) (lf 2214797335) (lf 2214797335)) (node (lf 104466155454634) (lf 131956025983066) (lf 104466155454634) (lf 104466155454634)) (node (lf 12765696389844703002650) (lf 7453232293481722200100) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 135255903944894)) (node (node (lf 2214846487) (lf 119858310889516) (lf 2214846487) (lf 2214846487)) (node (lf 126458200121538) (lf 9150639019429028773972) (lf 126458200121538) (lf 126458200121538)) (node (lf 1925347) (lf 8781587038866296668234) (lf 1925347) (lf 1925347)) (lf 3178801))) (node (node (node (lf 13221601413) (lf 3228009) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 9150593965840568942644) (lf 1400875) (lf 1400875)) (node (lf 62128917192781) (lf 7453250292487068925960) (lf 62128917192781) (lf 62128917192781)) (lf 1071985919098699946)) (node (node (lf 46732801155093) (lf 7896017195049270280216) (lf 46732801155093) (lf 46732801155093)) (node (lf 3557072917) (lf 8265096210403906191418) (lf 3557072917) (lf 3557072917)) (node (lf 135804116066455) (lf 7969885233938512265236) (lf 135804116066455) (lf 135804116066455)) (lf 2023603)) (node (node (lf 119307280507029) (lf 126454307012636) (lf 119307280507029) (lf 119307280507029)) (node (lf 1432179320012849182) (lf 1117004865827602504) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 15101305051) (lf 7969885243834116915238) (lf 15101305051) (lf 15101305051)) (lf 3178765)) (node (node (lf 123705863938201) (lf 7896161321232462676012) (lf 123705863938201) (lf 123705863938201)) (node (lf 57729259970569) (lf 9150639026026098540640) (lf 57729259970569) (lf 57729259970569)) (lf 129757943185572) (lf 3391803))) (node (node (node (lf 106507) (lf 3506545) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 128655075131446) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 5903624713299868942348) (lf 14698586323) (lf 14698586323)) (lf 1941677)) (node (node (lf 117108257235077) (lf 123155503644696) (lf 117108257235077) (lf 117108257235077)) (node (lf 65425170161703) (lf 14227767368) (lf 65425170161703) (lf 65425170161703)) (node (lf 48934106505241) (lf 7674728322658879438870) (lf 48934106505241) (lf 48934106505241)) (lf 16712130791)) (node (node (lf 85231410240267290920763402) (lf 8855473069064303984668) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1080987063388209224) (lf 14161633475) (lf 14161633475)) (node (lf 105784551419033653416149022) (lf 8560199070791429079082) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3293463)) (node (node (lf 12013854883) (lf 100067638165556) (lf 12013854883) (lf 12013854883)) (node (lf 129206375243971) (lf 1044912087619141644) (lf 129206375243971) (lf 129206375243971)) (lf 128108608643239) (lf 3260743)))) (node (node (node (node (lf 286731) (lf 3375445) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 954862082686779444) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323595) (lf 972885279906660420) (lf 130306155323595) (lf 130306155323595)) (lf 66527500755017)) (node (node (lf 1155209) (lf 3473789) (lf 1155209) (lf 1155209)) (node (lf 1450033) (lf 8265105215404137693238) (lf 1450033) (lf 1450033)) (node (lf 119311307415701) (lf 7305631306099873546252) (lf 119311307415701) (lf 119311307415701)) (lf 62129454063665)) (node (node (lf 100615582834835) (lf 8855419023669752184856) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 128657088397396) (lf 1531963) (lf 1531963)) (node (lf 136903762026649) (lf 7969759139746015428640) (lf 136903762026649) (lf 136903762026649)) (lf 892989)) (node (node (lf 10478020867438799962132) (lf 9150404810258172526636) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 56630151012419) (lf 9150666036628746534988) (lf 56630151012419) (lf 56630151012419)) (node (lf 123710025113761) (lf 8560226106682844512324) (lf 123710025113761) (lf 123710025113761)) (lf 3227943))) (node (node (node (lf 2483101701) (lf 3211615) (lf 2483101701) (lf 2483101701)) (node (lf 15637815463) (lf 8855392017465150701620) (lf 15637815463) (lf 15637815463)) (node (lf 6375989319) (lf 7674521149379438624776) (lf 6375989319) (lf 6375989319)) (lf 109412288167125515646877738)) (node (node (lf 10403094675) (lf 123151745351691) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 123157785346106) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 7969669061156398088212) (lf 119311441748167) (lf 119311441748167)) (lf 1007735)) (node (node (lf 5972893719) (lf 100066027552796) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 131956428636256) (lf 4094124085) (lf 4094124085)) (node (lf 122610379350171) (lf 7969885242734605287460) (lf 122610379350171) (lf 122610379350171)) (lf 3227907)) (node (node (lf 4228112411) (lf 131952938975276) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 9150593984532266614870) (lf 40136939708425) (lf 40136939708425)) (lf 15504007363) (lf 3309873))) (node (node (node (lf 73735) (lf 3441003) (lf 73735) (lf 73735)) (node (lf 10994736873683535806474) (lf 9150639001836842729524) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12396716473473078771784) (lf 7674728314962298044424) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 7315742765)) (node (node (lf 83417800140907063963435012) (lf 100065759117336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148162708) (lf 8855401027962940342330) (lf 12148162708) (lf 12148162708)) (node (lf 9076770979996205891734) (lf 8191264177221939052564) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 135255098540210)) (node (node (lf 119307817394325) (lf 918820090991411228) (lf 119307817394325) (lf 119307817394325)) (node (lf 4765294659) (lf 1035944469373550664) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 8560199068592405823526) (lf 15101305045) (lf 15101305045)) (lf 3293453)) (node (node (lf 1335331) (lf 8855401020266358947884) (lf 1335331) (lf 1335331)) (node (lf 57730333745161) (lf 9150666050922397696102) (lf 57730333745161) (lf 57730333745161)) (lf 1892455) (lf 3522875))) (node (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 33538124898341) (lf 963870381587365942) (lf 33538124898341) (lf 33538124898341)) (node (lf 14430134467) (lf 6493920523659648335884) (lf 14430134467) (lf 14430134467)) (lf 62129856897103)) (node (node (lf 117110136348821) (lf 136349643374616) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015642742935) (lf 15435874376) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332377) (lf 8560199059796312801302) (lf 53332287332377) (lf 53332287332377)) (lf 2023639)) (node (node (lf 102814874558611) (lf 98967589650476) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412128323) (lf 1080992560946430024) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025195735) (lf 7453376415266868084784) (lf 123710025195735) (lf 123710025195735)) (lf 3277083)) (node (node (lf 8338730055520019054755) (lf 8855256909476329340980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128656552321218) (lf 972859991139221526) (lf 128656552321218) (lf 128656552321218)) (lf 131407143526599) (lf 3457353)))) (node (node (node (node (lf 548899) (lf 3490133) (lf 548899) (lf 548899)) (node (lf 1324114368157466630) (lf 1035926877187407924) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8117504253868195217548) (lf 972891876976427088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175145191)) (node (node (lf 1319049) (lf 1008889885857349639) (lf 1319049) (lf 1319049)) (node (lf 20402012209) (lf 9150566945342316298294) (lf 20402012209) (lf 20402012209)) (node (lf 972894631594852500) (lf 7453232280287582666764) (lf 972894631594852500) (lf 972894631594852500)) (lf 13577312605488242360368)) (node (node (lf 100065759912082) (lf 8855473066865280729112) (lf 100065759912082) (lf 100065759912082)) (node (lf 32439015923739) (lf 123159664394326) (lf 32439015923739) (lf 32439015923739)) (node (lf 9150593986187843240088) (lf 7453376406470775062560) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 16577847519)) (node (node (lf 88521223397525) (lf 8486340038001930223660) (lf 88521223397525) (lf 88521223397525)) (node (lf 98531217821732469624815622) (lf 8634040113371674230868) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714764448) (lf 8191264204709729747014) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3162411))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 15637717129) (lf 9150548929844295155764) (lf 15637717129) (lf 15637717129)) (node (lf 1712209) (lf 7305631303900850290696) (lf 1712209) (lf 1712209)) (lf 131407411962059)) (node (node (lf 12013723795) (lf 6641530511643681980440) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 136351925076026) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 7453205263087864905748) (lf 119311441649815) (lf 119311441649815)) (lf 1007715)) (node (node (lf 48929945329673) (lf 8633913981795782049820) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 136354877866086) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066907) (lf 7453250308979743342630) (lf 122610245066907) (lf 122610245066907)) (lf 3482023)) (node (node (lf 6375858207) (lf 1080958476085690412) (lf 6375858207) (lf 6375858207)) (node (lf 57730333745223) (lf 8634085152666482901082) (lf 57730333745223) (lf 57730333745223)) (lf 15638225093) (lf 3473717))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 9150422830154240180278) (lf 129205167038635) (lf 129205167038635)) (node (lf 16175079633) (lf 7969885227341442498568) (lf 16175079633) (lf 16175079633)) (lf 16175177963)) (node (node (lf 117108257235091) (lf 8264961083723387158552) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691405351) (lf 9150566947541339553850) (lf 3691405351) (lf 3691405351)) (node (lf 53332287348821) (lf 7453205264187376533526) (lf 53332287348821) (lf 53332287348821)) (lf 2023543)) (node (node (lf 972861642219094152) (lf 8855355975473992138780) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6644359235) (lf 981902372551442504) (lf 6644359235) (lf 6644359235)) (node (lf 14832803997) (lf 7453340383171314171946) (lf 14832803997) (lf 14832803997)) (lf 3260687)) (node (node (lf 3422871587) (lf 8634085127377715462188) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 666609718919331852) (lf 1663051) (lf 1663051)) (lf 57731273252903) (lf 3277119))) (node (node (node (lf 9887797121270128132100) (lf 3375481) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538393350157) (lf 1116992771199664182) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043744303020015894674) (lf 7453151215494289850380) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1648379043718676558)) (node (node (lf 7822230220957885309074) (lf 1008889885857742872) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 855784546461073558) (lf 116561923440716) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769417) (lf 7453223280784909303834) (lf 66526963769417) (lf 66526963769417)) (lf 16577650871)) (node (node (lf 102265051635858) (lf 8633886968994110799916) (lf 102265051635858) (lf 102265051635858)) (node (lf 11953832472922519257092) (lf 8855392030659290234956) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 123160269373654) (lf 8560199074089963962416) (lf 123160269373654) (lf 123160269373654)) (lf 3440925)) (node (node (lf 12148056227) (lf 9150422829054728552500) (lf 12148056227) (lf 12148056227)) (node (lf 1679437) (lf 909815093511405600) (lf 1679437) (lf 1679437)) (lf 135805726941351) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 7822338320538517733428) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898083468) (lf 5460866824533992112136) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16712016103)) (node (node (lf 1712289) (lf 12214255627) (lf 1712289) (lf 1712289)) (node (lf 1974449) (lf 8855473083357955145782) (lf 1974449) (lf 1974449)) (node (lf 48934106587159) (lf 7453367388276404027404) (lf 48934106587159) (lf 48934106587159)) (lf 132507192074417)) (node (node (lf 117659959222418) (lf 6641602571436743295004) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015911276715) (lf 136353804124246) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794139) (lf 8191264183819008819232) (lf 1794139) (lf 1794139)) (lf 16510730462)) (node (node (lf 990879889489084556) (lf 11543314476) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14362927298) (lf 9150593983432754987092) (lf 14362927298) (lf 14362927298)) (node (lf 1859683) (lf 8560262136579375169606) (lf 1859683) (lf 1859683)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881714614408) (lf 9150566944242804670516) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 62127843434569) (lf 7231871349203642138632) (lf 62127843434569) (lf 62127843434569)) (lf 1071986469458690250)) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187621) (lf 8633995063081749282874) (lf 3557187621) (lf 3557187621)) (node (lf 118211661586583) (lf 7453277320681902964756) (lf 118211661586583) (lf 118211661586583)) (lf 679987)) (node (node (lf 5972959257) (lf 116558702215196) (lf 5972959257) (lf 5972959257)) (node (lf 174826577150006) (lf 954875276826345544) (lf 174826577150006) (lf 174826577150006)) (node (lf 999920078253867162) (lf 7453367402570055188518) (lf 999920078253867162) (lf 999920078253867162)) (lf 3227913)) (node (node (lf 10625756950164884652056) (lf 8265060173910305767468) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 57729796874309) (lf 8855491117547673960538) (lf 57729796874309) (lf 57729796874309)) (lf 15906709701) (lf 3227961))) (node (node (node (lf 1188989884648439812) (lf 3408241) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 128655344107691) (lf 117659958689846) (lf 128655344107691) (lf 128655344107691)) (node (lf 6107603027) (lf 8781559980984648679432) (lf 6107603027) (lf 6107603027)) (lf 1974509)) (node (node (lf 86321931657349) (lf 112160387203096) (lf 86321931657349) (lf 86321931657349)) (node (lf 3691307031) (lf 8855491099955487916090) (lf 3691307031) (lf 3691307031)) (node (lf 53332287348809) (lf 7453277321781414592534) (lf 53332287348809) (lf 53332287348809)) (lf 7986798679)) (node (node (lf 32437673631771) (lf 8855419025868775440412) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235326147) (lf 1117010363385823304) (lf 15235326147) (lf 15235326147)) (node (lf 53332690034775) (lf 8560181056392919564330) (lf 53332690034775) (lf 53332690034775)) (lf 3227925)) (node (node (lf 11476967587) (lf 9150620983040286703660) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 909804098797781004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 108203214782563847118798918) (lf 3195205))) (node (node (node (lf 95118293049477) (lf 3473785) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421238059478307602444) (lf 9150503894947532996662) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12544308436063486623764) (lf 8559955859918876213260) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16175194343)) (node (node (lf 1237015) (lf 1116976278525247512) (lf 1237015) (lf 1237015)) (node (lf 1107989974220062870) (lf 126457528238156) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709622509781) (lf 7453340374375221149722) (lf 123709622509781) (lf 123709622509781)) (lf 13872496543863466164312)) (node (node (lf 119859250946194) (lf 819749695013699628) (lf 119859250946194) (lf 119859250946194)) (node (lf 14295867589) (lf 8855419052257054507084) (lf 14295867589) (lf 14295867589)) (node (lf 53332689952801) (lf 7969903271426765963326) (lf 53332689952801) (lf 53332689952801)) (lf 3178785)) (node (node (lf 12148121765) (lf 117659824472116) (lf 12148121765) (lf 12148121765)) (node (lf 42336231399437) (lf 909818392046288934) (lf 42336231399437) (lf 42336231399437)) (lf 9076870068535266394278) (lf 3440973))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 1351813) (lf 131953475846196) (lf 1351813) (lf 1351813)) (node (lf 12249124496039062568972) (lf 936842188833816618) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1908841)) (node (node (lf 647179) (lf 3391869) (lf 647179) (lf 647179)) (node (lf 1062946280693907596) (lf 8855392018564662329398) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 7305604284502109274124) (lf 117112149942421) (lf 117112149942421)) (lf 62129856913489)) (node (node (lf 84023517546404981246148614) (lf 9150539907251877609496) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120606745) (lf 119860995244116) (lf 8120606745) (lf 8120606745)) (node (lf 136903762043033) (lf 7453223284083444187168) (lf 136903762043033) (lf 136903762043033)) (lf 1007707)) (node (node (lf 15944730714125) (lf 8264961094718503436332) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 9150621000632472748108) (lf 1630279) (lf 1630279)) (node (lf 1585320401054597152) (lf 7674755369545411149892) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195173))) (node (node (node (lf 1089541) (lf 3473755) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 8855355988668131672116) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 7231799291609604079624) (lf 5302214727) (lf 5302214727)) (lf 109412288176133265261609034)) (node (node (lf 1812111379) (lf 16643981323) (lf 1812111379) (lf 1812111379)) (node (lf 12282405043) (lf 116560715481146) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 8191264172823892541452) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 958563)) (node (node (lf 48930482233367) (lf 9150359765465805717532) (lf 48930482233367) (lf 48930482233367)) (node (lf 104466155454618) (lf 136354072559706) (lf 104466155454618) (lf 104466155454618)) (node (lf 12765696389844702937114) (lf 7453250307880231714852) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162371)) (node (node (lf 4228128799) (lf 123156845821996) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453701) (lf 9150666041026793046100) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859779) (lf 8191327257303536304202) (lf 1859779) (lf 1859779)) (lf 3211569))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 8855473082258443518004) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192777) (lf 7453277314084833198088) (lf 62128917192777) (lf 62128917192777)) (lf 1941613)) (node (node (lf 46731190509573) (lf 8264952076524132401176) (lf 46731190509573) (lf 46731190509573)) (node (lf 93091568025196665124454420) (lf 8855392020763685584954) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9076798002144061571270) (lf 8560181044298291658772) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1859795)) (node (node (lf 88520954929289) (lf 128653330300956) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325111) (lf 963886874261880904) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 7674755353052736733222) (lf 14832853205) (lf 14832853205)) (lf 3195149)) (node (node (lf 15100813469) (lf 8634031084182186917932) (lf 15100813469) (lf 15100813469)) (node (lf 57730333810761) (lf 9150666047623862812768) (lf 57730333810761) (lf 57730333810761)) (lf 127558517031076) (lf 3440955))) (node (node (node (lf 221195) (lf 3359091) (lf 221195) (lf 221195)) (node (lf 33538393350187) (lf 131953610063926) (lf 33538393350187) (lf 33538393350187)) (node (lf 14295916739) (lf 6051198665889813790732) (lf 14295916739) (lf 14295916739)) (lf 15906480301)) (node (node (lf 117110136316053) (lf 126454038577176) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642841255) (lf 14362001480) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426882073) (lf 7674737329858134196246) (lf 66526426882073) (lf 66526426882073)) (lf 16712130775)) (node (node (lf 85232590831888008332066826) (lf 9150620974244193681436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 1117015860944044104) (lf 15235375299) (lf 15235375299)) (node (lf 12913153249393756454942) (lf 8560262121186212380714) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326231)) (node (node (lf 15235080355) (lf 7896026217641687826484) (lf 15235080355) (lf 15235080355)) (node (lf 129207314784459) (lf 936830094608564244) (lf 129207314784459) (lf 129207314784459)) (lf 131407277777095) (lf 3293511)))) (node (node (node (node (lf 548875) (lf 3391829) (lf 548875) (lf 548875)) (node (lf 12148056197) (lf 963869282075738164) (lf 12148056197) (lf 12148056197)) (node (lf 121509793849541) (lf 972886379418288198) (lf 121509793849541) (lf 121509793849541)) (lf 66528037642313)) (node (node (lf 1319053) (lf 3506557) (lf 1319053) (lf 1319053)) (node (lf 20401496108) (lf 8486466144289054965814) (lf 20401496108) (lf 20401496108)) (node (lf 121510330671253) (lf 7453205258689818394636) (lf 121510330671253) (lf 121510330671253)) (lf 13577312605488510992464)) (node (node (lf 118207768879251) (lf 9150566928849641881624) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638710399003) (lf 131955623329876) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930329) (lf 7453277327278972731424) (lf 136904298930329) (lf 136904298930329)) (lf 1711434936395595836)) (node (node (lf 10478020867438799962124) (lf 102266124582956) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 56630687948871) (lf 8043744303011894837332) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890961617) (lf 8560262135479863541828) (lf 123709890961617) (lf 123709890961617)) (lf 3260711))) (node (node (node (lf 4630585349) (lf 3277151) (lf 4630585349) (lf 4630585349)) (node (lf 15637733513) (lf 9150539922645040398388) (lf 15637733513) (lf 15637733513)) (node (lf 7449731143) (lf 7969669054559328321544) (lf 7449731143) (lf 7449731143)) (lf 131407546245323)) (node (node (lf 12013707411) (lf 1080983764853276679) (lf 12013707411) (lf 12013707411)) (node (lf 12550856883) (lf 126456320278586) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 7453178241490100633620) (lf 119311441748119) (lf 119311441748119)) (lf 974947)) (node (node (lf 18143619751945) (lf 9150404801462079504412) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124077) (lf 136354475212896) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439179) (lf 7674755351953225105444) (lf 121510733439179) (lf 121510733439179)) (lf 3252619)) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 9150621006130030886998) (lf 48933703852103) (lf 48933703852103)) (lf 15504007331) (lf 3326257))) (node (node (node (lf 188423) (lf 3457387) (lf 188423) (lf 188423)) (node (lf 10994736881380184383498) (lf 9150666023434607001652) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 132506252353741) (lf 7969876220142187741192) (lf 132506252353741) (lf 132506252353741)) (lf 7584194637)) (node (node (lf 83418980732527781374738436) (lf 819738699897421848) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99517749035156) (lf 9150548933142830039098) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061472918) (lf 7969930269934786052116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 991349)) (node (node (lf 119307280490633) (lf 1035913683047874588) (lf 119307280490633) (lf 119307280490633)) (node (lf 5033730115) (lf 1053958868151468104) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 8781559997477323096102) (lf 15101305037) (lf 15101305037)) (lf 3162383)) (node (node (lf 2617548835) (lf 9150548925446248644652) (lf 2617548835) (lf 2617548835)) (node (lf 99135754527527676485877828) (lf 9150666053121420951658) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 57731273482279) (lf 3162431))) (node (node (node (lf 42334217805837) (lf 3506547) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 1008906378532159542) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134419) (lf 7010429357724455305228) (lf 14430134419) (lf 14430134419)) (lf 1648379043718709350)) (node (node (lf 117110136283269) (lf 918817891968155672) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 15704342600) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865737) (lf 7969930271034297679894) (lf 66526426865737) (lf 66526426865737)) (lf 2023607)) (node (node (lf 120407060603027) (lf 810742495758942252) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 1117021358502264904) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321435) (lf 7674755358550294872112) (lf 15101321435) (lf 15101321435)) (lf 3293467)) (node (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 128657491853515) (lf 909811794976522266) (lf 128657491853515) (lf 128657491853515)) (lf 131407143526567) (lf 3490121)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539285) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324114369164140550) (lf 1053941275965325364) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8707800064226900869260) (lf 1044949471014486096) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16712016103)) (node (node (lf 1450121) (lf 1008889885857349643) (lf 1450121) (lf 1450121)) (node (lf 1450157) (lf 8486511180285328752694) (lf 1450157) (lf 1450157)) (node (lf 990909030104334484) (lf 7453250294686092181516) (lf 990909030104334484) (lf 990909030104334484)) (lf 13577312604388730732592)) (node (node (lf 117657945956498) (lf 9150620972045170425880) (lf 117657945956498) (lf 117657945956498)) (node (lf 94905178124558541550665770) (lf 126458199326806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962530456) (lf 7969885240535582031904) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 16577847487)) (node (node (lf 121506840682645) (lf 8633913990591875072044) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768226848774) (lf 9150548947436481200212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1013431976714698912) (lf 7969930297422576746566) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 15637815433) (lf 8265123228703135580212) (lf 15637815433) (lf 15637815433)) (node (lf 53331750412365) (lf 7453205256490795139080) (lf 53331750412365) (lf 53331750412365)) (lf 131407411962027)) (node (node (lf 14161207443) (lf 85772107743256) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 1116994970222919738) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 7969714097152671875092) (lf 135804250415255) (lf 135804250415255)) (lf 1007699)) (node (node (lf 5972893717) (lf 9150422815860589019164) (lf 5972893717) (lf 5972893717)) (node (lf 4094009373) (lf 131957099724906) (lf 4094009373) (lf 4094009373)) (node (lf 122610245001371) (lf 7453277330577507614758) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 1318945) (lf 1116987273641525292) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 8855446081551400173658) (lf 48933166964745) (lf 48933166964745)) (lf 15638225061) (lf 3506485))) (node (node (node (lf 40133852209157) (lf 3309935) (lf 40133852209157) (lf 40133852209157)) (node (lf 129205167022243) (lf 12214403126) (lf 129205167022243) (lf 129205167022243)) (node (lf 131956429430988) (lf 7674755336560062316552) (lf 131956429430988) (lf 131956429430988)) (lf 1941739)) (node (node (lf 99516339626131) (lf 8855256894083166552088) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691405335) (lf 8486511182484352008250) (lf 3691405335) (lf 3691405335)) (node (lf 48934106603593) (lf 7453223278585886048278) (lf 48934106603593) (lf 48934106603593)) (lf 8121147495)) (node (node (lf 972865490711134344) (lf 9150503880653881835548) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13356277955) (lf 1008923970718318664) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 7453367404769078444074) (lf 14832738461) (lf 14832738461)) (lf 3293455)) (node (node (lf 6644097059) (lf 9150593961442522431532) (lf 6644097059) (lf 6644097059)) (node (lf 58829174317131) (lf 720652914045222924) (lf 58829174317131) (lf 58829174317131)) (lf 56631493189671) (lf 3309887))) (node (node (node (lf 11611119757) (lf 3408249) (lf 11611119757) (lf 11611119757)) (node (lf 59926672416781) (lf 8265060179407863906358) (lf 59926672416781) (lf 59926672416781)) (node (lf 1744981) (lf 7674512144379207122956) (lf 1744981) (lf 1744981)) (lf 1648378493627318350)) (node (node (lf 7822230218758660702340) (lf 1035911484024619032) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1107989974220161190) (lf 117661435084876) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287234073) (lf 7453232287984164061210) (lf 53332287234073) (lf 53332287234073)) (lf 2039929)) (node (node (lf 119857237680274) (lf 8855247897879028072492) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111747289283) (lf 9150539935839179931724) (lf 117111747289283) (lf 117111747289283)) (node (lf 1843297) (lf 7453367415764194721854) (lf 1843297) (lf 1843297)) (lf 3473693)) (node (node (lf 1351843) (lf 12080185396) (lf 1351843) (lf 1351843)) (node (lf 44535388921925) (lf 909815093914058784) (lf 44535388921925) (lf 44535388921925)) (lf 131407143297191) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 15503646887) (lf 7896125296833490157620) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 7453115184498247565320) (lf 5436465227) (lf 5436465227)) (lf 16712081641)) (node (node (lf 1712305) (lf 589835) (lf 1712305) (lf 1712305)) (node (lf 1466419) (lf 9150639002936354357302) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 7453376395475658784780) (lf 52232775721031) (lf 52232775721031)) (lf 1085498367919587536)) (node (node (lf 1253401) (lf 94568469331996) (lf 1253401) (lf 1253401)) (node (lf 105015911276699) (lf 123159932829786) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 8560199065293870940192) (lf 52232909840411) (lf 52232909840411)) (lf 16510730430)) (node (node (lf 990878240020267148) (lf 112161729380396) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15436669122) (lf 8855473099850629562452) (lf 15436669122) (lf 15436669122)) (node (lf 7181492323) (lf 7969930299621600002122) (lf 7181492323) (lf 7181492323)) (lf 3375405))) (node (node (node (lf 13221568645) (lf 3408231) (lf 13221568645) (lf 13221568645)) (node (lf 127554490237064) (lf 8486511179185817124916) (lf 127554490237064) (lf 127554490237064)) (node (lf 62128917192783) (lf 7305658325498614562824) (lf 62128917192783) (lf 62128917192783)) (lf 1071986469458690218)) (node (node (lf 1220629) (lf 774702703623634968) (lf 1220629) (lf 1220629)) (node (lf 3557187605) (lf 8855355991966666555450) (lf 3557187605) (lf 3557187605)) (node (lf 135804653068487) (lf 7453340371076686266388) (lf 135804653068487) (lf 135804653068487)) (lf 111830139851395718072385586)) (node (node (lf 5972893705) (lf 117658213859356) (lf 5972893705) (lf 5972893705)) (node (lf 1432179320012849182) (lf 981896874993221704) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 999920078253801626) (lf 7674728331454972461094) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260681)) (node (node (lf 1297089471455674396) (lf 8633995055385167888428) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 44535120437257) (lf 9150639022727563657306) (lf 44535120437257) (lf 44535120437257)) (lf 15906709669) (lf 3277113))) (node (node (node (lf 1188989885655097350) (lf 3441009) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 1053944578930204834) (lf 119858981978166) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5704933443) (lf 7969930263337716285448) (lf 5704933443) (lf 5704933443)) (lf 16175177933)) (node (node (lf 99516339658901) (lf 116558433779736) (lf 99516339658901) (lf 99516339658901)) (node (lf 7986405399) (lf 9150639005135377612858) (lf 7986405399) (lf 7986405399)) (node (lf 66526963769431) (lf 7453340372176197894166) (lf 66526963769431) (lf 66526963769431)) (lf 7986798647)) (node (node (lf 32437539397651) (lf 9150566931048665137180) (lf 32437539397651) (lf 32437539397651)) (node (lf 13624729795) (lf 1008926169741606984) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034767) (lf 7674755355251759988778) (lf 53332690034767) (lf 53332690034767)) (lf 3162391)) (node (node (lf 12013838499) (lf 8855491092258906521644) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 936825696159399948) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 108203214782563847118798886) (lf 3227973))) (node (node (node (lf 112710479093893) (lf 3506553) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292645) (lf 7896161326730020814902) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308434414017740820) (lf 8781316788803793485836) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16040943847)) (node (node (lf 47830836387863) (lf 8265060162915189489688) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653868811560468630) (lf 128656551526476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136903762043093) (lf 7453367395972985421850) (lf 136903762043093) (lf 136903762043093)) (lf 16712122600)) (node (node (lf 1286173) (lf 7527091331768779194412) (lf 1286173) (lf 1286173)) (node (lf 117111747289221) (lf 9150566957436944203852) (lf 117111747289221) (lf 117111747289221)) (node (lf 53332287299617) (lf 8191264200311683235902) (lf 53332287299617) (lf 53332287299617)) (lf 3211553)) (node (node (lf 11611185285) (lf 119858847760436) (lf 11611185285) (lf 11611185285)) (node (lf 59928551710733) (lf 909818392448942118) (lf 59928551710733) (lf 59928551710733)) (lf 8781695141208057757862) (lf 3457357))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 136351522422836) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124497688531337228) (lf 972870985852846122) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 66528037642343)) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 1062944631225090188) (lf 9150539923744552026166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237829) (lf 7453178237092054122508) (lf 121510599237829) (lf 121510599237829)) (lf 62129856913457)) (node (node (lf 84023517546408279848181766) (lf 8265105198911463276568) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 171527438237720) (lf 123159530176596) (lf 171527438237720) (lf 171527438237720)) (node (lf 136904298930389) (lf 7453232291282698944544) (lf 136904298930389) (lf 136904298930389)) (lf 1007675)) (node (node (lf 18143888187405) (lf 8633895976193365557292) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630151028807) (lf 8855491109851092566092) (lf 56630151028807) (lf 56630151028807)) (node (lf 123710025179345) (lf 7969903274725300846660) (lf 123710025179345) (lf 123710025179345)) (lf 3162407))) (node (node (node (lf 872488965) (lf 3490139) (lf 872488965) (lf 872488965)) (node (lf 15637733541) (lf 9150503893848021368884) (lf 15637733541) (lf 15637733541)) (node (lf 6375989323) (lf 7305586267904576503816) (lf 6375989323) (lf 6375989323)) (lf 109412288176133265261609002)) (node (node (lf 1812127763) (lf 112155286896647) (lf 1812127763) (lf 1812127763)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (node (lf 103367511405016791359471638) (lf 8560199054298754662412) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 958547)) (node (node (lf 1677910025) (lf 98966515908636) (lf 1677910025) (lf 1677910025)) (node (lf 104466155389082) (lf 126458870415456) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765696388194831515674) (lf 7453277329477995986980) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3187075)) (node (node (lf 6375612447) (lf 126455380754476) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 8486484176279750525014) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859747) (lf 8560262142076933308496) (lf 1859747) (lf 1859747)) (lf 3244337))) (node (node (node (lf 13221666949) (lf 3359083) (lf 13221666949) (lf 13221666949)) (node (lf 58827831861283) (lf 9150620987438333214772) (lf 58827831861283) (lf 58827831861283)) (node (lf 12396644407632502292552) (lf 7453340364479616499720) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 7584194667)) (node (node (lf 46732801187861) (lf 8855247886883911794712) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 9150539925943575281722) (lf 99517816152213) (lf 99517816152213)) (node (lf 8191327264458147414166) (lf 7674755343157132083220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1859763)) (node (node (lf 119307817394327) (lf 131951865233436) (lf 119307817394327) (lf 119307817394327)) (node (lf 12819316918) (lf 981901273039798344) (lf 12819316918) (lf 12819316918)) (node (lf 14832853197) (lf 7969903258232626429990) (lf 14832853197) (lf 14832853197)) (lf 3244301)) (node (node (lf 15100813465) (lf 8855392013067104190508) (lf 15100813465) (lf 15100813465)) (node (lf 48933703852041) (lf 8855491124144743727206) (lf 48933703852041) (lf 48933703852041)) (lf 129757540286628) (lf 3473723))) (node (node (node (lf 352267) (lf 3391859) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 136351656640566) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 6124985642184786214924) (lf 14295916691) (lf 14295916691)) (lf 1957999)) (node (node (lf 99516339626117) (lf 128653061865496) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642841239) (lf 14630469704) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287332425) (lf 7969885235038023893014) (lf 53332287332425) (lf 53332287332425)) (lf 16712130743)) (node (node (lf 85232590957988797898440714) (lf 8855491083462813499420) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 8338874188302428700867) (lf 1080990361923141704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12913153249393488019486) (lf 7453340386469849055280) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162395)) (node (node (lf 12013887651) (lf 8264961099116549947444) (lf 12013887651) (lf 12013887651)) (node (lf 129207314768067) (lf 972858891627593748) (lf 129207314768067) (lf 129207314768067)) (lf 131407277777063) (lf 3342663)))) (node (node (node (node (lf 286739) (lf 3424597) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 981883680853655604) (lf 1368103) (lf 1368103)) (node (lf 112713566560397) (lf 972888578441543754) (lf 112713566560397) (lf 112713566560397)) (lf 1621357445551800392)) (node (node (lf 1450125) (lf 3539325) (lf 1450125) (lf 1450125)) (node (lf 167133284016172) (lf 9150548930943806783542) (lf 167133284016172) (lf 167133284016172)) (node (lf 990910679573217476) (lf 7969714092754625363980) (lf 990910679573217476) (lf 990910679573217476)) (lf 13577312605488510992432)) (node (node (lf 118209782161559) (lf 8855446045267516456984) (lf 118209782161559) (lf 118209782161559)) (node (lf 33539064422427) (lf 136353669906516) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867454570708) (lf 7453340377673756033056) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 1941725)) (node (node (lf 10478020865789331144716) (lf 837764093523214380) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98530627489893313900199942) (lf 8265105231896812109908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709622460577) (lf 7674755370644922777670) (lf 123709622460577) (lf 123709622460577)) (lf 3309863))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 8265105214304626065460) (lf 11879620745) (lf 11879620745)) (node (lf 7449862223) (lf 7453178234893030866952) (lf 7449862223) (lf 7449862223)) (lf 131407546245291)) (node (node (lf 14161191059) (lf 1080983764853276683) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 128655343566906) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 7674539170375017906196) (lf 122610110881991) (lf 122610110881991)) (lf 974931)) (node (node (lf 2214797333) (lf 102265050841116) (lf 2214797333) (lf 2214797333)) (node (lf 4094124061) (lf 128658296356966) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 7969930278730879074340) (lf 121510733373595) (lf 121510733373595)) (lf 3293443)) (node (node (lf 4228112407) (lf 954857684640268332) (lf 4228112407) (lf 4228112407)) (node (lf 57729796874311) (lf 9150639020528540401750) (lf 57729796874311) (lf 57729796874311)) (lf 15772442819) (lf 3375413))) (node (node (node (lf 319495) (lf 3162479) (lf 319495) (lf 319495)) (node (lf 10994736881380117200906) (lf 102266795671606) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101206733) (lf 7453376393276635529224) (lf 15101206733) (lf 15101206733)) (lf 7584194605)) (node (node (lf 86321931657363) (lf 7822239225953552613400) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148048020) (lf 8265123232001670463546) (lf 12148048020) (lf 12148048020)) (node (lf 9076798001593970114710) (lf 8560226080294565445652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 958549)) (node (node (lf 720660063086346376) (lf 1080949679992668188) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5033746499) (lf 1080980466318344264) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 7969930279830390702118) (lf 15101304989) (lf 15101304989)) (lf 3211535)) (node (node (lf 2885984291) (lf 8855419034664868462636) (lf 2885984291) (lf 2885984291)) (node (lf 99135754527527676485877768) (lf 972852294557827080) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 61029942616135) (lf 3211583))) (node (node (node (lf 9887652997285959254020) (lf 3539315) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 59926403964941) (lf 1035927976699035702) (lf 59926403964941) (lf 59926403964941)) (node (lf 14698569923) (lf 7231790286609372577804) (lf 14698569923) (lf 14698569923)) (lf 13503521126143666995278)) (node (node (lf 6641530511650192507012) (lf 954846689523990552) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135802505322647) (lf 16107044936) (lf 135802505322647) (lf 135802505322647)) (node (lf 48933972287513) (lf 7453205266386399789082) (lf 48933972287513) (lf 48933972287513)) (lf 16577781975)) (node (node (lf 120409073885339) (lf 7527082324569524437036) (lf 120409073885339) (lf 120409073885339)) (node (lf 46734143692805) (lf 1117024657037197384) (lf 46734143692805) (lf 46734143692805)) (node (lf 15101321431) (lf 7969903263730184568880) (lf 15101321431) (lf 15101321431)) (lf 3375389)) (node (node (lf 1315079680977813508) (lf 837768491569725492) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1053962173263995074) (lf 909811795379175450) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 127008828350631) (lf 3162443)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 10847144912192639614982) (lf 1080962874132201524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8707854109071898132620) (lf 999917872787210328) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1908967)) (node (node (lf 1712265) (lf 12080021515) (lf 1712265) (lf 1712265)) (node (lf 16174686381) (lf 8634085132875273601078) (lf 16174686381) (lf 16174686381)) (node (lf 990910679573102740) (lf 7453277316283856453644) (lf 990910679573102740) (lf 990910679573102740)) (lf 132507192107241)) (node (node (lf 963870386017198226) (lf 9150638986443679940632) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 94905178124558541550665754) (lf 128657222615126) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1117015867454570648) (lf 7674755349754201849888) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 16577716415)) (node (node (lf 720662262378037388) (lf 8855274919476792344620) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 8855419056655101018196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1013431976446263456) (lf 8560226107782356140102) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3244331))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 96768164659336) (lf 8634058110177997701172) (lf 96768164659336) (lf 96768164659336)) (node (lf 62127843434573) (lf 7674566185375712411656) (lf 62127843434573) (lf 62127843434573)) (lf 131407411765419)) (node (node (lf 12013756563) (lf 9150287705672744402968) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 7822338323837052616762) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976631495) (lf 7453232284685629177876) (lf 122609976631495) (lf 122609976631495)) (lf 811091)) (node (node (lf 2214797321) (lf 10469572636) (lf 2214797321) (lf 2214797321)) (node (lf 1564735) (lf 136355146301546) (lf 1564735) (lf 1564735)) (node (lf 120410684874907) (lf 7453340380972290916390) (lf 120410684874907) (lf 120410684874907)) (lf 3178761)) (node (node (lf 53328528777241) (lf 7822338316140471222316) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259986953) (lf 9150593986731289870426) (lf 57729259986953) (lf 57729259986953)) (lf 15906660549) (lf 3522869))) (node (node (node (lf 1188963496369373188) (lf 3342703) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 102266125508770) (lf 112162400469046) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728595) (lf 7969903241739952013320) (lf 1728595) (lf 1728595)) (lf 15906726093)) (node (node (lf 117108525670547) (lf 102264782405656) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228309031) (lf 9150593969139103825978) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882133) (lf 7453232285785140805654) (lf 66526426882133) (lf 66526426882133)) (lf 8121147479)) (node (node (lf 972865490711117960) (lf 9150539909450900865052) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 13624713411) (lf 1053959967663112264) (lf 13624713411) (lf 13624713411)) (node (lf 8265136760400524181660) (lf 7453376411968333201450) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326223)) (node (node (lf 6644129827) (lf 8634112148975479734316) (lf 6644129827) (lf 6644129827)) (node (lf 58829040083011) (lf 720652914447876108) (lf 58829040083011) (lf 58829040083011)) (lf 61029808136231) (lf 3350935))) (node (node (node (lf 13758603405) (lf 3424633) (lf 13758603405) (lf 13758603405)) (node (lf 90673421238059478307651620) (lf 8633995060882726027318) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933972254741) (lf 7969660049559096819724) (lf 48933972254741) (lf 48933972254741)) (lf 132507192090855)) (node (node (lf 7822230220957683957892) (lf 1053925882802536472) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1107989974220161174) (lf 119860458373196) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769369) (lf 7453250302382673575962) (lf 66526963769369) (lf 66526963769369)) (lf 8121147497)) (node (node (lf 119859250954395) (lf 9150395803058917769260) (lf 119859250954395) (lf 119859250954395)) (node (lf 13758931139) (lf 8855401037858544992332) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018385) (lf 7453376422963449479230) (lf 53332690018385) (lf 53332690018385)) (lf 3490077)) (node (node (lf 11611185315) (lf 112162266251316) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921869) (lf 972865488697360416) (lf 44535388921869) (lf 44535388921869)) (lf 135805189808295) (lf 3375437)))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 8043699249423435006004) (lf 127005875298467) (lf 127005875298467)) (node (lf 5436465223) (lf 5534689829625983565832) (lf 5436465223) (lf 5436465223)) (lf 1974505)) (node (node (lf 936845490254872712) (lf 15033171975) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 3691421747) (lf 9150666024534118629430) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 7674737324360576057356) (lf 48934106488855) (lf 48934106488855)) (lf 1085498367919587504)) (node (node (lf 1677910037) (lf 774704902646890524) (lf 1677910037) (lf 1677910037)) (node (lf 105015911211163) (lf 126458467762266) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 8781559994178788212768) (lf 50033349713947) (lf 50033349713947)) (lf 16510599358)) (node (node (lf 990879889489035404) (lf 116559775957036) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 126458200121538) (lf 9150621005030519259220) (lf 126458200121538) (lf 126458200121538)) (node (lf 6913024067) (lf 8191291228506517274698) (lf 6913024067) (lf 6913024067)) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3424615) (lf 10000375941) (lf 10000375941)) (node (lf 127555161342088) (lf 8634085131775761973300) (lf 127555161342088) (lf 127555161342088)) (node (lf 53331750395977) (lf 7453232278088559411208) (lf 53331750395977) (lf 53331750395977)) (lf 1071986469458493610)) (node (node (lf 29139004497941) (lf 7822194189957278826520) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094074917) (lf 9150503897146556252218) (lf 4094074917) (lf 4094074917)) (node (lf 122609976533143) (lf 7453367392674450538516) (lf 122609976533143) (lf 122609976533143)) (lf 2023651)) (node (node (lf 88520954929301) (lf 119857237147676) (lf 88520954929301) (lf 88520954929301)) (node (lf 174826577149982) (lf 1008918473160097864) (lf 174826577149982) (lf 174826577149982)) (node (lf 990912328639266970) (lf 7453376409769309945894) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293449)) (node (node (lf 1297089471455674392) (lf 8855355984270085161004) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 57730333745221) (lf 9150666044325327929434) (lf 57730333745221) (lf 57730333745221)) (lf 15637979301) (lf 3309881))) (node (node (node (lf 10268778629) (lf 3457393) (lf 10268778629) (lf 10268778629)) (node (lf 128655344099490) (lf 123157516910646) (lf 128655344099490) (lf 128655344099490)) (node (lf 6107619411) (lf 5534689831825006821388) (lf 6107619411) (lf 6107619411)) (lf 16175177901)) (node (node (lf 117108525703317) (lf 117657945423896) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307680295) (lf 9150666026733141884986) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348761) (lf 7305793441184017317910) (lf 53332287348761) (lf 53332287348761)) (lf 7986667575)) (node (node (lf 50031738724379) (lf 8486511165991677591580) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 1080983764853276744) (lf 14161600707) (lf 14161600707)) (node (lf 53332690001999) (lf 7969903260431649685546) (lf 53332690001999) (lf 53332690001999)) (lf 3227927)) (node (node (lf 15235063971) (lf 9150638997438796218412) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 936825696562053132) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 108203214755541699262988326) (lf 3162439))) (node (node (node (lf 112711552966797) (lf 3187075) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 8043735279319965663286) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486509076) (lf 7231799293808627335180) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 131957436268774)) (node (node (lf 47832447000599) (lf 8855355973274968883224) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421721) (lf 131955086458956) (lf 3691421721) (lf 3691421721)) (node (lf 119311441764505) (lf 7674755346455666966554) (lf 119311441764505) (lf 119311441764505)) (lf 16712122584)) (node (node (lf 18143888236565) (lf 7822239236948668891180) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931077) (lf 8634085144969901506636) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401457315920) (lf 7674737355146901635140) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244321)) (node (node (lf 1417381) (lf 123157382692916) (lf 1417381) (lf 1417381)) (node (lf 44535388872717) (lf 972868787232243750) (lf 44535388872717) (lf 44535388872717)) (lf 9076843046387410583718) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p32328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a643eac82f0fa93bbe0d58f2919b23bbc6214f29809e3ca2797cd37188e33740938f2d83523cae16d8e6c9e5306ac1888e6306861e2c43887d09e4f0b5c16c8cd69e4b33d467d8c2f19a20b8409381af1cd91fd63eb87f48ecf21fc3b3472f802a1cbc3c74f238156008a790c2a10656374a78fc10b017539e673c824e8a3f147c6e94f13809e3c4a3a9c75301113c760258e849e371a242244f198fbe1cda702c04b1c093c560258f149e2f001402b4f15826e015c00282109d1f3a3c04447f191021fc2789c2d7042d3a4602580890e9a21fc39b805b000a39923f0c0891d22040a3a8c0890e9a1d4443f88710e6e1f8402c8007071d3c4627d83829e1f017475781be9e1b0b5c7314f0b85c239b2784c24f001e058a783c02700e53c1675687969deb109477a4e05852638147314f01883a012c1a78f009e07012c780c3b107213bfe21585d31de93bf640184489df71a0414947578eae022277cc04b0242040a77bc3570b8113362bd84cc9deb0edc396c04b0e593b260908ec89de71d340444ef181121d3443f87a30525399673282129ddf049c7364edd9dba0222433c88710ce1af2776c04b0056015a775c31106713ba675687a69dcf397402e4ee586aa0e6a771c1211cd93b862bd844a9cdb012c74c882f0f1e084400780051cd93a66025873f0ec63a62747ce8f04293b7e04483411dbb1d4c3e9c8530fa53b6e2bd8e71811239c40df4ed9905e1e6a76bc4b102293b560d580651da91f7643887dc8fcf1f5c3f34ed58672058c3ea882f0ed91d3e3a780889cf70c440448e7b02c51336044844b099a1d32769ceaf03713b4675687469d9f029c080424986220922766c45f0ab6148a765c06704911f0e44387c29d93012c0d181b902023b1e749877e9d8b214c3cc4ec389a2164a760c24b1d7f01bc75ec79b105e1d2a75dc5e907413ae60638b0a8e5f20bc3974eb78e1a21d444388848e6b1cd44094821910e208243bc87910ed1d563aa8088901b221c4064e0381ba0b2a3c9c7931c060a32441c8830e1939e60448e790f293ad643f87929d6702247478e629d6321c43c54eaf8efe3ab6438873a9d4f013c7534eab824206e2754c04d01123a4408447c191221f023d2c7950f4a0a3a753c02900ad3a9644087449ba71af43868dd310c92226444870c9d3f22043ca4e8f9d1e1e2a745c04f1d3d1cc60ff82828e4f1e1c3c787270e621cdc3f28e8a9d471d44044472d81121d343a887270e5a1cdc3f08e8b9d16016a750c8710fc13a7e0e882129d3b01340138e9b824e3a123afc04d024e02243a687510e4e1cb439b875f1d33015c001810085230a440444e9780de0a343a287a591021e9274ace9101113a3674680889d2721c43af4e918ebe3a3e43887509d1b1d4c6fd810085231d5414887ab8e621eaa745c00707213a2643f875c9d0f013401581211d0b015c72ec0891cba1cda741c8530ed539a673487869d0306a40804e7f90fe1e1a73ec8810ed11f7e43f87de9cf71da473cc8810e9d39de0338e729ceb013c10881b90f0e21fc3bd4e7383720224738ce5d0ef539be05481128ec31d84429878c9cdb040402b8e6b8eba39a643f87368eb322043ac4e678e621e3a424c887109139963c780890e621d52731c1d1042139861468e5f81121e8c72ec87f0e99396e31086fc90bf1a3c399c73310bd396610182c89caf19ec38e4e5589e611143068e189ca715442474e5189fa1bfa727c1e303ca1b2a39ac73510f9393608782f89c9701dc20d4e4986d2106a723c6d50c161bea722c15f0315390e36d83890945390615282ca9c6b1c342c18e35110938fe37386fe9c7b077c01145058dca141437f4e3b81d6124271cc2a7059538de2bf880d1c6b221c4194e338382037c0cc4e3188c213fc6fbc55301be12423d8c70d1bee1ec2717c2a701ca0b2a716c5470e2121a643486bc8ee71dcc407c879101d38ae41388390f9138a6405881f9122207a713c4a31c4b202c40bc891102d388e43c87b09c4307a412c4e1f8dbe137c07f84a49c3b1544330837b0821386e32b854707ca104270cc6fb0afe385e43b8879106938562e0870f091d384e36784d508b211e2708c017003e0e0a0eec1dd03b60ca2707c4bf096e02ea706c2c7015a03ba705c35d07d138261ae83f09c0f02a40774e058f0e380e43f87a29c0312fc2b94dff90fe1f326fec39d0dde0e6a6fdc8530ec137e615382c89bef21e444441df83ba077c3654df5815e11ca6f9c54d082d1b8e37187009be31bac5d5482990fe20a26f7c13f1bdb02a40784deb8a9a106a6f4c6650e21133643f8802898f133436084c69bcf080c2e44de386ae378a6f2c3550739378e20483e89bc311ac23686c91bbf0b246eec20d03f307e40114ddb8cca37662aa87109baf1c141ec86491bab1484386881f1ba722444414dd183c2095a314c7050c920f643144dcf8e0a194413b8dcd8e1a1e7c430888a9b9719946e4c54d0e21371e38283d90a4d37162fa8db89b8702bc05c81989b8302e40ba4dbf928e0cbc5584dbd88ca119c0114dbb9b76192c1018a489b7707fc10189749b7307841104db78e0a156c22f85209b6b19342004db39b6613742708ae89b672b942798b129b6336c453584f3151536c626e84e114d936be58d8b2d1b5b136c57846fb8d9a1bea6d5c441088a2e026d4c3890799) (ReplayFast.packedGroup 6 0x324c133824d0f321f4c728475d99ea34dc0d58d3306220224168808b187e1d7466b808d1a0e0ce46d787d10f9e32dc3dd8e9f007e02a4127824d0396003c13080231daa05f4040809111220ae409b83069b5f068479847b980961ee2448c01b1c39223e0318e96911b013c732488b809e3a3a443c0691de91c9e0288726910b068c743488180c63a72124c067049121fe2108ee090f310bc2b448719b6636ba436c1a31df121a60d18ee290c3107c781485780c63c1a02dc04b00b5015e025805680b3012c02c405d80960172315c7030c55189e38186268c4b1c0c31245258e0a1492290c7050a41058e03281628423013c108407380c601ca125c06704950596032816482d301940b4439380a20e4a1c8c051072101be031806e87bb01a41ee438f80a20e3a1cbc051072d0e560288394842f013c10b4213809e084a10ac04f042904260268108820701340814105809a0412083c04d020d0406026810087b701a41ed407180c601c242ac4431b690b1636882c488ff1b3c23f447d8d9e11f223dc6cf08f5093e033824e87bf01a41ef43158e0e0c52293c7050a4d148e382852286331c1c18c43178e0e0c5a23cc6cf08f10936033824c82cf01940b3485390f221a241fc879107d206e43c881a909f221c43647f9910e1fe23b8c8870ee100564388014908721c442147bb90e21eea3adc8710eb520e643f8ef28e4b21fc39247ef90fe213a3ecc87f0fdd1f2e3ec87ca8f6f1f643db47a18fb21e823bcc7d90ef120de41c8836904f20e4413481d90722072409c83910251ffe41c87fe8fdb20e43f6477790721dda426c8611099210643088408ffb21843fe47eb90c21faa395c8910e55211e44888469077224441d47d78fae215a404c7d7101120be4178854908b20bc42247bf905e1efa416c85310591ef642987bc8f03214c3c0472991021ca23edc8810fb51e1644087848e1b223c386486f911a1c32436c8850e1921ae445870c8d7b21bc35e486590da1af2400c86b0d791cae43286bc8863200421840158e560052394c72900291c9639280148e9b012c3a64e51862206ac19c412d80960684096802902fe1d32719c04f1cc53836053804d1d0134062a98e328f9b06843e64cd18e0a3b323cdc6e51ca11e2e0228e0c8e770d741cd408999a2022469b8d6719f6354c03281d10e763bac64c473b8e76343c67d81a1009e022c623876d197a39bc08e81431af61ee40488d788edb06843cd473b9aa6074467d80651ace32b465e808d1932099c01781851d811176066845d1ba50cfe3308710811333443b6833f1e2e022439d8cf5190e33dc0318ec68e7706ac39d804f0f16310c64a8d09004e060409b874d9da6015a3a2cca30966327239dc0651a6630fc6838c930622060401382671d7d02266808cf7192a310c6568cb9026206146998c43009e06ac03280291d4e1cdc39c873b10fe2204438874d0e8a1e9c0448071052610dc787c09b1ab934060338d0119ea321c763c1d11dd534060338cad03560c4468081d11d8e093a680c067192632dc13380a5030a09343b58162995b04fc737433f867e3c5a3e6c065014a05fc0b1433f8eda334419f8cf71a66310c0d5804f011a34243cd8cb91cde050c08e8d5f012235743dcc57d078e3c3a3cfc5af00451e6e096817f1da63a9a3cac73710fe1f341a0478f8cae1c423c3c8610f3d0cfe3b68cd1011a3cd408e833f009e1e2c6178cef034a3cdc65681431a020b5c3cd878f0f0e20bc43f873f0f061ee402e81bf09e60c2219fc11d187e33d40d583110096019c3ca824f000a015c39b887f0f9a0cfa3cac79511023cca79acf350f1630bc67782d7026e232a79bc1a5009e019c0968ea70e6e1cec43f88710e9a1dfc3d38089037e0a4c21e809119fd3cd661f8cf51a0e06ac1888f311cde32da799c7cf067d3cc6096817f0ed206e2797ce690f353c962d186408edb1db478bccf91a6a3c263c58d508edb33443b68f0919ee024c684808b192a060416b892b1e2e05040cb4f17919604bc08980a919713c3633282829e13019c0e8808b0f16321c775c2670f271e4c1254ecf9d9e06040bf8c729d9f32340c28cb28f170744033804f0622093c3cb88710f163c32763c79710e21e2c3cdc04f1e191db66998cf500ce06ac18880931a0e022c6498267030209343cd882f0e961db4799476980ce1e043be885311021e643b48f089d7f3afc1264cd19dd6334469b8d6719f6354c66e81a903a23b1c687808b1932060416d81231ce93b1e0e88065009e023464c826704961e5c438878b05b6398a668ccd119f234d46a88f3119b533460458f2f19a233dc66c8c95012634240c0812303563b3c76381b899a3019c0e88f251e2e3342799c06f0006058a792c1d100ce013c1708f251e630b84794c1d100ce013c1888f289e4b321c1338f2504953cbe6998cf519ae324c03381ab0622029c133824d0f3620bc3b681630302024c6834f278526181c1198d629e2f0c44127879710e21e2c0278f271cc53b3e0d5804f05c23b3a70ec01f1c3a03da6bac057005a3b946ba475d9e5e06ac02583111d9e1d7443f87370096019c74c882f0f363c5c1274edd9dba0d0a797c121011a341a794c24f1e4b1e5c438878b1cc53bbe2c481c89d8b3a4c3e8476b9d8a1daa775cf251e5e06ac7938eef1a6630fc66b81271dd6)) (q (ReplayFast.packedGroup 6 0x30e402081a10eba30a462d817d02fe30840488c551122050c62b857d1a971d2c0df48918152044c07782d1057222447194c5b809e39dc0dc877f0f063ac43d58e8b052619ac62d8719012231642108c549a3f0b6c706403184da00c23e6c0a50f9a032c68ec2a1062901ce67a80731a65346e25f839a9a3300a468bcd1300ad33063e08882996f0f1c65b4cbf80ba32fc1d88cc11a230d54257839a991b20e43ab87370fce3232669c3c9196f344c02e4ca1862633ba646c05b000e0e3a42bc4a102111f3e41c8efc83f303540fc47a58842316c38c8c588e972fd43bd474585a20d1a21cc35507450c4e03981d10f9e0c4c21c8c8d04ce009c12587971d5a32cc02b443986261f3c0398089013610e408e8bf50e6e015c6888027027e223a21cc1d10e8a328465b843904ce009c12587a50f2e3b64756874b00b6110442b4439809e019c09e81271946320465680a905a23b5c7198ca51d6210e2650c1d119a6099c6508eb50495328639b874304ce009c42b806f0f4a016c0c28441198d1d160e88d170e8a1cdc73f8eb50422092c1688267195a223a3a2c05700ba009c4478ca101520f1c1d887450229345e6888d138e6e2fd60e88bf49a233a9c02b802718e5341625f83a299a704c463943138f9e01cc04683131967019c0988cb3023a013c09e81271a32334c0548113022a3b5c16884b31a3638cc68981ad0b3f399c3c54313811a1f3c03981d101120bec68283130eba334c0488d170b3e050c68c83c700ba1cdc5face7f1d6a2fce108824f05a20b522cfc0911a2e02a408982d11c66399c39f859e8ed7172c1d1459f80ae017401683c91a2216fc68e445d82c61dac1274313811a1f3c5fa8bf300e607440278067011232cc0528ea700521cdc39c8e7f1d6a1c943ac82111d16092c127859f0dba099413483131a3e11726a4c23f0c4216f42da8641122d347e0ad88390122345c21184211a3e1c6468d4d479d5a016a65fcea700ae00b465f4d3f8b7e08fa17dc26305f5335e2a787108f9f01cc0e880670f9e335c7758c8c99af074403380931dd6307265bc1d100ce3bac6504bfd8ba6107c4464bfb8dd61c6a448c78d0f7a0c1a447c75d1901220603381d70f26099c64847cf811a022c61a47a58f4a092a3c5c42b0ea91d7616d8e330ec2383224dc0670f250b7640e886485ab0c2c1a3407380e6341c16e8c3f05aa012c0d08067026e075c691849b005a34ec0488d45037a01743a3c7370e7a1cfc41c87810f5606fc21e82928abb3ab402e449b8096019c02b87370e7a1cfc41c87810f5606fc1498091087a3512187c1a102fe00a43a641bd879206f217dc1cf0056092c782805685bb01cc683808b05ab324c0c0826700ce223c0028792849b107c41c40318062073c0378ebd0495075e03382630ab901ce044808d1926099c0398cb7030a00bc44740739926099c5fe8bfb012630fc0138747023a04fc0a5805719ae351c39b87390e7e06a405382fb1d123ad475287ab05aa0b74081824d049601cc147849b061e075c3268dd28e8f009c3ae8d2304ce026c6a287cf19ae02a4656811505de1e2c0be806f0e8e3ab402b805b027a0ec46a384b31a7d1e2e05480450f1607246f784610a9613ec0ef86cb091e0d6c01147cf8352220421084231a921c646a6475d84ce019c2aec1cf0f2510ee1ad83590d9510e60d684211d450bee02b8e6b1c1906f62df8d4a82671bac2b7871a81130224168875d0f9e10e43ae808905a204cc17d8cf71aa6325468481ab03020bcc0de8c43004e04dc3a641bd992a342467b8181032a34940d580651802300c21d8891030200144478275001e3b5418681ab00ca085444587890f1a39fc7528e7d0f021e8c0388165037a06e4149855d088604ec694c86f106e15fa448c5cb112204ec6af82331ac6174c694489183721dfc3c182330f761eac6b183090c0e0a4a21dc04f04221e347338e7f0f021d543d18097037a22441494195806209c4447413381121d7417d8cf7087232546a981ab00ca013c0498c43004e04cc7338e7f0e7e1d543d1805b052610ec78741339aa632541798c4305a2084410a81cd1a4a04cc65c813f0152045437982f50f16065411f85bd0e2104ce0d58065009e04c40998e5d1d4d36d60be8185197204fc6da4d758ffe21ba6b3c45b0f2b0db423c4133804e06ac3ca805b00ae35d40998d5e85f71d7421c808905a207446b38c8704ce0bec1254d6783a20bec127824b0622099c64c44398eba10e46b38f0919f135de0908e0c8873022c3ae808905a210e467b8d53188606ac0468d0910d204b466c8cb91aee04740a18d5f0f7238760488d5c9aef04dc168886919b238741088005039a35dc3a64e1d85a221a466c878d1cce1e0439f81b91dda35de0be8db51a4935d62e583871a53355c25983a088731d74045804f01120b4403381d1011a38746238cfb1a1e21a40d0876d1c66337465e87890f1a399c74f87810e7e1d5412582631a5210e408e810f028601746ba8d7b076a35da21ccdb502fa04dc02e81bb012210e46bc4e1d83a20b4471987890f1a3a7c3e9824f062233bc0d283409b6b02a43c581150de60bd26d7c4b3073534de10a8f270611224621e8d5c8f9f359c67c8f291aa10bee3cb8eb104210bce17986c305f51e6637c83088ebb02241688cf51a6e34cc69a83110eba) (ReplayFast.packedGroup 6 0x254621412d814a04b20dec03100e610d40de8431011e321c0138bef17da0cdc0e880570e6e39fc75a8e33049e092c19682a3062e09bc6604431811e344c21847438f620b12218c05700ba1d0c01680271936223c21883b70796327465183551b5d1d0e7768057004e32421c3c7451c6506f621a81bd00e600c40478cfb190e009c7978056861f1bac2b7871e837b10d40188067009e01cc0478099013a06f41c38c991a1e35e401381810eba0c3c62d805719ba32f46bd87370152050c76b8839084235f21c3c1bd03a20c441c3824e89371d04404844a870f019c02787971d3e3ab4758874f00ae0174745802d004e0e1c2e58c9b1bca327223bc6570c81117632b8dd8886b00c4039843508ba0254617445d812a026404e8c3518aa068422e84230f4911d62d185c088bb0744033804f1d461d547588ed917e510d601881d100ce013c0398095011e026404e8c2f188e30d460e81bd18aa0c440c0876908ba093c23a81bb00063a7c3a1874f086a01c20dec1ab0342343a018c07319ea34cc0ca8c3f08ee324c3a38d070342126c013804b00ca00c4691809d1a8a06f402c87370e721cf441c8ea50f0201c421a81ba8e8f0264039472588463a8a0dec3bd037a34ea2dac51b02d1126e0c080991a0d11de047807288eb0c443b38eb5086e003c1274437862206ac0b1426d80de1d243c081b8832b0254039413f8cba3762044c0f101f202b4164407380e634d467c8d51009e0194044811d027e311409b813d024e04c46868d6f19b632ec65680a905a23b5c08a8e331ae212cc73381ad0f1635aa09fc11d1a6a35440e880650116325c0498d0d034204bc09d8123030232ec6b78cdb006202a476b8d27022a35c411984b31ae635ac2e9842b111902260398cf91aa234d40448195188a1d7466d826d1a1a04fc64b80271a2d04fe0d08065009e02446b68d19196e32ec6b780a90286044c08a82d1027e3aca1b5c0a9023509b66a8875d04da336a17dc733100109b60e88065009e023464b802700ae1cdc39c8e7f1d6a3a943ac8e3304960b441368cad1a4e32ec05281850e4a0334038834908ea0fcc1b58d6905df01241c1419580e6024c0ca8d5084eb172c1ce419580c234d467c875d19b634340d081d100ca013c0458c97030200c469380971ada08cc6b9819517fa35aa0cac195027e12fc25988391ae235bc3bd85790375065608a801f073504fe20f84211ad612fc6b8412d80660b0c0654073811201cc02782fb19ee0194096811d027e310c09b813d024e04c46848d5f19b232e465680a905a20bbc17381151dae12b42598d610d96355c0d6842b1dfe1d546b18e67042207342da8d24827f047467b8065009e024c68481a1025e04ec0918cb91abe3364054811502263b5c25982d11ac2355c21587551116399c2e982111ac607341198d24825b01cc17d8cf7011204fc68481a1032a310c0968c95004e06043a6412d809e01940d08f2d19b204b465c8e1d01521ee46af81431dae35842108eda832b342467b81a1066e126c0c081b9032a1dfc3c18d251d621eec3d58d3719ee34243a38d1f19b206840c081b90efe1d6c3be8ea51cfa013c032877b10721e0c3d58293051a09d4139843705a20b4c3b64437830205040a48cb91abe029401787cd00e203343e3843708ee1ff4200476d99ee34240c081a11802300c08980a102c61d2e66083148e8f0684744877b0372060424dc08b192904fe03982fb19ee024c6218f2d19b2023464a802700ae1ce43ac849b028e04fc6af8cb9014a061406580cd058611dc6928d3f1aa916f610980130721126e621802700ae1cdc73f8f2d19b2126c10881cd1a4a310c11f85bd0b7e026c7928d551aba0ef447b449b9886009c02b87390eb20b440898cad014232e40c280cb0586126c692472985de167e17386ca89370c046a4438b8ec2085217dc07303a20bec133849a85f70bec643838b011a328409b808b185d0e2e03982fb190e02240eb8cf3011630bc0488cff19a6344c6818057005a16fc67e4313897e0e8217dc06700e6013c044831303420bec1c5811d0276048c0978ca3190231cc0548113022a3b5c16884b3194a38cc2cf8c9c87170744033888117b62f640d0804f111e1d2c60e876d18e601143a3817d1122050c651838b005a326c394805d0e6e1cf439f8e7f10721e043d58e8b037e0a4c2bc866b194a1c646544729879610c62df8ca6871706843dc81d100ce1e4c1348265009e015c39b87390e7a1cfc73f8eb510721e043d58e8b049e06fc149815d0af219ac394884f071610c23a5c88f03a222040d081b500761d1c0be8ecf028222423a3c74b03710bee18980730112022c61c813703420bec3a3803f0eba02446648cd3196e344c62c805700ba00b41d88ccb015233540a181151dae12cc6c94cd59b0e36946c883551a35332e66a8ce10b7e33aa664c1d119d202a46648d9d0286044c44882d102fa39d2664c2fb1a5a332402b805d005a0f2c6c285bf1b413326033804f0e6e1cf439f8e7f10721e043d58e8b037e0a4c2bc866b1b3e1c646d14cbf82863b5a62dc3c70afa017475781ba8e8f0684033804f025a024466387b9199231646658747197d31662bd8d4a98730684033804f1872047409d8123025e315c6148c21189f02a408981151dae0b442598c591c66167c6274c3983ae))) (q (q (ReplayFast.packedGroup 6 0xc3c27d8da51ade398c65682e708c213142478de50bd61b2a779c6d716313bae0e28ebe9dc31aac35683d90c9221ac4268624904b21344124edb9db60c3c19b856f164629942a18cfd068a056418b8ab09db70c3c09983371662299433e8345166a2ac418a8317048a05640af89ab128e01d42a781c503353b5676a830f0266199c5988a650cfa0d1459a8ab10c4a189c1ec83d3048a2bfc4d5854d089e01e433284169dab04cc3338b31164619f435e8b3507a61892769c67b1da31ba438d4ecf8daa1bea766c65108013b1e2308ec38de61b2a760c10f0de63af275fc54f0b293af6234853919ea133a759c3351d653ade1f2841899b7170c2e0804919b53ace328806d1d4f21ac3fe84069d3b1bcc2624e97855603641664e959aea2152747c6690b3a1892743c04301013a0605e82ce9cf70a2c3474e7983f60a02096c12d00b50cfe2a8833e9cef1b742ce8dd29caf1ba472b4c8388821a3263fce7719060fd463f4e7787ee0fec6714e75888634a2732ccd51a0d1b9628886fe8a0314043724e6388c215bc72ec6eb099138ee4328e25902611e270ec47b102621926f7c5510f1d37ae0728ca69b9f19dc34f4db58d8e0b226d7c0bd194d36962a584fb1941368e1ec86249b270f642904d919c4a11ea40ac7b71029361e2ac871e9b0b21ac399868c8f8f21343e34d7d8b421b2a6bdcc390c4d35e6383832d03d135ce23485710a8135c6326886e9adf15bc2c94d6d8e6a11ea623cc471111323e66a8478830b0614647474b821e11842478de5099507a632582450e95079e0f381e90d9535ae36581e9065135a641088330b01358e05387e09ac30fac1f8854719f9357e03484271071355e18f817284fb09f40ed82569aab153c27d84611c75354e1fb83f518dd3546399887a8ecf1d9c1c7412998ee04a462f4d4d8136023463a4d4b808a03d26a4c5f5044134fe768806e9a7720dc4374d378cae18f269ac0a3014e31823f0c04d0fc134ce02480229a5b16ac693c6f10d95092e0e782630495349621685cf0721348e34482929a3f02c408d4d19895e0e8268bc1a31d2a041a689c31f068d343e18f82568eeb1dd40c74d0d8aaa01fc0cf4d098a9e33ca683c45909a611ea681c54b0e2133fe2a5848e8c3b1b9c30e4cfd88d214ea07cc0ab02e503ce07c801701e533ee10482c899f3118c2474cf78a922ff267ac35d073933ce331871099df196c3514ceb90d61ccc34a4cdd8086103c66dc3570705336636385c699ab204c43746e58dca1bfa669c54508c61242665c80d08f133262318494998308241664cbf854e0b3265ec209059d32ee1bd84949973043c65bc6f3099d32ce37982f6995311842494ca784060b3a652cdcd04f1328e36285c30b8201241ac8382994311842484c9d86f6171a64dc6f3021e0bda64cc2530651325e40787c4992b168c31d4c938a8e0f9429c4c918a92315262dc77710dd3166419857e98af1bcc08784ff099131560b7853a989f169c0114c47901e11ea622c2091bf1310e0fd8434987f110c32684028e73169c39c4c39908e220a61ac4630a7130be2a18710985315343c74c218a9a2ff260ec1b51d85300e0e28c0188a616525fec65b0e212fce063818e97df19fc5f6c62d0e21187630e86fc97b7220c15087c106312f6675b86fa91ef0a9c191489185420c62447c1db04b11ee603480630f71220607582ce8f9b21dc42547b98886100a3d2c71706491e8622d85268eeb1ff43ba479f809e1f947508e671d46002c109479d8a8e14fa3cbc84110011e4e1f683f106ae37aa3c5c3911e32016a3a4c4b70e9214cc0e285728efb16a431d476d8a9e067a3b4c02d07560e443b3cf1900b11d7623485388eb702c40b947598cca10623a4c5331b811d1e16c81008e73169401146bd88d2150c2b585388be3044c08d84b102ad064e055819302e5065632a8f2480e705cc0bb80b90a7100c60398031032a02546218099026e34220e9c5b30d95065601881950e8e074c09b8cee86c312642b341d38e8e06540e98361006117462d8879e86c304dc65942778bd617c4365419583a6013c0338031023a1d1c0ca8c2f186a068413b813b0246315c6278c28861b154c3884277986a04bc610426f8dda1c6a0e9c031032a30fc3a381371a0d06f61b0835f0d9506ee3f3838e82cf019c73d416580ce0c4473c412d9cd2084a066c82d0acd032e21d8382814b1184247407190a6208c2904031837a01cc018826f02ca01c465c8cf7011e325401380570e6e3a2468f8cd90152029439e8781013234240d081bb013a357462d857b1abe32fc6b040a599ee023c64a818101323422038c33719ee0a2c052802900ae1cdc39c87671d4a1d640e9812d0196033416082bd011e325403780710ca209dc3ce87c1103e0c540b18167035a075622d852083a706140478c9482cb09bc0de8cf7006201cc6a982d70e8a34940b282311ac505966a982d70e8a34947968cd90356300414581d31972023c64a802700ae1cdc39c87671cfe3a94108800f03aa01bc0b1816500e20c346e741d5830234246da8cac83a70b5c3a281ab1802300c14580a50052015c39b87390ece39fc7528759042208540ea81d30ba2023c64a818500e2058c0b2806f019a1944186845b04ee1e8435e4745839a3bb47348210886b0a9416444318aaa0cfa137c1bd00e6) (ReplayFast.packedGroup 6 0x212a7cdc6cd0d9e28b27ccc04905113e5e19989409a2f013468b4f95866625127c9c9ed065e249a7c8c9f9066624ea7c7c1e104bd3e3627384e909a62d6a5edc32b0e0e2f6a7c5c32b066624ba7c4c30114c53e1e27384e9143107e610081f882cf06ac0b34165835605926c8c6d71b213d1609b8f448e9713fc3a54cf18dae33c2722c32f1c891e1632c878486e306b41b84eb78a8e3ada3a3c1af0e8d1ee632687b890f306cc43c4f838a923e0a7b9c5451ee53d3e20e8f4e8837155420d45eb8dd617aa747c6471d1d325632a8c949c4318d47104c5587da0fac010836318aa09727c2c5d70e4d3e0e0b7853c9f031c3c7bfc16f1efb14ec36483289ef7096401083ea9ef3110c2bf4f778da21c1c195886a9eeb1b0c19147fb8df621dc3fd4f7382de3d4a7b8c2ad05e93dbe30a8e488ea31d44000800d0ecd1e2e41c800d071d085e3c582169edb168c32a85c29ed71cdc73f82149cd3085473480569ed31b2417c4f67854e0c927b2c11906d6055a7b1c26305193d8631b867e8e4f1e2c3934f5f8dd611a42b884c49ebb15c467e4f5b808a03da6c8c4591b213d66552832f12753d5e197893c9b2333c426b8d9099e3135c22c84a699130ccc19a8976830b32240c28cf0983f152c2484135826a307a47ac8fb0c0e23d269fc9f5060a2362013c0271a7d0f5e05c83d68ec3021c1088761020d3d560e682109ea7118c29d4f518b5a008a7a7c34d07ea0f6a7a6c5e507393d2e0f082589e930b5c4454d3f9a7e015a7a3c13700ad00de01b83bb06e509be13783469e8b06943a64cab83b208823c2c253050507be0e6821103de1e143c44c239846049c6554f4389b2137c2728b9a9e83175c1094f3f8aaa067a79ec55109293cee22d84789e7321d422d8cca9e6f07344464d3b9a7616126abc17d1aad3cd629a81748b1b16343884f3383461f82798c2d11a2511ce23986ca9913061c0bf8c889e5f10246f18f2d99a60e0a20bc547082d3cae2a98ca09e531704793c6c509293c962e98f178f3e0e5c61bc00d00262232619cc31186e0e946194c2b874a30aa787c2e110d11cd639a86fa8c0318041e64f098e6a11e2783c8390fc21cdc00180569e0b0744446474b8de61d2a781c65f0e21254e0b789529dfb16842e14ef38d8a1afc26546018fda21f22fec6010d7e17f2770c00d072d3b6e29a840f032d32ee230855119753b561f2863a8837199403f841a9ac706a46b1478b802600143c54e638cb61702724c6e10df93896061847e9bd3116423c476986961da26dfc2170ec204226a3c6e70df9325e2a48710983b198c1048bbb99b20b225dcc6e11cb52e862d085fe85bb1b6c16e8e4290631164721857f102e20c25cbc73d0fc60ec41c7800700b12d9e0d28338939f17b43654967824e3caa393c7270425256e12f8953855a0c92485c4b302920452457c34b074e0e3a456c1cd04251fce6a388068f93006c0108dbd09251f163ee87f28d5b103c2cfc35707d114ce0d28e7287fb1bb438e43d78a6605ea1b8c51d02d1029e0d480a70211091e02681b10ea907a6235818d86ca1b2a0c5c5351c1505760d7810882b70e0402285c6802b00545588ef30db20c3c1a28a64802b0c2c00a815b0a9e36fa0adc015065a056c6f489aa82b72bfc36c8ef3002a1b4c2f58b0d0e161b5435786ad1daa212c4078aef018b13b43ca401586163bcc2b786d51c9200540ad80c512c5056e779830f0daa00547248bb9066e15bc35886d30d5e1aac366815f062e1f143e487cb101e1ddc413870d0a4e19141e9815b0bd62e740ae818b1705056e36a86af0a9615345ce8b8307f211e42768b66802b3bcc1878133002a392418583370d621abc35586cd0cfa2eec0ad896702be0c5c3e287c90f96203c3bb88270e1a149c0c6854b0a9a2e845c383f908f213b45b5418d87a619142b786d30d5e17ac5d0815d170e062e2278595011a37ca0aec3fd07f2063460e847882b715bc062c54f038a325c2ca40158db229947248ef3061e04cc33383370ade1ac435786ab0d5a1b342cf854b0a9a153c5cb895312b6062c45688af16f61924386888310de1f2c4238813062a0c5c312824702b605741eb83d51d4600541b880c508f9062e2a6854f12a61ac435581e9139e1c3c311830b02be0c5c3e487770316165c048809d050a0a240fb825e831715342a789530a962e5c0da81c703160304485459f8da63bcc187856f02663924311867f0b3e17ac35886cd0d560cdc0f4830b0cce38945cb8e630b2a16440e2895a9cc73bcc09986cd0cce1b4c2f58b970ade325c04d895b0b25325e0e28091192d273e4e78ee1137d2e5e5cb8ee116e5325e0cd876d015605ea4adc6cd1de604cc33385031216134436a86d90d621abc4a980c108f6325c76d490b92163b8447f495392b63b844a94e25889e1abc35585950b2213440468df308261914332836910de38944e3459f87e238242d5846b0b3e133a724c30b1de60c3c19b856f0d621b4c35786ab0d9a150c2348cfd0bd6056418b8e630f8a1f2c268880f0e1a191478181e90c920d1c77e8b0d13562bfc23c80791c913c0e77981330daa3bfe598867d16693bf677986d308d215bc09986bd1dfa133c75e835d0cfa113c1f54efd9de604cc18786d305ce113c3658ef98c663bd61b283ea9cc715bc6b784c9038a1d6a2f5c56f0266)) (q (ReplayFast.packedGroup 6 0xbfc766c4610dd62be6844909885ff2be476684fd06f6154c5fe905705fd425662c832485ff21c417f4af989fa0dec1b4855317fa2be2766c55317fa13f41bd89bd06d21b44718907310e22be4766905b164a2cdc59c909716013b365fe906b21292be64de86d120c241cc5948b1d15f22cac4d28ae910de0f6422087ff1d99427638885bb1c9123c627b84dd09e623c284dc4611fdd426662c802302d6415282bd07102d6415a483c90709ca13e45aa490791e613844835057822a415a832d065176d425e1ec8e94a0fb01840a74c5985660ad401144fd8aa613f4231816f092a037c5dc90712121185636c86d714b513f62a9906b09fa38c483e909089fb2ee430a843120d613f42a98bfd092a037c84b4615886218542ac906b09fa154c5fe845718b236cc84ac30121293166368905b166e2c946eb8b008c2b154c5fe86150aa6316424a80df20d6424284bc48f09a20bfe82982ff2129424682982ff14cd31665dc8c590862118422b906b09fa1b4484b905b05fe424284bd06b18b2414a0cec199011a067284aca5d14ae296c5328a631b3f110c54b4c5988ca10c41f7855317fa26f4230845720d613f43688c5908aa34040ac8d9f20b6424c441881f2129367e1808f8914aa297452b8a5b14ca11141ec8d9ea12b2cdc5928dc719a22de2849c7050e062ef2848ca93151e29ec54e855b1bad41ce3828703164138862228a9787b226fa17fc2ff11d52a2e1f8841889fb154c27e846302de125483880df20e6297a27ece210aa64244849848f092a035c06f8ed720ae10c483085590da213f417f8bb9122113f654b8a91153229d427e8dd708be2a2a849c4610ae642462a98bfd1c422cb430ad01d1c92185433f507385fe238a80fc367004538862a98e21203e123c24a80d701be3b5c8399057855a0d14376905705f9407e83c86c90d820d1480f4e218aa6424424a80df20e60ab47e783450dda0c8c71086caa12341e41a2902ea11f220c40f8dc6a11b0dec845c35707d541ce1809072a1130acc2d386caa0cb1b445e28b8113aa2d941ec8331088235d47664d9f8ab6367a62cc55320c926fe2ad8c591b6d26f64de86490c96191c4df5087888610fc5af49dd93ba192c32389e0a10b4214324864b138142164ef86511711420e325864713114206378821d0b42185c2fd507f8d821204380507d88c213f4247507b965a41e61808a5ea0ef087c83ac39b0bfd41ce18288d2a0cb142c83246e380d6067230dc61b0dc541c61568345064941be1568345064541b623c880f10b9402e382900aa0d70ab41a286ed203d2e1e221806d080527765e6864f13bd26f64de8b870ca227724dec64d0c9e26f2411c4a31036208a834c6d517b1419e18288e6a0cb037c24b50638662269a830c3311349417e1988924a0bb037c28b501fa03e0c8a82dc331135916b637885ad0d9541662a98bfca0af3d2c191505584b20ca2829c301060a232a828c43f0afd413e1568ec6a09b13445ecc6cd17b10efe1e283bf076635fa825c61f0b9141262d381f50b85411e2a28bfca08b1bbc36550438606278a820c4d109213eae7d58258a07f192c4e4503d852e0a2281dc45b207311645d447a186da1e82807d00f124d40de19983311239392e2aa8e4aa06b030c23d4fab8b4e3eaa819c59b0b81402e22d8c8e930b0c044c249838602260a7c0c21d20152d762748b5c98ab1c3c62a8f80a0633cdc633502f8d821c7a816c30112f140ae43d88410bb540a614f86dd0e5527a636a89e8989f17242e1837f189d282e2798a0aa04f187c35150258de20be2732c6cf14c6296c3258e648a6f14dc3654c8f8d9e323a35dc6bb0589408e23486f3021e1322810c44d0b29407e7a58f70a03b1b8438d501b8082020237ec6c30df93dfe2a48f7ea033116423d418d86c6063280bc30112f9405630f869ca027192c324896ea02301b4202500f866a25aa806c331133d402e3788f70994b01b4652500980da21bc3ff8404a00f187c2e05005961e400e7ed89f88e630a5c398500180d60a1a7ffc30114ad3a7665b8e9d021e14627fec5a10c26170a7fdc47102e214ea7fcc3451fef1bb438f4b5789ae13b45ab4cd599aa11fa7fac2ad1a593fce1ae83ea9eeb3dd438f4ff182ea0ca27f7c6eb0d953fb618288e29fd707b41624fe99d1e1f347e44fe78dae24f278fc0d31e3d385e70b86fa9e47123c24883571e453e567ca8a029fcb3f944fa41938326164a7f2c32b154138ae71583189fc70cac5584c59904231627f0c32b15653f7e00f801b01e93f7618288dc9fb70c0452c4fd9860a23a27ebc30511c13f561808a5c9fa711ac0114fd183fe171a7e7c3450dda1c8a7e6c8250a4d3bde374860286cb0d9477b4fcb8a0613127e4c6071d9d2d8e27484ed16c53f1e30686fa9f7f16847df4fc585ee3f0e05881748d771aec23d4fc1860229927dfc6170bf1316e19989488323316c0c84fbd8c4207fc2e44fbb9092216c3464f9d8dba3e727dcc333128d2d1626e84f316893ede01182b51c5311b436547a188b61e8471484789f6b11b40888cb69f670c6c38f4fb18d860c927d7c4e908fd3d967b2815491230cac4484fad8712176a425c853109618aa7d5c1db0b8d129607d84a49f5321f437d4fa7902621f47234fa589aa2db27d1c37f1f43082c2e34f9f92d2031c5d24f9d90a6) (q (ReplayFast.packedGroup 6 0x592832c43f20c941e6238853aa0c319345ec4f7d8b461964129863d20c205bc2a48f7d0e320c9a830c43120c12cf62229087167941961b684e71b1141862d1865904a619041f483571fa137ce129906e99bf196466b49af935e135c4d784f111bd2e4e23783ea96af13844fa49af9606139446e44d989b2337a3c9c7931be5136658d84d911d522f64d784ed09e222f24d7c9af09f222fa5a6cb57169a13845c9505b95c613845814b53a0b613b426b8b52a0b72e342708b4699c71bbc2fd4cdf972a24142718b50984b338c61283b119bd415e08984caa0a70cc44cd5043a0a626fe37a9043137d40b61b38c589f133e24501501788b6116458850138a0635be0e18d6e9fff15b464846ff8cd23eb2286c50d0dfd300e2a78c029ffb116c22f8b949b8f154c2484825904a371a292c625104a14927edc703211d3d4637786cb0b563d427eac3750929231e18188c69f8342445034e4d8de639327d5c46b0b5641127c6c46b1a59148e6c3852290cb3f544fe46df8dbe0a7c4324f87a0c227fa429c29f0dbe214a6b4c4df1ad236da69dc4431a75142e06f850b092135ae6b590548dcb1b843724f7b831a0fc27b9c8250c493d0e1ec84009da706f41d14ecd88821002732c4f516a1392e1c48d9a833338dc0cc486390c615fa71bc2a71cb138862358fee9c3f0da462ac2030b892ece23586ca96e3039c10682cc945f0db421f84e71c6e3cea431c83710c525ee22f855b1c3d21661b68c8e90770f647474199977206622eec5dd04e720ec42c41998332281c139897b02de10c467b81990a922dc47ae89f909d228bc2ac8a0513ee110c2bf89fb10661164406847b017a0672517c16f0a9214ec29e86c918aa28ba5b8c9ff03331b44139843112f633dc0b785490332421482d8b711eba2c3c59c8b3716022c6c381844309a6213c419816f0a9215fc2ac8f7d1ef614f25b8c199165928be7108328833325ec0b78549086209cc7ae8bfd20e228bc7ed8199066240b20ccc4e9137a1b447e08fff08860c047c487031a7606d40cc8979017a3992517c97b02de28ba548c6d70e6a384a53bc36d1c2528fe2d085c4945f41c483c49c58cb63ff24c1c65b0b9125ee4bd843104e627fc50589c513fa13f44fb89f508b6260c1ec8a02938b25ec13989f892f741ac218897a930b1564290497b84e629dc4c289c50e160cc44bd89d113be27044da8a1188b60f644c3c4e713070db421f8a1092f70cc44c184e906621c2c80b830108b625ec4c3836d087e0f64508c47908021ff440849c584e629dc4c289c5164a42145808a1109ce2bc2508d00b06da2bc24e2cfd51ffe28bc274900b06020db452a4985930a2ecc4e986d1138a2e045b28a11176e2f0c51f836d1bae41942ac8ed2938b2ecc4e989c494ef09cc7ed8b0e945f0c0451786510c92261a517ca770c9625f24c2c331130a27524e2ca2f0da221bc409830114ea29b46b38a9092e725cc3288649138925ce5b8864b136d13f680984fd12e538867d582591b3f0064010838297671c143818bb29a4f12e43654bc195ce0db457b4b8f8d5e323a5bfc5a11a4d2d56276900a93a7274c324864b1375274e5bf865113a52d1630f82050b912be61bb85c6952f416c5034a37946e279a545c4e909da13c44794a838c9e2f62524c6d90daa2a0a521c5a703ea171a520c5550cc2006c03e837f151528fe84986d1153227545e08a1117860a7c1988e76946f13ac2778b6494632a642738a72945f0c042748a14944328845834a11976e116c5cd4a0b9416286452184e71459282e5088f871415284650884ed145128862798ae2942b2a042768a6c941f34fc57849e7922223ec2738904937f4244460440388b2323a17fc4031f1a2d1417f48c388063e3447889051e862e52201c9bf1186100a4f2c1991a3e05424dfcb8f173613845a448c389ae13b45aa47fb8136392a201cb6509aa2eaa17fcb9509b62d42139c55305fe427413942ff9b3e09cc1c083791d9a09cc1bd8553142a2ff417f8369137a1fec46189f7080626fc4f28a4b14762a5c51949e5880641ac4f28a0f13cd1fee51a8a2f144228fc5218a411422415c1ec86d709c211043fd8400942b154c57c4a0f942a183450749bf8886111450448c58d9a213a461c8c309e6136c51948c3943213745064273977209ca201ca31144a28e45248a1707b210fc4df42739b3e154c13984631ee615c482e42738aa62ff417f906b0862230c2308e31091e13444628a0704e641fc3068d3e84e728dc4de8a0513c61b644fe86fb17b221d443d8a030ff21ccc4fb844307b21a54201827312d5230e17f88c31c41279e37d8875140620844fd89fd1b6e0f644fb48c59486279c18188c49187154c268849701be230c5218a3309be2322710c55317fa0bfc218906b1c4227fa84bc59d0cd2189a710d097149628ec50c8a4d144e3884519509793ca28145018a0f212e395251bc7050e0628da4f2c6d90dae279284bc9fb0ab627f282ec48f20ba1252846c60d0c12291a6cfc2a701d60b2a507ca09141a367c507507f918e0c0c4f548c3918623142728a2e918713dc26e88c2942718345094a159492183450a5057942218345204a238a2e123a27ec65114450bfe2a984fd05fe2be6231816f211a14fa17fc4fd07020de42a982ff0dc21c442dd907f15f10bfe27e838106f2) (ReplayFast.packedGroup 6 0xf6429251998b5219f431e5197852a0a228cac4af0e75464e294871086c70d8c29883f0a3230be48628ec702293e061a28f80a31f199c6c2518d8cfa17e201fc03f0101462e0ff86630b8544662a8837b091d38a671480228c2719ec309865b22321a7280ac65b20294626374867d0bf5461e23490dc8dff182437f5185934e2cbc1228aaca3071c3c0cd4ee99dd23bb278fc463055a05c478f518188c245fe379810f0995386636b855b1c3145f62a1854f02e91f16387828486e70d341ee87c506e5315e2308c56a2f736942a584fb22f3011c2474e279bd211647134d9388be364a79ac10f02a50c9e29b832886471964129832706461b1c05b8f350c8145de05580af0a7545d62a98494a1571b0485551738ba61e7a7c2c42d1f0945c630f8f6ca2df087411c45918b22026c2c94cb18d9e213a0c0cc771962060465a516d80560162667c31f00e5331666783b1198916ee2dd8710a2d7079c12b4ee99dd20a328b4c0b50235397e72f8d2283af31ac63281d718d1381e03382631cc122ce0588114807300e4703412f858604bc0c388b281eb00e407a516786ba0e8a61bc2a5008a0b2a3cfc79f186e0e4249ec8df036e24f28b2c42f084615fa89cc6552271458e30385dea29316848a45161885e19d28afc08b046d45762a1856d0a75045e0548116a2b7295c18089f6a2b315147ae5157821e05528aac0e5059d16062ad8580a2a717fc4778e4ca2a3107422446fd84061bf4164514f8406196c6da514da176008c06882ca8bff16ac1cc85fe86b7196c10190491bce170c166835b008e03440114ef58d8a3bd429f514b8d860b223cbc21d05e5176e3cb85daa067116481946018c021bea8a4c6170b85451e1f38538a28b11b42654fbb9f7618928a1c04921cd42662b89098a28317a46f2513f87ea00da89ec425069e0e3a89dc0b11e69215e0d88856a273168c31e51378cf21a7a7a9c5451ea53a5640687e89923193474a47a58d861b040b787a5192144d61e9863a862f0a841958316a267188c33f51318caa1c42897c1b91d5e01625f6cbed0a7144b62a28710a257031c23f51298d8e1afc17c51278e0e0a843955125854a39626a3c6211a8d35b66b686faa1df19e464a472f839a1cbc7aa503798b6281a3acc07f0eb1142e2a9850a968b196c5a2500fa06e403a7d1c6651f453ef63318fbc993b198464e4eb78cae3ada76ec54321dd3b0e2a48ec299f3151467c45eb8a9617aa286c6e70a1939de3818e768a3f1c1428f4e8d809a3a3220ac1a51db9104e20a870f0825448e16b8f54a2430ef40168058972f1e3439e8057000a084a3b3c121172e0ec46fd886d0022000c3b34d6380ca358a01dc03b1c7944462a19110a23f011c70880f0a23b0824144511b824e129a88cc67b0c26027434f5117808e0e0a88ac65b0c3e170a889c509183d4186383832f109d391630390608ee7116c060847b0ee63912888c56d0b2940ce444880f08f6323c15e83692066374a887d10f179a19345c4510f8c8e19245c5510d8086011c0cb510b840636d2884c111073a132a883c6f1043a044417c51058c16440e1828a009c5323bc714510182160be287fc6c10d8602ea87ec6f1043a41d2878c5a506f21702875d0f1161d42460e090eaa0f741ec4ff4fc18b92170c2d28382937f3f0484889bea1f7196c1c08b44a1f31b1c35f82f6a1ef08640f545f38be61b2a87ac45b08f943ce37885fe9463018411f4a15942a28c2732c3811cc943468688022a12b008c0b59094a18311ac1b34bb3855a393251ac6f3176528a65148f3b146935e66bc8bae841b083486050f195e2135458d4bdb848a2f6a82dd05b09ae13b457250ef8ad633f2876c37908ca12526bac6510c962bf24c3c43f130e100435a8d74a1d705ec0cd507991de30b2671c5fd19c61cea761c16d20f130b62348ec2984701242e0413194aa0c0c46c411f984604c408f8c2ca1d302c408950e786ae008a872c3ef0b4a0d5c2e350e38206002441c50e186da2d9268ec32b1a39437e5258976a1bb0d8c1f450db8d920b2a86cc4951b4a125c36086c908ce36f428481d914db045417c4a15942a13cc536502d8d921b1c8164f9b8da23e6a86bc4d1098e0bfa86ac5a30cb642fe32081db217d434e1f38c94a1a31524238816d07d614fa81ccffd20722e62867c677192929b65348a6d09d229ca860cddd21764302866c6f1219723bc36550c986aa42ea863c14f0a29241e1508d7891e323c448350c585f2430e05a86ca949727cc1228a4aa18303541654e298de638a26dacdb50b8542fe12b8640a17b170c36385a50b4e0b3406a8022a1770aa415580229ccb0de473248ef855e23ba85cc10d029d42662349098969322f44f348ef8562008a27bd0b911de13dc5a450b989e213a44794f07809e3c1a85bc6af08f1399607590b4946f10fc2c249e7946e279c7328b9aa16b3a5c16682a9004528463248a1089b326bc26c50b38de611b415886caa163154c6de802301ae1242468c8cd09c22342857c10f05e542b606e82cea1571b2417a50a98a3232e428750a78da22f6a518ca31150d42965108af1161e139c5964a21944213b42748ae8a14711046d450a18c9a402a3a8c0510ea1427e023838301ea0a9421d40ad815a02bc365509d85620bd23acc5550eb142662a48538a11f02cc265507f83a2))))) (q (q (q (ReplayFast.packedGroup 6 0x2640a787c9021e047404e8c7507b63b94638834f1e020ec44ad87e718f61d048b691d287b7027463a809918c631bc6a99121077a1cdc3a087d910123d3c223851b0aea15ec2b98c7883a706d40298157023a074c63884b30736007c734811a83a706d4029809f0866012c034811d17a22f4c212834f0ed2256c6378c7b1e2a1cdc39e87df1cfe1f643c083970722126478c8c6d1e7e347c63081d3034231e40df81b90ab6060c1ef83db0c923a9a79fc2d105d608546334f19834a20e278ac11d1dda474a4adc3b707223c6402e453785d631b417482f10f92042c08e82d11e2a31dc0a38c630a6631a40f086371e7e3dec4ad85ed0a6d14ce0d280670ea614cc3e9817d1ca20ce4630830b02e53cfe0f086371ec23dec79f895a9ed7019c7514f1580a604742688157013231ac456873d0e7e1ef43d58799052631ec34085e71ec219fc113862303ad1f263e491d88ce3021c33847c9828a306c087811d05a21f2463a841f083a108c6388c7318fa3b948b38c6f0b9617d48908f6b18cd1f260a28c1b021e04747348c71085610942168c7918e631f42c387c90ae6319c376853105d21b2c77c86330bda114433f4e6985a23b941d0839b18de172c37881bd005a0ba47348c66828b05240a247c9810e10cc16887c918da353463183410fa23ab47588f148f9310ac2168f2f18f105160a291db0f9231d28eec1bd0735476e08791daa3b3043c8ec8157012e31d48edc41f083a31c439d8c72a3b3021c6a68671883e1074210842318e231cc63c8c7d0ce2459a3e4c09702ad186e1cd8ee507421f2482d861b21d534ce21d8d32915b3bb402b8c65004a07640168023087631ba202c11d027a3b5c63b40cd80a210740348405075a033463b8c79046a31ac8e58ea31d6222b28e9c5bf18c9472e0d181a118be31840a484b111651016028841d00d208d46358405100e3a8c0d281a7034606846368c7918be318405885652392448e63b81491dad15963448f2e880b1074750913d09320144034840518f2069c2bd84a1093a1d4c62f8c77105a05244598c610a3a1592818c5d71e5f1c6463e4405880a08cc63244059d621012456c41d00d208cc6328f2f115a31c2797cd190b9617a481848ad84663194202c22d080a319c63e9123111b1c6463640cd9e82318c2bd81a700d20ebc63d841f00a208cc1168c6518ce07344468753071203323f1c0931a9a306c7a087618056016a1d9c12b07661f8c3f38dfb0e82472c0828c630006015c45643b38ec2319c09583b318360ed477687371d1204140838011010e0e3a1d9c12b0766107c1d6838f001a345c0498c62876731d43e784d1115e31bc01e822d18f60ecc89e838f18e60d24797476182560b6c0e68f550ec21e343c88e7f1bf61f9c39b91cb020a318c0088003071e015c7a091d2a3af188c1258c68a3ab08d463550558d16112a7a0c3b1115b024c60d4405915a101279fc52f1e060962782c0671e093a462eb842d1d423ac41c880131e8134961198c1a8fef0ec47c247cf883e3172148c04f111a1d5414881cb03a220bc1308c690cde343c12b862306364152096c001001604b2338c5cb0bea17946338c7b013631d40498c1b07921f3c3388c728f9f01a420e8e908ce3024c60d85f518ce1cec25f896718bd18ae0da81a30342317c6308f3f227510168ea8c1a86a70034344841f00a21d5c3e787d70ce20d3c1a58353001a107c0288bd117a6192420287f70ffa211c435862b04ca0a42428c6890b9e107c69288510ce5349634485cf075e210c30747e598d61a241d891d518f6475c3f2873f1a4a001c02d51d78b9e211430751d587623e146338689083e089c632802b00b61cdc39f87ef0f560a3c130826318d23d2c3118670915b1a24116823318ce31942eb88ad1d621e9c14951cfa39e04642588c77075a0ed48e9cc7523a3025c60d51cf83a6306c0a48c77075a317604b8c7483a7014c1da83ab076e31dc6378c7b028e17c405980b50e2e074a626c6850d0e31d404e8c6a95a30a6c351809704812a2e5458c4d07623622545c3a5075631724f3c70315a1240e4f384f789ee2a2c27c84f3120546861648e41008a03c24f6c8db13ee0c1458049718cbe0a5c8d04921998e0cb44f644b7896e12f4727491b9956090245fcb0f1292031c50348b989861b2a458c8b111722484061891a917302fc0608970916322fc45880c7117145462fa83a0998f0cc4195898c95a31c143838ad08823155420843fba2a2331c1fd8c74a2a30ffc1fa8c728fe71fcc8a851cd8242041a8e5c1a3093e041a8e4c41f0afa0eb422551c7821e143a8e2c04701ed45461fa9150a38714ac0bb51c18d960c6c32051bf816e05ca8dec3bb1b29103620685290b3d3f6e3248fdaa377118482251b9888616120c2c45909ae11ea0c0c18503013dce1ec86491ee614828dbc54b17f946d636186c70bf146ce10e823ea36301b420351af8a8614fa8c6c6e90b5246328d6c4690a81313e3308c4ea357008400f82b6a35319842e051a783f642b2793c55106f63c9c64e51a58e06192442742b5803e094c15a8195065205c41f44fa18cc60e047d0478584a61e148d1c08f050d46860fd828297f715c45fd519f866a213a8cec6030e7618ea8cdc57b034e06fa7e6c5350ae51ade4ab80c31251149629283d90c521adc7e645258c92) (ReplayFast.packedGroup 6 0x399c75088a70932273c63885d7072e004c78949cf803e0e72453c33918ce02c4630806503561cb400f83a318e2175c7a4472d816602c4217842d085231e46388c731c1e459a2f7c6e9016a02cc6be4563816602c400f842f085a31e46388e0f07350e36192825e8673158c10e85ef18e201440588c610ac60bac63681ab016602d417886cb05a201943968c7d071a31d420f87550faa06ac00e8e51067231a4185863504bd0e360588c610ac60bac63685ef18e201440d5810b0222019404d8c63012e306c09b88e511be0e341c48ee68e5b01440d58065085a1d543ea81ab0681173e216885118361f941d8822b0e5a173c63d45ef8ac602cc05a82f10d96044400f85ef0745158e05a80b3003a08842b18c710bef17bc2fb86ca90f30c2c871422998fa10b4028838500ca024c114822d18c631ac63d81a10eaa1eac8f34563816a02cc00e82210bda31f42b18c1b10a231722b1c0b50166007411085ed18fa10b402885cb01623184032856310f21cb474283b700560eca43cc1a118c63534402c0990fc9158e2f68c7d085a172c032811d02321bbc36585e318f60edc39681ad18f212c42b147f198ea353404b8c63183604841db805c8fbb319402e822722751f6e18f8c608d2f199c64a45f3856202c417583248bdb17b42f946858e2a18d436545e58e361afc31d45678c6635822b1c13d18ed0fee7b08c688787318c09081a305a23a643ea866f03ca04046fd873d00ba3bb41e183b398ca0cf61138c7a83cb04840d180a1000634d443c874c802300ac029822b18f60f2402d87370e7a026414a8dff0fbe3a24414878118c604dc0f28c5f03460cf400883fb110a31a46e8866f1b710796631805303ca31b40d283b318f21c4c2b182d10681158e2f8801d016602d44e7822083cb0bac38c8c790e2a10840d3857b0ace12648e981e50bda088219ecc6301f6068c3a38101029e31b416883471c7239244df42bf8e7a1ef439b8dff035e04847a28307057e0cf21fdc5cb0bea2184638438b8126318c63b857d086615640d3859708420e2c1ae8cf51e9a172c2fa8c7b18ce0f144558f36871710cc639838b18ce17d41ce835518de104c6a983b9167d0e2e0348421009e3cdc6af85cb10060e741aa8c6f1aa60ee422342478346073410987890f1a399c3ed882d071631e421082470af63c140348c6918e618dc39d8e090932146c2b1438b895e34648ca8d11073617946398c6f069244fc63d43639ed631a2114c235045217f2117c6970c6e0d8c38981e70512096201bc38b006e31ec04b823518d6024c631835d18e601a41aa8c6f06be007c63a841307f610741178c770afa0ee422388a7100a200c3f888391e9e068c0d0851b18be318418984bf02363fd40bd422f8126318c68c91cb0bca17a463e8c670d12013c778403787160d74639806906aa31bc1a4809318c6025c63a841307f610741dd8037239602544538c7518d61a2c778403798ea0eec302809318c631dc2be8b3f088e201c3ee803718ca08bc635868b168247dc2cc438b8126318c1ce839b093212bc25f8c7718be0e2c63385f50bd231f463d8c5d0846068c026857d0d0a0f14757844a8717024c631839b097e317c0d18499073a172c16d838aa3ff12641cd51fd885631c4217842723f731f4639835d1e9947e60f3825e8b6b097c1f8830b0b690f0e1e183b718de31c42fa8de4a3ef1c3c35151f598de379463851f39dd20ce4130826318d20c2c6e851f1874231c28f7c42d085e10a463891ed98f2465463951eb89420e528f4c5bf18dd479e3438292a33706d407d8c6d029e0b6446543b3826e466a125cc6b0cfe188c1258c691b723d841688c73069e44f41ef851b0766317c1758c6d06760a3418582611ba10ece24c83b3094231dc63c85730b12027a8f2c6850d1231ec1158c6a90a308a41168c6b10a231ea3b7c3af20a90cf60c7876f0f82224419e484385b2317a1d9c49f0765184640388430c210e2e1c58106a3c70c440b44dbf8012002c6df51e1834606948efcc5f05d631b28edc4a123b31c6463c51d385d6046c861c0b32185473604e8c75083a107c2108c7318e231e41ae8d1a910b025460d802b0132318c04e8c75034604848b68c67110a107420f91d318e631c4110916705a2126402b8e6b2399221604a8c1b0132318c0338884a3a7107420f842118e631c463c84b722cd45b60d189669d970474090811318bd0b5613182d51d9544ee1db8c7a899b1084266512f92ce319a871c62304bd3c6600782129d5f201c4018e9321c519be168830b068a0cf4636449d8eda44ea0e9c11d18f219bc24e8c77028e318c0d38f1907560edc0e98c6f18f615d42df8c65037e3abc7764f1998f219bc24e8c77028e318c0d38e7f0f920b440258f1918da0bac63388390016084278cc1a71bfe1f2408582d1023a012c78c8f7b80ca00046308339225e3cfe185887982fa05ca0e9cc790cde127463b814718c639fc3e4804b07560ec41db838918de31d463d809d03a631cc79f840918da115478c8619114119be63c87c9009621e47bd83b11a9a318c33781a71abe31ca43ccc79105215d40e38c63034e159a337c7ef10521f247bd83ab07620edc6378c7518f60d5c6f1840908aa1a6428d83eb0d0231f4311887918da19bc17585d718cd3dee0878ae49e03474c63d495b80a6)) (q (ReplayFast.packedGroup 6 0x6c44b341038162317c0818c6705b6040c63380b318e202c462f8105083e1f3c0c5cd4d183621a46314105831631b40828c7d0162317c0d48065016631c405091db1d51062e0818c670162317c0d48065009a3b7c0598c710162317c20f8c75012e353460d8f0f18c504160588c5f0206319c16d80b318e210b40588c5f035201940818c670bae222a081c18b18fa01940588c5f035201340ac8103020a1d4c6fd80b318e2028400e822105a20ac42e78ea910ae02ec63a8499093e31e42388c770b0e15ca0c5c0650162317c0d4804d02b2040c08287531bf643fc0598c710142007411082d10562215c63c81638e320bda082c0b318e202c462f801d085a107c63e8c750136088404b83c31835040e0ac80b118be06a403280b318e201340828c7d020608a42168227183620e46328737024e3bb2082c163020a02c462f81a900ca02cc638804d0bce31ec3f88737107210ac8ec4163820a172c0588c5f035201940598c71009a107c2e7875718fa1f9c2f38c7b075e47ac8ec41058162317c2e58c6d020a31ec2f38c7d02d201340598c71085a06a40328755105e062c6348163061609247c74163816631c40588c5f00ca06a40508ea9093e31dc2508c791d1a0474026874f1cfa10540b18c6302fa3bba0c5c0b318e202c462f806503520284754849f18ee128463c8e8d023a01343a78e7d086e0c440be84151dde318a082cc6d016631c40588c5f020a107c63a8d4d0fe2025c631873718363a246bb812105a2466a082c0b10166056430281030b96317c0d4806518e201343aa875710721f543f3873702d21fc41d78391069e31cc728834318d20c2c31b8f8e820743fc8da85f90d8a02ea059c0b118be013405989cf0206319c0828c61035201942f48c7b0bea31f42e58c4d0ce61f5c3ab4105816e02e42fb41038162317c16d81048167040c0598c1b012e00dc63a842118f1040e0598c1b0126318c058812318bd02ce0588c5f024e062c04389cf0b9602c462f80a1003e01741cd8499020637ec5cb8c670bea17a463e8c7b23de02ca0c5c01f0142021c0588c5f0e6e3a248ff8102821300b43f9844918e60fcc0c5410584ea31d48e8801f073611b424c839d0162317c0508105095e31e40d881091bf6049c2e580b118be2e5c63385f70bea02dc63e8c61085e358a082c01f073a172c1cd846d1bfa02c463b84c9025204146fd873d172e319c2f48c7b0796017213ac01f073602c462f827518f212bc63b829104ee306a148c093006e04946314277803e0e6c13a8c79095e31dc05881051bf604a41e3873d00b909d600f839d0b960e6c23684990162317c05081b108423aa40328dbf18c2319c05b85f6849f450463d41ad80b6001410841058162317c0508499095e04a4082412d825a222a0b4c0b11085059e2fb839c814f08841d182d10932029a0b2c2e1042102ce1e58c76816302c4630801f02d231c405981ad1a3631e2059c0b318c635340b38c7d013231ac344842302ca31b419c8c6701623184032824f052102ce0b38c7d0ac602c463081a1049e02cc639816718fa0ce4633804f00ca028400f801d0ea61d54741882f1e0a19d463486230b69093e0b48c71003e09d20b4c0b318e6059c63e816518da0ce4633804f0162318403280b5003e175c21681d118c606843aa8169105e22e4124c6230ce902ce0b38c7d02ca31b419c8c67009e02c463080650142007421480b318e2175c0e88c6303421d4c3aa81691e0a3a0c4178c7918d20dc443c867483a3024c6a68f411f0a306a059c01f0736059c63e84290672319c02780b118c2019405984991c1e31e40d6851d0ea620b42b4416980ca222c3cf82d1239d059e0b28c6d0672319c02780b118c2019405a80b30142007c00e87150e321b2c63c81ad02ce31cc213851d0ea61d543ab8e83105a399c3fa83710ad20c2c24c816904be0e1c63441698c4616a41ef83a3069e31c20b3c633117105963968e830bde02c463083370672319c05a80b3003a05942e5827718e205a40b38c6882d306ac050801f03a20c447828e8b02d210943c4851b18e63a7c1f88623049d059e33e838c82cb1cb474185ef016231840d583370672319c05a80b30142007c00e856702ca31cc453838d07e231a428d91e282cb007c2f78d050162318403281ab0672319c02780b3016a159c3aa8ed90e5a1f4c7418337014200745e887a9071a31a438981d10622059c72882490d9605940b4833505c60b7c2cd864b0a3d1ea602786230e261b2c31a87a89a0b17bc0588c6100ca06ac19c8c67009e007c05980b50ace1d5c3fa872d1d060cdc050801d18f23414639851d06e20c44634838d0c6a188c36583df069e31c426183a29a0b318445388b987e20fac2a3853a914f013c31186370f5341fc63445678f5231e4215842718e231cc1d1856711711ea66828c71083e31d43d4842518e51ea66b084510cf20faa396c5ef016231840d5833918ce013c03280b50166007c3a988a718f21cb420f841d18e231cc25f827722cd1cb600f80b3016a17bc0588c610356019419c8c67009e1d4c4538c790f521e3419b801d18ea027463582930d021cb4638842518e635842e58e8b18d218dc1c64d618cfe34d63198b3f8e261b2a453c42b18e21cb613b839c8bdf31f40588c6103560ce4633804f00ca17bc39687551d46) (ReplayFast.packedGroup 6 0x6d402982e3067231b4175814f11c90ce610e8c6b05c6228410c813723c206d40258053060e095c4728261029e1f2473042e3843204dc16882e318da0c1c12b8261051a3ba43d38c651d5a1eec113805d0612182c63d4307826e4784168805906160ab45b387d10faa3ab474c88ad05e2317a171c13723c20b4402c82eb05da0b9462f8e990f561efc18482bf18d222b439b873d1d121e047068eab1aae318215fc2931ec6181c1d942758f92053a008c09918c604dc1118c6500560264631809d18ea014c02c82751b7208ac0088c6900ae31ec63e88850e820f248f28c5f101221fc13bc5f118f109d613b809d18ea026463191e105a2088c632804b00b20f2402e87371d5a37fc13a8c5f05d631b47bd8725002231f213ac09d18ea0f241118c6500ba1cdc744809918c60b4401588851c1a31a463082bf03c231b414a8d0e84d3072c16a8c688497092c39e87bd0c0a014c09e891b05a21e62125c13d00b9075e1da8c7b044e31943b087370fbe0ed463d822718ca1d8439f87ab0e6e1f646ff8eb5017231d420f805304d2075c6358efb049509a61da8c7b044e31943b0874110121cdc75a80b918ea107c89e838f18e60d24115822f98ca31ac117867f1ec2475a117cc6b18ca1a0422584490aee0fcc63c83eb045e475a124c1e305d208820ebc4d100b2126424f8c5f022a02640ab41d180b23ab4758805d035a0474094817185a2044a0b4c35520aa112c63d86891e9a31f2082c74110121cdc3ec841d1bca31bc6a9802d0fe60d3478d83dd0d0244cc63e4103876a0f048fa40fd8b46171a05cc09d18d631ec34c84331a9a025c6318c1b0172319c07e810318d204140b481a7034a223463c416985a204dc3338bd117a605a4637802d1e8e1d3439e873f0f7a1eac183828d05260ccc3278d8482d304dc168874518ca076c02580590092439c0118c7306aa01a463884251cc21d5413087d50cde095a082cc631836319c8b68c5f026e01642f8811b18f2126425991fd034e31c43a883ab18de16fc11b4103813a31ac2198c7b1a9a318c04b8c1b0d3202e4633916d18be012c09b805900ce040c16885f118f247f40d38e071d0a319401691e882070274635866708662f445e98e331c0a3ac43d3828d04d209946c240fd8866353404b8699183602e40ab8c771836318c09b82370b7e31bc1e088d8817331ac63181370bce089c33f8c650c463bb40eb87371b7237fc16891e1078647cc8ef40b3809636e46558c6918ca019c0158e848163196414440a198c6306c0508c670e320f0c60d812123350286043896680b3007c0598c710206318405b80b900b210b4215842518fa31e463985351a6a0fc202cc0b118be028407e805918fa05c40828c751a9a025c6318c1b02423cca082c05918fa05c407e80b118be02840828c63034609d2082c0b318e23d0402c8c7d020a31e40498c1b0162317c02680fd02e205a46464059816631c402c8c670bae03f40588c5f1e2e068c0e88c6281fb02cc63880b118be0164633810518f203f40d181af18c631b40498719183631f404d8c751e823e1207ec0b118be016463382db049231b40828c7901fa3cba124c0b318e202c462f805918ce013417080fd18fa05c47518ead1d6209242e9838918f63d540d68d2518c9092602c888b18cd03f602c8c67016631c42eb888b016631c402c8c670bae199c0828c790206318400f806700d222846348c730a6a0fc431c8ef680b3041463c810318c202e405b80b118be028400e805901fa31f42f6817104420b447548169835e223207ec05902d202cc63880b118be0b8c60d876718c60b8c60d80b3100a31c202cc169020a31e40818c61016631c40588c5f0932127c63b805901fa092463e82e31836048463185891f9a31cc03485ce849302c40828c790206318405c80b7003a17b41108719049101660b4810318c202e405b80b118be028400e80591836024c63181a305c631f42f6817104420b4474642e3816621446384059816631c40588c5f093205a40828c790142007402c82e3034606bc6318c6d016631c438c880518f901660598c710762041463c810318c2007c034800118e6016429a83e90e8215cc1f988090aea111a171c04d1d1a1d5c78e82d10fce001c11085cb10c105a60828c79020631840598c710162317c0268c750136318c0d18097183604840b48499093e31dc2c385730a6a31cc03488391e3a1cdc016802b0fe23c0463742df8b7e31ea0b4c10518f2040c63080b318e202c462f80a10fc21d4403483ab18e631bc29a8de2820b040c630855902d20b4400e810518ce088405c80b70bda3b420b4c10518ce05a40588c5f036202cc63884a10206318405c80b70142007442b87650fce3aa40338069001a31a46398397063e172c7c782210c720bb43654277845631ea0b4cc6d016631c405080b118be05a442b87650fce041463381b10942040c63080b7003a3aa400683970b960884124c6ed05ed08a62e58ee082e3040c630801f003a019c0348c6902e231ca082c0b118be06c40598c71094202840828c1b0126318c1248c7d045209d609187e084530074033806918d231cc114863704bd09260588c5f036202cc63884a10bae3c5a114c10318c202cc63880b118be0284185831f18da0b8442b8ec516cd05c631b825f02e20fc2082c0b118be))) (q (q (ReplayFast.packedGroup 6 0x18146ff805902260bac63682d1044e319409d8c771dae31e40828340827700dc60d802b05a204f40eb91f318fa478409d8d4d18c504b602c80b302260ba402686f3097606f40b340b398d6013401b8c1b00b2043c0598c71096612ec26184bf18ee393c63c82211a920e642f48c7d004631ec21780250d0e013c12340b3823a00dc60d80b30e6e3bb43ee40b38fbe0134087811d093204b463c803718d63ad40598c6d001a172c48d82271b7208841348c64801b10ac3ef80371836012c1ca8397076200346a681e5107102ce21587df006e306c02581b3107208a4059412d809a126401b8059097213042f88e4f1a9a3d04110841f0b960e52026c0371836016408d811505a204743e4824d18e204b4635804d18ce0bac17882e918da22b439b873d0e7e37fc3de87ab06120a34149814518ca07646998c6f0ed2181c19e414584c20b441318c6903c2095c185833a809b04b41268c7100b2046c08a87c9023a0b4401b8c1b0096083c02685d7017231f463a809f076205140e0805d03a21cdc73f81d30422002c38c86ed1d4631b47b881ab04e9013601b8c1b049a31c402c811b022a1f2408e82d10ed208540268c6f1cfe31ec39b8f14825b09346388059023604543e4811d05a200dc60d809d18ea0ec40968c6d05d6319c02e87371cfe074c8188216825b0264631809d18ea09346388059023604543e4811d05a200dc60d804b034a0a44633874518ca04b42e585d70ba631f463d869b0b7e31bc1ed912118e63ab47b08362825b00dc60d809918c6069404e8c75076204b215fc2df18dd0a4604c8c63034a093463880371836027463a83b100b2046c08a811d05a2012c00885cb12b631cc02e85370e6e3ab463e8dff1ef61c92126c059022a047408d80371cd2306a123cd4d02ad08d626e84e9160507a601683bd00b506e60d18c62829300dc09e8c1a828b051c08a40b98bae174c05c8c7c827700dc60d80cd0e7e1eac6914125814e31e2066c3b100b502167658c62809f0f1c2bb849b00b501361db8726806f00dc04a8c6a806f00dc62e403b837205ca01bc09318c600ec62f81a3024600dc6388061009d00de0268c7b0d16024c6318037037e1e0c3d58292806f024c631857b006e31e2027c09318c600ec62f8123009a31ec1d788d88077024c631803b18ce013463d868b00b20c1c027811323c20a4c09d87ad18e2202420f876e809f0c1c0498c630076319c1128c65009a31ec345811d029231dc1e286f9009e31c430891c8809f013463d8c77078a10cc0498c63006e31e42cb8421034e0e2c45588a91cbe31f201dc04d18f61a2c0498c6300b200ec62f8307009e31c414987ad1012242c63b83c520aa21fc63c84bf0236051408a404f883e0ebc2e99055100e3a8475885bc8077013463d809318c6068c01d8c71083e0ebc8b9403b819a024c63181a3009e013463d868b0076021463b8ef1083a10848f640858076024c63181a3009e013463d868b078a13341488c788077024c63181a3009e013463d8069010a002c639835d007631dc1e2812520aa201c7578eb109321dac109403b80d231cc1ae809318c601648ca873b19ea37f425585cb007631941238ed0819b024c63181a3009a31ec2ba857b0afa31e463b80cd00d201940428c7318c214d42b98499095e3c9463840cd8126318c2bd8c790346013c0268c7b0d16048c01b829318e209343d1404d8126318c0668c5f009a068c04b8c75046a08b41198c6b18ce319409182db1eaa1e347588e671bf61e043d38101037e0a4c004843d0ea9033662e82ed0126318c02c82bf034e06940d08c7918da318425f84c118e20334639862b0a6a0fa40bd831d03d10bb602c8115012e31d404982ed18e2318c0668c73057e318c0d381a118f2318424e8fcc85db052430d8c76857f4754183809318c610cc15f8c71027604740a48037037e31e42cb877b08420bb439d8c73113e357a176c09318c604740df877b105200dc1b08c788277318c2198059022a12cc25f8c7718f2165c09d8421112a224c73842bf8126318c0668c7300b20afc637803d21ce107c02882ed075a31dc0a48233022a319425a84ad1c0e079c63442ed8126318c0668c73057e31bc1ab803d083e0144183805905da00341a9883918fa1dec40181bf088e04741f9811502263be483c83e8860f024c63180590af615f48918c7885db024c63180cd18e6016415f8c6f007a439c0e58357083e01441768ea11d620e3c24c811b05a208b41088c6685db01643bf88071d4606fc22388ab023a04ec1f981151e2231da15fc41f00a201641d2834b057e052408a8499071e3a8444e8ea2857f0e940498c63019a31cc20f805118ee15f409d822d037e319c3bf87830ef63a443d588390f3e0a4c63e80670b961a041fd427582e631820f2c1a718c504160d881b323bd029e0088d1918ee0f1c63581050746126425f84b718be04a402e87370e823a244048221014e0b446308107010e06bc636824b0aca31ec084914118dd04161aa8c6f005a0d746398d1918ee0f1c082805a83730c2c5b3405398d20794636830718d60794636813723c206d4168804b00a60164299821d04ea235c472831118c205cc0be81b90efe1e0c3dd87ab057e0c220f2c13723c2016417582ed05ca317c45682d10e6e3a24080834503c90b8e10e8c6b026e) (ReplayFast.packedGroup 6 0x353463181211dda3a6439b87ab1d12041c24c8ebb18f600448a88c7c8023003c63a809d23ce31aa007c00b18e200dc60d8421084631e463e85f5014d00360058c71006e306c111821d001a318c6a684210249003601b8c1b05c6014a005c00718be00dc20f842d08563534002cc7d014231e2000c00718be00dc60d8127000e317c00781b9001e001c62f81b118f200040028c67001a002c00882e500260094638402b81623e3a012cd4d006e306c3f28f2e802735340038c5f036231e40d48c61006e306c05387490bed00466a6800f00761cfc42287371d6a001c62f81a918c200040028c67001a002c63580371836344c634801118ca32ac11385cb18f61a2c1e4860e8023073c16a400f80020014633800d000e317c01b8c1b00963a140128003005a00ac7468c6f18ca0b44008400d80b2019c034806518d231cc63081e1063e343c7c7817b0cb214bc3884005800e317c0028c65039a003439b8e7f05b60842006c00518ca00dc60d802b000e317c0938056800b00dc60d800718be049c0068c6b0002001c62f80371836003c00281b1034631e46318d4d00761cdc3a08e7f1012004c63887f71e5d004e0038c5f0346318c6a681b118f206a46308001006e306c02c87490026013463785650211013602483550046072c0ef8213097a172c21c4013800e317c0d18c631a9a06c463c803718360ef41e3801318dd00ee0038c5f0346318c6a681b118f200dc60d912100ba31bc7a083c718e2004e6888c76800b001c62f80371836012c41c8ea31d0a3c1c39b8eb1000a126402e82130712172c8f8400f800e317c01b8c1b00ce01940418c6918c23cc4736400d800e317c01b8c1b013245b4631400b800e317c04c8c630346027463a80371836012c41c8e850e6e000c016805d0fc231bc1d884991dca31c2000c0371836012c0038c5f18da06bc0008ea31d623a4c41c877b0e6e002c0048c6f001a319c1708f0b111606b40b2804d0b96015400780cd02ba31c424c8438801b002c0038c5f18da06bc01b8c1b0096000441c8737001231bc006802500563194008c1d9006e306c02c82210b96008c873835518e6089c638888718f500360038c5f18da06bc01b8c1b0096000474d4009806e306c01680108003002c636800718be00dc60d805900ce01a4000800918d231cc0068c6503b6450c63780110e6e3a240938746802300dc60d805903d2015c6a68084801b31b401b8c1b000e317c0938037183600240038c5f035e0b64027400b800e317c63681af006e306c02c82d10016319c009806700d200246348c7303c200ec637914318ca00346a68c630242013a006c05900ce31a40f0806918e6450c632806518c2002400082d1000e317c0d78037183610cc008809f009e04a400687371d12057424c8ee518e2215c63c85891f99003601b8c1b00b61f8c006404f820239ac776403b80260194630800905a2001c62f81af006e306c02c804f1a9a318c09081011d921d8c0be87d50075013e168800718be00dc60d804f1d12049c080404f806e306c39b81e8809b001c62f81af006e306c02580591a9a318c6bb841518c23cfc7554013800e317c0d7803718360b443af400d98e20f24127400b800e083c1794007806e306c003809918c604dc0278c67001a39fc00982d11c6631a400380b3009a1bcc05c809918c600dc60d804b0422002c41c8f7103421f6a05cd1cd000d02ce0278c67001a39fc00982d11c6631a40038037183609f43a28c64809f004c0038011806e306c10e80108027016408980070132013401b8013000e0264631809d18ea013424c8037183601641d8841f0ea2069c13b401382ae12cc638400d8e6e001c04c8c63013a31d402680371836003463b84b318e20ec409b805c801b0f1c09c805c800f01340038c71096631dc0598c67006e306c00983c718ea35340068c6302061e0409c85cb172d004e026800718e212fc63c84b318ee00dc60d8c6b0166319c0e8877f100e003463a84210aee111c225816920aa354c34491fb18f50036026800718e212fc63c84b318ee00dc60d809b18c604e40d38579037d001e0598c67009a126408287370fbe39fc09680070172084c0098392800f003463b804d0932041439b87df025a44f463980b318ce00dc60d8f8518fa1d044048e7f1d6a01645e88bd318ea107c4578727071e31bc2e585d90baa174c1a4800700260d4463d8211045e450c0ed8c6905a60b5c4008c6d109a1c645fa8c791d1e013a006c12d020a1cdc73f87df0166319c01b804d093201642588c79085600341c780b90026027c108814702e104b608287370166319c0268499006e306c1d883b518ea31dc05c84b1001a31e2082c037183601640828113023a3bb402b805d18ca00b41db82be820b00dc60d80b318ce013424c82d1020a31e42588c77076a052402e4105806e306c2158105034e318c6a68f41019a06b400381bb0f21041601b8c1b00963c5c05c8c7507620512059c04d093200dc60d804b00b202cc08986f305d204b4638813b0e6e22b4202813718f2318c21581051a9a3d040a2cc8d0002033209dc12d18e200dc60d8c6b00b202cc089804d0932012c3ef813b18f60edc0a2824b18ee3b5c63c842b020a1e2a0a2c059043a044a09dc05902260ba402686f3093204ec2e585e3001a1b2c25c8c788277)) (q (ReplayFast.packedGroup 6 0xbae1758220895b12644788b6509be23ea255c8f112122d6c27a8baa87af0f5c07c91c30921129622f815f0375127e26a8e131d2a0f3224ec59d0671126e326888288eb09442d890f688971bb42b6871e8893018411b444784a207aa21bd1dd0c0510be88c86c519390b7626d845f0ab60b72215c5b103d510a60db84eb0ee5109e30c8dce884b19240ba442388c2014c27f8361071a0d5424744218dea282a20fc67d0ef910762d08024882b3f5c4fe4411852e0e2c202c09105110f7e1ef893487f71bac2b7816481ef007c00d80f687f3044405d43f5873a3bca1efc0c7158d0f7670891c48183118467f40bf87ba1adc06080bf14590f7648288b7018e23221edccb110661b3c1b6843f09ce05d42c281871d4d06060c083cb924e22d418289488793113435143c788d215c47ae86eb0eb613221e2d15b16010f0e36184ca878307fc82543b79df214e21dac47f102a072a1d9c81505890e5e75e84b10eb633f21cac6c30d9247e21c9c1730a7d05e605b81788723117c4118d92871f1834300438d81a6038c01141d98b5207621c5c65b204d0e1e3328e2c86e30984490436b8aa23f5201cc14100710d8e2d4918886c313fc8c0435b8dde17fa1a9c54518690d4632a8474869b11848bd434b8c421bf21a4c54b21b10d06708909e867b1b54722433b8d9e261a19cc6cf1c750c4615890c4860f1b4442942f186662fca176c6630e610b9615785ac85c71b343688a3a85bf219459242d9808a38f216bc6c11ed1016e02d8a8b076a0eb41d38c4a80b7016c16b83c10772314216bcd7f078e312202dc05b1b010b5635f86c71da50afe072805282bb116c437900b104e05742904293971e044a148c57f0a420a3e21983d308210a362b885451ebe3fcc61a427f8a9233ca13ec663061909ee07f8cec84ef0da4759418399a2060c2c0427588ae129404141078c9a041a134c6cf188d098e8b4836b0921093e2848df6849b3f0c192424b8dda41c415683451f89091e2768d66845f070c75f4229866a193c44442178a06131a10ac54d2041084e2708bd880b7016c6ca4211940a07f65328301167107a60f4870f0bc907a629e853900e61b043628fcf0e46344c32141e5866a01b46e6827a83b319f43be86430cb237420ebc6ed14d9074e30f918a83a3168482241cf899602a482b41cd84aa07aa0e5c2a106560b120ddc3d9104a18920dcc571204503f632a80fc83671c1c1518866836315c42a38ec0835f15c40d6c469192506a64c089cd0c3a272a0d2c2451121068e074848b203d064626d855b1a51002e2d1800f0cc203f475b81db04fe002a0c5c91d065a24ba0bec335134905d63678cd482e331fc67041698032007407841678dd21c7a0b2c3470e3d05761fa83f91a5105261228036828f02bc7e9414589c20e248158e46827b152c07284910d9211942338ddd059904ee12982b51efa3fc209cc6270f8e0c5209bc7390412009209ac0ab02e904b6104804f8e1e013c095ccd9059904a659e908716f5049632086ad050d048632b8ed4823f008412b411389d22f62084c65904a60a1a083c4430d1904168be87108207197c0fe903c820319e438e40cd88c2119487e40c5a1760b32058c5c5014f1b1c16640a386fa3cf2050cc370869005658e801502661b5c36c8a890daa42045d340158142029c058867b002a028c58e40b98cca0a22051cae70cce1b6435786ab0d9a028c2a7854b0a9a2bdc220864d0d1a361442d880d019a15bc05c80c514fd033636b86af171a2d4c3ca40b99ff22aa4197893e8167193442c40a39642199c36c8647016629742f5856f0d5e1aac3668ff915522c1427685910a06238405c8eeb127e0cbc05140b9960a10cc227868d178241b2059c6d7162102c636a8b1e814f1b5405380150cf62c7a053c60d15cd028e0608c4681431b5433e8b1e802b00545da4087803e006c07740858ab635a2041c6c10d920bda033c3890bc101763688bda80b72a2c1de8c5280b32f545eb819080af187c1ad405588c24462029c4ff1941013e1bc8381091a42d2026c3350ca2402201dc3350ca2329201bc647212d00b633486090d19009633185c68027154c82e40118cb2094c320400f87ca11da006c20701da0b32005c0911c360962004c6c70d7e0bd2003c66303fe4522002c11f025604f409a400381460b843974001800e317c01b8c1b0002021c001800f1a99000e0008037000a31cc631800b18e2001c62f8c1b0022319c00187371d1239fc39d8cf50932172c78c886c800b001c62f80370852109c002400398c60044633800718be00dc60d8121001a00040058c7100ae00240018c6f1bca3b942e58499172e37ec4364011800e317c01b8c1b02420044635800d0002002c638801318ca07641138d4918f631f48f791e718ee1e9c1e5855c8027001c62f8037183604840088c6b1dda1cfc3d580131ec631a2009c73f0f561cdc3f7801118d60034000800b18e236e46e285cb0bd231f463d8687051e09847a586230cd900460008087000e317c01b8c1b013a31d4007c00f225d00360008087000e317c01b8c1b05a20034633801101323b8c631401180020b440068c670022108463c8433001631c4043800718be00dc60d809f0ce239b425781288023001c62f803703150036168800b18e2021c0038c5f006e306c0068c65001e) (q (ReplayFast.packedGroup 6 0x62e0c5832f066a26323c6c8b305e51e2e231854501570e4c055853e8f13118c36547839b7a43323c0c6c905d2133a3bdc2f9054a045405482ca8ee71d94791476181da1d823b7c5510ed61244247837507191dae2a884651b7a0e341be84968c6f0ab431b4769a2fa30023b3c1c101b6053a1e4c65d0792023c3c94765a2f2124216cc2d9092917f62fd85fd0b560e6a3b1c56f0b21079632881e48ec30364011475f856244023abc64d0bad1d4e1a289528ea3193469d474f862229b21d9c459018e0ecc23d474d926e0ccc4fa4749a0a627d23a3ce2f02611d165ae8b468e8302f465e413d8a1204f21e4c65d0791030627d80c08e7f1974716473181d61ab460f46038c060b3a392c2a3048a1cc2294c7250a5227ba17ecfc305f9016603680588e7b0d1c72b4737848a212a398c3d908be057c7158526810b0f64042469d8cf21a72397c67f0e39064e2a5846319a645742b68192826304c457846f980061be21cbc571072d0f1e1e38aa08e5b1ae4578472786a605ea392c32b0662263a37fc1c50dfd1c5e2ad8e348e2b037c2a981c30a121bfe0cf86fd8122166237ccaef15c239d457446b994aa0c044fa44ad87ca12b235bc67d04b50d0e1a18aa08d5b03ac86d40cd8d8a033234dc239012b025411e44378d8a1b2421b46899dd60714048876c8ce70d1418746718ade140c229866d838e165a321c5af1c4118de83888b305ed18be15683451935160649b8335133514d62b68c928a5715b48ae8b930a790f1e1978936872f1bac1cb83c680e701cc29e441b9a1a026c20d4317866e0c5a294c32d065625b2256c657083d0d8e10e8362885b194c33c869d013a12821fbc6670ab23b421a7c667026507668c683631c1607621a1c32d13350b862d4867d0c8507a626b8d6c82b70e040ad849483570204743804101f901460638d6c80072ee400140338a8e0f940078ccf0a79000e338800309a2168c34484ad0cda080417f84690dd615c47af86ad19ea06548d680110b01000e2d186550d1212b40018679192a048430f8cda800712b400186e90cfa325435685710e763efa001c62f0b46195434484ad0cda18dc0f485710742303402882e1181206ac38991310ce615242a3852b0a5238446cf83f720e22fc47b38c0f098616fc08d822100ca0d3c5f38bf917d62ffc0198002835718dc33684ad03d20b84604857107423034028862f0b461c1c64a91391832048429a8255085a11545f88c1300ca06ac39287531d221f4c5ff834305a20882339c5a30caa171c0fa820508e231641f3902c85c3195438c9193192907a631b85a3095a19b40f484691ebe3fbc67a86730a8107a631786890cda07a47fc871f1eea36e47d883a11a3e0b8231bc62f0d1212b428786eb0ae21a6a317c5a30caa1a24256866d0ada150c3178c970c3a3fe47fd8201098618dc281811b038e41f2356c6e90cfa07a4391469b83d21c7a34cc3ff228e008a100c543040118ce2a1856d0d8a1afc29c86330be91a2e2a186530e2118de2a1856d0c6e1642317c4ad0a8615b4336871103d223dc31787208c633e0c64b86311efd1a2633884ad0a8a44c2343c34521f119d62a2856d0a121642339c321032919c63818aec840315b42c841f389fe334a0f4c66d068a07a438a866d095a1c0c5768a5503e6396c57841f386020c0c4fa88d9054e0b2433982ca83d319b41a284ad0e062bb452a867515e20c0418189f511b20a9c16482cb1c0607cc10080d1229a19c41f381e88ceb1c0c576901d192a1c0c57684ad0a5244c2339c04501a219c60f98ddd0b5e11c20f4c71703d119be2d783e8895b1c1457344ab895a12aa250c653226d0fde33686551eda0d44388912d009215242a3852b0a520bfc287832308aa3a1c1c18f67181e304c5f080f707ee2f9c5048b3b018e252a170c2ff0a1e305c6048bff181a2fac25082e114d519b63838aa08c7308cc0a746378a2a1bac67e90e91d79164e2b685928c57152489846278a8e1e3a312c6e902ce1c6c19b8667062a1ae4313461d8cfa3b4230dc7051ba918461ba8e528c1f3f1c3068d510501180e5788a5506060c0446c80dd13e9180686181148bff0eac69e45f78b3a1bfa2fac56d0e3517c622c82688bdf08243318db48bd319846e443c38d920f0a2f1c6491b4509b62f182cc805f00bc13645e78a8a33222f2c51b07d1178e36484948bc315ac75e45d98cd2280a2ebc705111102e603f80b88b9f192c73b45cb824630c22dec459067116d632386690d1916b62d4867d1ded162612a83288b031b2c190916a8aff039465e457d865a0cbc48f457ba2d619022bcc66106f615447944069866601a22bbc553092d0a063268c8283f3007c72081f9086900ae01582808acf01b40004565832e06640bd4563870615763308efc87530ea48de45379b1a366c1d28da680d344ac06383b280c7018c0348c868a6714c486e452f8de6132c77986c90a3d14866de84948a3f28d4714451d871a124a275c1770175137e22f8b0488e31b2c1ffc47108de008a0b8cc7f02e232041ff8ce8815f02bc7ad44cd8b3a19a47b944c39eb647142e344c193ee0ccc49c44bd8cb2168c7e844bb865e0cac49444b980c2071c04f44b7967212d64748305140909be2b6826f0e4112ce32c85b104a218f2258c31d237d012e025842d1d0900de7e487cd006d) (ReplayFast.packedGroup 6 0x15723d3c4d10ec608045a9479788221c9e30981630dea183410846f98e0e1c0c56d46f78dee2dac32589b28def191c32789b08cbb3cec51c46018d6a11e202ec64b00b90ece19983b28b73150c1c9441182c61ae20c0c3992175058e30286ed0302058c2d1865506a243c41c088ef0d9641246de42e583fe198c208416382c6197437b416383021be40fa82051b7a449417281630dda1bd430285a1043a420487e85b90faa38545d0801f1fea1c3c29085170e76021c0e286010e32165439387838122460a300c5a10dda0b940b186010f2d1be632e818102c61e0c37bc2e5224a1bda32ed12505ca184c37c45b98b42181487885c120ea087c3ea42e5a24a06040b186ed0dea181417287a703da07fc10281f51b7a16e487885a50c8a1c3c36590ed053a0ab405e865d13ea183450245b9840a07d46de86ed0fc623bc1c687d10b711e9e0c081630f061bd43f382e58dda181432d90fb05ca1ef4878904911de1e9c6de838d0b73042c36582f7017616e41a285e7002605da112c5b90f5906060b186f50c0a06042d1865506c610b47b683512316412410186f70b461bb43d480ad02161d7c1128153029e071c28747a98caa168c3f84181a24a06023cfc60b0c0e26ca3c6c7070e0626521dbc6c50ada0edc2fa441391ea23e20c0c18108261be63d491051a7d1bde3f288028827104c3de81810fcd19763668cc7058a16dc3d8456386ee46a2209c1810dea058c28784130fcd14a636a8b9089fb0a54030824088271bb430282e5040a13f439c810b0ebe088c112841289fb0b9432d860520921bb473185631a6613f4294456385621f22294c605053628c227ec223044a0ba4209ccef0737026c0aa42e58cb620e20c0d1250b421bb40c0816305ca180410e90810c0a1bd412485150b821c3c2c8871905e50b960c086050dda08745d08385000e184c2d081631f02071c030869b062246cc3f1808f013a0d541ae8413222217044de817b13ce1c3c8c185950b323d6c2ac84d1029e03ec80786cd0dee213c40c84a915ca183458c41818c0a1bb410e816304921bd437686050b42170400382e5111e41bc38791a902c613f44618513040a08745d091dd07360ac47ef85290dea05ec0ce81c901020602294c5a10c0a46a40b190810dda08745d091dd0d9217047f9870f09fa14e429f87190f1913f617286050dda08745d085a102c61bd418887e306be143c27e85290e5201848d9809902a914a6376871f1c020bca27ec1630c26001c30286ed043a2e841c28f8105ca168418887e306aa46a42e086450e1e0d741af85390ab2420438c82f301f61bd42878393038201840ab80bd0dea0bfc36685290c1a13f2294c5290df113f658c8d9116190b9630286ed043a058c1248a3e85b30fa40ca419f815a03c2020c041008a067a124c5a117420d5483a41638f3e1bb412482d90c0a196c87d829b21e223bc6778ec7012e058c2dc824085b3118430285a105ca42cc16c424989fa158c1249125100513f62b187f304921bd436686050cb60a6c32e87bd19de10cc0b187c719460da46f28a0314163a7438185590ae21f6c0ff84fd0fee2224694880f14511fde4168a008fb7196c56847ab8fee1f6a2dbc7070e062aba124c8250c0a09243d587e5049220a41c0837911de3b1c2db85b91073181456847f58ae2151475e47e5860a1f9430388e484931fcc4128249026619fc3dec6050536114c6774217821e085a3dac46d0f7d0926124879f904a1f9a177c6610f3d092641488250dda1bd4302865b0cba412414d8e1119de025c3da851905de2b446998249047d1ed632d86050cba328c37a88251052379474e829b0d3e1c64677809b0ae2025c1b487f30d9a043c3de814f15a2326c26880bd03da07fc14e82ad0fea279c16287b50f6e204c23f89730e191fd615c87f5105b182c3a44829904a1f9c0b1c6ed0c0a196c7318b4505361b1c2d287390d3e0e7408881631f69209637686050b4242cc2b1846105ca0b663ea8a3f05b208741ad47d586f21f5240ac37b2351158e2d090b30c0a08741ad87e3147e158c01e823c8ebb15c43ae48039006181c50940b1840602c2404cc2d0b4e4342403c4670fc5093e12780128f5713fc3a587ab0e1e43c2402caff0ca226aa401ca450c16285a3fbc6470c9e275a3fac33106560ccc4c9819912451fce37986050b4619547b683510f9e462c82487f18fc6450c6998359055a15ea3f7c3550a5d1f9e3f286070c1a2baa3f2caef0c162cc23f1c20503ea008a3f0c20500451f7e6de87d08b8b198c88e40b18c0a171405887dd8b4a169c3b047db978e192c4ec47d986ee38a23c1c5a10de2181451f838106f241dc3c142d98c0a170438782d88faf0ba40a947d58b420e043c147d39fba27e23e8c38d22251f3e2d190b28f9b2b0426e8ac2846b08d458984d7160d1f2608582f9044a02b40a947c78c0a412415282031bce170c16685a50ec2445a177c65b19461e642658e6306aa0bba3dfc6f322111ef6087917f0f320e741aa8e6285df196c73182ef0b851eb624086ca8f5711841ce917e890f121c38847a991b2182c47247a78c0a1ce46998e628f4702f40ba479f8c0a17241bb8c4e80ab13fc02a47998b4a0fd23cad10311c91e4e3838c8e8f23269c1968aac885b1814216478f8666031c134465d8c0a197414d84510d45)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18e03280628347120c0d1488f8e0635ea149c4e905250646382819090ff1bcc8a941458c16051242fc2a52341215e3238fba86770db419d41bb8c9206ea016c64700591e1632c87848d5b1b548b145f78da240a227bc413166510d63288b8686d71b6c2fb4343866225e2135c0e7208503ae65380470111039e07580e7000e38dc3d4818a81d7039c37a80d5000e10d413584d10686062c0758b490ef60cb42748aaa81d703ac7954343854e13dc2d091ba84d7039c003843506d6066402685810dea14641a186170b42080c2ae89c518aa34c46cf87ad08aa09746d38d65088a110413589ba8b0303ac3569175040639921b5c00701aa039c1b5888e886b035421a85811aaa13c642b84f109da236242bc8dd09f22b8a2c0c435000e0354073818b054e215c2c088bd09da217a21ac20301ce001c71b80d5031635543bd804d086a09dc36c86fb10ea203430b85a118aa0da4740847e8ef7267c1968aa486d70dac21a42f98c2e28fa06ac0e7009a001c17c818b01aa21fc26889af01d61ab46e342f985f2001c0cc80e70ef6223e443888d8606222e45a83351175221e495833512f105f60be8940910b293c197892a89cb2ca45858d07162d0be6073804d000e38dc0c580d509ca21fa06ac6f1054a087472082f901aa045243fc18b0c2a1bec43a880d0c2e16841018c5506d2399443f832d154a37a4553487f933e37a44d0486189f221822aec6170ab921e633085c290db267c42fc33512751dee15386f1043a1dea398c9a9066a2512272c6f509a2139439884d889cb217c1978f5709ca22d242fc8d709ca2a9a428caaf065e251221bc6c1086d20b63328079232d039e00380e6850f097c143478d83f63c347c78cfb03f608dc04583951cf112c61f5878a829b1b24258915c81cf013430b85a10406315477e83690cc2449407387a922aa37e48a582cf1d0e1e3488b83550c2e3efc05e8efd0c8a2714026882d0cce02f402683fb10da13440a6824105161b34435885f10a121b603081c71ec920b6510817517b21b6452c40e78dd2185c1018efd224a198432285a118aa013437a8e591bf20b3c15482ab0b6e011c43680f1222e0d5407384d91059039e07383fb0a311216365843b090a445a436ce9706f20e0401148699b662f62430c4e111bd215e2308da5069a03647a84853809a2f62428c6cd11122f6440786af0db211ec542436b854a1bc410e82f902223e346ee40a38d920dac05148458ec23774167484387321042051c2a90ec2028c85d48398606239a416c61517b1137e26f8b028fcf42ec3f348298326279a3c6c7070e061e345f1893300da2aea412d0631401200e80689f88fef066405847f19fc628123f3d14d003a377a3f2c56d1dd51f6e85d8dde8f570da40ba47a78e0617c23d1c55b07211e7e06381848eb719fc099474794020ccc4a1410380f6040a39bcf8b1f25081e10380e1197d08fe48d823e854716741ec82a28bdf1b644f4457d8daa1f92209ca6106022802177c46919fa14e43ad8ff3098d083610682ee81cf42b420882cd01ce051c0e744118d920aac82b42ef85920b3c07390ba84ef293c19689788163331c1b8896a809b181413b85ef01621cdc3d1841104ee1bd402687a90825013639b87a30dee02c43a387ab0c0e1e7c39b87a304ee0bbc5a087a304ee02c439b82030c0a39643d386c70afa387c02647ab81621e8c57544138606104a3d1c2770c0a17bc39b80b10c1a182c13b87a302c62a6c3d4830312251e8e30687370c1602c413b87a30f4e2e723d1c60d0e6e182c05889d912c609dc3d582ef17060cd410184ed06da1e8a177c2030fb60bba39bc2770c0a453a151c2a30e6d1f9636b86d915191f6e1558e588fab0c0c47247d1821a1e621dbc543076d1d1e4a68607129d0ede35f83b68823058c537860714e109de13b841113e915f65a58607169d104613b830102c6295213bc60b01622804058860b02c60c0453040b1800e104413b81630dea15f43a380b086330a8c122815f06311ec60ac818e8e8b1e2c6694411882209de00382768e4f26ac1988a048df31d1453242778c2609dc39386f8896315b42584745860623a2393ce370e891be62be86f90163168410180b107020de485a90bb0ec2086c12d81ea8df3184c3a282778afa058c306861304ee04f437a8210896312c438f4277800e184c3068b2b0dea184c306816304ee38dc10842778c0a15f42d088150c26183437c872704ee080c73280b08f53080c85642778c1a1b344d58aff128e02c421f82768f4f02c46538e590f2f0de415487608e8b18340b187450602231a3a2c9eb060a2352312c2450ab21892301c4ff08c21544308838d00a515f6003857d15c615f4309860d161915f63cb82030afa1ea43cb81630dea180a2bec79704061ea42c086130dee000c3cb8605147e3bf438786611b3e38442be86cd1112203c3028a3f1dfa1c3c1b482cf017a05d423e845b0f4d15f61b48df905920b3c36480bd008e439c05587450afa1ec44c7474580061b344448175101e43d43a247b18afa0cd4498404d96d6000c3668335009a1e8c1e983d909ae2d8c5af86bd16b11ea63cb82030c0a184c3cb82b90c1a1ea42768a3f06d21ec23e4c17b0f8f15b40b247b18f4637e43d6c9ab065a2ac23d4c6451b763bf23d1cdf9059e1be43d1455d8406) (ReplayFast.packedGroup 6 0x474260874d031222347c8836d005e11fa446c4c10e9a062421f866301aa13fc446800703fe0b943a390e508aa00b46ce83d9164506267cb89fe805f1c2c828843f146e101c0c4802e911b198c896444d81aa469c22644f197b219241e2444d81aa003422686f504fe41ec8ad886514221cb2017c1a7005d11367189002830719245ec4145841213c46f441038cb6187c0818fc081bb117c2fb400d8db20374006888d028a060c1018df901aa416c0738703009a1b3437d8875025a231c226818b196122b60a686ca828b051418089fa828b013406e888d028a231c80787030db21bd4109c2130e591dae330837b2232290c3b54145911a001c36c86f506021cb4108841313f619a42ce8144911b035402b888c89e306141b480bd09e20092454c99b15ce2b841ec9010913b196c30f904921f643c43ef488d801a037438186d9009a0c044fd82e51842403c45e8b5717b1222e62281fb036633ea26fd01709bd060e09e80d4801b037436c80d5009a060c0068db30e061b3437d8875025a080c6fc818b10d2015c463412d901a082460e8df905920b3c1b482ab055202f4070802308fe0ddc7ac91a515e500360c180dd0e061b6406a804d01ca38bc006812d031621a202bc05704061b1c88a42078412081c65f80bd01a23ebc37cc369026d13c63638cc0825b003405188bc801b04b4104800d198243b41c090ba8307037436c804d0dea1b346d9830120f61cb449389fb0df621d443d880d108213c44b5888b000e40140c1889c89e31c0c37c41838dea196c30f904910ea0354366818321e246941c685790789060e493887d106e21d44108183208e27f206ec0d50f520372226c8a9161a00dc58440dd8602035406e81c30db2013437a89fb13ea1384446823509e219841e482111f8e21d443d880d108222742d08617229246a40329049040a1f8c1b480cf1e7621940b683ff1d863b6c8d743c98c3e0854226856d0791223618089fb0db227d427086f522b608d4278877b8e6a29da181c7e3229108d62a781c301be14244f240dd8e061b6406a804d0dea0c0c11a83010ef61bec43a887b101a210406e84f10226192c3d4888b911625aa278c7a92009037636c8303046a013437d887b108221d4406830101aa1bd406e84f1234e222e39689fb1c2607fc00383690f1a22723bdc0d50dea1ea483d44f18f521fda06ed00501ba38e465e877a860736cc02680d50db20c0c2a980df0dea1bec43a90ed09e20dec7938807049d13c638186cd109e416445a43038db2013437d887b1082154c37a830117fa160439687f7000e227206ac0d5060613c444588cf09da2332445c30309e2035444588cd09e617ac469488b860613c446880d489e3035427c8a5506070c0c27880d486070c0c06a88d909e621842f588e28147028c1654853a1760b2241ccab708862b0a3a0c37921750a6607480d70e7106ce32f8299072a0a0a06ac1b301aa298a208c00703fe198c13540d58366013406a8411009a06cc3a0904301ce07ec33184a994c229947e486470cd200dc43d82430e6639ec1414411a086039c3818979110e2984325906881ab035482188bb2086039c38181b3009a12a441c84110332420c13b8a5f14b2298436a81128823410c06a86f5082120e6821861f0cb6080c88a86c711151d0682180e7114106ce41c87410db222b40d98703111a214c463c64b0c8e26aa3a0c8c72086035402686d9115a039c3a088bb840609923a0c6fb10f61ccc43a880d117630741b4874108fd231e8218203001a1f6e1c083791d2e1f6a45ec64b109319244ce42658dd609920d9c04d0db222b437d887b0e6621d406a904301ce080c2c088bd03651eb63238bd883671bac0d982658ade37e40b241b390921c0c36c804d033206cc13287ad0c8e044c4d28b2702922aaa3d6c703009a26ac59587918c96044a132c99f161a2c240a48aa483671b64366870b0f5a1dec3c8859d0cd23fa401b868f07a6099484c898d1346116c0d948bd8dea22f2208c6630b02080c28c8bbb041a0b241aa86c3082122f633182030b021bac66b8519177608341648355082122ee5838b0d16122b8c45cc4450b6922de3309148916b191c457c64915fd22b632d861f2216410a455c8bb060a25aa454caa5048a267a18ccb1d06322aaa453c669020d035606a8a6301aa20e2450c1fb113f197c14b826a8fab192453c46158c9619244be413184061e3206ac6150262013437d88750c2a1c0c366904301aa1f5452c8a5b14c211642ce8867053a39623eac6cd0faa0c0c2ce88dd11be11640d98e3711ad222e5b890bc8f1b187c4c1472b8b3a17da37cc64b233d04c609884a98b02410a169c669050109ae14182891b72457a098c26b0afa013437d887b108221d436682d3026225e453188870e06192c4274131a0861bd409886cd19f60a9c5308a6314b622141b591a50df2295c14b878c85a71bd4098857d009a1bec439881710f6210443a86cd06061f5447388df0b3a1c0c1b583890df2177c16982db0e5612a422f855911c20d4c2a281190e763c0c673888b0a2e469461088da913b27ec500836b14091f7664e87dd1e4d003674b8137004a1b1c00647f78fee403a3ccc5a10f31225636891268f031b0c3c0489389ba38622b1c065189d0536361814c8783198c1e044838e06280a032c5a50ac5)) (q (ReplayFast.packedGroup 6 0x39c37a9005001a296c22c84d70dae00b406a82130e0601340e18235040e0f2413bd08317b108d668680bd1ad9084e073800d009a1bd452d9005078a1b5c26b877b0e59081e1a189e281cf00b406a813d005a17ac07341898c8e1f52073c00d0dea035401685090ed6039c30a8189040e1c0c0268a5b0dae084a073c6f501aa00b40068189040e013452d80e7030506267188234826f296426b8a5a825700b442980d481cf138439640a39e4e327406980e30e7100b613b800d01aa1bd401680a3142a062406a8277005a031400681370e06013402b8bd902561b540738a9480af015c841412b8cc21c0c1498bd906d21abc13480bd040604aa0c4c0d504ee00b4062800d026e028c381804d12fe0d3c325857f17b100b613b800d0e06013437a82ef20f60624802802d03060fc4325897887e32f6414986d506d2104c2d086172351060e37a87030306001c10884130c8e41a2016c6f520f600343fb8183000e084452a84131f9211146a8802c85df09dc006870301aa013437a805505de41ec52d86d709ba2f6432586470422060c4bc42ef86f6154410387f701be1d6487685e707e109de00686f504ee28541778277001a1c0c02686cd0952109430a886f17b2204c3578593150229d42cb84788b270134006827705de12a438184250c2a2f6436a85930b2e039c57d45978e0601345ec857f0daa0db400680e714dd1096026800d04ee0bbc2548703041230741678369017a165c540842514e9165e60e83690e06003406a85930c8e192402b8a788b2701345ec82930aff039c52444a98e061bd483d915b200a1924149836d0e590bbe00680d505de04de09b8887188a221209bd1a7026d0bbe13b800d009a1fdc52f834f22b6001c177841310ba21dc767434f94be13a452c427781aa013413b8deb069d0fde073857c869f1c0c37a907b22b6192444686cd111221dc43587330dea3b3c20986130422041c1fb8e7485df1bd40c180070422229c2094277801a035402682071c62154c09b8db117fa198c00381ff0951081e443857f027f278c199892a826f066413b400d826e081c09f800d0db2035402689a905de1cc41a780a31616308471b8aed166a16dc2768a82869f04fc00682ef0e6226a409b82070db203540268d75027a38dc5858aed0b6e165a103c207027e00341778731026e1b6406a804d13522ca471b85b701462c2c089864f00ae2cd2051c0e50145081e09f800d05de1cc436c804d13522ca46ba82071c6e04da177c0d50f5204da103c5b717b213cc576413f81aa04fc0628136828b150c2c9413f827e003406a8afd040e04dc104857f1616051458b850305de2c841a7864d05ca2cd21a7c57f1616082460e8df915da0da44288b54828b1b6402684d70e6a0512103c13f001a2bf436c80d5009a2ca409b82090afe2c2c27486fb10ea20341a78207198216dc42888c50c9a06cc59a443389d2161215fc36d000504fe06a91a7026f00347c4402f820e46e47bc9165034e39ca006c00d027e035401782bf026e0134381868f0df21e44463843310a715343b1c5030ec510ce0c586d908651e4606a8057027d1be671b813e8d1f04fc260c7a901a910ce37a90a517b104de06a802f027e031610480c501c2034409b837710a503161048665059a03143638af8869f02f407080d10df211fa062c209059a03143638fa2857f154415f413f805e003438186d901aa013437a813f069e231c260900f00aa10ca2cbc4ed17b11306017800d01aa155480980d5001a38c409f834f118e1c0c36c804d0dea1fdc83d811320090d3e09f802f001a035402680550bd21b6437a907b04220624003872d0df6104c0f9c44510f61ccc2da413f805e003406a804d0306015409f8c21201e1c0c36c86f5060241ec802879112d504fe09f802e8307001c0ff889e805f0d3c06a800d005e060c0f988b50a0615bc153cde10dd613247e18165054e35aa1a7c00d005e0354281820083e7060c45d834f137a01340f984c0869f22ec0c1804d069e22f4260d00f0e061b6437a843390da2f621a7c0d5113a00ba0c1c00d005e060c132c20904c9060e1a781f30e061b6402686f5200a456c39684ed03050f1e0ff8024869f07cc00680d5005e140c36c804d0e1622ec1a7820909820bbc6228f59078e13b437d804d10ea21ec4068733115204cc2b786670d1e1a3414584330b8a15ae046859685df150c2b58df905dd1306445834f917607cc006802f0db23e44260874d09da0b940be834f0c1d22ee017800d01aa22d6281854f1add22a65868aef15fe091c591486da00a0c66276872c83e700bc2f5800c82fb3ee4502402f805e1bd485288b5117a22ec06a800d005e05f44368941134a1c0c37a86cd0e1a41ec3e580e51c5e07cc18c486d917a134438186cd09e60c0443587fd13ea03940f98ca906d222a449b417d8316403c0be84e91c5e21b245dc02f01aa00347188a20916b22d401786f5214a15fc06a48b5805e1bd483d888d89e61cb20c4c6f520f613a4802412d811a055a017c7030db2013401788bd031204b45ec8e37031513c639c8e20889b1fdc5ec418981aa1ea4096c02f117a1b6402687f70e062f62017c0d5005e15fc22686d9009a1b3437d812d10e900be38186d9009a1bd427886d9009a1bec43e883710f61ccc43a880d0ff21134130800d01aa) (ReplayFast.packedGroup 6 0x12c406c80ed0a8a1e2c01090e7144501ce04282ab00e502161a583ef017a09b41558c4304b603c404480850406045c28988c3210a062c4f3842904d21b7418c8c0687df3904136c0f105560214372808901d61c92042cca701e20aac1a5808901da03641018739222a021426640f1840609b407580f1014e045e88f878c81e30aac1368ca7224a03c41f780bd031602241a5910f1176045c07f84d90db909b6155826d01b203b439c8e590d921e5c39a90ba84db152c10182cd08ee09b2155cca7055622f21c9c2d906ae0652155ce5905560aa436483931cb20aa43ee8e59055232f412b863f05b122f6078866e81ff1b3c07f89048dbb424c134888317322e8c5ba8b9f108e20ea151c731135a299c5998b01161e2acc26f8b25166e1b7436782a281ff1b3c5cc8ba301fe2dd41ec8be8872b0a5c4b884a107291f262b68ec30d921b0c3e444cd9232240448a8909121a244448b845f0ab61332039c56d0a8601ca392c335135a25245338b0116362acc5928725166d01660e4833500b122ee5e68b8b153e2ec44f08969177e1c9456f4085966e2c0458d869b165a021459248a98e0e1c0c56e47e78a2a08023eec3ab114e447a02cc05913591f263e4915c8cdf445c1d5463f86f20eaa0f5c3ab03d6367c12b405992922c0434d80588bff006c00c825707d219022e2c63d0cde18fa135c6510c9e2e2a044c089188607ec0068659229209aa255c29503f6457c2e2426b8112310c00681fb0cb20a5413544a9895617fa044d125001a0eac2548377041a00341d584a906ee0dfc3f3800d075612a41bf82030fba0222254c2031bf212a2453c3790ec1227e23b909a88e710ec239489d8d921b0c2bd814d0b3d051e02385a31b3e38440a3877a8fb7168c32a820d05920d5c1ac86c30af512a6101800d07561f6c254488d8b22222e38983e90c7512a6101800d0756367c70884a9059a011c443c2570bf912a600682030756367c70885a30d921b0c254877a908b0ffc4224099813208da442c0d517b121b637685d10d96464410c8dbc86e711141b948638cfa1ba4428c3470e391f363e684d709d22b223b5c5710dd6059229ac7050e0e2aa21cbc545072d00ce2b686330a6a00cc817423b8dd208ea3a0c6510bad0cd619a89ac8d3723ac3b589488b1b2db42c3cb4307b22d820f5c5a303d617f211dc5a91a6e37442fd421b843608ea29bc58d0b0e102c29c43af875e26b2053c203014e445223bc3810e8111be10186171ed90fc608d814e877f153c89843b984421a6a1d7c32d15650eb60b7854908de0f9c29f43a98c32228218ccba306322b1a1d2c6c907e1047e2d7811f08ed016e02d823307490e9e03081c702a90e961d383bf074a362c1d68d82874f14dc1d48d89075e36021d2c3b9074e365a16dc2db074921161f38366908707ec33187d519f60aa412f47d5a3460a0a3c8cacd1af22732347cdab0d1d1dee07e865521ce15ea1c9c39310890cd619a89488ed706dc596473587421cd23acc6c310850e4e00f854507ce0e4a134d03b04d11cd61f683668e631c143838ad2894b255c5cc8ac716ea12945ca447787c611da396c44319d510a64b48ba5177e2b7c48c8429178913760de84ca8983137426046f987c60652267c4cf02861312357c4a92191028672080a1054a3b1c06c87388d2b192c5ec4599813a166213dc45511f62d6c539827b0d1f2dbc5a1844316c917fe47c88ed088623ca255c5ff121e110447e43ab840603f216dc2db184a0eac2554671891e1c3c2e344c19866130409184ab9856309a212c425095518562a58cf28bff10fc22288fe884b23c421245fd81fa439c0ca45db9b562e2c5d290651789172e33e9138833f011c0cf45b987420d9a2cbcba306da2e221decb4d175e3e945d143a5877a0e922c9c57d17b103c600f801b01e1022604482ce8aff37a44e5452b8cc20ddc5dd44f58b3a19a42ed43a5988230ec1d28c3c877b13d41de83b11a7113d62ff8d4089bb049c1d58c248983172c61243ab877a0eac67244a9808e01241674425884a13d426d8908884b24442718baa87ef115402d43f18d8e0d9a07fcb9501fe2a1a1e4c5430a550d0e4848bab036e256218cc24513910bbe21f8b8a8597218c34a42a785920b2c0228dec84ef1c1c197826884cb1ff4104c44106da46c2075cc1d041203aa0d9c441036508d6304844104270db424f41b386da0e2424f418985360e2a0c1c73911de3b1a09fc543025615b4039c07307d614ac09bc01f02e504ae1a2844a81cf1bb42fa40d58daa1b5c58a40c58dda087433d86190bf900b636b84dd17b10036006802d14c5015e01680d50f523e22016c0e7018a015c01680d502560314016826500ad04ae281856f04020a9a073c02d01aa22d402b40c5801a031402b80e7009a04dc09586cd0e06081c8418889101e1bd480283c50e5a13b41b690b717b104de00680e7009a1bd409b813f200a0c640c141378cc6335c01640c581aa00b433880578426039c381800d01aa013411a83f7018a221c02b813717b1031610983f7046a039c0168703001a035402686cd0412031460e82cf059237e41b48d9f1c2202f407086c9110a439c2dc81b3031221bc5ec881316a643d453e84e114d108d6260821381ce00b4381800d009a1bd41098a5b200a1b5c26b8235027e060c6108276846b))) (q (q (ReplayFast.packedGroup 6 0xb6e3778fb6815700347b6861f01550aa616d8b76815702ac15486c30d92008400680fd06d219542d186f506860ddc1bf8c590af637241f290a506950d0e05582a90d861b2400680fd00421bd46f283432086429482d856f1f950d0e0558021201e003407e83690dea104c108900522b63f2419e88750d6a332a055c00d05521b2436185a30caa03f41c0837918b215ec1e986f5193a0da4010826d01560d0c1cb857d1b661bec43a821122b641ec3fc885486871b2436185a30caa0fa42bd42a98552008437a8343072a410c852885320b50e561a182a909a2003407e80210dea410c1ee90a520b61bac06581c7007a055a1a1c2a9001a168c84d8db30677195468142a98552003407e83690caa168c010833b20860d2c1a183e5001e105c6dc809d08910cee19d82a90042003407e83690b4609b41ca82cd8afa0b321cacfef08d20d2a19dc2a9001a03f41b48021067600cc1a5c6f50826084480282df1e723f221a1c0fd0116023c20782371b72065219dc33b0042003415480fd22b6080480783690dea084480290a105bd0cee00680fd05520da4010826d22b61bd4108833b0a06410a19dc64d201e1bd4366857d0df621d44069005065f180442742fd8302193c6f489b885b70604328857e859f195407e85a31b3e38442ff8886859b1bec43a887b0ff21ccc00686f520f608448ad82c990aa041c163c3d30d2d0aa6010800d01fa168c64e900f0caa1bd4681845505520aae209907b0422456c2218c1306790aa60068655090d0a9e64a8cdd05110a9612f87d485470bf4192427b985a1694404426d8c0a3db4026416982d22644326899684d7094409242698e0e304c41c8ac481b319542d180d884bb0db471342178dae14a2106c73908e1080e57d8b0915d62c7c5088b2683f7023437e41f989fe32a20f5d03f1745075e6e08fc3099106ee2d4919c833f277c4e687a71391062e5808b3707b22c920c0c18116e619444e341818c9e19344db41698ca2193c55e411982be149207fc67f17f503c612180ed87a60652070c9890ca229e2068c59d02be06ea055c6c70caa227407e40a7939a01b45bc40a18c0a0d44026408984d6270432689e0810b194432788fe808f14d45ec4021840637e40238f6f224a011c01086ef010a02242348571194e038406884cf03023d42044c0850f52011c00380890142329c3988047010a0464044873d13ba039407f855d01d9021601080470142062c0cf820d010a3eaa050c3fb0041021628c87588043011c7b79125008e001c05087a90112011c050808501e208342d5873d10c6277445483af00361ba401084710316230c5878ca7017a0b1c02387ab05f1028602380070142011c0788ca701a2038472c86c905520b1c8a482f90e1e439c05540a1808e1cf4044808503162c3c36789ad0392230c28980ff1672028432788a9166e22244078ca7017a05a405385f104ba09141a18d0a81e303c43d48047000e062c05080470aba07aa09ec17b1a010466431804681e3011c0c580f1054a087481281d703f20a9a078c047011203c400383ae81e3022404280470e7a2ce40c580a1166e191c58786cf0e6236bc07840a188de011a042d125010a011c00380a081ff25241978ab28143011c04483af10c642140fd83ed027a080c3d482f90b020b3c08c8369017a03fc05041fb8dd21f1a09ec04710c6067c09e81eb811242141d780470dd2080c72c82f906d21abc1678fbf017a199c05086cf0d4a12945d1419f808e1ba410185a105f2062c0cf8ca68317011c1018e5908ee0be20a3c4c105b6232a098c5071c7d045e2348fee81e3230c4378269103a2a1c4828b95173625ec5cc4047808e02161018e590a560212075c4e702e9036623985c6814f2b1c5668d0715ad02863988889101e2c3c81d847c810b198436390bb00b30dfc2e340479c6e01640238c4319f6021436180a0808f0d2c8928203014e0b243639115008e016406c404785921b1c88a8089008e42b459c88810a260b3c08c88c300b20b2415480bd11520ebc8428455077209ec08b85db0c0a30446c48d850b2e19a459940a7a24a080c0448059210a011c44082c90f920fec1514085988633ec1d4839480b3011c101912507561f6c14a8410808f38dc023404f972a2e7c1c48b50808f013c4218046809f03c4023c059009e1bac10180a70262196c30f9115008e412436388a70195013e1a580890316021407589bd1152013c076c94916022cb458783db15e1036637580a18cfe2142027c059014201641cb80eb08c2080c02780d901da1ce444f8fef0ce242ec37583ed074a12bc0b2404f809e0b3423b849481d7016407586eb04060eac0a382ce81d701642d1889f0755021602c875b00b202142f582a50c8615bc1ce82171f6a217a042c3fb00b30d2c0758843224a021404480eb210a062c02c8ca701ca02f417f82030e4a045c1648bbb0d921c3c05583d316022cb4587833b15e1045e84288a906d203e60ba8b0e810b449404480eb194e021439240eb81d603c632c8c4303f61f546dc84aa81d7449402c8ca701a2039407082030b460eac3378d9f06b208843bd86c303d502162b6854301f214ec36087c680e721140114059a24a0d2c65382ab011201cc04280eb1142421402c40eb8112443c0758059817a00fc02c4085994e021403982ab08c6) (ReplayFast.packedGroup 6 0x832260c6ed068a1cba255c6ed055a3fe42b9820d88c63c7c3c49089041a16941c083a889531bb41a28636891715141cb85710eba413c77c8fce888f03f43e784aa875333e42f3838d0a2d0c3e6ba884913510c1627f848a8527118427f851c839b152c3a580ee82fb086422340ff940a27dc8518a00810b08640e6403780ae0084136829301fe021482d834f01aa00dc39b8bd9019604fc8394037869e0354837824b048604fc0658f950e8e00dc0be42038e6e2f62042c2e5010903fe149808500ae008407f84d104060c143e9420381fe13b41878a2081ff00841498057010a0b941a783a90e6e09b43ad80ff04050ea612582e50ae219fc7e7430f8526021402b8021061e34fa1a7c34f115e2cd21a7c64d0c8e2bf2173c6cd065e21d437d86ab171d0a4e149905b00420a4c06a80850f0a45c439b826d05ce11245ec870715490b9e010829301aa02143c291710e6e03f41b4826d05b31b3437d8875101a0cbc6f484a885271bd40108057010a1e148b8873701fa09b41d482e705260b62173c057010a13441738a2085271cdc1b4834f0d9a402c19788750df61aac1498014865f2034197434f8e6e1b341a78813101e21f47678b1f16621d5c57d43a98f9e0ea41d2434f8f9e0da437a8f3b02e613041a7912b127d130676e83a489532c643268af488932c343268af2860b06e408786630f3200946cf83dd1e6a092c182430f8cc6108401285c31b3e0f742608099060b022c14342e78cc603f42d187850f9e0ea41358de5061e15bc14a84c705120b9c18243a982e63b72182c0250086147a128c10f0ae211a46f28cb6845b196c30f8ad0842f13b469f40cb97b21bec3818875140620344a28eb909c902160428021201e015c13686f5015626f40658a21040603fc28780d517b21bec3818bf910ea280c161880d09c9080e8398bd90daa04be1018b2e8197403c09f875b20e6035482d8250816f15c476040ab8cb6187c14d84488133043c2818152810b1bd40558021013245c407e900f00ae09b46f28d9f1c2211544818519010a032c1a28257059e17f47af803d016e2212065c021201e02ac04c86f522e2021428c890308aa03f46f280f3039206ac02b826d019622145fb8be117f204bc5f340858dea1464481845501e60aac18284a9010a0ea2065c6ed0356168c07e8f6d1ebe0b3c15686cb019600f4855822b013d0266055805700421bd404c80fd068a168c32a8de507ba367c70882cf04ae190489c85fd0e3200f4388852d0e5242a40a940998dea02ac02b86ed020203f41b485a31eda00848078de507ba367c708845509920bfc287822d042e1b243bd803d02ae1f5c04c421786d2015c376826d01961b2c01e8216845b015c13682ad1ee21b2c116821788ae02dc2668bd9191e085a266c18108f2204c06a8fa8899342bc64d82ad0f0215c416740ab80ae02ac1a28655185e0b3a260cbb30a0608b479a40ab80ae02ac02b80fd1c220ab437686730896036214cc6c5053245d2258c46106f21efc255c38103070de40c144a58e8a334c67c83570961122e2308361021e0e743cc83790ce1121e05684c28013171c2e4822b001111be0ab91c7029d0d3630b916e81df36941a6846109f6021c3df80ee889309047e0803d0b9110a66f2917e8843043c2818798882f150c2f04411855a30b21d7c22d02a50eae3768788875322c466643a59bca11a42b88e9c872b1bcc6938cb2869f0eac1d740ab88960b3a02bc34f00ae02aa1a7c0ab07520e5407e83690caa0e94010826d0dea45c41a7915b20f608448a482c91d9e13da1cac0ab072a0ea632a830c872b09b401083a5015645c418083a901fa0da436c86fb0c560e521d2c0ab00ae0efc05540e1874a0382207ca0b07290fee43a880d15460b245618de915910e5643a880d14520e5416483ae87df154c1c083792162008c245816b03390ee61b482f885fb193417e43b1958a37a456543af8cba28aa164c87b0e6621d43fc82c8875719341ca42ab855625d43288a248753008421043a58c9e19344be42698e0e1f34134439594363cec50f43438cf244e2155c64d0c9e25ba154c3371a3909464de8bd8825337a415440b7816e000a08bc4550e0a1c1c6098129159d02de5e78c0d0762304a055c117105a02aa007c3e50242003c128802307fe1e7464980b7167d064e23683a8822f045c2688193001a02ac3c286f505561dac10082fe8557003407e80ab0f0a064c6cf80211c220adc1ee81170caa1bd415586eb0196010c8cb42ab81fa384406c84d901fa134432a85a30556006c01e888b0686026c0ab434385fe1364268866c85570bfc07e8e111b3e134432a90e7192a1c4c14a8289012215aa08bc00d01561e140068863001a168c1a1819301fa367c0108e11056e045c00685a30156074c006819300421cdc1a186f5072a143c22a82aa85b32c245868535067a2bca166cab71bd22ae20c9c0ab001a03f43c282cd09a20b643b581931b650b662688379001a168c7d0865505b2218c1288de51b7a008c1d28db307531bac8478fee874b152c60f888d01590b36055800d0f0a218c1368021001a03f41b4917101560d0c1ca8785072e0b321cac655185d0d0e055800d0f0a218c1a1434b8cf20fa464a4343804202ac00687850e6e1bd48b884130422456c29a833c815700347b686170155)) (q (ReplayFast.packedGroup 6 0x5ca10bc2af042d0b3e23683f880f3113c03c829509710b36228869c8583008c6de827a85331964186427b8562042c06984ea84d3143c237809b0742016a128c37507c616e2127c3451ee108ee4a38b190f3e2c3200ec01d055e0864536422f8e0e0cac427402f90fa20dc43d873310ea1fe43dc802e845b1c142c9410980f20422111c67d0475060e0c190cf0cee16a41118ce2842f086472641e992722bcc4fb8af509be031c0f442039fda27fa0ddc6ed0cfa08740dd41cd88c60edc45641a393f60c0452d41838ca6109a0bec6cd0ea246e43558e1682a30a841d9413d803e1ed205bce31016d04be2328610824b193473a41178a9e1bfa038c70500e1035e06b81a282071c1416e40ff8cb2049206cc6eb0fe903062d087d0816f142c1274095a2d60b8202bc25306463dd201ec4ed15210026004802500ad00de276836d05cd00ae12689aa804b185c1a6821d0129002601b800904fa008437a802513da1e5436a822d007a03f469f84b5005621843078669010900ae01b80090042009401e829901fa015c116817d0f2a1b5413680c1040600aa042d067140500ae060904f0fee00aa01ec057006e00240128021045a09b469f8085007a080c0c18860807b34fc1b487950daa1bd44f686fb10f61fac39980b7099e00f407f40b78f2a1b541c0837911de05f40c1827b0fee41cc5ec40858012078402b403da1463f62012c009006e00841368e3101be035401280fd0bce15dc187871520e613442264025801200dc71880250e2a36ca012c021001200dc71880d504da009418787150fee0664015c5b717b10096004803700ae02142a980df21da0e0447785a30dda04f436540098012008410b800900ae416c03d8a20801300ac07e802104da1bd436680090fa627b43ca878d0daa0d3c37d8875101a34fc1b6832f08fe0b045018a050cd2183a004c02b01fa00dc02b803d0cc600942e486bf0b4e002412f82f5050608ac3af403d805603f401b8057004209b4187803d0fee06642db8bd90daa035409780ab8a9202da01ec03d004200ac07e805704da130408b407b821e01d628183a6807b1e34015c0210056085c015803700ae416c01e8a20805701ec1b48037004209b437a802b0fa627b43ca8d3f02061b5437d887510f62034399847f00ea0d3c17382c114060b4c5024075804200ac3e98369006e01ec081826d0f2a1b5437d8875101a3cec03a827f0dea3f5c207407580f6337c01b402b9b3e00dc03d866300ae00ac08184c100ea0a1a015c07b0cc60da401b8057004209b437a85a31efa0d2c05584550056035428786fb10ea21ec3fc880d0e66054406c870b0399036606a80d917b1054635a847904d1036606a82d9089100ae7b68de51efa367c70883a5005605ec1d5838321ce0d6464a8719197102ae01b8d0900f7008403d830f06d200dc02b826d015603643fb8199144216dc5ec86d505ce2c2206cc0d920b6085c01ec1c30079045e3ad811681b341ac05885b7061e0da406c81c3110a00f66cf8503021e455c0a8803d0fde445a10bc2170fa5045e05885b7061e221203dc22f004245c403d80b106d2015c1368a21022e036412882ce822f288405880d50df621d4406811717b21c1c1fd83b0845f00dc2a7807b00ae1bd47088d9f059e0b34225856d045e1a64030809d0ece0bac11b40d98fa605f4173407b8dea01ec01091710b4619541b4826d1c22379451080d90fa627b43ca817d1a7e3b3c173887510f61c9c3fc87330251036601b8057055a1bb43a983450992036203dc3bf006d002601285a50cc6290c1a2909500f6002414443ab83824432015d0af045601d4015413d88ce1bb43c4813c8697168c32a86ed068619e4080863b0e360d14206853319e645aa19dc67f0e350626229818885fb19fc073418386f20e0423084fb0f7e060a05dc2ad02d6033c0858dc301750bd633180250b4e1ce403d8286859b1bb42d182cf08961f9c2348729082d0936327864d1339092e57f89ab0e822c8a07fc9fb01fe27d2042c0fd06f20e0447785a3010a0fba0e6c7f1039a04a47f241cd859a0cac4fb412985023b343339134822f060417e8128806f015c010826d0dea1b3401b8117079627b40e6820303c208b41a787950daa3b3c43a820d20c2122c2638ab10e6e16dc19e420da0e62f6412587368407008469f84f909e6238a0e6c021022e00dc02b826d039a035469f886103c204fc83991b7069e130410141e18dda03f42d1838106f223bc43684670d9505f637a89ed055619347ec4117806e015c010826d0dea0d2c19d8117069e0c1406a81690e6e16dc43441698dda0ab41a282f7041a093208bc34b0676008401b805704da1b3407e85a3088e0e041bc80d51b6623bc37d88750f861bb43c486cb072612046de824303c209540be82f50e6e045c19b884f02d23474155433b869600dc02b802104da0734284833b075612944148737069e035436684cd10d6213439984cf09c22bbc5768ae115d620ec57344cf962e2c6458a8af505a62b92266c82904050eae19d834b0982015a19dc33b006d0d2e01b8057004209b418280d5099a36cc26787370696411c83982e5061e2f621a5c03700ae03f41c0837911de0d2c2d183aa899f00dc02b8305099a1bd425544cda36e00da263c345055a1bb42a287891dea22cc87c420d855a) (q (ReplayFast.packedGroup 6 0x1f8a09bc21f07fd03a60b08d4701d204dc4bb8a4d0c3e196c824861304f6291c54b8a030b3a192c0cf857117f63fdc7fc8667066e27cc525888f0d5204e20cfc65b0c3e412413d82590c26291c4bb8a330756136c1c49047145a143c1dd8d590ab23fe4525413781d2351c1fd9047033e11a42b8834f1d3a3fe467a839d213204dc8d6419f87f633dc1fd90470cb6187c824827b04b21bb406283a11a8e05440cf82ad068a0bdc085806115a23d6c6998268833f2a5c32d850f05fe22a45fe8547210a067c1478b9512b206a45bc428fa10a2ccc45486d107121b6c6ac90330631067e157819e84f71bb40808343068a095a0f3c4551b29056e7cf8487198501ce2a284630dda19542d181bb03ce1e240ad83a105620ab4477807306ae15ea0f5c5a305e906a632883da82a3240c28c840c822327244e6892502a22662074c1611a8e06a4526861f0cb6412430980e91416136c87d90f11466008c477811081d3187c51d80e9145a0a6c1c584a108a2280c5088a2681d3184c52386ed0cb6187c8248a3b21f643c46de802311de1b2c08885a31466280c2ad86db07120e44513824f01d106a66a383fb035207ac13d8b2483d7134448182ff021e0a6c1c58061073506a66a38b251a8e05841fd8a970cb6187c82486d10e0a09ec2078417035218bc5688257053607040f6820506860e2c030845108de421405e80cf00461ce4710829d0e8506a632d861f0c261bb436882d12072143c1d581eb082206a414785591fee3fe438d8337159a19e41ba428f945e2de4166828f0c962eba208c55b145e0eec4ed8b85059a104414741eb8e0a2e7c5ca86db0712156c2518d9b103210b40f5884e882f0a6c5fe838b08a2155a208c64b17910eee36d83891062389c1dd8d9a881f196c30f90490c26351c28c840d081e04f4568829b1a960e2c250809101361592207cb33135a196c58d83ab09520e245598257068635641228b36881b072405f80f30d3632d213dc65b0c3e412430986ed21f643c46de802311de1b2c2cd8111081a12ac82c827a881b1b445998b1b0952040c1508ab282231bb4088829b073a0bdc34f87191f690fee6a3816116710fe6044885917150a3e22d8705201634a430d8369051d0a462ad845b0db6390c1c488191036389c410883506d20a42127c065071a15e202ac5a300aa185c40a405580aa09420b0c16107f227fc101824f021e3e1c0b189a5044a193c59386d50c5e2aac3838f7717b221342688a21029204bc3cc81b90e960d841828b290e1e382c85f424f9f0e36cc0b189a51626193c36b8bd91f8e1acc383887b155621047c0824f164e083c1c486ac84a3168c1bd85510146290c1028dbd0a4209441c643f982c20ec66a38b2c844b185c012821d040a21fa06fc0df1b7a43b4290849111de08921b1cb9517462e7c139c60904e505860b0836307f21a0432783a50f9e09341d888aa87f31a041d2864f0c8a06ec06a89a702c613cc37d887b0fd6193c2798445049a26844498da913460da400543638dda13cc0b186cd088a0d8c35586b10daa0fbc3ca882501aa1c346c28d290c5e085c3e586670ab22ab412b872322720cdc8c2831487df3e0484080b1231d0d8e2798163088a395437d855910f61ccc34686671f9e02c45ec85b707de14d20b0c4450d02351c54b86ed02c23e0430b85a12102009410e836321e61adc0fa82050622008c1cc806508aa0fe436890df18090fe6454868113ba111438688830f96211c4d68ab310e22cdc3128d2882c3351c0b0864f13590ec63178217072b047c01187e306fe03f20b0cd4702c2281a0c8c7050e0e120c51d89f30b4610420b0cd4702c2182459941619a8e2ccc3688d47088a2a5c0c88161055a0d14127820f081a199c3348fcf166e168c1ca41618da22a5c222816111520fec6c241618da22a5c2228161076236120b0c2d10cce19ac89c824307de1b44398870d0f962acc45188a5164a224468e81611dbd06466a38a97032241ac1fc83fb8cd22cda0c8cd47088a1bb454b85a303220ab412786cb041e10343338fcf192a14c41fd440d9b0a1a3435986ab0bb90fee2b98fce83230fe433383ef03210fe62228d850d1a1acc38386ab10ba2b3441f8fac87df168c37691390242434c6e883110fc603f48b5825708c6367a1d8c707156506462228b1b03222c92097c12f085e201c88c43ab85aa10e42e043a5918e26a43278b34873f0ab42e085c30092147a1c1c37706fe23ba1bec38109020de4865437585421e4218bc159062d0bce644905e855f27240638924843319cc25441b18656281a07ac21d004206c46a580f5047907c615781f083cf0abc10c81df03ce10aa04ac21d0dda06ec2d6867d0cb21cec21b8094822b427408a82f281d32c6c5998a0f0712145c212855101d204bc0e4839f0d363452074c12f21620df40748496869f186433d829b0d42025c1a741b1856202a40d8434b89aa0d2a1acc4bb13e60ccc49a432d86b225dc19689f286b30cc41958998869f18648d9427384e622e21a6cacd1be62eba1a5c4590db60ce2191c5af07e90bd61f2857a85df1c1c3818adf1be62f32175c5b504e709cc1b5424f8dda093a170c68f178a0bbc5b742dd83ce1f520f8c1f108e90b665bc838917090b4e23084ff085207e20d8c21d204905ce37981b10a8e3d7410e8f810ebe) (ReplayFast.packedGroup 6 0xc3c0dd80d5005619440f440c3a0b6403c0b180c301b2037c5ec86d7143a00dc50640df8e0a000c01b8a1e81b30b9c80b8bc10e0a2f643c78fe681872c143828bd90dae2c0a04cc3b7029a11c204ac54b0a121f7c6de8379091d024e01281630dea00b44558189096a193c04985eb0ce61f4c1b885e913da00dc69f4093805a009404988ab0dea062425a864f02c61b34507807b13da11042548371012a1aac1f780d4812b058c36686fb0c1e21dc33385d701ce1052049c8611a7d01ee2f4802c80c70ac4167402580c601ec30b8139004901ee031802d1a8e17ac3398133031201ec5598667167226b45998b0f0bd227b4507864f0c1211041b68a0711d6030c27783b51c4a20443fe8733080e09c4349405f884204f406c810f0a06130c04c805f004614bc1aa85c704661702039c2330b8d018e016818900e600b46a38f9b00c61bc410e8617210200942d08ba10cce07b410281f50622008c032835f06aa34b47fa85c106a20a743878093038e01848d9828b013a166404791110b2a13448488559012a28ec4948977144e27cc5018a4b023102564548111012a2c6c1d98948812b255c0f28b74812703d404a8515022d018e0318d47140d018e0498073005a351c54b806317622dbc5d2845909aa037c05d8adf0e0e10c41fc40df9a8e2f2c5d88389174a135436d845912d23e7c2f4808917160db4713855904ee3fe456f4063812601cc0168d47152e018c2188089161e02ec06f8b69175a2e1456c845909aa0db43c940df9a8e037a05dc1c30a9e0ab41a2906b064a02ec32a810480c701cc0168d47161e17a4044806301bf031458d406396d2276c0318b8512ca099440840cd8e0e1c145be812b157d03165788b01071208d2049cd47140e351c0398092812b27b44d683cb01e602fc04a409396362c3c22c8b330db6283c28a84d9071223ac81a880b102e129c09381230742314c0498d1480e700b40988073018a187c32d90fb20920eac87887df1636283c5998389135a187c32d904904f6086412d8b370f7a2acc1228d5a80e700b40988a07005a04c454b80730de2087430b80250b420924066907503da08145bf8351069233fc7fa829d017a142455982c5135a2cdc3d782450f820c5419b811480e700b4098854b05a201cc28487150cea04bc2c881fb074204742ba8af1135a2ccc59c8b1b0612252458083890f7601b4220877f193e025c2c58157191604d40df81a1190901ce01681311672283c599860916361b6c1c486ed003a26b436888eb09522acc15085e913da110407185a30caa01cc12b80df07261702071c70702622ccc36d8b390c9e0bf459b818b164a1674122845f1095037e0168131141e2c6c27181e100e607b410285bf06922c9405e845f03961ecc3d787eb102e446c1e740d98a96108a04ac06d00020206045808f20360902031cb69175a2e7c53b8b8480b71c142ad8124805b016c0168ae880b7037c0b1802d1a8e016c031834f053604041c587f70006283c4cd8aeb15da026c04b86d50c9641348ab406380b603643fb80df0c2603540b1802d000636cc4cd869515d9016e06f802d012a03a46a38aeb0daa2bbc4cd864f141e18bc087811d00b61d24001849902c61b34168884f17b2216c2688a21037204bc3cc909b18ae38c416980e3096205e41f6845515c202042ac80630886041c0b88e350cd6345a04ac6ed01be058c366802d02263e0410e86170b4202542db90750dee2bbc0328ae108860fba089c02d01be03540b1800315de36cc3a48a83133503a60168d47044a283a06fc02d1a8e2bc2016c02d01d2058c0b082031f0e2cac30f865b2092184c13d80df021e18bc14d85b70716018404d845102aa274c2688bd90daa2c9a06fc02d02c22cac32d861f209209ec83580e9005a2c4c10181611656184c32d861f075636cc824827b04b2058c6a380df0a1e366c6b283892309040632d861f2092168c1cf821e81b31bb433c810106861c6c64a834522d614c42b9402d81d200b4309861f0cb6412413d87f701b20a6c1c58451012e026c18781130e0616dc3178084822713cc0b1811322ae13fc5ec86d5161200dc57d4113a0d21e5206cc02d0cb6187c824827b20d600b4309865b0c3e0eac07480d5209209ec12c87f709e6058c6a385b701b2037c2878d9b1aca46141c481a9162e044c56082451385037e32d861f20921bb487d904721e2067c16080090aa6037a06cc02d0c26196c30f83ab01d2412413d87f709e6058c6a387950a2e366c1c481a9110900b607484f302c6058425a8727005a0894317805b0b6e0e9406c8b0d044e044a06cc3a5096a043c0b18e3101b20834113c6d51661016e10b862f04ae168c3e78655032a44e467a8361072a00248c38cdb1972089c38c90ae805b00b483586ed005a0d1415682f701f605840748f8102c613cc58c86d70df621cc40b88770c46168c12586cb161a09d4678855907123bfc7e7402d81d2058458c872702c6016c2db83a50059016e074816309e6058458c86d70df621d44068877096a351c04a83a10496143c586803d030a0da405e835101fa08cc02d809b08dd092e32a8727096a1b3403982510495087e32d861f209245c43e790d522860d4209cc205027106a658b864b1341067e0cf8517025d067e12785a7102903a607483b0827308741ad88ef220e))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c5d2406785c211547cd810f00f23614033866709a2435c64a853322fd01e6383819107be2f92033c8bf01f1018e6ed81ff042e011c087866300c6171c2e4912904560a0c317825e80c7141481b8217008e001c0ff830506d20ddc1bf8023027a13443178173115205dc03180bd01f22cdc3238b38808f168c25e8fa30fb100f6012800f007a198c00381ff0de611546a38b39165a283c02389ed05c218240338b0f120614648328d2f068233341618a0680cf2ce42238b370b3a19a442b83d9225a2c9201ec025004f07fc416400f801e00940e985a70782197c14b81ff0512010c2d2802322e2187c11c82ed1f1e17cc343400f804a07fc01e800f1b96002200ec1ff0bd20022007c01d004a00f42868007001e2ec45268bcb16de0bbc36d8615174a116426a8027179a16742608adf054222541a5880b06da11ec5c58ddb1f3d009e2868bb116de2e9426a800717960e2436d81ff097a3db41b486050dda01e414a8061171608dc53b820f1c4e20442ac88410e36199c033400f801e007401e850d01260094331800703fe009c5998b1b0a1a443c7cd84c1115201fc4448883107e211c05c84d1077a08041b585871d1d02e68878f9b00fe22a4444883f0db602e41b485c70b360edc578903906d6374c50182a115b902e603f910f1f362bc430480b8804f00f46e58024801f009400e803d0a1a02640ff8f6d0c0a12f41b4862301263e6c08e8261001e02ec5ad8b9514660d34383807916f21934220832f02ea3a9c3f480c7004e0f42007c4bd0b4607fc26886ed001e0804708829500c20e9c23982e9046d02ee012801d007a143404c81ff1eda181425e83690126001c03c80bb170a2e7c6f9864d08b21e4c56c40bb804a143404c8f9b0db637cc14a8061046e083c05c864d16862dd41c48de9093e2044341884100cd02e605c800308062d4205cc3890172116424f8441019a323a05ccb75158e428c38387ed10dd02666f9807e8127009430a803c80ff06c47f089f2807b00f458c809302c600f46a3807f0a1e0bfc0128007003a026458b80d516261bec43d8733162a22e4572409983fe003c0044093807a351c58d400f8dda07fc0f885a3097a3db47d1838306ee003c36580231bea02d41d782d6807b351c03f850f05fe009400381ff007a002422a82e101262e2c5d28bc517962dbc832838908723652049c1ff0012198c00380930a1e07fc00482e105fe115433180070b460e8425e8f6d1b2a0da4302804f1bd220443fe873315e20b643268128807b02e436b81630132351c03f850f05fe0094331800703fe0b4401e83690b8e166c16a8b0d16562bbc37d836f10ea21ec40688411a0e02f420d823b148a0e2469581ef0bbd00f60b18b0d007a2bba05cc0991a8e01fc28782ff1f360094331800703fe2e945268bc517962dbc17784590db60e2437680b9179a167406185c705aa02ec69540c387120da421c834b057634aa05cc00717962dbc1c48ba5149a198c2d183a1097a3e8c0ad8377001e0a445df40999a8e01fc17f80b902c61b5c37d8875101a143c7cd80250cc6001c0ff801d0132030c584845908f206141b480bd0b8e166c20d874701961c243238867057a280a061c1630dae1bec43d884110ea2034331800703fe030c22c8479030a0da405e85c705aa106c06c800315da1d343d640d987120dac69582c31405030e571836b161502e66a3807f004a198c00381ff003a02e4049cb330a1e0bfc04985c70b360b545788b2d0db63e6c1c4836304e630346958459140602ee16182bb1c39024e1b48af10c122cb41c4809306c502e6287809983fe07c42d184bd1eda3e8c1bb802302161bb405683af0ebd024e222849e80ff351c01281ff003a028c0048b1b004a00746a381ff0146002459c802503fe007405180091a8e001c5998d47003a00940ff80a30012024c03f8b2c812707fc27e407f804a07fc00e80a30012351c6d686051a8e00940ff801d0146002403f86ed221e0b8422a8007013216cc1c083790872024c4778d2f1b2a12141c48ccd0586286204cc66303fe290c2e385a50752028c004866304fa40dc0b488a904be0a0c14582cb19d6156c17140938dda16cc1be407f83e2168c25e8fa106f236f447786ed0d9501ee2ad883080eb1c1438b401d804a07fc00e80091a8e001c5078047096e27b458d84410c120e2403d84bd00ea0da424f8b0e80f712dc4f6860908820bac59b4075804a07fc0f0401d8bd20072023c795166500b62ad8f72803b00940ff801d0012351c00382e108aa145c2128a0f16362ccc1c483a11b290076012866303fe00b403f80b90dda12a400e82870b463db425e822b07061d3a016c02d004a07fc00481c908aa351c28b842505c21a6c690402d804a001c0168517084a0f2c507812f02a2080c06a84b51f8e1f4c222887510fa203441b8433127a06dc3cf88c0805b1b9c3108fbd0e020dec2884025812600940878075005900ae1c4825c804b00b40c4807b004a09344024025804a01ec00481f5040a00b4049802b0386153c023856d22223b0c34c809d012e0bf430b91b2808f00b437680930056070c023821d0c2e16847c0875f049205ec03085c12306023c8d94047804a00b4049802b0e2a416c0b180bb01620354023402b812600940b1802d00f6002410281f5012a1bb404c80c30c8a) (ReplayFast.packedGroup 6 0x10c247851d0f8a05341cc831b00be1cba00dc4ff08c2006c3b282930e1e3e62021c08509fe06a40df80430dd6071c00f80c11f6d071e33181bf0086008c39c83791fa1010e00d8043052506fe3758461211106a633186eb08c207fc0d440af89fe118401180af09e106ee086802283530b7415240f38b4a430206ec70501b9021e0798087073903ce0d480f2837302a41fa80ac836f135480c41b18be2135406641a988c2073a0d1c3891b2901f62aa807c834316a4191419f801e068a0c8c60911710636007841282f7003c8ad4179801e21920bbc119149905ce00782de82e31b3c19741698cb209aa0a6c46b09b9052e3248f42828b1934396414387a6324209fc1ff1bb6002209bc59d0bc5046e007907a81ef1b44198864f10dd039e8d58642802300443c2405f873a37942d28092808f017c56b8021008d017e007862100bd036e2a28e3108c2007c069810d09d61b0c1ce9144815f0adc07284770925011e007804680bf294401089f10602392456b404793e20c0452840338bd202bc02f80470ada00cc100861d0dd2150c09f81cd02ca3fec07386bd0236036c2c78097218d036e02380da81cf00cc2b6861d0792059c37480af027e059468983b7029a0c9a06dc171222102be02f856d0d11017e01080330ada0804374854322ee017c1a9853901ee1f947c1844f02ca02bc0a180db01cd03de8e28f5b05f1017e01985a10a8615b48bb80210c3a080437481370296142488880f7029a130c205805e81ef15b4019861d0dd203dc218805e81ef080409b814b22221b2400780f6826f011c04240f7804200cc2b6861d04021ba40b2844f1ffe03da073c13705ad02be02380210ada00cc30e82011fbe14541f586bc808f3dbc019c1692222114c019856d0a8644c4023403382d244442a180850ec600cc07386c10dda457468f80ae81cf05a488880850a861d8c019856d0e3e025c00783471ff60fc2057c097029d029e0538958806705140b980330c66053407386c108c6121401080af01f9039e2a180e7028a15b45f640e78ada051407385f50e421b048ae8d13227105160b49111028a15b42a18177042a05e4360853682f319fc2fa417782e6150c2b6917702d205e40bb83c882f305142b685430d8214e401080f781ee0faa0bbc1690ada17d43b4867e81ef021c28480f682e715b42a181730d821e9429c871102ee09bc2b68c030cfd05de316826e82e715b40b9816f001e05920b9c1690ada1c7c0b9833b0c62003c1a341738ada1a2c10a83c882d3003c0b44171838e02120b4c1890ada150c0b4853d0a721b0438f85f51a26065433f4169838e15b40b4901d010905a60c4854317dd058e2ec8a4c82c33274004412b82562324724812b0c4223220adc64d0411055e22a8bde82a32db41c48bae827b17242e085a50fc504e661185c2826b0ab415141318b4a171a097c00f078902ee3138a9280d30a7c1d9806906da02ea095c6f50109049e0f683b88247392404241198dea044208bc4310011044e0138112822b07fc3c240118b4600440fb820b056a0f9c011411383fe0022088c00f0421020e37a8082821f25641c48950820b461c082410b86ae3cb470541059c161312080c00f0042401203ec07d06fe1062032c0650fc6158a07fc0cd0c12084207cc621010903d67cf8a4c81df003c01084f681db117c18340e9848603b429340e38da208ba06fc00f2009036600781a3163500b622f802c81ab0bcc6448928819b00844fa8bb90197003c52a830115e1030e1bf80fd148102fe05d8021141902ee0078a6b06022ee45ad40b98b42185c43c800881570f9c1c685e68133196c1b283e90132196c1b285a307d5026632d912d19b5024e32d9006810b0084041c00f137d01e6007800c80cf003c27b406399321b1c008405f831a0faa028c6d1120d003e010800e808f19fc80e403d8ab20492012c445106100760ef82dc802b191c3c7400f804a0b9400a80251a120054012801d001e00542808025000e198c023803d096d011e281821700bd00f601e80250cc6001c0ff800f002a14044f68501079600940778a0f01e602fc2208673185e05dc5598b2502be32bc04e8404807b17a400ac025007a07fc0048ddb004a003c01e81ff0012011c003816300c618bc01e8025001e07fc0048163000e011c0318305144200545988ecf10ea1dc458682170cc60a1c0358173140a251c55880671645005601e8025001e07fc004800702c6011c0318305144201445838b290e06191c317821703fe00240238663000e058c3668737050e2f64386806b02e61b5400a877912be28f456a806782be0bc2028c03d004a003c0ff8009000e058c0238063060a288410b86630c5e05cc39b85b704be0a0c14580670c8e280c5978b211616251436a845b00a1019e3668bd919d61b542228aea80c7080c25a8d3f0f2a021427981f31c8d011e0f88046807b0094007803d00c607fc10b86630c5e0a92031c00f004a001c0ff803d060a14140318f9b021e1fcc2d184bd01323794170836900ce3df405580ff0e62090c03c8b010c9a2f145268adf16de2e945df84e7145e3cec2ac880b1d3a1f04154808280f30da403c8b6f174a2efc80584e7178901e63318d8519d6199c14582a680cf0da46f2830507ba1e140338b010c9a2ce2033cb2d00ce2dbc1778b8b12d2)) (q (ReplayFast.packedGroup 6 0x24c09086e101762f34381804f01bb0e1c08240bb80561cfc021409382421b8437480ef0b3a1cfc5e6404f838e005414f802b008604840dc86e10dd61b4c35f8093175e013c5e64093838e005414f802b00861b8437480ef037200847cd86eb0da61afc049864b0e7e2ec44f085bd06d20f1a049c29f1cee116439f8bb0809f16f41b48092802b00ac02181210a36071c37081b900423e6c3768a870176005439f8a9e802b1b8437480ef0b3a1c0c37586ed151e11643698647002a1e947908a528087010c02740c18c0a06cc539404f8dc21bb453340438dc2010c0278bc517021bac5d58b070dd203bc35f80c1231618140d98b6481831b840218b81009e2f1432686eb17562c1c22c81c7053e00ac37480ef037200847cd86bf13aa04140608bc30caa325c4b0813b0356031c03681ed00020f742e340c1853e39da027c6e10dd6010c5d58b070dd203bc35f809301320da45e1859d0181010e3708b0f009e010c37086e901de1afc049809906d203042ce8b36818311640e3829f03721b8436983390e062cda03dcba304e62d42027c6e100f62dd45d2844303721ba4375850f009e0e840f3407b8086071c14f802b0dc21ba407781b90dd61b4c35f845900f637a440887eb01820cac082918b078e181417080dd1b52045455a40c1808601ec06081b908b2071c14f86e10dd203bc37686eb0da6040c19c84390a1e11541708d9f1b2a08842ea8d4e820706e437586e10a1e11541708c1281bb03bc287845505c210e46ca8c13093a0542060c1b9008601ec22c86e10dd61afc1e38089191e143c605407b808611640e3829f00561b8437480ef00423e6c37586bf06d20f1c044810500e239dc5c4807316860e840b9407186da0332021c6eb0dc22c6a015c6e10dd203bc0dc86eb0d7e40e403d802b1be22e545d48b79017e0db45088479175e204432a80990ffa1ccc5d8864d0c1204a2015c07b0dc21ba407781b90dda1b4c0218a8715322a4c53d855b005629ca021c0dd00f61b8437590390372010c5cc8b750ab61b8437480ef0dd61b4c5a8804f0182390c3d183d310362e8c87788351ef22e92021c0dd00f61b8437480ef00e203345be843f0712084c3048bbf0132010a038c6e1038e03742ad829f00f61bac81c86e901de06e40108f9b0da6042c038859d17122db40a8825c80e3156c081858d00e1042e06e86550dc21ba407781b90dd6143c1d0810b019903760e3807b0dc21bac81c86e901de06e43698b07176e2e0406e859d1786026428783a116ca115417081a281bb1c1414f90e1067101ee0e480cd00871b84375850f212640e40e386e901de06e40108f9b0dda1b4c35f8043039a187c88a8093074204041b48cab08f2202c409881700f60374547872b175d03761c48e431b36350c2ad85cd0dbe2a4a03dcbab15322edc06e8bc28087424c81c860900862eac54c8bc307120a7c27a4043a12640e403d8a8f175e0a7c021407b888a09cc5d1807b177907365e68bc5153e2ec45df859d053e040a0e4c6e10dd203bc0dc86eb0cae072428783a101322ec45df8aef178a042e1c486bf0ab603041e9810b1b31072637086eb0dd206e40e48b07172a2e642ad850f009e0e842b98d9883931b84375802101b2009c37081b90dd203bc0e386eb2072143c1d081bf0862072406689d112ba0e243278c0d0f1d07262ad80250199048635f86c102421c4c64941c78dc2008450340bb81762a7200aca8f153a24b422c8014837f1b840ddc021023506e637586e105fd01ce32a807306a103762ce80dc8353088c0ec41a1832a06620c9c0211772037a0c8c613001e196c30f829b0d46025c11f40998cf243bc2d1861f01264054204809880b3016400441738a1e0fda065c4f3160d012e065804a82d3032c3aa415f819639820a6c14f010903a63e0881f02be03a4448413b804227fc5d58b0707662582091c5e914f5047637a810d804205ca085c7130c7504163708021065a1e9406a40f98312443a079c2f901dd039e221864d01fa3db41b4860519220b1c6c240db944e24a403689768023004409d40cb81b6032c00783011135036e010889681972ee445240c18ab636dc22f86db0712136c41140af804205da02bc00f0d71010e2ce82fb0321007608e80f90245006e0658a188033006414c801a80331e6c04284610dd6006c057805701820e5c06d8019001e018c27f801d0372010a06dc1df0b6205a2021c06300420adc0dd81a11fdd007627f8019001e006c02b86590dd61184029801d008503060578019001e006c02b80630f361964375867d0efa16a42598023015a021427f86030216064a057c00f00ae006c031879b018219f425980ae81831e6c042800f00361e6c02b80630182426c32c86eb0042118427f81f9003a06e415b40c18b6202be14980848033006c00780570042006400b82b708c2168c7f740638042039a02bc01b1bde015c02fc79b1c62021202bc79b00ae13fc04240578dd6118400d878503be015c2a291590ee61d7202bc01b04a6196437580570b8a1c640eb810500c5010e06d80ae80371e6c14a808509fe06a40df876f00860a341f6805f037e006c08680230dd6198c39c837901e60a1484d84bf1f65017e0428043035206fc00d84ff0dd61184265805f06aa31647db81d107e9017e230808509fe1bac26581a9037e) (q (ReplayFast.packedGroup 6 0xdc04c825300823edc001800507c60f9c00a40058c860c6c1908021006e026412980250006168c0008655090e35cc021801508d6168c1bb836700e61c7c18984af0602054c00288ca8087190c18d802101321bd44ff85ef02ee015c6c38e548083081402c4037800201e433e8c950b9616840078fbf017208141ae873b10c6076c16d40358aaa01dc3fd819a80570acc2c44025886200dc007800300360094015800d0002008400481dd0b4608140208043006a16fc1aa918d002900d6000800f001a168c001801b004200940158009006e0774102804106a2185c00ac035002a1bd436680df02f204440bd806706da116c0348fc880870004007800d004a002401b81dd0b46081402086550dea1f8c62c8fb7015a1b2c05a90dd083e32ac1d180430116023c0468091009101a643a8877101a11e440181810bad012611f814f0b7e051c0664043832e07040424041875a31642384037806e01041028008808300dc012816f001e003406185550cae01243fd8040806f003c006845d022e003c006802502d617440b7815900061bd400080210fc600d400a803700e6010c190819507a6037c0bc87a102f5010e00d800f001a000c37a80010c8606f40b9403788760c841c940358042015a015cf7d0019009601286f50006003c00680010b46195413f802b07ca12b40d7800b03d642fc2be836908ae09b417f86fb10ea203423c819280570004007802504fe003432a85a30a92002485f83e70fc605b4056819c804b04fc37a80030036003c00680210236037c0bc81110a6a13a40158605004900ae01081790dea0d440d4836900ce3cec7d38056804b116c274802101061bd42d180b10c2e015c03380b3088a1b54723812f112635b443a811f033e02f440681c11e760da407e807321721f8a00dc00f0132003200ac4ed0195004601081108007000c00783bf0019000e2f480210226403c01986f50d9a037c0bc817b031204443ab880f048e015a000c0110226004400a803300020084012802b03261bb437486eb0dc2062432a81770556019c30380030042335c80740118dc2000401086e90326005401280ef0dd628cc513818902ee286484681b2800703640bc84d7045900060158015185200ac00a865519ae000400a81890326008437086ed0dd200240ff900f0602038452b8a6114aa03fc01b40018056000407e83690dc20054019802503121bac81c86e901de064c0108f9b0d86000c6848011006a40dc063847d1016203c00d8ad3157e1d5c56f401b81d22c92001c6e9004a00ac00a8033000203f47b686050dd60da43708655031240e4077819300423e6c0448a9719ae00d4063847d1022204c39980030b3e3252001c6e10cce21bc3828003177e0a045be4001802a062401286e103da00ac32a86eb0dd203bc0c986ed0002006c66b80348037008406c8111003604bc26a80690181000600a8189004a1b840ff802b0caa1bac37480ef032600841a88cd707ba06ac01a80c70002029c0628110806b25644b48955021e08d44a8402f89aa392a015c6ed001a00540c481930066008437086ed0dd21bac0779039212600ac5e68177153e2ec42ce85f7101600bc5c58a7715dd00be3708015031200cc3758bb1004205dc0c986e901de40e43768a9f0bee202c0428f9b0dbe207414f86d30d7e198457784d507120d2c0db84a706d202f407a80fb2352171c0e186388057005401986e121260084015802f006a010c6e589768087005437086eb006640e437480ef0dda00840218dcb1315010e2ce8f9b0da60a7c433883d1b9627341b589b4806b1b8401389de805f1b8459b86e1002a00cc01586eb20721ba407780211f361bb436980f90066424c0178a670b3a424c14f8801109a062c747402f8cd200cc0108a3b12ee289c6848137206e30e2015c01500661b8484986e901de06240108f9b04c200ac51d8163140617a45138137108e2a5c24d402b802a00cc37090930dd203bc0108f9b0dda0cc40158a631526048c3348137108e126a015c331002a00cc37086eb20721ba4077819300423e6c14f80250b9e2e245d78b6d02a208d2012c5e9002b1b8408080210dc21ba40dc8015006a00ac43a80250dda3e6c35f802f13fe010c027864d02e20afc427404f804205ea021c00d009e010c4fb404f8c0a181c8c5882480870b241b689f4805f009400a80210dc21ba40dc8035005621d440686eb008611e423d903506d2031c05080210dc21ba401586ed060205ec44c802f14bd010e22c819e806b00543768034804b00543768025006b0034370802101320442012c0210dc21ba40dc8015005621d440686ed001a048401283691e7605e2015cfc900cd00960df86ed002a003409083f30c4606e401086eb0da6028437d8875101a20840cf81851bd200d401288931b6e10f41b94025823a00560dc80210dc23e6c37686e90dd61b4c35f86c101de071c01580430242005414f804f00f60094381859d01262eac22c880116ca21041b540938dc21ba407786690c8e1c0c3758093017e111430480dd1b09024e37086e901de0a7c22c80dd1ced00962a380ef17862ebc330850f16da0e840a88445004a182424f8d950ab20da404d85390a76171c04b83e11a3e1f8c8bb814c80f7013c015804302421b8437480ef0dd62c1c03d8b94809f1b84080802b0086) (ReplayFast.packedGroup 6 0x43d2021c021006b0444326812e80631554010812f00420644018864d022100c601080350062040c021807d80e204ea021c55301bd00d62a7811a80631c3c00b802100fd00ae00e8072803f005c00e86550331005e021801d0322005c6ec8088802f007466b830d0332005c1e9802b0d8e190400f81bb0642000436491c1006201f462c8377006900c63828191017e00c203bc113020100c60108f9b00021c7c2ac90a51a5100ae00e8cd7033200c412a801f002e0f4c186870500423e6c0c8802b064a325434286351bb206ec03b855b0222025400680e708da38843f040779f361c140c98095214a0572015c705003e00841868f9b19ae21bc413801d033200ac018c01707a6007466b81a08057095404c800102b2343c291401f803a008405a4017803a008405a801f003a0c3404c8705002e335c0108f9b001e0664311819110d621bc39988270a4e0564015832904421b1c018863d0cce37642f283650c0a046c0888107025d007e00e8021016a007a025c191004201dc1988176803f003c00b8db9003a0c3404c870519ae00847cd81990322186c4378559104e149c0ac80ed0256007c2d7863b0cce012c09c813d0c0a00d438280bf1b0a044209cc0ef06ee16fc6f28455017e36846c785d31a89012e43587fd0096171c2e180bf06d218146c28401012504ae6ec8cd7061a007404c870500423e6c43788270c361564000819904aa1c6c333863502563edc09ac1bb1b6e0032095c70500423e6c4358733032204e4302812b002103b61868001002e06447b0871a8133116c0804017803a335c0cc919904aa19f420f830d00023efc1ae81990b521cec7db8017060500b604d80ed013100767be8c4505ca013c3318cd7026a376c08d8111025e001c077859d0cd2007401680df0032003209dc113201504d60818cf2825706ec083809482530f64027412783da22da033c06700da01a2091c1f50435048607f8036823f012407f8490823b03fc02485591ef213441eb848f2116043200ac0f901aa0052066c3cd019904661c480cc822f136c066411389ce0332087c51b07d9005629d8014821b14fc00a410b8a820052082c3e50029040e2a4801481ff151400a40fb8a86005207cc469002900ce6f9803280fb198403e40f5800e03ba075c4450199038638a808480071b440018bdc81bb031c15c80de80d70ccc0c7807900d60a7c7f5828881b703f41b480eb019903562b880148007000c06d407f800601fa065c00321d5031600180d48187000c1ac40c180060cd205fc00305c102ee00188a88113000c04440b9800622fa05bc0031ff902d60018a968167000c62d40b1800640da056c003191102ae00188a2814f000c5d840a580062aca050c00316e9026e0018a7a8133000c5bc409580062c02049c0031715023e0018960811b000c4b440838006281a03dc00313e501e60018a6680ef000c4f04073800626b2034c003157d019e001899880c7000c56f40618006252202cc0031269015e00189cc80ab000c494400b81ee1ffc005404f80062cda019c34507fa00cc15686ed064a04d46e085ed0e5d01363688889101e388c0ba81270d75012e3308377026101262318014808306b400a4003801e000a01bc539002900a67a98014803b2844066401b89fe0292006cbb900420362004c033002900162a380148007006c00685a30caa001400e8009000607d402086f5012a021200ecc29000b1954010801d000a0c04095802900aa000a014c003006e008400286d9019a0c044ff84f30df621ec3998049088a00240ff82ab0d1a199c64a81f508aa21f441b87eb003a04ac32a85a3008236f472a8585034e0134027836906f216fc1c783d1071a0e1402580291989013e05b900e809b1bec43b86cd17b2175c60a80150b7e02aa002c0210dea033400284f30235001600186550dea001402a8084800b19542d1804102c207d46de81ff0092008431180370dea033422a80e1010a046c103804f088a001438286ab182a005472a85bf0a8a15640558538800b05f422286cd109e049419e8d851066069c8b0916511320012024c021023100de01086f5019a183401b81108087325c00a4037809a0084302826d019a182c0c1818c805f182406640258882033200acbb90219002e0ad80cc800b20bc0b440038b46195402080050dea000c04c80250042000424380370236037c041811100ce13a43038fc910ea21f44068837002a00bc1b4807300ae002c22280630b0a008c0da90b8805f21d440684e90132008437a81111e760b246f48179025e06bc0cf40158dea0084001811b01be13a404c8111006e019c7e48875101a181c32a81f5148600241b4800b1e7606bc0bc40058132195401b80030dea000401080052112115c08d80df0222019c52184e91f920da478440058dea000c01280210b46000432a8487000a065400a813906ca3edc62c86cb22d2143c041806102a5005600291390cce1bd400180990caa168c01b80010042181408d80df0222019c02084e90daa3b3c02b88750c1e2034097800b0df23eda002c6f5000600dc002857d05fe005430286fb10ea2034005c09900061bd4010811b01be044402b80d9088a29dc7098893025e0da40058178802b00dc00283a100061bd428780990042037c088806700ae0364303802e800b168c00086550042)))) (q (q (ReplayFast.packedGroup 6 0x84088801b002e06ec010812f1a12013c00e80f4803f1684331830b00fe1c1c43581ff0ffa171c1b480250295007600483d90042001c185807f0e0e010c3348e8f109a3ddc43580550d4e034200dc0170042046c0398019009e00240038245008600847bb8051109a0cdc00d8629025d006e333866902561c7200bc1bb01d244c2003c021002e002408d8037003a005c00480a500860084003801f018a00f443788130ffe1ddc04a800b032201cc06c806100da10d41e9802b01fe012400d87b1021900ae06f80b91a0d006e4378837017a006a00bc0190066018400b8559014a041c027802b0662007c36880951bae038404c4017814a041c0278007003e00ac198854f0da2002c00e8043007e00b407786e902ce185c2d0810f002e3bac2c881c5063a025c048809d23ba134436581230eda115c06b80bd1fb60134050402d814a3fe4083804f00560cc4368803b000e002c00e80430cd216744358889109a04dc016403f814a041c0ac801f0a9e005a01dc033000e029400581910042012c0498177014e0234368845f020e007c2a7804f1bae3f6c2ac8159002d00ce0078021000e02b400e8043007600f401b807310de1ffc0198094807b008436880828077008404180210236007436880430042001c056886f1026025401d8099000e029400581388077001c052800b010a152c2848263074d00ce01d8129086900763828703009e00740819130803b001c381804f035600cc003805900ce064403180690e0a002400e804680671c14004802102361c14004801f00c2001c039809500da1c14004801f000e1c0c02781910356004400ec44302ad006e01e8032800f010c022801b00d2008403f807b0da206440278703003a011c435873300c6110c00380ef005e16d200ec02100f61b440c880630e0600241ec849b108e3a3c07a401b809e006c01f800f0006008401b801d01b100de0c88010803b0084041801d01661b4402187030e1a1edc435884d012a01e414f82c503da014c004804901fe046c02f83d3006e156408b812480bf1c0c6488e8f06d210740774053803a008404180b30da21c0c437882700060f6430a8134807f006c02780030042064400880d9003a008404180b300861c0c368886f012a18544138191007e00f41ec845f1b6e3f6c0bf808e807b21bc3ff80bd009203fc08f849509a20da405f8ea70802061c1e9808f007a00da01fc01d0042020c05980430e061b444378837012a185405e811b0067110c8dc8075007d006e007801d0042020c0598043009e1c0c00d8009012a06ec01983d303261b440c880fb002100ce381801d001206ec010808301661b4438687b710de204c3bb803301ba0182019c001003a008404180b30326341c0308079001a0a7c07c80d5058a00dc08581ed0e3e1c3c0ac831f20020bc200dc01b0086025400e81bb0042020c059807d01bd006e3318191003a00cc02780430e22006c1ec801d0042020c05986d10e0621bc4358827109a014c333813701e9014e00081330e3602dc4c2401b8322024c00d809a808b045405240438322010a01fc04901fe4102005c00b020e066445a808480170644005801080471b444448e23058a07b406d400b801e01e40398019053e002c0118060806b1c1438180d50082013a011c0030202193c01182b9018a00d43828099007342943c740358572193c08d80030202031c36880f901aa005401b815907a600d40978041009e1c0c4418889108e388c74782c5024e03ba01ac06d0eea10d2005c0190046000c039864f032606ec0308681006a001404a80f1009e1c0c00540358e0a026403b878e80471a040018023003601e2011c7630109006e2a680ec8033008404140038f36006c00180530109000e3cd801b010a13fc001808b0259000e010801b0f36369465d81910aa602140fc836901fe1c1400c800280371e6c04280390046034c00d83790fc5008e0c88023014600fa011c79b00be008c01c8045010a13fc072801b07860da41bc839d2292185c00386550102013c38183a7000704bc0888025006a02c422a80031d4e01840368072808b1e6c011808509fe1e6484d403f8f360212011c0a9007e0e0439c909b007e003c01c838106f202a473781410046078c2dd823c807f00e43cd801b010900e600784610e1e154c2468489007219c409886bf0b4e16841c68761010d00e604480a9091a1c3c02280390e72170201cc0890aa6003c65685510a9607fc01f80210072187c1188455013d022600c879b09121e640c885510112154c01f80ff0e1e12342e3854b08aa02fc2e0870508c2030404280e50006046c119886f02aa20dc0da85830ab2397209dc2b9022104e60c980cb00e211e2095c6e901dd02d603f801d0169005e00e801703321644775858f0f05041e32a801681f701c464840ed8042020c07d870500423e6c000829f01e2013c04a819307b2116c08380ed01dd041e2ce8f9d1d1d03b601880b9012a018438791490b42001c80d848701d903c60218031004202c40748061012a020c0dd80110da203c4073803b03fe01ca078c7050e0e03fc083403b90d6039c3fe81ed086a03c401d40e98a9603a4083c70f0042168c0188001090e018405c8095014a04540d580ed8ace01ca074c02101060084018854b01f6037c097845b00c2031c074880b00e2) (ReplayFast.packedGroup 4 0x32c805402d8cae42fc1e9810503aa15640b2402b8da20ae405a870710d61e1c4418847000600c4015807300ba0524122815901de198430b914900ca07b406786e304f100ae6ed8002800f10c4003402583220094057813b004b00940214029800a1c42013c36909790096013864f00e5007e01a8002802f1b4401080c30002000c0c88017009e02ec052801f0f961c343238010803f000c00280128037214c001401381aa004c00a401781aa0102009c3170e3d000e0108083002e15d40c88455006e0254221801b00060084003830b00fe1c1c02186d101c635c4419885b104e00940a286910c0a00bc33380ef0dd216842fc85fb0e7632540278f8f0026007c1ec8db71aba091402b401380061cec2ba804902423b94009811c804b010c0108007061601fc00b8707012a1b447bb87fd0036000c01b80d9022e016c09280490ab215842af80ab024200a41e98159187e429c133815e803b046401780cc8037006400380211f36010c185807f002e15d401b8191017e006c027812f01be1c1c44187c11112203c43587fd00fa044c0388751024a05d48958c91080e37a464781a70ab203241e983d50ad2115c415810b1d4a05640d2806e8037008409780211f36005c01b8007061601fc38386550b46039c06f81ff00e2050c85f40178322)) (q (ReplayFast.packedGroup 3 0x847cd80250e060004058870d0f6e1de404180b900c2064c0018017001a002c332801b08b6001400a800f02b20a54035401b8042000404180850036009403080390325005e02787030361004e0108f9b004a1c0c00080b110de204c38687b7010602e40c980a50542072c00781ed00f2001c23e8e7706d203ca003c0210106064c000845908b6005c0064001801e00041858006800300640c881fd00320ae406f80030002376c0394001804a006405280850056013c13080190da20ae405a8025014a1c1c00185a310de204c44187c1103e02140008031005a03f41b4802f214a402c6f48013001900be0128009116a) (q (ReplayFast.packedGroup 2 0x388c16281ed01fa008c1b481bb21ea0022005c0030cae1c1400f8009020a00340dd841f09a6341c07783b3102207b43f580fd06d203ac00e4007800a001c32c87050052000a003c019001e01e414f82b9000202e40c980b30da20014012870d10de1edc40982c503da000c0848007004e11f2002c04f0026) (ReplayFast.packedGroup 1 0xbb900020cfc0014001832200440008025000a0064059819300c20ae405c800700e61b440078079053e002c07b82291026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32328 : (runProg 6 (evenMask 217) (s32328,get4 s32328 0) p32328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h23 h28 h32 h46 h64 h72 h79 h84 h94 h96 h100 h114 h127 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u67 := (R u72 (R u71 Z319 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32328 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),(R (R Z5347 u32 32) u96 96),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1945 u46 46),Z6469,(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2664⟩,⟨⟨(R Z298 u69 69),Z3868,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1123 u94 94),Z5466,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2164,Z6911,Z2164,Z2164⟩,Z2878⟩,⟨⟨Z514,Z4857,Z514,Z514⟩,⟨(R u28 Z1398 28),(R (R Z5606 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2274,Z7384,Z2274,Z2274⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨Z654,Z5213,Z654,Z654⟩,⟨(R u114 Z1758 114),Z5736,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7799,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z969 u67 67) u87 87),Z5366,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u7 Z1986 7),Z6742,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u114 (R u84 Z2707 84) 114)⟩,⟨⟨Z387,(R (R Z4451 u32 32) u96 96),Z387,Z387⟩,⟨(R u57 Z1242 57),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z7022,Z2207,Z2207⟩,(R Z2929 u128 128)⟩,⟨⟨Z551,Z4927,Z551,Z551⟩,⟨Z1490,(R (R Z5628 u32 32) u96 96),Z1490,Z1490⟩,⟨(R Z2316 u46 46),Z7479,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z707 7),(R (R Z5238 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z5783,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7835,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5400,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z2042,Z6813,Z2042,Z2042⟩,(R Z2770 u125 125)⟩,⟨⟨Z453,(R (R Z4786 u32 32) u96 96),Z453,Z453⟩,⟨(R u28 Z1300 28),Z5542,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2234,Z7152,Z2234,Z2234⟩,(R u121 Z2956 121)⟩,⟨⟨Z574,(R (R Z4984 u32 32) u96 96),Z574,Z574⟩,⟨(R (R (R Z1578 u23 23) u32 32) u63 63),(R Z5660 u100 100),(R (R (R Z1578 u23 23) u32 32) u63 63),(R (R (R Z1578 u23 23) u32 32) u63 63)⟩,⟨(R Z2347 u125 125),Z7613,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3359⟩,⟨⟨(R u72 Z795 72),Z5266,(R u72 Z795 72),(R u72 Z795 72)⟩,⟨Z1833,Z5845,Z1833,Z1833⟩,(R (R u114 Z2607 114) u122 122),Z3589⟩⟩,⟨⟨⟨(R u84 (R u72 Z184 72) 84),Z3830,(R u84 (R u72 Z184 72) 84),(R u84 (R u72 Z184 72) 84)⟩,⟨Z1076,(R (R Z5438 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6885,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u114 Z2815 114) 126)⟩,⟨⟨Z480,(R (R Z4830 u32 32) u96 96),Z480,Z480⟩,⟨Z1358,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1358,Z1358⟩,⟨Z2250,Z7266,Z2250,Z2250⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨Z615,Z5040,Z615,Z615⟩,⟨(R u65 Z1701 65),(R Z5685 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2408,Z7675,Z2408,Z2408⟩,Z3427⟩,⟨⟨(R u65 Z849 65),Z5310,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z6087,Z1902,Z1902⟩,Z2638,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z908 114),(R Z5352 u100 100),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1951,Z6587,Z1951,Z1951⟩,Z2672⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),Z3876,(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨(R Z1128 u94 94),Z5473,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2175,Z6928,Z2175,Z2175⟩,Z2888⟩,⟨⟨Z519,Z4874,Z519,Z519⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R Z5612 u32 32) u96 96),(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,⟨Z2281,Z7428,Z2281,Z2281⟩,(R u62 Z3181 62)⟩,⟨⟨Z664,Z5219,Z664,Z664⟩,⟨Z1773,Z5748,Z1773,Z1773⟩,⟨Z2487,Z7808,Z2487,Z2487⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),Z5375,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),Z6758,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2743⟩,⟨⟨(R u65 Z415 65),(R Z4485 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z5513 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2214,Z7026,Z2214,Z2214⟩,(R u57 Z2937 57)⟩,⟨⟨Z555,Z4950,Z555,Z555⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5634 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2323,Z7533,Z2323,Z2323⟩,Z3319⟩,⟨⟨(R u7 Z716 7),(R (R Z5243 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,Z5794,Z1821,Z1821⟩,(R u121 Z2544 121),Z3548⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3803,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u23 23),Z5412,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R Z2053 u8 8),Z6856,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u62 Z2780 62)⟩,⟨⟨Z460,Z4797,Z460,Z460⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5552,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2238,Z7159,Z2238,Z2238⟩,(R u121 Z2963 121)⟩,⟨⟨Z581,(R (R Z4989 u32 32) u96 96),Z581,Z581⟩,⟨Z1659,(R Z5665 u100 100),Z1659,Z1659⟩,⟨(R u126 Z2384 126),Z7620,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3376⟩,⟨⟨(R (R Z807 u79 79) u96 96),Z5275,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1837,Z5864,Z1837,Z1837⟩,(R (R u114 Z2612 114) u122 122),Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1080,(R Z5444 u100 100),Z1080,Z1080⟩,⟨(R u121 Z2121 121),Z6889,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2826⟩,⟨⟨Z484,(R (R Z4835 u32 32) u96 96),Z484,Z484⟩,⟨Z1381,(R (R (R Z5591 u32 32) u96 96) u100 100),Z1381,Z1381⟩,⟨Z2254,Z7278,Z2254,Z2254⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨Z625,Z5054,Z625,Z625⟩,⟨Z1712,(R Z5700 u100 100),Z1712,Z1712⟩,⟨(R Z2427 u63 63),Z7706,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3443⟩,⟨⟨(R u65 Z856 65),Z5322,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6209,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,Z2649,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z938 u20 20) u23 23),(R Z5356 u100 100),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1971,Z6673,Z1971,Z1971⟩,(R (R Z2692 u20 20) u50 50)⟩,⟨⟨(R u72 (R u71 Z364 71) 72),Z3881,(R u72 (R u71 Z364 71) 72),(R u72 (R u71 Z364 71) 72)⟩,⟨(R (R (R Z1206 u8 8) u23 23) u32 32),Z5481,(R (R (R Z1206 u8 8) u23 23) u32 32),(R (R (R Z1206 u8 8) u23 23) u32 32)⟩,⟨(R Z2185 u122 122),Z6953,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R Z2902 u64 64)⟩,⟨⟨Z535,Z4887,Z535,Z535⟩,⟨Z1461,(R (R Z5617 u32 32) u96 96),Z1461,Z1461⟩,⟨(R Z2290 u100 100),Z7462,(R Z2290 u100 100),(R Z2290 u100 100)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R Z678 u46 46),Z5224,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1788,Z5756,Z1788,Z1788⟩,⟨(R Z2501 u128 128),Z7819,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1009 84),Z5387,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1998,Z6785,Z1998,Z1998⟩,Z2755⟩,⟨⟨(R u65 Z424 65),Z4734,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R (R Z5518 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,Z7064,Z2222,Z2222⟩,(R u57 Z2941 57)⟩,⟨⟨(R u28 Z560 28),(R Z4967 u100 100),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1518 62),(R (R Z5644 u32 32) u96 96),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2332,Z7562,Z2332,Z2332⟩,Z3326⟩,⟨⟨(R u7 Z723 7),(R Z5254 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1825,Z5814,Z1825,Z1825⟩,(R u121 Z2551 121),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1056,Z5424,Z1056,Z1056⟩,⟨(R u72 Z2072 72),Z6864,(R u72 Z2072 72),(R u72 Z2072 72)⟩,(R u62 Z2792 62)⟩,⟨⟨Z469,Z4804,Z469,Z469⟩,⟨Z1341,Z5562,Z1341,Z1341⟩,⟨Z2242,Z7182,Z2242,Z2242⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R Z595 u92 92),(R Z5000 u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u1 Z1674 1),(R Z5670 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2391 126),Z7637,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3385⟩,⟨⟨(R u1 Z823 1),Z5290,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1844,Z6029,Z1844,Z1844⟩,Z2622,Z3609⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3854,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1088,(R Z5451 u100 100),Z1088,Z1088⟩,⟨(R u121 Z2128 121),Z6894,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z2849 u23 23) u63 63)⟩,⟨⟨Z488,(R Z4840 u100 100),Z488,Z488⟩,⟨Z1387,(R (R (R Z5596 u32 32) u96 96) u100 100),Z1387,Z1387⟩,⟨Z2258,Z7303,Z2258,Z2258⟩,(R u121 Z3059 121)⟩,⟨⟨Z644,Z5198,Z644,Z644⟩,⟨Z1730,Z5713,Z1730,Z1730⟩,⟨(R u127 Z2439 127),Z7720,(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3452⟩,⟨⟨(R u84 Z891 84),Z5333,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1923 u69 69) u103 103),Z6279,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,Z2656,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z5361 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1975,Z6699,Z1975,Z1975⟩,(R u84 Z2699 84)⟩,⟨⟨(R u72 (R u71 Z368 71) 72),(R (R Z4317 u32 32) u96 96),(R u72 (R u71 Z368 71) 72),(R u72 (R u71 Z368 71) 72)⟩,⟨(R u72 Z1224 72),Z5492,(R u72 Z1224 72),(R u72 Z1224 72)⟩,⟨Z2189,Z7003,Z2189,Z2189⟩,Z2910⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4901,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1472,(R (R Z5622 u32 32) u96 96),Z1472,Z1472⟩,⟨(R Z2294 u100 100),Z7475,(R Z2294 u100 100),(R Z2294 u100 100)⟩,(R u127 Z3257 127)⟩,⟨⟨(R Z701 u94 94),Z5233,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1805,Z5766,Z1805,Z1805⟩,⟨(R Z2506 u128 128),Z7827,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5394,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2035,Z6800,Z2035,Z2035⟩,Z2764⟩,⟨⟨(R u65 Z431 65),Z4768,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5533,Z1288,Z1288⟩,⟨Z2228,Z7112,Z2228,Z2228⟩,(R u57 Z2946 57)⟩,⟨⟨Z564,(R (R Z4980 u32 32) u96 96),Z564,Z564⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R Z5650 u32 32) u96 96),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨(R Z2342 u125 125),Z7605,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3352⟩,⟨⟨(R (R Z779 u8 8) u32 32),Z5259,(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨Z1829,Z5829,Z1829,Z1829⟩,(R u114 Z2596 114),Z3581⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3826,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5433 u32 32) u96 96),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u57 Z2086 57),Z6871,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z2807 126)⟩,⟨⟨Z476,(R (R (R Z4826 u32 32) u96 96) u100 100),Z476,Z476⟩,⟨(R u28 Z1347 28),Z5579,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2246,Z7232,Z2246,Z2246⟩,(R u57 Z3022 57)⟩,⟨⟨Z599,Z5027,Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5677 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z7669,Z2401,Z2401⟩,Z3413⟩,⟨⟨(R u65 Z840 65),Z5304,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z6077,Z1879,Z1879⟩,Z2633,Z3620⟩⟩,⟨⟨⟨(R u72 Z289 72),Z3861,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1101,Z5461,Z1101,Z1101⟩,⟨(R Z2157 u46 46),Z6898,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u127 Z2853 127)⟩,⟨⟨Z492,(R Z4846 u100 100),Z492,Z492⟩,⟨(R Z1391 u92 92),(R (R Z5601 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2262,Z7347,Z2262,Z2262⟩,(R u28 Z3091 28)⟩,⟨⟨(R Z650 u69 69),(R (R Z5209 u32 32) u96 96),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u114 Z1746 114),Z5723,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2461,Z7782,Z2461,Z2461⟩,Z3458⟩,⟨⟨(R u114 Z899 114),(R (R Z5342 u32 32) u96 96),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1930,Z6387,Z1930,Z1930⟩,Z2660,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 (R u84 Z905 84) 114),(R (R Z5348 u32 32) u96 96),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R Z1948 u46 46),Z6471,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2665⟩,⟨⟨(R u7 Z308 7),Z3873,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1124 u94 94),Z5468,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2166,Z6912,Z2166,Z2166⟩,Z2881⟩,⟨⟨Z515,Z4861,Z515,Z515⟩,⟨(R u28 Z1404 28),(R (R Z5608 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2275,Z7386,Z2275,Z2275⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z655,Z5214,Z655,Z655⟩,⟨(R Z1760 u100 100),Z5744,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7801,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3473⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3737,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z997 84),Z5369,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1987 7),Z6744,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2719⟩,⟨⟨(R u1 Z389 1),(R (R Z4461 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1248 57),(R (R Z5510 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z7023,Z2210,Z2210⟩,(R Z2930 u128 128)⟩,⟨⟨(R u28 Z552 28),Z4932,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5629 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2318 u46 46),Z7495,(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u7 Z710 7),(R (R Z5239 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1817 u67 67) u103 103),Z5784,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z7836,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5401,Z1023,Z1023⟩,⟨Z2044,Z6823,Z2044,Z2044⟩,(R Z2771 u125 125)⟩,⟨⟨Z456,Z4790,Z456,Z456⟩,⟨(R u28 Z1302 28),Z5544,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2235,Z7154,Z2235,Z2235⟩,(R u121 Z2957 121)⟩,⟨⟨Z576,(R (R Z4986 u32 32) u96 96),Z576,Z576⟩,⟨(R (R Z1579 u23 23) u63 63),(R Z5661 u100 100),(R (R Z1579 u23 23) u63 63),(R (R Z1579 u23 23) u63 63)⟩,⟨(R u126 Z2377 126),Z7614,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3372⟩,⟨⟨Z797,Z5268,Z797,Z797⟩,⟨Z1834,Z5848,Z1834,Z1834⟩,(R (R u114 Z2608 114) u122 122),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3831,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R Z5439 u32 32) u96 96),Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6886,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u114 Z2816 114) 126)⟩,⟨⟨Z481,(R (R Z4831 u32 32) u96 96),Z481,Z481⟩,⟨Z1359,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1359,Z1359⟩,⟨Z2251,Z7267,Z2251,Z2251⟩,(R u121 Z3046 121)⟩,⟨⟨Z620,Z5048,Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z5690 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2423,Z7676,Z2423,Z2423⟩,Z3428⟩,⟨⟨(R u65 Z851 65),(R (R Z5314 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1903,Z6095,Z1903,Z1903⟩,Z2643,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z909 114),(R Z5353 u100 100),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1953,Z6615,Z1953,Z1953⟩,Z2674⟩,⟨⟨(R u72 (R u71 Z361 71) 72),Z3877,(R u72 (R u71 Z361 71) 72),(R u72 (R u71 Z361 71) 72)⟩,⟨Z1182,Z5474,Z1182,Z1182⟩,⟨Z2177,Z6939,Z2177,Z2177⟩,Z2897⟩,⟨⟨Z522,Z4880,Z522,Z522⟩,⟨Z1447,(R (R Z5613 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2284,Z7430,Z2284,Z2284⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z675 u46 46),Z5220,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1777,Z5750,Z1777,Z1777⟩,⟨Z2489,Z7810,Z2489,Z2489⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3752,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1003 84),Z5379,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1995 7),Z6759,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2744⟩,⟨⟨(R u65 Z418 65),(R Z4487 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R Z5514 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z7049,Z2217,Z2217⟩,(R u57 Z2938 57)⟩,⟨⟨(R u28 Z556 28),(R (R Z4953 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1507 62),(R (R Z5635 u32 32) u96 96),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2325,Z7548,Z2325,Z2325⟩,Z3321⟩,⟨⟨(R u7 Z719 7),(R (R Z5244 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,Z5800,Z1822,Z1822⟩,(R u121 Z2547 121),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u23 23),Z5413,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R Z2055 u8 8),Z6858,(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u62 Z2781 62)⟩,⟨⟨Z461,(R (R Z4800 u32 32) u96 96),Z461,Z461⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5556,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2239,Z7160,Z2239,Z2239⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z585,(R Z4991 u100 100),Z585,Z585⟩,⟨(R u1 Z1663 1),(R Z5667 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),Z7621,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3378⟩,⟨⟨Z811,Z5282,Z811,Z811⟩,⟨Z1838,Z5866,Z1838,Z1838⟩,Z2613,Z3596⟩⟩,⟨⟨⟨Z247,Z3839,Z247,Z247⟩,⟨Z1081,(R Z5445 u100 100),Z1081,Z1081⟩,⟨(R u121 Z2123 121),Z6890,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2831⟩,⟨⟨Z485,(R (R Z4836 u32 32) u96 96),Z485,Z485⟩,⟨Z1384,(R (R (R Z5593 u32 32) u96 96) u100 100),Z1384,Z1384⟩,⟨Z2255,Z7281,Z2255,Z2255⟩,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨Z631,(R (R Z5195 u32 32) u96 96),Z631,Z631⟩,⟨Z1717,(R Z5702 u100 100),Z1717,Z1717⟩,⟨Z2428,Z7712,Z2428,Z2428⟩,Z3446⟩,⟨⟨Z859,Z5324,Z859,Z859⟩,⟨(R (R Z1920 u69 69) u103 103),Z6219,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,Z2651,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z940 u20 20) u23 23),(R Z5358 u100 100),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1972,Z6675,Z1972,Z1972⟩,(R u114 Z2693 114)⟩,⟨⟨(R u72 (R u71 Z365 71) 72),Z4021,(R u72 (R u71 Z365 71) 72),(R u72 (R u71 Z365 71) 72)⟩,⟨(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),Z5486,(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1207 u8 8) u20 20) u23 23) u32 32)⟩,⟨(R Z2186 u122 122),Z6965,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R Z2903 u64 64)⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4895,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1464,(R (R Z5618 u32 32) u96 96),Z1464,Z1464⟩,⟨Z2291,Z7468,Z2291,Z2291⟩,(R u127 Z3254 127)⟩,⟨⟨Z679,Z5230,Z679,Z679⟩,⟨Z1789,Z5757,Z1789,Z1789⟩,⟨(R Z2503 u128 128),Z7820,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1012 84),Z5388,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2030,Z6786,Z2030,Z2030⟩,Z2757⟩,⟨⟨(R u65 Z427 65),Z4735,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R Z5519 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z7076,Z2224,Z2224⟩,(R u57 Z2942 57)⟩,⟨⟨Z561,Z4975,Z561,Z561⟩,⟨(R u62 Z1519 62),(R (R Z5645 u32 32) u96 96),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2334,Z7572,Z2334,Z2334⟩,Z3335⟩,⟨⟨(R u7 Z725 7),(R Z5255 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1826,Z5819,Z1826,Z1826⟩,(R u114 Z2589 114),Z3568⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z1058,Z5429,Z1058,Z1058⟩,⟨(R u72 Z2076 72),Z6865,(R u72 Z2076 72),(R u72 Z2076 72)⟩,(R u126 Z2800 126)⟩,⟨⟨Z470,Z4806,Z470,Z470⟩,⟨(R u28 Z1343 28),Z5564,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2243,Z7196,Z2243,Z2243⟩,Z3018⟩,⟨⟨(R Z596 u92 92),Z5009,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u1 Z1675 1),(R Z5672 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2393 126),Z7654,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3386⟩,⟨⟨(R u1 Z825 1),Z5294,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z6031,Z1871,Z1871⟩,Z2623,Z3610⟩⟩,⟨⟨⟨(R Z270 u8 8),Z3858,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1090,(R Z5452 u100 100),Z1090,Z1090⟩,⟨Z2131,Z6895,Z2131,Z2131⟩,(R (R Z2850 u23 23) u63 63)⟩,⟨⟨Z489,(R Z4842 u100 100),Z489,Z489⟩,⟨(R Z1388 u92 92),(R (R Z5598 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2259,Z7314,Z2259,Z2259⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5204,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1735 u50 50),Z5714,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R (R Z2449 u79 79) u103 103),Z7721,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,Z3454⟩,⟨⟨(R u84 Z892 84),Z5338,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1924,Z6325,Z1924,Z1924⟩,Z2657,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),Z5363,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1976,Z6713,Z1976,Z1976⟩,(R u84 Z2701 84)⟩,⟨⟨(R u72 (R u71 Z369 71) 72),(R (R Z4319 u32 32) u96 96),(R u72 (R u71 Z369 71) 72),(R u72 (R u71 Z369 71) 72)⟩,⟨(R u84 (R u72 Z1227 72) 84),Z5500,(R u84 (R u72 Z1227 72) 84),(R u84 (R u72 Z1227 72) 84)⟩,⟨Z2193,Z7010,Z2193,Z2193⟩,Z2911⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4921,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1484,(R (R Z5623 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2295,Z7476,Z2295,Z2295⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R Z702 u94 94),(R (R (R Z5235 u32 32) u96 96) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z5772,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2507,Z7828,Z2507,Z2507⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1019 84),Z5395,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2036,Z6810,Z2036,Z2036⟩,(R Z2766 u125 125)⟩,⟨⟨Z436,(R (R Z4771 u32 32) u96 96),Z436,Z436⟩,⟨(R u28 Z1290 28),Z5538,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2230,Z7122,Z2230,Z2230⟩,(R u57 Z2947 57)⟩,⟨⟨(R u28 Z565 28),(R (R Z4981 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R Z1575 u23 23) u32 32) u63 63),(R Z5653 u100 100),(R (R (R Z1575 u23 23) u32 32) u63 63),(R (R (R Z1575 u23 23) u32 32) u63 63)⟩,⟨(R Z2344 u125 125),Z7606,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3353⟩,⟨⟨(R Z780 u8 8),Z5261,(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1830,Z5832,Z1830,Z1830⟩,(R u114 Z2598 114),Z3583⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3827,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R (R Z1073 u69 69) u87 87),(R (R Z5434 u32 32) u96 96),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u57 Z2089 57),Z6873,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u114 Z2809 114) 126)⟩,⟨⟨Z477,(R (R Z4827 u32 32) u96 96),Z477,Z477⟩,⟨(R u28 Z1349 28),Z5581,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2247,Z7242,Z2247,Z2247⟩,(R u57 Z3032 57)⟩,⟨⟨Z602,Z5033,Z602,Z602⟩,⟨(R u65 Z1695 65),(R Z5678 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2402,Z7671,Z2402,Z2402⟩,Z3415⟩,⟨⟨(R u65 Z843 65),Z5305,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z6079,Z1893,Z1893⟩,Z2634,Z3633⟩⟩,⟨⟨⟨Z290,Z3862,Z290,Z290⟩,⟨Z1102,Z5462,Z1102,Z1102⟩,⟨(R Z2159 u46 46),Z6899,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u127 Z2856 127)⟩,⟨⟨Z493,(R Z4847 u100 100),Z493,Z493⟩,⟨(R Z1392 u92 92),(R (R Z5603 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2269,Z7364,Z2269,Z2269⟩,(R Z3092 u64 64)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5210 u100 100),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u114 Z1755 114),Z5729,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2463,Z7783,Z2463,Z2463⟩,Z3469⟩,⟨⟨(R u84 Z901 84),(R (R Z5343 u32 32) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1931,Z6425,Z1931,Z1931⟩,Z2661,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 (R u84 Z906 84) 114),(R (R Z5349 u32 32) u96 96),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R Z1949 u46 46),Z6473,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2666⟩,⟨⟨(R u7 Z310 7),Z3874,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1126 u94 94),Z5470,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,Z6925,Z2171,Z2171⟩,Z2884⟩,⟨⟨Z517,Z4866,Z517,Z517⟩,⟨(R u28 Z1410 28),(R (R Z5609 u32 32) u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2278,Z7405,Z2278,Z2278⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z657,Z5215,Z657,Z657⟩,⟨Z1765,Z5745,Z1765,Z1765⟩,⟨(R (R Z2480 u46 46) u64 64),Z7803,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3489⟩⟩,⟨⟨⟨Z35,Z3738,Z35,Z35⟩,⟨(R u84 Z999 84),Z5370,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),Z6756,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2740⟩,⟨⟨(R u1 Z392 1),(R (R Z4463 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1265 121),(R (R Z5511 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,Z7024,Z2212,Z2212⟩,(R u57 Z2935 57)⟩,⟨⟨Z553,Z4935,Z553,Z553⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5630 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2319 u46 46),Z7506,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3317⟩,⟨⟨(R u7 Z713 7),(R (R Z5240 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1819,Z5786,Z1819,Z1819⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7837,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,Z5409,Z1032,Z1032⟩,⟨Z2047,Z6833,Z2047,Z2047⟩,Z2772⟩,⟨⟨Z458,Z4792,Z458,Z458⟩,⟨Z1313,Z5548,Z1313,Z1313⟩,⟨Z2236,Z7156,Z2236,Z2236⟩,(R u121 Z2961 121)⟩,⟨⟨Z577,(R (R Z4987 u32 32) u96 96),Z577,Z577⟩,⟨(R u127 Z1592 127),(R Z5663 u100 100),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2380 126),Z7618,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3373⟩,⟨⟨(R u72 Z799 72),Z5273,(R u72 Z799 72),(R u72 Z799 72)⟩,⟨Z1835,Z5850,Z1835,Z1835⟩,(R (R u114 Z2610 114) u122 122),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1078,(R (R Z5440 u32 32) u96 96),Z1078,Z1078⟩,⟨(R u121 Z2117 121),Z6887,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z2818 126)⟩,⟨⟨Z482,(R (R Z4833 u32 32) u96 96),Z482,Z482⟩,⟨Z1378,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1378,Z1378⟩,⟨Z2252,Z7273,Z2252,Z2252⟩,(R u121 Z3047 121)⟩,⟨⟨Z621,Z5049,Z621,Z621⟩,⟨(R u65 Z1704 65),(R Z5691 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2425 u63 63),Z7683,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3430⟩,⟨⟨(R u65 Z853 65),Z5318,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1905,Z6151,Z1905,Z1905⟩,Z2645,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u114 Z910 114),(R Z5354 u100 100),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1955,Z6639,Z1955,Z1955⟩,Z2683⟩,⟨⟨(R u72 (R u71 Z362 71) 72),Z3878,(R u72 (R u71 Z362 71) 72),(R u72 (R u71 Z362 71) 72)⟩,⟨(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),Z5476,(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32),(R (R (R (R Z1203 u8 8) u20 20) u23 23) u32 32)⟩,⟨Z2180,Z6940,Z2180,Z2180⟩,(R Z2899 u64 64)⟩,⟨⟨Z523,Z4881,Z523,Z523⟩,⟨Z1450,(R (R Z5614 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2287,Z7438,Z2287,Z2287⟩,(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩,⟨⟨(R Z676 u46 46),(R (R Z5222 u32 32) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1782,Z5753,Z1782,Z1782⟩,⟨Z2491,Z7813,Z2491,Z2491⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3754,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1006 84),Z5380,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1996 7),Z6760,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2748⟩,⟨⟨(R u65 Z421 65),Z4637,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1274 121),(R (R Z5516 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,Z7062,Z2219,Z2219⟩,(R u57 Z2939 57)⟩,⟨⟨Z557,Z4964,Z557,Z557⟩,⟨(R u62 Z1509 62),(R (R Z5636 u32 32) u96 96),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2326,Z7552,Z2326,Z2326⟩,Z3322⟩,⟨⟨(R u7 Z720 7),(R (R Z5245 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,Z5809,Z1823,Z1823⟩,(R u121 Z2548 121),Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1047 u23 23),Z5415,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2070,Z6859,Z2070,Z2070⟩,(R u62 Z2786 62)⟩,⟨⟨Z462,(R Z4801 u100 100),Z462,Z462⟩,⟨(R (R Z1339 u94 94) u122 122),Z5557,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2240,Z7163,Z2240,Z2240⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨Z587,(R Z4997 u100 100),Z587,Z587⟩,⟨(R u1 Z1666 1),(R Z5668 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),Z7622,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3382⟩,⟨⟨(R u1 Z814 1),Z5283,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1839,Z5869,Z1839,Z1839⟩,Z2617,Z3606⟩⟩,⟨⟨⟨Z267,Z3840,Z267,Z267⟩,⟨Z1082,(R Z5447 u100 100),Z1082,Z1082⟩,⟨(R u121 Z2125 121),Z6892,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R Z2847 u23 23) u63 63)⟩,⟨⟨Z486,(R Z4838 u100 100),Z486,Z486⟩,⟨Z1385,(R (R (R Z5594 u32 32) u96 96) u100 100),Z1385,Z1385⟩,⟨Z2256,Z7283,Z2256,Z2256⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z632,(R Z5196 u100 100),Z632,Z632⟩,⟨Z1723,(R Z5703 u100 100),Z1723,Z1723⟩,⟨(R u127 Z2430 127),Z7718,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3447⟩,⟨⟨Z864,(R (R Z5327 u32 32) u96 96),Z864,Z864⟩,⟨(R (R Z1921 u69 69) u103 103),Z6269,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z2652,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3715,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z942 u20 20) u23 23),(R Z5359 u100 100),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1973,Z6683,Z1973,Z1973⟩,(R u114 Z2694 114)⟩,⟨⟨(R u72 (R u71 Z366 71) 72),Z4023,(R u72 (R u71 Z366 71) 72),(R u72 (R u71 Z366 71) 72)⟩,⟨(R u84 (R u72 Z1220 72) 84),Z5489,(R u84 (R u72 Z1220 72) 84),(R u84 (R u72 Z1220 72) 84)⟩,⟨(R Z2187 u122 122),Z6976,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R Z2904 u64 64)⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4896,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1469,(R (R Z5620 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2292 u100 100),Z7470,(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R u127 Z3255 127)⟩,⟨⟨Z691,Z5231,Z691,Z691⟩,⟨Z1790,Z5759,Z1790,Z1790⟩,⟨(R Z2504 u128 128),Z7823,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1015 84),Z5390,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2032,Z6787,Z2032,Z2032⟩,Z2758⟩,⟨⟨(R u65 Z428 65),(R (R Z4738 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5530 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z7078,Z2225,Z2225⟩,(R u57 Z2943 57)⟩,⟨⟨(R u28 Z562 28),Z4977,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1520 62),(R (R Z5647 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2336,Z7582,Z2336,Z2336⟩,Z3337⟩,⟨⟨Z758,(R Z5256 u100 100),Z758,Z758⟩,⟨Z1827,Z5820,Z1827,Z1827⟩,(R u114 Z2590 114),Z3569⟩⟩,⟨⟨⟨Z156,Z3824,Z156,Z156⟩,⟨Z1067,(R (R (R Z5431 u32 32) u96 96) u100 100),Z1067,Z1067⟩,⟨(R (R Z2077 u100 100) u103 103),Z6869,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,(R u126 (R u114 Z2803 114) 126)⟩,⟨⟨Z472,Z4810,Z472,Z472⟩,⟨(R u28 Z1344 28),Z5567,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2244,Z7209,Z2244,Z2244⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z597 u92 92),Z5010,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1689 65),(R Z5673 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),Z7661,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3388⟩,⟨⟨(R u1 Z827 1),Z5296,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1874,Z6041,Z1874,Z1874⟩,Z2629,Z3611⟩⟩,⟨⟨⟨(R u72 Z287 72),Z3859,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1092,Z5457,Z1092,Z1092⟩,⟨Z2136,Z6896,Z2136,Z2136⟩,(R (R Z2851 u23 23) u63 63)⟩,⟨⟨Z490,(R Z4844 u100 100),Z490,Z490⟩,⟨(R Z1389 u92 92),(R (R Z5599 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2260,Z7326,Z2260,Z2260⟩,Z3071⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5205,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1743,Z5715,Z1743,Z1743⟩,⟨Z2454,Z7770,Z2454,Z2454⟩,Z3455⟩,⟨⟨(R u114 (R u84 Z894 84) 114),(R (R (R Z5340 u32 32) u96 96) u100 100),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨Z1925,Z6327,Z1925,Z1925⟩,Z2658,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z952 84),Z5364,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),Z6725,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u114 Z2703 114)⟩,⟨⟨(R u72 (R u71 Z370 71) 72),(R (R (R Z4423 u32 32) u96 96) u100 100),(R u72 (R u71 Z370 71) 72),(R u72 (R u71 Z370 71) 72)⟩,⟨Z1235,Z5504,Z1235,Z1235⟩,⟨Z2194,Z7016,Z2194,Z2194⟩,(R Z2925 u128 128)⟩,⟨⟨Z546,(R (R Z4924 u32 32) u96 96),Z546,Z546⟩,⟨Z1485,(R (R Z5625 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2310,Z7477,Z2310,Z2310⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R Z703 u94 94),(R (R Z5236 u32 32) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5780,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u57 Z2518 57),Z7833,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5398,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z2038,Z6811,Z2038,Z2038⟩,(R Z2767 u125 125)⟩,⟨⟨Z440,(R Z4772 u100 100),Z440,Z440⟩,⟨(R u28 Z1291 28),Z5539,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2232,Z7139,Z2232,Z2232⟩,(R u57 Z2948 57)⟩,⟨⟨(R u28 Z566 28),(R (R Z4982 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1576 u32 32) u63 63),(R Z5655 u100 100),(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,⟨(R Z2345 u125 125),Z7607,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3355⟩,⟨⟨(R (R Z782 u8 8) u32 32),Z5264,(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨Z1831,Z5833,Z1831,Z1831⟩,(R u114 Z2599 114),Z3585⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u20 20),Z3828,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨(R Z1074 u69 69),(R (R Z5435 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u57 Z2091 57),Z6874,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z2812 126)⟩,⟨⟨Z478,(R (R Z4828 u32 32) u96 96),Z478,Z478⟩,⟨(R u28 Z1351 28),Z5582,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2248,Z7259,Z2248,Z2248⟩,(R u57 Z3033 57)⟩,⟨⟨Z605,Z5034,Z605,Z605⟩,⟨(R u65 Z1698 65),(R Z5680 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2403,Z7673,Z2403,Z2403⟩,Z3422⟩,⟨⟨(R u65 Z845 65),Z5307,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z6081,Z1894,Z1894⟩,Z2635,Z3635⟩⟩,⟨⟨⟨Z291,Z3863,Z291,Z291⟩,⟨Z1103,Z5464,Z1103,Z1103⟩,⟨(R Z2161 u46 46),Z6900,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u127 Z2862 127)⟩,⟨⟨Z500,Z4852,Z500,Z500⟩,⟨Z1393,(R (R Z5604 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2271,Z7371,Z2271,Z2271⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨Z652,Z5211,Z652,Z652⟩,⟨Z1756,Z5730,Z1756,Z1756⟩,⟨Z2472,Z7784,Z2472,Z2472⟩,Z3470⟩,⟨⟨(R u84 Z902 84),(R (R Z5344 u32 32) u96 96),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1934,Z6427,Z1934,Z1934⟩,Z2662,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R (R Z5350 u32 32) u96 96),Z907,Z907⟩,⟨(R Z1950 u46 46),Z6477,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2671⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1127 u94 94),Z5471,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2173,Z6926,Z2173,Z2173⟩,Z2885⟩,⟨⟨Z518,Z4869,Z518,Z518⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R Z5610 u32 32) u96 96),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2280,Z7417,Z2280,Z2280⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z663,Z5218,Z663,Z663⟩,⟨Z1771,Z5747,Z1771,Z1771⟩,⟨Z2485,Z7804,Z2485,Z2485⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1000 84),Z5371,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1992 7),Z6757,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2741⟩,⟨⟨(R u1 Z398 1),(R Z4469 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1268 121),(R (R Z5512 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2213,Z7025,Z2213,Z2213⟩,(R u57 Z2936 57)⟩,⟨⟨(R u28 Z554 28),(R (R Z4939 u32 32) u96 96),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5633 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2320 u46 46),Z7516,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3318⟩,⟨⟨(R u7 Z714 7),(R (R Z5242 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,Z5791,Z1820,Z1820⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7844,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3801,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1041,Z5410,Z1041,Z1041⟩,⟨(R Z2052 u8 8),Z6850,(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u62 Z2774 62)⟩,⟨⟨Z459,Z4796,Z459,Z459⟩,⟨Z1322,Z5549,Z1322,Z1322⟩,⟨Z2237,Z7158,Z2237,Z2237⟩,(R u121 Z2962 121)⟩,⟨⟨Z579,(R (R Z4988 u32 32) u96 96),Z579,Z579⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5664 u100 100),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u126 Z2382 126),Z7619,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3375⟩,⟨⟨(R u72 Z802 72),Z5274,(R u72 Z802 72),(R u72 Z802 72)⟩,⟨Z1836,Z5863,Z1836,Z1836⟩,(R (R u114 Z2611 114) u122 122),Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R (R Z5441 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6888,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2825⟩,⟨⟨Z483,(R (R Z4834 u32 32) u96 96),Z483,Z483⟩,⟨Z1379,(R (R (R Z5590 u32 32) u96 96) u100 100),Z1379,Z1379⟩,⟨Z2253,Z7274,Z2253,Z2253⟩,(R u121 Z3048 121)⟩,⟨⟨Z624,Z5051,Z624,Z624⟩,⟨Z1706,(R Z5699 u100 100),Z1706,Z1706⟩,⟨(R Z2426 u63 63),Z7699,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3441⟩,⟨⟨(R u65 Z854 65),Z5320,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1914,Z6155,Z1914,Z1914⟩,Z2646,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5355 u100 100),Z917,Z917⟩,⟨Z1957,Z6659,Z1957,Z1957⟩,(R (R Z2689 u20 20) u50 50)⟩,⟨⟨(R u72 (R u71 Z363 71) 72),Z3879,(R u72 (R u71 Z363 71) 72),(R u72 (R u71 Z363 71) 72)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),Z5479,(R (R (R Z1205 u8 8) u20 20) u23 23),(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨(R Z2183 u122 122),Z6942,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z2900 u64 64)⟩,⟨⟨Z529,Z4886,Z529,Z529⟩,⟨Z1455,(R (R Z5615 u32 32) u96 96),Z1455,Z1455⟩,⟨(R Z2289 u100 100),Z7455,(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z677 u46 46),(R Z5223 u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1787,Z5754,Z1787,Z1787⟩,⟨Z2498,Z7818,Z2498,Z2498⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),Z5383,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1997 7),Z6773,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2749⟩,⟨⟨(R u65 Z422 65),Z4639,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R (R Z5517 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,Z7063,Z2220,Z2220⟩,(R u57 Z2940 57)⟩,⟨⟨(R u28 Z558 28),(R (R Z4966 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1510 62),(R (R Z5643 u32 32) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2330,Z7557,Z2330,Z2330⟩,Z3325⟩,⟨⟨(R u7 Z722 7),(R Z5248 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1824,Z5812,Z1824,Z1824⟩,(R u121 Z2550 121),Z3563⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u23 23),(R (R Z5418 u32 32) u96 96),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u72 Z2071 72),Z6863,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u62 Z2787 62)⟩,⟨⟨Z467,Z4803,Z467,Z467⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5559,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2241,Z7165,Z2241,Z2241⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z593 u92 92),(R Z4999 u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u1 Z1672 1),(R Z5669 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),Z7623,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3384⟩,⟨⟨(R u1 Z817 1),Z5289,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1843,Z6015,Z1843,Z1843⟩,Z2619,Z3608⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3841,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1086,(R Z5449 u100 100),Z1086,Z1086⟩,⟨(R u121 Z2126 121),Z6893,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2848 u23 23)⟩,⟨⟨Z487,(R Z4839 u100 100),Z487,Z487⟩,⟨Z1386,(R (R (R Z5595 u32 32) u96 96) u100 100),Z1386,Z1386⟩,⟨Z2257,Z7301,Z2257,Z2257⟩,(R u121 Z3058 121)⟩,⟨⟨Z635,Z5197,Z635,Z635⟩,⟨Z1727,(R Z5705 u100 100),Z1727,Z1727⟩,⟨(R u127 Z2433 127),Z7719,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3451⟩,⟨⟨(R (R Z888 u20 20) u50 50),(R Z5328 u100 100),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R Z1922 u69 69),Z6271,(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2655,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z943 u23 23),(R Z5360 u100 100),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1974,Z6691,Z1974,Z1974⟩,(R u114 (R u84 Z2696 84) 114)⟩,⟨⟨(R u72 (R u71 Z367 71) 72),(R (R Z4263 u32 32) u96 96),(R u72 (R u71 Z367 71) 72),(R u72 (R u71 Z367 71) 72)⟩,⟨(R u84 Z1221 84),Z5490,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2188 u122 122),Z6986,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z2905⟩,⟨⟨(R Z543 u67 67),Z4899,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1470,(R (R Z5621 u32 32) u96 96),Z1470,Z1470⟩,⟨(R Z2293 u100 100),Z7474,(R Z2293 u100 100),(R Z2293 u100 100)⟩,(R u127 Z3256 127)⟩,⟨⟨(R Z699 u94 94),Z5232,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1791,Z5765,Z1791,Z1791⟩,⟨(R Z2505 u128 128),Z7825,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5393,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2033,Z6788,Z2033,Z2033⟩,Z2761⟩,⟨⟨(R u65 Z430 65),Z4749,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1282,Z5532,Z1282,Z1282⟩,⟨Z2226,Z7101,Z2226,Z2226⟩,(R u57 Z2945 57)⟩,⟨⟨(R u28 Z563 28),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1553,(R (R Z5648 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2339,Z7599,Z2339,Z2339⟩,Z3351⟩,⟨⟨Z771,Z5258,Z771,Z771⟩,⟨Z1828,Z5821,Z1828,Z1828⟩,(R u114 Z2592 114),Z3570⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3825,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R (R Z1070 u69 69) u87 87),(R (R Z5432 u32 32) u96 96),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2083,Z6870,Z2083,Z2083⟩,(R u126 Z2806 126)⟩,⟨⟨Z473,(R (R Z4813 u32 32) u96 96),Z473,Z473⟩,⟨(R u28 Z1346 28),Z5570,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2245,Z7221,Z2245,Z2245⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z598 u92 92),Z5019,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1692 65),(R Z5676 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2396,Z7667,Z2396,Z2396⟩,Z3390⟩,⟨⟨(R u1 Z830 1),Z5303,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1877,Z6043,Z1877,Z1877⟩,Z2632,Z3613⟩⟩,⟨⟨⟨(R u72 Z288 72),Z3860,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1098,Z5460,Z1098,Z1098⟩,⟨Z2151,Z6897,Z2151,Z2151⟩,Z2852⟩,⟨⟨Z491,(R Z4845 u100 100),Z491,Z491⟩,⟨(R Z1390 u92 92),(R (R Z5600 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2261,Z7337,Z2261,Z2261⟩,(R u28 Z3080 28)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5206,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u114 Z1744 114),Z5722,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2459,Z7776,Z2459,Z2459⟩,Z3456⟩,⟨⟨(R u114 Z897 114),(R (R Z5341 u32 32) u96 96),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1928,Z6335,Z1928,Z1928⟩,Z2659,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5365,Z958,Z958⟩,⟨(R u7 Z1984 7),Z6731,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u114 (R u84 Z2705 84) 114)⟩,⟨⟨(R u72 Z386 72),(R (R Z4441 u32 32) u96 96),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u57 Z1239 57),Z5506,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z7017,Z2198,Z2198⟩,(R Z2926 u128 128)⟩,⟨⟨(R u28 Z549 28),(R Z4925 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1487,(R (R Z5627 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2313,Z7478,Z2313,Z2313⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R Z704 u94 94),(R (R Z5237 u32 32) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R Z1815 u67 67) u100 100),Z5781,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u57 Z2521 57),Z7834,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5399,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z2041,Z6812,Z2041,Z2041⟩,(R Z2769 u125 125)⟩,⟨⟨Z452,Z4774,Z452,Z452⟩,⟨(R u28 Z1299 28),Z5540,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2233,Z7146,Z2233,Z2233⟩,(R u121 Z2955 121)⟩,⟨⟨Z573,(R (R Z4983 u32 32) u96 96),Z573,Z573⟩,⟨(R (R (R Z1577 u23 23) u32 32) u63 63),(R Z5656 u100 100),(R (R (R Z1577 u23 23) u32 32) u63 63),(R (R (R Z1577 u23 23) u32 32) u63 63)⟩,⟨(R Z2346 u125 125),Z7612,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3357⟩,⟨⟨(R (R Z783 u8 8) u32 32),Z5265,(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨Z1832,Z5835,Z1832,Z1832⟩,(R u114 Z2602 114),Z3586⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3829,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1075 u69 69) u87 87),(R (R Z5436 u32 32) u96 96),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u57 Z2095 57),Z6884,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z2813 126)⟩,⟨⟨Z479,(R (R Z4829 u32 32) u96 96),Z479,Z479⟩,⟨Z1352,Z5584,Z1352,Z1352⟩,⟨Z2249,Z7265,Z2249,Z2249⟩,(R u57 Z3034 57)⟩,⟨⟨Z609,Z5037,Z609,Z609⟩,⟨(R u65 Z1700 65),(R Z5684 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2406,Z7674,Z2406,Z2406⟩,Z3425⟩,⟨⟨(R u65 Z847 65),Z5308,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z6083,Z1897,Z1897⟩,Z2637,Z3642⟩⟩,⟨⟨⟨Z293,Z3866,Z293,Z293⟩,⟨Z1108,Z5465,Z1108,Z1108⟩,⟨(R Z2162 u46 46),Z6909,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R (R Z2874 u87 87) u103 103)⟩,⟨⟨Z503,Z4856,Z503,Z503⟩,⟨(R u28 Z1397 28),(R (R Z5605 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2272,Z7383,Z2272,Z2272⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨Z653,Z5212,Z653,Z653⟩,⟨(R u114 Z1757 114),Z5734,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7798,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3471⟩,⟨⟨(R u114 (R u84 Z903 84) 114),(R (R Z5345 u32 32) u96 96),(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1937,Z6435,Z1937,Z1937⟩,Z2663,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32328 ok32328)
