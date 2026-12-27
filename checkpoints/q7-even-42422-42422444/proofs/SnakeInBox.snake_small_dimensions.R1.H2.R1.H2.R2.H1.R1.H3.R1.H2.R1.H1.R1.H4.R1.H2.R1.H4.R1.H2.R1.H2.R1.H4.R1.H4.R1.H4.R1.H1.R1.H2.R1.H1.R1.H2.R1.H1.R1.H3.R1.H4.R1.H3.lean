import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s33976 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3539301) (lf 7305793446681575456800) (lf 286725)) (node (lf 99517413499013) (lf 8486511165991677591580) (lf 99517413499013) (lf 99517413499013)) (node (lf 1477229060987322376) (lf 954868679756480566) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16175112361) (lf 1130512367516958732) (lf 16175112361) (lf 16175112361))) (node (node (lf 1155085) (lf 954855489039663144) (lf 8191327255104513048646) (lf 1155085)) (node (lf 24741897609229) (lf 7822338313941447966760) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 1144050653250650166) (lf 7583965261) (lf 7583965261)) (node (lf 9372026984762366017710) (lf 1130514570432561222) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1237139) (lf 105562176700480) (lf 1237139) (lf 1237139)) (node (lf 8855234388183685070992) (lf 7896161321232462676012) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120901719) (lf 1035940071327088716) (lf 8120901719) (lf 8120901719)) (node (lf 16577781975) (lf 8781388844198808289288) (lf 16577781975) (lf 16577781975))) (node (node (lf 2214846491) (lf 9150341751067296202780) (lf 2214846491) (lf 2214846491)) (node (lf 139650863055006) (lf 8855301945472603127860) (lf 139650863055006) (lf 139650863055006)) (node (lf 53332689952801) (lf 1080987063388209242) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 8781587004781436207116) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3441009) (lf 7969786163542802956324) (lf 1335443)) (node (lf 127005338443943) (lf 7822194198753371848744) (lf 127005338443943) (lf 127005338443943)) (node (lf 1053955576194228362) (lf 1053954470104891446) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407546245323) (lf 1130525562327777302) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 7527046280383705464964) (lf 94567328858156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907620) (lf 8486466136592473571368) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069898653840) (lf 9371999934020294885434) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132507191877809) (lf 6493884492663606050824) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 116560313417874) (lf 1035944469373550603) (lf 116560313417874) (lf 116560313417874)) (node (lf 169328347856932) (lf 1053936877918961708) (lf 169328347856932) (lf 169328347856932)) (node (lf 136354006221012) (lf 963886874530332756) (lf 136354006221012) (lf 136354006221012)) (node (lf 210015244632158) (lf 7231916385199915925512) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 4362346525) (lf 9150395794262824747036) (lf 4362346525) (lf 4362346525)) (node (lf 14161600707) (lf 8486457135990288580660) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 8634103170363527299168) (lf 7181492323) (lf 7181492323)) (node (lf 3277113) (lf 6272631657866327261206) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221601413) (lf 3187075) (lf 7305793449980110340134) (lf 13221601413)) (node (lf 3288670217) (lf 8264952085320225423400) (lf 3288670217) (lf 3288670217)) (node (lf 130306155323533) (lf 1035945568885194806) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 1130517866417356832) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433739) (lf 1053941278180196404) (lf 1433739) (lf 1433739)) (node (lf 1433771) (lf 810742494550982700) (lf 1433771) (lf 1433771)) (node (lf 14564368581) (lf 1008911876090445888) (lf 14564368581) (lf 14564368581)) (node (lf 2007219) (lf 7969669054559328321544) (lf 2007219) (lf 2007219))) (node (node (lf 5972877321) (lf 126450683035659) (lf 5972877321) (lf 5972877321)) (node (lf 4362510377) (lf 9150666019036560490540) (lf 4362510377) (lf 4362510377)) (node (lf 745501) (lf 8634085149367948017748) (lf 745501) (lf 745501)) (node (lf 3178765) (lf 8191246156226359771144) (lf 3178765) (lf 3178765))) (node (node (lf 1335331) (lf 9150422815860589019164) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1053941275965472820) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848296484) (lf 9371999957110039068772) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342663) (lf 7305703369191469744150) (lf 3342663) (lf 3342663)))) (node (node (node (lf 335881) (lf 864776899422322716) (lf 8781650071668893925418) (lf 335881)) (node (lf 90067113590792198824411146) (lf 1080956277062287400) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 1117015860944044086) (lf 7449731143) (lf 7449731143)) (node (lf 110620845065368920025317422) (lf 1130512369530224682) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5435957257) (lf 125353654517814) (lf 5435957257) (lf 5435957257)) (node (lf 97318524526761) (lf 1026915279751790636) (lf 97318524526761) (lf 97318524526761)) (node (lf 119311441649815) (lf 9150639008433912496192) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 7231844327605877866504) (lf 2023543) (lf 2023543))) (node (node (lf 102814874558611) (lf 1080990363466727526) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 7527109350565335220276) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 1008923970718351446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277089) (lf 7453160222693544607756) (lf 3277089) (lf 3277089))) (node (node (lf 55528357437477) (lf 954848888949997596) (lf 55528357437477) (lf 55528357437477)) (node (lf 963883583311200390) (lf 8855473082258443518004) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13208400242012120989734) (lf 1130494775062216712) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3359063) (lf 8191291199919214952470) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457383) (lf 8781541979780278698016) (lf 77978150488493595035746308)) (node (lf 6641602578041397330052) (lf 9371954881531346681884) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 50033081294923) (lf 1026926274868150326) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664420122792) (lf 1130534357749841932) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 42333143932933) (lf 1035920282332479528) (lf 8781587038866296668234) (lf 42333143932933)) (node (lf 1351104630041640972) (lf 8412634124301227360296) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553901350691461298487312) (lf 9150503897146556252218) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 9372022478413690945710) (lf 1130534361642156102) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10403111059) (lf 1080969472745799744) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8634031084182186917932) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 1144026463994593356) (lf 8120901717) (lf 8120901717)) (node (lf 16712130777) (lf 7305658325498614562824) (lf 16712130777) (lf 16712130777))) (node (node (lf 6375596055) (lf 774704903854850076) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 918833286070501428) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179297) (lf 1053967664244621402) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522861) (lf 7453178242589612261398) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1089541) (lf 3359091) (lf 7674737337554715590692) (lf 1089541)) (node (lf 1035923583082487942) (lf 8412490009113151242280) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 44535388921925) (lf 963886874261880886) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900137643) (lf 1130496975293464602) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 253969) (lf 1144008871808172039) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1080956277062582312) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 7896161332227578953792) (lf 6107619411) (lf 6107619411)) (node (lf 16174948529) (lf 7674476113383164837896) (lf 16174948529) (lf 16174948529))) (node (node (lf 5838659603) (lf 117657073041494) (lf 5838659603) (lf 5838659603)) (node (lf 3691307031) (lf 8412724198492798189612) (lf 3691307031) (lf 3691307031)) (node (lf 6376087627) (lf 8855401042256591503444) (lf 6376087627) (lf 6376087627)) (node (lf 1148555360443678942) (lf 7969786148149640167432) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 106113677910173) (lf 963856087936057372) (lf 106113677910173) (lf 106113677910173)) (node (lf 8338874188302428700867) (lf 9371900851529957670964) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 8634112177562782056544) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 8781388851895389683734) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3383707) (lf 7969885243834116915238) (lf 1105927)) (node (lf 11342766217) (lf 9150395800859894513704) (lf 11342766217) (lf 11342766217)) (node (lf 1062963875027697804) (lf 1144031961552699446) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676909) (lf 1130496975964553252) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 105562176487478) (lf 1695879) (lf 1695879)) (node (lf 1958063) (lf 8264952087519248678956) (lf 1958063) (lf 1958063)) (node (lf 52232641372183) (lf 1080969471202115648) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023603) (lf 6051225685288554807304) (lf 2023603) (lf 2023603))) (node (node (lf 729097) (lf 1026943869403299936) (lf 729097) (lf 729097)) (node (lf 8120606761) (lf 918833285130797108) (lf 8120606761) (lf 8120606761)) (node (lf 696397) (lf 8634103163766457532500) (lf 696397) (lf 696397)) (node (lf 3162383) (lf 8781559980984648679432) (lf 3162383) (lf 3162383))) (node (node (lf 11208532131) (lf 8265006121918684200988) (lf 11208532131) (lf 11208532131)) (node (lf 954875284410613892) (lf 8412724202890844700724) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676933) (lf 9150666050922397696102) (lf 15906676933) (lf 15906676933)) (node (lf 3162443) (lf 7305793441184017317910) (lf 3162443) (lf 3162443)))) (node (node (node (lf 92368171745412) (lf 1035913683047514123) (lf 7674737344151785357360) (lf 92368171745412)) (node (lf 129204361732267) (lf 8264979106917989695528) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 1080989262411497526) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 1130525563669954602) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9731940489) (lf 128649974431755) (lf 9731940489) (lf 9731940489)) (node (lf 132503030849705) (lf 1116987273641377836) (lf 132503030849705) (lf 132503030849705)) (node (lf 8191327264458147414166) (lf 954875277229064268) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 7969714090555602108424) (lf 8121147447) (lf 8121147447))) (node (node (lf 837755303000948874) (lf 1144040757645852683) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1126002723126591642) (lf 8486340042399976734772) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202833862863) (lf 1117010363385856086) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326245) (lf 7453178237092054122508) (lf 3326245) (lf 3326245))) (node (node (lf 88255274414891845003001860) (lf 8634031075386093895708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466157489704943750) (lf 9150639001836842729524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1130512367248523272) (lf 16040911047) (lf 16040911047)) (node (lf 3473755) (lf 6125039693076896153626) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 7453232293481722200100) (lf 1335429)) (node (lf 8412526040113556504708) (lf 8855491083462813499420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385855918090) (lf 1116998268757737526) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355549839528) (lf 1130493676490096662) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 81000834017446539126980612) (lf 1080956278606266408) (lf 8781650092559614853200) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 9150503887250951602216) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353741) (lf 9150539925943575281722) (lf 132506252353741) (lf 132506252353741)) (node (lf 202317723713584) (lf 1130534361910591562) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 14295474323) (lf 112159514902604) (lf 14295474323) (lf 14295474323)) (node (lf 3959873587) (lf 963864884297777196) (lf 3959873587) (lf 3959873587)) (node (lf 991321) (lf 9150593979034708475980) (lf 991321) (lf 991321)) (node (lf 2056379) (lf 8191102041038283653128) (lf 2056379) (lf 2056379))) (node (node (lf 14966595743) (lf 7084360458003596869660) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 8633995059783214399540) (lf 4765294659) (lf 4765294659)) (node (lf 123709958062240) (lf 1053968763756265562) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260721) (lf 6272613643467817746454) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 8781650068370359042084) (lf 4630618117)) (node (lf 2751782949) (lf 9150359772062875484200) (lf 2751782949) (lf 2751782949)) (node (lf 12248998395249496195084) (lf 1035944469373550646) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 9224444023324234498218) (lf 1130514567479771162) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 647215) (lf 864790093561856052) (lf 647215) (lf 647215)) (node (lf 3154468903) (lf 9150593959243499175976) (lf 3154468903) (lf 3154468903)) (node (lf 14430134467) (lf 8486457142587358347328) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 6051207670890045292552) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279781031942) (lf 1035945571099918422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 450613) (lf 9150593961442522431532) (lf 450613) (lf 450613)) (node (lf 52232909905995) (lf 1026937269984641108) (lf 52232909905995) (lf 52232909905995)) (node (lf 3252619) (lf 7453367386077380771848) (lf 3252619) (lf 3252619))) (node (node (lf 123705863938193) (lf 1053928081825644572) (lf 123705863938193) (lf 123705863938193)) (node (lf 6778626117) (lf 8486466143189543338036) (lf 6778626117) (lf 6778626117)) (node (lf 15772442819) (lf 8855491120846208843872) (lf 15772442819) (lf 15772442819)) (node (lf 3522881) (lf 7969741119849947774998) (lf 3522881) (lf 3522881)))) (node (node (node (lf 581639) (lf 3506559) (lf 8191291208715307974694) (lf 581639)) (node (lf 11879653513) (lf 918826688061030440) (lf 11879653513) (lf 11879653513)) (node (lf 5436465227) (lf 128649974726710) (lf 5436465227) (lf 5436465227)) (node (lf 62129856929895) (lf 1130500274633703462) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574581133446) (lf 116557561364534) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 62125695672361) (lf 9150395803058917769260) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215052822) (lf 8634085138372831739968) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1859795) (lf 7453178234893030866952) (lf 1859795) (lf 1859795))) (node (node (lf 50029859676187) (lf 1117015862219309152) (lf 50029859676187) (lf 50029859676187)) (node (lf 991297) (lf 1008905279020384308) (lf 991297) (lf 991297)) (node (lf 1826911) (lf 8855473099850629562452) (lf 1826911) (lf 1826911)) (node (lf 3293455) (lf 8191327221019652587528) (lf 3293455) (lf 3293455))) (node (node (lf 11476983971) (lf 918820091930968092) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 9150593965840568942644) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 9003074083391570215076) (lf 9372063014101892137072) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293515) (lf 7674737329858134196246) (lf 3293515) (lf 3293515)))) (node (node (node (lf 106507) (lf 774711497837576203) (lf 7674737355146901635140) (lf 106507)) (node (lf 6862972516324592599178) (lf 7822284270745919422504) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 1080990361923141686) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735727) (lf 1130514568956166192) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10805715081) (lf 136348770959414) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 9371783753541599313964) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798001593970114710) (lf 8634031101774372962380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986798679) (lf 6272631650169745866760) (lf 7986798679) (lf 7986798679))) (node (node (lf 1946378253) (lf 1144046255808168048) (lf 1946378253) (lf 1946378253)) (node (lf 17114341551) (lf 7527136372163099492404) (lf 17114341551) (lf 17114341551)) (node (lf 1144037465621446862) (lf 9150593984532266614870) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3260711) (lf 7969732107153134878732) (lf 3260711) (lf 3260711))) (node (node (lf 99517413499043) (lf 1008892084881145884) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352519) (lf 9372062981116543303732) (lf 5973352519) (lf 5973352519)) (node (lf 9076870067985174806694) (lf 1130522262853320712) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408225) (lf 8191102050933888303130) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 7674611236765148987428) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 6641602578033813061672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129206375243971) (lf 112156226453558) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545429098538) (lf 1130511268676403222) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 112711552835717) (lf 864785695515344940) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577765) (lf 8412670153098246389800) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898670284) (lf 8855446063959214129210) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132507192107217) (lf 5534653800828964536328) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295670941) (lf 116557561413716) (lf 14295670941) (lf 14295670941)) (node (lf 12550824099) (lf 9150548925446248644652) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 9150621000632472748108) (lf 136904298930389) (lf 136904298930389)) (node (lf 2089087) (lf 7453250292487068925960) (lf 2089087) (lf 2089087))) (node (node (lf 1302679) (lf 810733700873879580) (lf 1302679) (lf 1302679)) (node (lf 13624713411) (lf 7896161325630509187124) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 1144042956669141082) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 7674566193072293806102) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 7453277330577507614758) (lf 11074084997)) (node (lf 2751782921) (lf 7527082322370501181480) (lf 2751782921) (lf 2751782921)) (node (lf 112713566560397) (lf 1144030862041055286) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177963) (lf 1130494776672829472) (lf 16175177963) (lf 16175177963))) (node (node (lf 1302673) (lf 98965106933812) (lf 1302673) (lf 1302673)) (node (lf 11879702695) (lf 9150638995239772962856) (lf 11879702695) (lf 11879702695)) (node (lf 1531272257522516036) (lf 9371900858127027437632) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023669) (lf 7231799291609604079624) (lf 2023669) (lf 2023669))) (node (node (lf 117658348609670) (lf 1144031962157006934) (lf 117658348609670) (lf 117658348609670)) (node (lf 8120705079) (lf 9371972904725949218860) (lf 8120705079) (lf 8120705079)) (node (lf 12765570287405265141786) (lf 1117009263874228308) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3416479) (lf 8781532959386884407304) (lf 3416479) (lf 3416479))) (node (node (lf 1008894837821505680) (lf 837755298638151708) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 97926681115943859833552900) (lf 9371909858729212428340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 195719848542276) (lf 9372026976508780085344) (lf 195719848542276) (lf 195719848542276)) (node (lf 3211591) (lf 7453250300183650320406) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630343) (lf 126452897726475) (lf 7305793452179133595690) (lf 1630343)) (node (lf 32438613270563) (lf 1008898681950617640) (lf 32438613270563) (lf 32438613270563)) (node (lf 5302214727) (lf 1026943867054456886) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574799) (lf 1130522264866586662) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473613) (lf 9328869430) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 954857684640120876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610110881991) (lf 8634103152771341254720) (lf 122610110881991) (lf 122610110881991)) (node (lf 2040053) (lf 6051252706886319079432) (lf 2040053) (lf 2040053))) (node (node (lf 50031738707987) (lf 1053967666190827620) (lf 50031738707987) (lf 50031738707987)) (node (lf 32439015923739) (lf 1080962874132054068) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701911) (lf 9371999948313946046548) (lf 69825498701911) (lf 69825498701911)) (node (lf 3490073) (lf 6051207673089068548108) (lf 3490073) (lf 3490073))) (node (node (lf 15235113123) (lf 8633995046589074866204) (lf 15235113123) (lf 15235113123)) (node (lf 118211393151171) (lf 8855464075059188760628) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029808136231) (lf 1130488177992351752) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375445) (lf 7674755344256643710998) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1155211) (lf 92368305307688) (lf 8781560015069509140550) (lf 1155211)) (node (lf 8633913991695749628042) (lf 8412580081105698816040) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297862) (lf 1117021358502264886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 1130534360165761072) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027071633) (lf 1008908580441292858) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607913) (lf 7822338316140471222316) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288983) (lf 963882476483821644) (lf 6510288983) (lf 6510288983)) (node (lf 16712130791) (lf 7453223270889304653832) (lf 16712130791) (lf 16712130791))) (node (node (lf 10537361549) (lf 7527028272577902870556) (lf 10537361549) (lf 10537361549)) (node (lf 105565599940766) (lf 8265006135112823734324) (lf 105565599940766) (lf 105565599940766)) (node (lf 9371954918370892693662) (lf 9150666042126304673878) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195179) (lf 7969786150348663422988) (lf 3195179) (lf 3195179))) (node (node (lf 95119098552453) (lf 1080949679992815644) (lf 95119098552453) (lf 95119098552453)) (node (lf 5436383241) (lf 1035930175722176566) (lf 5436383241) (lf 5436383241)) (node (lf 16712081639) (lf 1130491476795719692) (lf 16712081639) (lf 16712081639)) (node (lf 3391845) (lf 6125057710773940551712) (lf 3391845) (lf 3391845)))))) (node (node (node (node (node (lf 286727) (lf 3359079) (lf 7674728328156437577760) (lf 286727)) (node (lf 125906229502117) (lf 8634085118581622439964) (lf 125906229502117) (lf 125906229502117)) (node (lf 1477229061658427400) (lf 963875879145439286) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 16711983273) (lf 1130514566540247052) (lf 16711983273) (lf 16711983273))) (node (node (lf 24740957921293) (lf 963862688294420520) (lf 8781650087062056714310) (lf 24740957921293)) (node (lf 26941055082509) (lf 7896125290236420390952) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 7822284280641524072506) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 1130517868967493702) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269907) (lf 1026926277217255488) (lf 1269907) (lf 1269907)) (node (lf 8855301943827497320592) (lf 954857685043019820) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510288981) (lf 1053954470105006156) (lf 6510288981) (lf 6510288981)) (node (lf 1144050661371723990) (lf 6272640657369000624136) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 2214846487) (lf 774704901438930972) (lf 2214846487) (lf 2214846487)) (node (lf 139650460401822) (lf 9150449850652492824628) (lf 139650460401822) (lf 139650460401822)) (node (lf 6510223393) (lf 1117015860944044122) (lf 6510223393) (lf 6510223393)) (node (lf 3391789) (lf 5903651740395191353366) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3457393) (lf 7305793448880598712356) (lf 1597587)) (node (lf 783718705347707014) (lf 7895981175048344272936) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 1053954476615417994) (lf 1080976068271767606) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407546245291) (lf 1130534358420930582) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 7527046286980976582794) (lf 1035922479140667403) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062946280693907596) (lf 1008898681950912552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 9372062984415078187066) (lf 1728595) (lf 1728595)) (node (lf 16175177937) (lf 7231754255613330292744) (lf 16175177937) (lf 16175177937))) (node (node (lf 116560313335940) (lf 1080980467862077524) (lf 116560313335940) (lf 116560313335940)) (node (lf 12148170917) (lf 1080958476085837868) (lf 12148170917) (lf 12148170917)) (node (lf 136354476007638) (lf 8265105231896812109908) (lf 136354476007638) (lf 136354476007638)) (node (lf 17114783983) (lf 7305703361494888349704) (lf 17114783983) (lf 17114783983))) (node (node (lf 6509830173) (lf 864776894657511452) (lf 6509830173) (lf 6509830173)) (node (lf 15235342531) (lf 8634031088580233429044) (lf 15235342531) (lf 15235342531)) (node (lf 15504023779) (lf 8855464099248444571744) (lf 15504023779) (lf 15504023779)) (node (lf 3359035) (lf 6493992586751244533782) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1351813) (lf 3219847) (lf 7674728331454972461094) (lf 1351813)) (node (lf 97318121824421) (lf 8486313014205142695976) (lf 97318121824421) (lf 97318121824421)) (node (lf 130305886822541) (lf 1053959967663112246) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177933) (lf 1130525562998865952) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695883) (lf 1116991671687872519) (lf 1695883) (lf 1695883)) (node (lf 16040452267) (lf 7822230229749414133804) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070630109380) (lf 1026926274868363328) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2056439) (lf 8191029983444245594120) (lf 2056439) (lf 2056439))) (node (node (lf 729111) (lf 136348502523994) (lf 729111) (lf 729111)) (node (lf 532533) (lf 9372062976718496792620) (lf 532533) (lf 532533)) (node (lf 794709) (lf 8855446078252865290324) (lf 794709) (lf 794709)) (node (lf 3195149) (lf 8781541966586139164680) (lf 3195149) (lf 3195149))) (node (node (lf 2617548835) (lf 7527136358968959959068) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 1080962874132348980) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676963) (lf 8855491124144743727206) (lf 15906676963) (lf 15906676963)) (node (lf 3408201) (lf 7453277321781414592534) (lf 3408201) (lf 3408201)))) (node (node (node (lf 756683911430455428) (lf 963856091493089308) (lf 7305793455477668479024) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 1116985074618122280) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1144037459110920246) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090855) (lf 1130514568553513002) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 3288604689) (lf 126452897726518) (lf 3288604689) (lf 3288604689)) (node (lf 106114751783085) (lf 1035922479140749356) (lf 106114751783085) (lf 106114751783085)) (node (lf 135804250415255) (lf 9371999937318829768768) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523817079) (lf 7305631303900850290696) (lf 8523817079) (lf 8523817079))) (node (node (lf 6862900449933387776138) (lf 1080990361923141643) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12550824107) (lf 7896044232040197341236) (lf 12550824107) (lf 12550824107)) (node (lf 123710025162959) (lf 1026938369496268886) (lf 123710025162959) (lf 123710025162959)) (node (lf 3195173) (lf 7674521151578461880332) (lf 3195173) (lf 3195173))) (node (node (lf 55528894308389) (lf 8265096193911231774748) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177349128326) (lf 9150620987438333214772) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040911075) (lf 1130496974085505032) (lf 16040911075) (lf 16040911075)) (node (lf 3408215) (lf 8781587010278994346006) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1106053) (lf 3506535) (lf 6272640672762163413028) (lf 1106053)) (node (lf 8412526040113757855906) (lf 8634103132980131954716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 58829979623499) (lf 1035933474257109046) (lf 58829979623499) (lf 58829979623499)) (node (lf 131956832239784) (lf 1130488178931875862) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 42334217805837) (lf 1035920280117379083) (lf 8781650089261079969866) (lf 42334217805837)) (node (lf 1351106279510409228) (lf 8486421100596199784488) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 123709085573325) (lf 954865381624414266) (lf 123709085573325) (lf 123709085573325)) (node (lf 1974385) (lf 1130517869235929162) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 1116998269764829248) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 8855392013067104190508) (lf 3691421747) (lf 3691421747)) (node (lf 8120967257) (lf 8486511192379956658252) (lf 8120967257) (lf 8120967257)) (node (lf 136905708437720) (lf 7453232278088559411208) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805829787) (lf 8855211860285916020764) (lf 10805829787) (lf 10805829787)) (node (lf 12953460897) (lf 8265060178308352278580) (lf 12953460897) (lf 12953460897)) (node (lf 123710025113761) (lf 1080989262411497562) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178801) (lf 7969687076654419230742) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3391859) (lf 7969885242734605287460) (lf 872488965)) (node (lf 1035923583015338118) (lf 8486276985408123666472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 116554273030198) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 1130500273828397082) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647185) (lf 1144008872681259052) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 1116985074618417192) (lf 3288719403) (lf 3288719403)) (node (lf 14430150867) (lf 954868680159297600) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919390896) (lf 7969624018563054534664) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3691241495) (lf 1008923973335646294) (lf 3691241495) (lf 3691241495)) (node (lf 7986405399) (lf 8486511174787770613804) (lf 7986405399) (lf 7986405399)) (node (lf 6376087579) (lf 9150548947436481200212) (lf 6376087579) (lf 6376087579)) (node (lf 3187075) (lf 8191147077034557440008) (lf 3187075) (lf 3187075))) (node (node (lf 123705863954589) (lf 85767947206684) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 963869282344288308) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 8855473106447699329120) (lf 15772475619) (lf 15772475619)) (node (lf 3522875) (lf 7231871356900223533078) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3408255) (lf 8191246172719034187814) (lf 73735)) (node (lf 97318121808009) (lf 9371756729744811786280) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062962225558880396) (lf 123151745499190) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906480301) (lf 1130500274499485732) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 112159246352438) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 8486313016404165951532) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1116998268757950528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056419) (lf 6493947543058389352456) (lf 2056419) (lf 2056419))) (node (node (lf 1261056276323024904) (lf 1035951068658057312) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 991285) (lf 954862082686631988) (lf 991285) (lf 991285)) (node (lf 696349) (lf 9150611997831264501844) (lf 696349) (lf 696349)) (node (lf 3211535) (lf 7969930263337716285448) (lf 3211535) (lf 3211535))) (node (node (lf 11476967587) (lf 9150449837458353291292) (lf 11476967587) (lf 11476967587)) (node (lf 1026932878448541828) (lf 8486511179185817124916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676901) (lf 9372063008604333998182) (lf 15906676901) (lf 15906676901)) (node (lf 3195211) (lf 7453367393773962166294) (lf 3195211) (lf 3195211)))) (node (node (node (lf 92368641532038) (lf 1116978478555529244) (lf 7969903263730184568880) (lf 92368641532038)) (node (lf 129205167038635) (lf 8486340035802906968104) (lf 129205167038635) (lf 129205167038635)) (node (lf 16040730831) (lf 1117018059967332406) (lf 16040730831) (lf 16040730831)) (node (lf 140203907735783) (lf 1130534359763107882) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10805715085) (lf 128652189450294) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607919) (lf 1144008871808253996) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571222) (lf 8265096220299510841420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800679) (lf 8191075019440519381000) (lf 8523800679) (lf 8523800679))) (node (node (lf 837756402512576650) (lf 1117021359777448042) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953542831) (lf 8633913994989921583156) (lf 12953542831) (lf 12953542831)) (node (lf 140202833862815) (lf 1144031961552732246) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162407) (lf 7453205258689818394636) (lf 3162407) (lf 3162407))) (node (node (lf 95119098552483) (lf 8855392004271011168284) (lf 95119098552483) (lf 95119098552483)) (node (lf 5436399685) (lf 9371999930721760002100) (lf 5436399685) (lf 5436399685)) (node (lf 16040911015) (lf 1103492968507588616) (lf 16040911015) (lf 16040911015)) (node (lf 3178845) (lf 6272613645666841002010) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 7674593222366639472676) (lf 1597573)) (node (lf 8412526040113757855876) (lf 9150638988642703196188) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 99740291233317385788735498) (lf 1144019866924613686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 1130494776001740822) (lf 1925227) (lf 1925227))) (node (node (lf 112710479126669) (lf 1116985075625295912) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 9371864816135868874792) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 9371900854828492554298) (lf 123709085556881) (lf 123709085556881)) (node (lf 1657386792661942320) (lf 1130525566220091472) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14295670931) (lf 1035940071326973963) (lf 14295670931) (lf 14295670931)) (node (lf 12550840499) (lf 8265105209906579554348) (lf 12550840499) (lf 12550840499)) (node (lf 123709622509781) (lf 9371954907919625748556) (lf 123709622509781) (lf 123709622509781)) (node (lf 2056429) (lf 8781397851398063046664) (lf 2056429) (lf 2056429))) (node (node (lf 10671579287) (lf 7527082315773431414812) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 8855355988668131672116) (lf 5033730115) (lf 5033730115)) (node (lf 123709957996704) (lf 1117019159478976602) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309873) (lf 7231844335302459260950) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 6494019617145101828134) (lf 4630814725)) (node (lf 22542605918217) (lf 9371720700947792756776) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 1053958868151468086) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 1130517866014703642) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81605370723245044590002182) (lf 954862086109429812) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 8486529186987256873000) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 8634031095177303195712) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 6124994647185017716744) (lf 811059) (lf 811059))) (node (node (lf 86871553228934) (lf 1035945568885194763) (lf 86871553228934) (lf 86871553228934)) (node (lf 8120623157) (lf 8486529189186280128556) (lf 8120623157) (lf 8120623157)) (node (lf 52232909905947) (lf 1035944469373599828) (lf 52232909905947) (lf 52232909905947)) (node (lf 3285391) (lf 7674728314962298044424) (lf 3285391) (lf 3285391))) (node (node (lf 123708011454621) (lf 1080949679992520732) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778691653) (lf 8634040095779488186420) (lf 6778691653) (lf 6778691653)) (node (lf 15772442787) (lf 9150639026026098540640) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 6494019608349008805910) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122439) (lf 3539327) (lf 7231916403891613597738) (lf 1122439)) (node (lf 792726454291169416) (lf 954855485616865320) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5436465223) (lf 131948912263222) (lf 5436465223) (lf 5436465223)) (node (lf 69826572574827) (lf 1130512369261789222) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 117656804573238) (lf 1187857) (lf 1187857)) (node (lf 62126769446957) (lf 837764092583657516) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610110882003) (lf 8855446067257749012544) (lf 122610110882003) (lf 122610110882003)) (node (lf 1859763) (lf 7674539163777948139528) (lf 1859763) (lf 1859763))) (node (node (lf 32437539397651) (lf 1144037459715145824) (lf 32437539397651) (lf 32437539397651)) (node (lf 991273) (lf 1026919677798301748) (lf 991273) (lf 991273)) (node (lf 53332690034775) (lf 9371981933915436531796) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326223) (lf 8781623031379431981064) (lf 3326223) (lf 3326223))) (node (node (lf 12013854883) (lf 8265060165114212745244) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 9371954894725486215220) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1130480481410842632) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 7969885235038023893014) (lf 3342667) (lf 3342667)))) (node (node (node (lf 221195) (lf 810740300963545128) (lf 7969885260326791331908) (lf 221195)) (node (lf 8633859947400709554314) (lf 7896071247040891846696) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 1117019159478976566) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485287) (lf 1130517867491098672) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11879456905) (lf 139647305891894) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607917) (lf 7822284272944942678060) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 8855392030659290234956) (lf 1777753) (lf 1777753)) (node (lf 7986798647) (lf 6493992579054663139336) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214830093) (lf 6641584557038233780252) (lf 2214830093) (lf 2214830093)) (node (lf 17114341535) (lf 7822284277342989189172) (lf 17114341535) (lf 17114341535)) (node (lf 1008928926440472734) (lf 9371972927815693402198) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3309863) (lf 7453232280287582666764) (lf 3309863) (lf 3309863))) (node (node (lf 125905692565667) (lf 1026906483659063324) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436399625) (lf 864793387331960886) (lf 5436399625) (lf 5436399625)) (node (lf 16175128805) (lf 1130525561388253192) (lf 16175128805) (lf 16175128805)) (node (lf 3490145) (lf 7453277323980437848090) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204363) (lf 3342703) (lf 7969759141945038684196) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 774711498508697640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129206509461699) (lf 1008918473160097846) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545428901930) (lf 1130512368188047382) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 112711552966797) (lf 963864887586111532) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 8634031081983163662376) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322190992) (lf 8634112156672061128762) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507192107185) (lf 5903588682303826657288) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295670917) (lf 1008922873824018516) (lf 14295670917) (lf 14295670917)) (node (lf 12550824083) (lf 1008900880974168108) (lf 12550824083) (lf 12550824083)) (node (lf 1117015867454570708) (lf 9150639015030982262860) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1720444884563640414) (lf 7674611221371986198536) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14966579351) (lf 8264952078723155656732) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 954862083089530932) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 1117024657037197402) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 7969714098252183502870) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 3473785) (lf 7969786164642314584102) (lf 13221568645)) (node (lf 3288670245) (lf 7822230227550390878248) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871693) (lf 117653784674358) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726117) (lf 1130496975696117792) (lf 15906726117) (lf 15906726117))) (node (node (lf 1433745) (lf 1035926879402246196) (lf 1433745) (lf 1433745)) (node (lf 1450159) (lf 9371999924124690235432) (lf 1450159) (lf 1450159)) (node (lf 119311307530437) (lf 963875879414054976) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056437) (lf 7305586267904576503816) (lf 2056437) (lf 2056437))) (node (node (lf 2214780937) (lf 1144031962425442390) (lf 2214780937) (lf 2214780937)) (node (lf 450601) (lf 9371981911925203976236) (lf 450601) (lf 450601)) (node (lf 794715) (lf 1144030862041104468) (lf 794715) (lf 794715)) (node (lf 3482023) (lf 7453376393276635529224) (lf 3482023) (lf 3482023))) (node (node (lf 1008911880453079196) (lf 8264979100320919928860) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 117111747289283) (lf 1008905279020679220) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848542244) (lf 9372063005305799114848) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227975) (lf 7674611229068567592982) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1122313) (lf 85770967105564) (lf 7674728333653995716650) (lf 1122313)) (node (lf 58827831877675) (lf 1026913080728535080) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1035951066443415606) (lf 6375989323) (lf 6375989323)) (node (lf 69826438324327) (lf 1130525563401519142) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5435957261) (lf 123154362794038) (lf 5435957261) (lf 5435957261)) (node (lf 91882494649641645491191848) (lf 963864884029079596) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 135804653084887) (lf 9371972915721065496640) (lf 135804653084887) (lf 135804653084887)) (node (lf 2007269) (lf 6125039683181291503624) (lf 2007269) (lf 2007269))) (node (node (lf 85232590831888008332066826) (lf 1080989263955099748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 172627285393450) (lf 1116991671687888948) (lf 172627285393450) (lf 172627285393450)) (node (lf 69825364451415) (lf 9150666041026793046100) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 6272568601973985820684) (lf 3162395) (lf 3162395))) (node (node (lf 1351717) (lf 8855355975473992138780) (lf 1351717) (lf 1351717)) (node (lf 127007486173379) (lf 9150611980239078457396) (lf 127007486173379) (lf 127007486173379)) (node (lf 13208400242012121219142) (lf 1103469878763061256) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391829) (lf 7969903249436533407766) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1269899) (lf 864783496492089384) (lf 7969930297422576746566) (lf 1269899)) (node (lf 1417261) (lf 8633941009990616088616) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1144042956669141046) (lf 1712209) (lf 1712209)) (node (lf 140203773485231) (lf 1130512371275055172) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14027202705) (lf 1035930175722176523) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607889) (lf 918828888023990316) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288983) (lf 8265105227498765598796) (lf 6510288983) (lf 6510288983)) (node (lf 16712130775) (lf 7674584199774221926408) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805813389) (lf 7822176177757792567324) (lf 10805813389) (lf 10805813389)) (node (lf 139650863153326) (lf 8412580087702768582708) (lf 139650863153326) (lf 139650863153326)) (node (lf 1144036915261587614) (lf 1026943867054456922) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3244331) (lf 7674755338759085572108) (lf 3244331) (lf 3244331))) (node (node (lf 125905692598437) (lf 1116978477548650524) (lf 125905692598437) (lf 125905692598437)) (node (lf 5973254153) (lf 1080966172666970166) (lf 5973254153) (lf 5973254153)) (node (lf 16175128745) (lf 1130494775330652172) (lf 16175128745) (lf 16175128745)) (node (lf 3424613) (lf 7453232291282698944544) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 286739) (lf 3408231) (lf 8781532972581023940640) (lf 286739)) (node (lf 125905692565637) (lf 8855446047466539712540) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061658411016) (lf 105559156588598) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16712081577) (lf 1130517865075179532) (lf 16712081577) (lf 16712081577))) (node (node (lf 42333143965709) (lf 1008898684568207400) (lf 7969930299621600002122) (lf 42333143965709)) (node (lf 1351106279510458404) (lf 918826689000734760) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7584096337) (lf 8265006138411358617658) (lf 7584096337) (lf 7584096337)) (node (lf 9372026984762365821102) (lf 1130522267014070342) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1466515) (lf 1035933474257109003) (lf 1466515) (lf 1466515)) (node (lf 8855301943827497287824) (lf 8265096202707324796972) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8120901717) (lf 1080976068271882316) (lf 8120901717) (lf 8120901717)) (node (lf 2039929) (lf 6494001586253917896712) (lf 2039929) (lf 2039929))) (node (node (lf 2080595991) (lf 7527046286976412385308) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 7822338320538517733428) (lf 1581121) (lf 1581121)) (node (lf 12986944728738332016672) (lf 1144037459110920282) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440941) (lf 6272586621870053474326) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3482023) (lf 7674728330355460833316) (lf 1597603)) (node (lf 8486285992611741450374) (lf 774711500924616744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053955576127045770) (lf 1117004865827602486) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 130307900334283) (lf 1130491477735243802) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 7527046286980775231620) (lf 1116987274648551468) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062944631225090188) (lf 1035920280117788712) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5839167571) (lf 918839883140268096) (lf 5839167571) (lf 5839167571)) (node (lf 16175177905) (lf 7305541231908302716936) (lf 16175177905) (lf 16175177905))) (node (node (lf 116560313417860) (lf 1117009264881107028) (lf 116560313417860) (lf 116560313417860)) (node (lf 134152566751396) (lf 1116987273641672748) (lf 134152566751396) (lf 134152566751396)) (node (lf 136354476007636) (lf 8486466160781729382484) (lf 136354476007636) (lf 136354476007636)) (node (lf 17114783967) (lf 7453277314084833198088) (lf 17114783967) (lf 17114783967))) (node (node (lf 6510092321) (lf 918820090991263772) (lf 6510092321) (lf 6510092321)) (node (lf 14161633475) (lf 8855392017465150701620) (lf 14161633475) (lf 14161633475)) (node (lf 15772459235) (lf 9150612004428334268512) (lf 15772459235) (lf 15772459235)) (node (lf 3391803) (lf 7453223278585886048278) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1613957) (lf 3416479) (lf 7969876236634862157862) (lf 1613957)) (node (lf 11342766245) (lf 8633886966795087544360) (lf 11342766245) (lf 11342766245)) (node (lf 1062963875027697860) (lf 1080981565829988406) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177901) (lf 1130534359092019232) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302663) (lf 1116991672695062580) (lf 1302663) (lf 1302663)) (node (lf 1433767) (lf 7896017206044386557996) (lf 1433767) (lf 1433767)) (node (lf 1761367) (lf 1035933474257322048) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 8781325793804024987656) (lf 2023651) (lf 2023651))) (node (node (lf 270345) (lf 136348770959450) (lf 270345) (lf 270345)) (node (lf 8120705077) (lf 837768490630168628) (lf 8120705077) (lf 8120705077)) (node (lf 794701) (lf 9150593983432754987092) (lf 794701) (lf 794701)) (node (lf 3244301) (lf 7674755336560062316552) (lf 3244301) (lf 3244301))) (node (node (lf 2885984291) (lf 7822284264148849655836) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 1116991671688183860) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789637) (lf 9150639029324633423974) (lf 15369789637) (lf 15369789637)) (node (lf 3457353) (lf 7969786155846221561878) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79174032212100) (lf 85771235835932) (lf 7674728336952530599984) (lf 79174032212100)) (node (lf 90068884532267569981440010) (lf 1144006672784998440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 1035953265466703926) (lf 14027448523) (lf 14027448523)) (node (lf 140203907735787) (lf 1130517867088445482) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5436088337) (lf 126450682740747) (lf 5436088337) (lf 5436088337)) (node (lf 132503030849709) (lf 1053936877918666796) (lf 132503030849709) (lf 132503030849709)) (node (lf 122609976533143) (lf 9150666030031676768320) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 7453205256490795139080) (lf 8121147495) (lf 8121147495))) (node (node (lf 711654513434574986) (lf 1117019159478976523) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12550824091) (lf 8264979113515059462196) (lf 12550824091) (lf 12550824091)) (node (lf 140202833862871) (lf 1053959967663145046) (lf 140202833862871) (lf 140202833862871)) (node (lf 3227941) (lf 7969669056758351577100) (lf 3227941) (lf 3227941))) (node (node (lf 55528894341157) (lf 8412670146501176623132) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035945575395639430) (lf 9371981916323250487348) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15504007367) (lf 1130500272620437512) (lf 15504007367) (lf 15504007367)) (node (lf 3424599) (lf 8191327228716233981974) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 6494001601647080685604) (lf 1138821)) (node (lf 8412490009117514285188) (lf 8634112140179386712092) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99739700883462732043010058) (lf 1053947873035026486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136354878750888) (lf 1103469879702585366) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 80999653353768227677749252) (lf 1053934680841994280) (lf 8191327260602071187536) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 8633995053186144632872) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595533) (lf 8265096210403906191418) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856716849) (lf 1130522267282505802) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 954875280248963148) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 9150539918246993887276) (lf 3959857203) (lf 3959857203)) (node (lf 794713) (lf 8634085144969901506636) (lf 794713) (lf 794713)) (node (lf 2089211) (lf 7674593206973476683784) (lf 2089211) (lf 2089211))) (node (node (lf 10805829783) (lf 810733698457960476) (lf 10805829783) (lf 10805829783)) (node (lf 12953452704) (lf 8412634130898297126964) (lf 12953452704) (lf 12953452704)) (node (lf 123709622460577) (lf 1117018059967332442) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211569) (lf 8191048005539336503318) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483101701) (lf 3424627) (lf 8191246171619522560036) (lf 2483101701)) (node (lf 1384489) (lf 8633850937998068514856) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 1008922871206674486) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411765419) (lf 1130512368456482842) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 647175) (lf 98965106638900) (lf 647175) (lf 647175)) (node (lf 3288719399) (lf 1144006672785293352) (lf 3288719399) (lf 3288719399)) (node (lf 14295916739) (lf 8265096213702441074752) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 5682272789415183171592) (lf 974947) (lf 974947))) (node (node (lf 5838725143) (lf 1008923973604081750) (lf 5838725143) (lf 5838725143)) (node (lf 4362526773) (lf 8634085127377715462188) (lf 4362526773) (lf 4362526773)) (node (lf 6107586635) (lf 9371909876321398472788) (lf 6107586635) (lf 6107586635)) (node (lf 3195139) (lf 8781442887394336833544) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454623) (lf 1008892084880850972) (lf 123708011454623) (lf 123708011454623)) (node (lf 6778560579) (lf 8265105214304626065460) (lf 6778560579) (lf 6778560579)) (node (lf 15504007363) (lf 9150621011627589025888) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 7453232285785140805654) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3441023) (lf 7969903258232626429990) (lf 188423)) (node (lf 11879653541) (lf 837761893560401960) (lf 11879653541) (lf 11879653541)) (node (lf 1062963875027648652) (lf 125351037190198) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8855504637150434525356) (lf 1130534359360454692) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1695903) (lf 112159514787894) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 8633886968994110799916) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 1144019866924826688) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 7231817306008113594376) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 1035951066443415563) (lf 1269787) (lf 1269787)) (node (lf 532521) (lf 963869282075590708) (lf 532521) (lf 532521)) (node (lf 630813) (lf 9371972926716181774420) (lf 630813) (lf 630813)) (node (lf 3244303) (lf 8191291192222633558024) (lf 3244303) (lf 3244303))) (node (node (lf 12013838499) (lf 7822338307344378200092) (lf 12013838499) (lf 12013838499)) (node (lf 1026937276495052932) (lf 8634085131775761973300) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369543845) (lf 9150666053121420951658) (lf 15369543845) (lf 15369543845)) (node (lf 3244363) (lf 7674728322658879438870) (lf 3244363) (lf 3244363)))) (node (node (node (lf 92368641532036) (lf 1116978478823964700) (lf 7969930285327948841008) (lf 92368641532036)) (node (lf 129205167055019) (lf 8855274917277769089064) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 1144039658134208566) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058031) (lf 1130511270421233712) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 11879456909) (lf 131950455947318) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766697) (lf 837764094731173932) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076770979996205891734) (lf 8412670172889455689804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800663) (lf 8781370829800298774536) (lf 8523800663) (lf 8523800663))) (node (node (lf 1286173) (lf 1144042957273284714) (lf 1286173) (lf 1286173)) (node (lf 12953542815) (lf 8855274923874838855732) (lf 12953542815) (lf 12953542815)) (node (lf 140202699579599) (lf 8412724221582542372950) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211559) (lf 7453223273088327909388) (lf 3211559) (lf 3211559))) (node (node (lf 99517145063587) (lf 9150539909450900865052) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973270597) (lf 9150666023434607001652) (lf 5973270597) (lf 5973270597)) (node (lf 16577781959) (lf 1130514566271811592) (lf 16577781959) (lf 16577781959)) (node (lf 3277151) (lf 7453205266386399789082) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 7969741127546529169444) (lf 1204359)) (node (lf 1368103) (lf 9371999917527620468764) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 954875276826345526) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030076604459) (lf 1130496975025029142) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552868493) (lf 1116985075893731368) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125925) (lf 954855486019764264) (lf 130303739125925) (lf 130303739125925)) (node (lf 132505178579089) (lf 1008908577555562554) (lf 132505178579089) (lf 132505178579089)) (node (lf 202317723467824) (lf 1130534362313244752) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 12147990661) (lf 1117004866834595916) (lf 12147990661) (lf 12147990661)) (node (lf 12148170915) (lf 8412679162496524402732) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043093) (lf 8486529206778466173004) (lf 136903762043093) (lf 136903762043093)) (node (lf 2007277) (lf 6494019600652427411464) (lf 2007277) (lf 2007277))) (node (node (lf 1302683) (lf 7822230220953321111580) (lf 1302683) (lf 1302683)) (node (lf 5033746499) (lf 9150503893848021368884) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976446263456) (lf 1080992560946430042) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326257) (lf 7305631311597431685142) (lf 3326257) (lf 3326257)))) (node (node (node (lf 9463472261) (lf 3408249) (lf 7453250308979743342630) (lf 9463472261)) (node (lf 3288670247) (lf 810740295527727144) (lf 3288670247) (lf 3288670247)) (node (lf 130306155323595) (lf 1080980466318344246) (lf 130306155323595) (lf 130306155323595)) (node (lf 9224435015574619766954) (lf 1130525562596212762) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1187979) (lf 963869285364187188) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 8855473075661373751336) (lf 7449468967) (lf 7449468967)) (node (lf 963886882651390098) (lf 8855392024062220468288) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 679987) (lf 6272568599774962565128) (lf 679987) (lf 679987))) (node (node (lf 963857191810515078) (lf 1080981567373705302) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362526761) (lf 8634103141776224976940) (lf 4362526761) (lf 4362526761)) (node (lf 52232909840411) (lf 1053958868151517268) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 7969876220142187741192) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454609) (lf 1116978477548355612) (lf 123708011454609) (lf 123708011454609)) (node (lf 6778560517) (lf 8855401024664405458996) (lf 6778560517) (lf 6778560517)) (node (lf 8634112179769926238370) (lf 9371999954911015813216) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342661) (lf 7231889371298733047830) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237127) (lf 9060139019) (lf 7453277332776530870314) (lf 1237127)) (node (lf 1400875) (lf 963862685005824040) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 136347495645238) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929839) (lf 1130514568285077542) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1140957193) (lf 117657073008694) (lf 1140957193) (lf 1140957193)) (node (lf 62125695672337) (lf 864785690750533676) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748167) (lf 9150593972437638709312) (lf 119311441748167) (lf 119311441748167)) (node (lf 1728691) (lf 7969687068957837836296) (lf 1728691) (lf 1728691))) (node (node (lf 50031738724379) (lf 1035953267681312868) (lf 50031738724379) (lf 50031738724379)) (node (lf 11511308769138041061416) (lf 1035926877187260468) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 69825498701915) (lf 8855491114249139077204) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 8781650052977196253192) (lf 3227927) (lf 3227927))) (node (node (lf 15235080355) (lf 8412634117704157593628) (lf 15235080355) (lf 15235080355)) (node (lf 6912925767) (lf 8486529193584326639668) (lf 6912925767) (lf 6912925767)) (node (lf 61029808365607) (lf 1103464381204840456) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375437) (lf 8191246163922941165590) (lf 3375437) (lf 3375437)))) (node (node (node (lf 352267) (lf 810740301231980584) (lf 7969930296323065118788) (lf 352267)) (node (lf 8633913991695816810634) (lf 864783493472190504) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040714439) (lf 1144040757645852726) (lf 16040714439) (lf 16040714439)) (node (lf 131407411994831) (lf 1130522265537675312) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14026940553) (lf 864793392096739386) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833297) (lf 864785692495446060) (lf 132503030833297) (lf 132503030833297)) (node (lf 5973401685) (lf 9150539935839179931724) (lf 5973401685) (lf 5973401685)) (node (lf 7986667575) (lf 7231862342004387381256) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805813403) (lf 756690502929416220) (lf 10805813403) (lf 10805813403)) (node (lf 17114292399) (lf 7896071253637961613364) (lf 17114292399) (lf 17114292399)) (node (lf 1144037465621446814) (lf 8634112172065223917654) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3326247) (lf 7969759128750899150860) (lf 3326247) (lf 3326247))) (node (node (lf 125906229436579) (lf 1035913683048022044) (lf 125906229436579) (lf 125906229436579)) (node (lf 5973270537) (lf 918836583665713206) (lf 5973270537) (lf 5973270537)) (node (lf 16711999717) (lf 1130534357481406472) (lf 16711999717) (lf 16711999717)) (node (lf 3514795) (lf 8191246166121964421146) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 7453277329477995986980) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 6862963506918730334248) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 927853687049044106) (lf 1026932871938015286) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1630361895557480490) (lf 1130514567211335702) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6346382602072256233604) (lf 94564040146951) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739076749) (lf 8855392010868080934952) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080978823360118928) (lf 8855473085556978401338) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16175194321) (lf 6051162634893771505672) (lf 16175194321) (lf 16175194321))) (node (node (lf 98966516678788) (lf 1008922874092453972) (lf 98966516678788) (lf 98966516678788)) (node (lf 837768498751226002) (lf 1026915279752085548) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123159866687700) (lf 9150666036628746534988) (lf 123159866687700) (lf 123159866687700)) (node (lf 210015244697710) (lf 7969759126551875895304) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1826975) (lf 8486313007608072929308) (lf 1826975) (lf 1826975)) (node (lf 15235326147) (lf 8265096207105371308084) (lf 15235326147) (lf 15235326147)) (node (lf 7181475939) (lf 1144050653250650202) (lf 7181475939) (lf 7181475939)) (node (lf 3522869) (lf 8191075027137100775446) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1155205) (lf 3506553) (lf 8191147093527231856678) (lf 1155205)) (node (lf 26940786647049) (lf 7896017203845363302440) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323589) (lf 1008923970718318646) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726093) (lf 1130500274231050272) (lf 15906726093) (lf 15906726093))) (node (node (lf 1695889) (lf 1035926877187244043) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 9372026945722454507560) (lf 16040468655) (lf 16040468655)) (node (lf 14564368595) (lf 8265105220901695832128) (lf 14564368595) (lf 14564368595)) (node (lf 2007267) (lf 7453160220494521352200) (lf 2007267) (lf 2007267))) (node (node (lf 270359) (lf 123154362794074) (lf 270359) (lf 270359)) (node (lf 8120623145) (lf 9150638997438796218412) (lf 8120623145) (lf 8120623145)) (node (lf 745557) (lf 8412724220483030745172) (lf 745557) (lf 745557)) (node (lf 3514795) (lf 7674737322161552801800) (lf 3514795) (lf 3514795))) (node (node (lf 1008911880453079184) (lf 8633913981795782049820) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125907840311491) (lf 1026919677798596660) (lf 125907840311491) (lf 125907840311491)) (node (lf 1603336999258325028) (lf 8634112179761805312100) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260743) (lf 7969759134248457289750) (lf 3260743) (lf 3260743)))) (node (node (node (lf 139273) (lf 85771235541020) (lf 7674737340853250474026) (lf 139273)) (node (lf 58827831894059) (lf 1035920280117493800) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 1053965465221333046) (lf 7449731147) (lf 7449731147)) (node (lf 69826438324303) (lf 1130534359494672422) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 2214731785) (lf 123154631229494) (lf 2214731785) (lf 2214731785)) (node (lf 91882494582086001678942224) (lf 94564040228908) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 8634112159970596012096) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007253) (lf 6272613635771236352008) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897410068490) (lf 1117018060974129252) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 172627285393434) (lf 1144013269854765108) (lf 172627285393434) (lf 172627285393434)) (node (lf 69825364451359) (lf 9372026969911710318676) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195163) (lf 6493929530858903093260) (lf 3195163) (lf 3195163))) (node (node (lf 55528357404707) (lf 9150503880653881835548) (lf 55528357404707) (lf 55528357404707)) (node (lf 127008023044291) (lf 9371972909123995729972) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219110) (lf 1130491476527284232) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473749) (lf 8191264178321450680342) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1400971) (lf 918826692020633640) (lf 8191291226307494019142) (lf 1400971)) (node (lf 26941055131685) (lf 8855301938875533361192) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965263) (lf 1117024657037197366) (lf 7583965263) (lf 7583965263)) (node (lf 140203773452495) (lf 1130517868833275972) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7674638256168252833928) (lf 918839886160166976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7084346957107568115856) (lf 8633995055385167888428) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 8120901719) (lf 1008918473160212556) (lf 8120901719) (lf 8120901719)) (node (lf 17114783975) (lf 7969732104954111623176) (lf 17114783975) (lf 17114783975))) (node (node (lf 87971467575436) (lf 756690505345335324) (lf 87971467575436) (lf 87971467575436)) (node (lf 139650863153310) (lf 8486367063997741006900) (lf 139650863153310) (lf 139650863153310)) (node (lf 1843297) (lf 1035951066443415642) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 7969903243938975268876) (lf 3309867) (lf 3309867))) (node (node (lf 99517145063557) (lf 1144000075715526684) (lf 99517145063557) (lf 99517145063557)) (node (lf 5973352457) (lf 1144016568389681206) (lf 5973352457) (lf 5973352457)) (node (lf 16711999657) (lf 1130496974353940492) (lf 16711999657) (lf 16711999657)) (node (lf 3457381) (lf 7453250305681208459296) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 548899) (lf 3424615) (lf 7674737335355692335136) (lf 548899)) (node (lf 125906229436549) (lf 9150593952646429409308) (lf 125906229436549) (lf 125906229436549)) (node (lf 1663051) (lf 1008911876090232886) (lf 1663051) (lf 1663051)) (node (lf 136355549855972) (lf 1130525561656688652) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 24740957888517) (lf 1026913083077722152) (lf 8191291228506517274698) (lf 24740957888517)) (node (lf 1351106279510458380) (lf 8265060171711282511912) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7583965201) (lf 8633941019886220738618) (lf 7583965201) (lf 7583965201)) (node (lf 9372026984762097385646) (lf 1130525565549002822) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1728659) (lf 1053947874981527616) (lf 1728659) (lf 1728659)) (node (lf 8855301943827363070096) (lf 8412670155297269645356) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 729173) (lf 1117004865827717196) (lf 729173) (lf 729173)) (node (lf 206716307161176) (lf 7231871349203642138632) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375596059) (lf 7895981168451274506268) (lf 6375596059) (lf 6375596059)) (node (lf 4362477601) (lf 7896125296833490157620) (lf 4362477601) (lf 4362477601)) (node (lf 123710025179345) (lf 1035953265466703962) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457325) (lf 7305604289999667413014) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 7969876235535350530084) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 8264916056523206393896) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1679437) (lf 1144026463994478646) (lf 1679437) (lf 1679437)) (node (lf 130307900334251) (lf 1130494776270176282) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 139275) (lf 1116987274916986924) (lf 139275) (lf 139275)) (node (lf 1062946280693858444) (lf 1053934678895706152) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6107603027) (lf 8265060184905422045248) (lf 6107603027) (lf 6107603027)) (node (lf 132507057660081) (lf 7453115184498247565320) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3691175955) (lf 117656804606038) (lf 3691175955) (lf 3691175955)) (node (lf 3691405351) (lf 1144008871808548908) (lf 3691405351) (lf 3691405351)) (node (lf 6376087635) (lf 8634040113371674230868) (lf 6376087635) (lf 6376087635)) (node (lf 17114718431) (lf 7674638242969750470664) (lf 17114718431) (lf 17114718431))) (node (node (lf 87046201075363972919820304) (lf 954848888547098652) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 9150539922645040398388) (lf 15235375299) (lf 15235375299)) (node (lf 15369789635) (lf 9371972933313251541088) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 8191093041535610290198) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3359103) (lf 7674737338654227218470) (lf 13221798021)) (node (lf 11879653543) (lf 8855247895680004816936) (lf 11879653543) (lf 11879653543)) (node (lf 936861435992506508) (lf 1117010363385823286) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906676941) (lf 1130494776941264932) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 1116991672963498036) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 810742496966901804) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 1053947873035239488) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023635) (lf 5903651732698609958920) (lf 2023635) (lf 2023635))) (node (node (lf 729121) (lf 139647037456474) (lf 729121) (lf 729121)) (node (lf 434217) (lf 864790088797044788) (lf 434217) (lf 434217)) (node (lf 794653) (lf 9371954912317672259668) (lf 794653) (lf 794653)) (node (lf 3293453) (lf 7969903241739952013320) (lf 3293453) (lf 3293453))) (node (node (lf 2886000675) (lf 864776896402423836) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839618) (lf 1144013269855060020) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15369789605) (lf 9371999958209550696550) (lf 15369789605) (lf 15369789605)) (node (lf 3490121) (lf 8781442895090918227990) (lf 3490121) (lf 3490121)))) (node (node (node (lf 756683911430455428) (lf 1008892087766876188) (lf 7969876242132420296752) (lf 756683911430455428)) (node (lf 102816082665643) (lf 837761895707918376) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027448519) (lf 1053967664244621366) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090831) (lf 1130522265135022122) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219409) (lf 128651921014838) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783081) (lf 1080958476085542956) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798002144061571270) (lf 7896161338824648720460) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 7674566185375712411656) (lf 8121147479) (lf 8121147479))) (node (node (lf 837756402579759242) (lf 1144040758250029158) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 12550758555) (lf 8412553066105004310580) (lf 12550758555) (lf 12550758555)) (node (lf 123710025162911) (lf 1080981565830021206) (lf 123710025162911) (lf 123710025162911)) (node (lf 3260709) (lf 6272586616372495335436) (lf 3260709) (lf 3260709))) (node (node (lf 88253503491431971867082756) (lf 8486457122796149047324) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575865442438) (lf 8855491096656953032756) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577847527) (lf 1130511267736879112) (lf 16577847527) (lf 16577847527)) (node (lf 3490135) (lf 8781650060673777647638) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 7231871364596804927524) (lf 1204357)) (node (lf 8412526037914533249156) (lf 9150620974244193681436) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99740291179273090748661770) (lf 1080969471201902646) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549855912) (lf 1130491477466808342) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 81000833945388945089052676) (lf 1053934681110429736) (lf 8781623070961850581072) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 8855355982071061905448) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353743) (lf 8855392020763685584954) (lf 132506252353743) (lf 132506252353743)) (node (lf 202317723713616) (lf 1130525565817438282) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 12147990675) (lf 112159246467148) (lf 12147990675) (lf 12147990675)) (node (lf 3557187619) (lf 9371900847131911159852) (lf 3557187619) (lf 3557187619)) (node (lf 8120967257) (lf 8855446073854818779212) (lf 8120967257) (lf 8120967257)) (node (lf 2056427) (lf 7969741112153366380552) (lf 2056427) (lf 2056427))) (node (node (lf 1319071) (lf 6862999529118679597084) (lf 1319071) (lf 1319071)) (node (lf 1597507) (lf 8486421107193269551156) (lf 1597507) (lf 1597507)) (node (lf 123709958062288) (lf 1144039658134208602) (lf 123709958062288) (lf 123709958062288)) (node (lf 3244337) (lf 6051252714582900473878) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3506547) (lf 7969930278730879074340) (lf 2483134469)) (node (lf 26940786663461) (lf 8855211866882985787432) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 1026937269984591926) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234498250) (lf 1103492969715548186) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 647199) (lf 98965375074356) (lf 647199) (lf 647199)) (node (lf 7449485359) (lf 8855446054063609479208) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 8412670166292385923136) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 5903633718300100444168) (lf 974899) (lf 974899))) (node (node (lf 5838921751) (lf 1026938371845161046) (lf 5838921751) (lf 5838921751)) (node (lf 3691421737) (lf 8855446056262632734764) (lf 3691421737) (lf 3691421737)) (node (lf 6107521051) (lf 1008922871206723668) (lf 6107521051) (lf 6107521051)) (node (lf 3219847) (lf 7305793433487435923464) (lf 3219847) (lf 3219847))) (node (node (lf 106113677893777) (lf 1026906483658768412) (lf 106113677893777) (lf 106113677893777)) (node (lf 5704884293) (lf 8412679166894570913844) (lf 5704884293) (lf 5704884293)) (node (lf 15504007331) (lf 9371981940512506298464) (lf 15504007331) (lf 15504007331)) (node (lf 3473729) (lf 7674593214670058078230) (lf 3473729) (lf 3473729)))) (node (node (node (lf 319495) (lf 3473791) (lf 7969930279830390702118) (lf 319495)) (node (lf 11342749833) (lf 864783491727278120) (lf 11342749833) (lf 11342749833)) (node (lf 1695823) (lf 126450683035702) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 1130496976098770982) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 116557292929078) (lf 1695919) (lf 1695919)) (node (lf 26941055115281) (lf 8855247897879028072492) (lf 26941055115281) (lf 26941055115281)) (node (lf 103367511405016791359471638) (lf 8412724209487914467392) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 7305604282303086018568) (lf 2056371) (lf 2056371))) (node (node (lf 32437673631771) (lf 1117015861950873696) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120705065) (lf 98962086740020) (lf 8120705065) (lf 8120705065)) (node (lf 12839366270349736509468) (lf 8634112170965712289876) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3260687) (lf 8781587002582412951560) (lf 3260687) (lf 3260687))) (node (node (lf 15235063971) (lf 7896125283639350624284) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 8855446060660679245876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497435301) (lf 9372063010803357253738) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260747) (lf 7969876227838769135638) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1138699) (lf 774711497837576199) (lf 8781650074967428808752) (lf 1138699)) (node (lf 129205167022243) (lf 9371783751342576058408) (lf 129205167022243) (lf 129205167022243)) (node (lf 14966972619) (lf 1053968763756265526) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735759) (lf 1130512369932877872) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14026940557) (lf 136348502523958) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833321) (lf 8412553061706957799468) (lf 132503030833321) (lf 132503030833321)) (node (lf 9076798002144061472918) (lf 8486457149184428113996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8523800631) (lf 6125057697579801018376) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236557) (lf 1117024658043895920) (lf 18143888236557) (lf 18143888236557)) (node (lf 17114341563) (lf 9150422829054728552500) (lf 17114341563) (lf 17114341563)) (node (lf 140202699579551) (lf 8634085150467459645526) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227943) (lf 7674584201973245181964) (lf 3227943) (lf 3227943))) (node (node (lf 125905424130211) (lf 963856088204754972) (lf 125905424130211) (lf 125905424130211)) (node (lf 4765294601) (lf 9372026952319524274228) (lf 4765294601) (lf 4765294601)) (node (lf 15503777959) (lf 1130517864806744072) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 7453232287984164061210) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 8781397866791225835556) (lf 1335431)) (node (lf 56628540153895) (lf 9372062967922403770396) (lf 56628540153895) (lf 56628540153895)) (node (lf 129206509478091) (lf 963882476215304246) (lf 129206509478091) (lf 129206509478091)) (node (lf 1630363545429098570) (lf 1130500273559961622) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112710479093893) (lf 94567060127788) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390243469) (lf 8265096200508301541416) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 1035930175722438714) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194349) (lf 1130534363252768862) (lf 16175194349) (lf 16175194349))) (node (node (lf 14295474309) (lf 1144026464598868044) (lf 14295474309) (lf 14295474309)) (node (lf 12148170899) (lf 8486466138791496826924) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930391) (lf 9150611993433217990732) (lf 136904298930391) (lf 136904298930391)) (node (lf 16779215084) (lf 7231889363602151653384) (lf 16779215084) (lf 16779215084))) (node (node (lf 14966579355) (lf 7896017197248293535772) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 9371864822732938641460) (lf 13356277955) (lf 13356277955)) (node (lf 123709555343520) (lf 1117021358502264922) (lf 123709555343520) (lf 123709555343520)) (node (lf 3391797) (lf 7453205264187376533526) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1122437) (lf 3424633) (lf 7231916401692590342182) (lf 1122437)) (node (lf 26940786663433) (lf 7084360464600666636328) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 1117009263874179126) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444022773874507946) (lf 1130534358689366042) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1187975) (lf 963869285632622644) (lf 1187975) (lf 1187975)) (node (lf 11879702699) (lf 8855491090059883266088) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 1666396739890462770) (lf 6493929528659879837704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117657878806662) (lf 1117010364392734806) (lf 117657878806662) (lf 117657878806662)) (node (lf 532535) (lf 9150611975841031946284) (lf 532535) (lf 532535)) (node (lf 50033349713947) (lf 1080980466318393428) (lf 50033349713947) (lf 50033349713947)) (node (lf 3350935) (lf 8191237149027105013768) (lf 3350935) (lf 3350935))) (node (node (lf 864779649745649808) (lf 1144000075715231772) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042086981) (lf 9150548929844295155764) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 9150666047623862812768) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 7305676347593705472022) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368199) (lf 9328869383) (lf 7969786166841337839658) (lf 1368199)) (node (lf 32438747504683) (lf 92365016973352) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 139646433181750) (lf 7449747535) (lf 7449747535)) (node (lf 69826572574823) (lf 1130517866820010022) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731789) (lf 9060433974) (lf 2214731789) (lf 2214731789)) (node (lf 62125695639569) (lf 918828887084285996) (lf 62125695639569) (lf 62125695639569)) (node (lf 119311441748119) (lf 9371954901322555981888) (lf 119311441748119) (lf 119311441748119)) (node (lf 9224480056518695862450) (lf 8781343808202534502408) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738740763) (lf 1035953265466703883) (lf 50031738740763) (lf 50031738740763)) (node (lf 1531963) (lf 1053941275965177908) (lf 1531963) (lf 1531963)) (node (lf 53332690001999) (lf 9150639019429028773972) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277079) (lf 5903633720499123699724) (lf 3277079) (lf 3277079))) (node (node (lf 12013887651) (lf 8486421093999130017820) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 8634103146174271488052) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 65428391780391) (lf 1130485978969063432) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342673) (lf 8781541974282720559126) (lf 3342673) (lf 3342673)))) (node (node (node (lf 614411) (lf 92368036872232) (lf 8781623064364780814404) (lf 614411)) (node (lf 8633913990596238000266) (lf 8265006128515753967656) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040845519) (lf 1080992560946430006) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994799) (lf 1130525564072607792) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 11879587985) (lf 102263910252602) (lf 11879587985) (lf 11879587985)) (node (lf 106114751733905) (lf 8265006130714777223212) (lf 106114751733905) (lf 106114751733905)) (node (lf 5973401685) (lf 9371900864724097204300) (lf 5973401685) (lf 5973401685)) (node (lf 17114800375) (lf 7305649318299359805448) (lf 17114800375) (lf 17114800375))) (node (node (lf 88521223397517) (lf 7084306414808068325404) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114292383) (lf 864790090541957172) (lf 17114292383) (lf 17114292383)) (node (lf 1144037465621381278) (lf 9371981935014948159574) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3162411) (lf 7453277316283856453644) (lf 3162411) (lf 3162411))) (node (node (lf 99517413531813) (lf 1053928081825939484) (lf 99517413531813) (lf 99517413531813)) (node (lf 5973352517) (lf 1008908577555300406) (lf 5973352517) (lf 5973352517)) (node (lf 15504023721) (lf 1130485979237498892) (lf 15504023721) (lf 15504023721)) (node (lf 3375461) (lf 8191327230915257237530) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597579) (lf 3408241) (lf 7674638258362913259556) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 7527046293573482151976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8634004080183119200394) (lf 1035940071326974006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407546245347) (lf 1130517865746268182) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 7526974222789667537028) (lf 94567060422700) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 792728653582860428) (lf 9371900844932887904296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670224) (lf 9371981919621785370682) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16175194289) (lf 6272523563778688778248) (lf 16175194289) (lf 16175194289))) (node (node (lf 116558702723204) (lf 1035944471588290644) (lf 116558702723204) (lf 116558702723204)) (node (lf 1482805) (lf 1035922479141044268) (lf 1482805) (lf 1482805)) (node (lf 1117015867454570708) (lf 9372062994310682837068) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 210015244697694) (lf 8781415865796572561416) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 1318945) (lf 8633886960198017777692) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8412670159695316156468) (lf 13624729795) (lf 13624729795)) (node (lf 6778806339) (lf 8486529217773582450784) (lf 6778806339) (lf 6778806339)) (node (lf 3227961) (lf 8781370837496880168982) (lf 3227961) (lf 3227961)))) (node (node (node (lf 11074117765) (lf 3539321) (lf 8781442903887011250214) (lf 11074117765)) (node (lf 2751766537) (lf 810740297943646248) (lf 2751766537) (lf 2751766537)) (node (lf 114912724033677) (lf 1026938369496236086) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 1130514567882424352) (lf 15906726061) (lf 15906726061))) (node (node (lf 1302667) (lf 1053941277911760948) (lf 1302667) (lf 1302667)) (node (lf 11745452199) (lf 9372062974519473537064) (lf 11745452199) (lf 11745452199)) (node (lf 14295916741) (lf 8634040102376557953088) (lf 14295916741) (lf 14295916741)) (node (lf 2007251) (lf 7674521149379438624776) (lf 2007251) (lf 2007251))) (node (node (lf 188425) (lf 123154631229530) (lf 188425) (lf 188425)) (node (lf 991287) (lf 9371999926323713490988) (lf 991287) (lf 991287)) (node (lf 745549) (lf 8486511196778003169364) (lf 745549) (lf 745549)) (node (lf 3383707) (lf 7969885227341442498568) (lf 3383707) (lf 3383707))) (node (node (lf 1008911880453062800) (lf 8855274910680699322396) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 125908377182403) (lf 1035926877187555380) (lf 125908377182403) (lf 125908377182403)) (node (lf 1603336999258325028) (lf 9371981942711529554020) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 7231916392896497319958) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2751602697) (lf 837755301926486044) (lf 7969930282029413957674) (lf 2751602697)) (node (lf 58827831861283) (lf 1053934678895411240) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 1080987063388209206) (lf 6375989319) (lf 6375989319)) (node (lf 69826438291503) (lf 1130500274902138922) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3288473609) (lf 125353386082358) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491159056) (lf 1008900880973873196) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804250415303) (lf 9150620994035402981440) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007221) (lf 6493974564656153624584) (lf 2007221) (lf 2007221))) (node (node (lf 102815008792731) (lf 1053968763756265483) (lf 102815008792731) (lf 102815008792731)) (node (lf 172627285327898) (lf 7084387492795500675124) (lf 172627285327898) (lf 172627285327898)) (node (lf 69825364418639) (lf 9372062998708729348180) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 7231799293808627335180) (lf 3277083) (lf 3277083))) (node (node (lf 29140078370853) (lf 9371864809538799108124) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023109831) (lf 8634112153373526245428) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400238163494748198) (lf 1130493675550572552) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3490133) (lf 7969930271034297679894) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1663115) (lf 918826692289069096) (lf 8781587036667273412678) (lf 1663115)) (node (lf 26941055131661) (lf 9150449844055423057960) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 1144046255204073526) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452463) (lf 1130534361507938372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1812127763) (lf 954868683179196480) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320616) (lf 9150503889449974857772) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 729175) (lf 1026932871938129996) (lf 729175) (lf 729175)) (node (lf 17114783959) (lf 8191093033839028895752) (lf 17114783959) (lf 17114783959))) (node (node (lf 1302559) (lf 8264898035527627112476) (lf 1302559) (lf 1302559)) (node (lf 1144019870952046750) (lf 8633941016587685855284) (lf 1144019870952046750) (lf 1144019870952046750)) (node (lf 6510338129) (lf 1053965465221333082) (lf 6510338129) (lf 6510338129)) (node (lf 3326251) (lf 8781559983183671934988) (lf 3326251) (lf 3326251))) (node (node (lf 125906229469349) (lf 8412724189696705167388) (lf 125906229469349) (lf 125906229469349)) (node (lf 1477229061658427460) (lf 918839882200645686) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16712081637) (lf 1130500272888872972) (lf 16712081637) (lf 16712081637)) (node (lf 3506533) (lf 7453277327278972731424) (lf 3506533) (lf 3506533)))))))
set_option maxRecDepth 524288 in
private def p33976 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x453e03a9153070a453c4c382130e221c348ac8382a2c3036406f8e091bea457e01a8064a2b344f438780c1019e0aa416282bb1cfe397473c8e37009e1e4429a873301b24564748515d886e10828acc4211d2a10dc704514fa2a6453c74b8e23009a261c109870d070a456405d80c1019e0aa415d82c11cf239ac03a915b834e1ccc72290b71d2945664c391578e2245563868382a1b701fc86d514f9c4601344c387110e1a44f48a780770a6a38dc8a98385070601ec3888167042602ec06782a9057639e40d387911c8a03640bb8e08a2a71c44386837aa2a31cd43b9514f8aaa156c2a889870e221c3c38686cd0d863a4403f90ff09e22c4c2958e3702ce05ac0118425019e11941bf91418366164a4c3c70f0d9a1b0c05c80bf019a06740cc8195031e3a5c71b8e450ab6155429a91411d2243fc21084f1130e2c4c0be84370b254536425880f908a203a8a5d14707194526388870d228f0aec1c151458ee602cc39a8750a2870e1c73c4e7f8e22450a58ac2c104e9084e58a8e37030a388c02a817f1cfe04ca105c20b0022084a73fc1850202388a58ac9891c8a05fc388807b02ea059a4c4c17f0e2206040c18e371c4601ec8a1414f838e086209dc7110e1a0dec1c29137104604ec1168e7f0182032c06782a9058a0aec1608e5d1cf239ac02781c700ea2c5405482d90f161cac3bb8261228a3a5c2bb91471c6e055c0c0814f1c8a06cc4c451478e22059c0b581b3021239140c18e22a28b1c440c481871c4638dc8a1c10902d52c5611683850e1a069c72287331d2a42dc74b913d0f22037c6fa8b1500c91e4616c876181661e2c42087488e671c3c07382d90f161cac3a480b308a2114c89d41a78e221c3407182d90f161e4439587330e921d84059913d1d2e15dc2be81a702da45040b38e369cff208c09d91370e221c341bd87130e1e1b2c35d8383017e03340bf819d033206540c782751d2e388c71b8e6b009a03fc3af8e91084a0e642e887cf849a0e323afce371c8a450489e80730e221c3c29a8b2115da09744c4815b02fa1d743af803d01421cbc39984270e961f3c20680b30726039473f843f1d2945060b6816f1c1244fe01e809ca27b1c3c22f845b22773a2487f8e9090471c4438680c5018e0e0a09dc82302760b1415d8e5d1cf208d4518413ba26e1c4438683830332063c7118e45227604ec6fa513b962a019a89bc7110e1a442e05c90a381760e0a518ca31067e286a59cc057166f0b1450cc1c90445208e2fa8a190016003c0088b15044e37d472e882314360ca47118199026528662fa85ff1432173473f870d00d237d44118a1b146628bc37783f9166b442c38e4a198d9e1aec19280691bea208c50d8331143101a60298068904708e411f8e5d1c9a015c16281c904491cee39d8822966702ec0798b29871a0dfa58ac7130d961aec01c803b0ba12c1e371871d21461c1a577c1ff21f928a6388873980f605aa385c4730b1d0df6594870d16722b843779137166e0df4415873910961c721bec7110e1a0dec58e8b3906fa0e0c0ce81ad1d2e16442ad851716290df6388870d15de2b841888b390dde2c743878b350d861aec16282bb1cf20df459985a10d6e129c58385190e150df672e85fd046a28a21bdc37d01960dea89cc6dd0a2a1c2a0eac1d303aa1b5a89bc33f15c144d636e8716a267024c22651318dca1c1a897c6e30e3d1e5e4228796a25b1bc41ea84caa257438401351298dde1c7a83fc65707aa41fa594cb290a762c72893c6d90e1520b641686b68eb31254355473d8e7a1d62892c06109fe3b02891c1b30b2d448641c882c8fc321243f0479990721e6288fc2fb05d6034288ec6970e2d446e01080230b69446604981b102f9445e0d7809302f9445609784cca2271b2c35e8716a2230b04138510f8c8e0f04222510d8e36442e34784a1908e212440e4499893202f425051098db6130a883c00f00460f220e6c1cd03960da2882c369220701f40e582c104e54406029824f00d113be1cf84eea1ff01fc236839f084943f636f8324a1f7040408e50f9823a008410750f785ba43d63b590f390821e2a1b4c71106d143c63868716a1df02f406681b8a1db434487284ec8f7b01641f1870107c11d5e3de88170ead43ae02c846d21d30f8c2f285ed0dad439e1898324a1cb064486886ff0aed438e06180c9004d43860e681cf0dad437e02c846d07c1437603f870f1be6436e2378424a1b31bdc37d8570a1af014c07c8064a1ab11dc06850d38d8a1b4427550d1832215ca867c0f1219b014c03241bf8e1a42dc85e41bb837e02e40dd50cb8db21bdc38550c98b16431e234849e99431c34387871119414316308860b0df21c2a125c05301e6092c03350c380a6093c03350c18dee1bf430344ef80fe11b420e44e989de1b1c27450bf88d2127c05c8576a17b37b429a8df2a17713ac2748701217142ce03f8399216542e6233857580b20e5c1f145718aea03342b850b78322162c2348576a16b014c07a8064a16710cc232841ca163119c1f050af896212cc36a86bf064a42b610381f5004d42ae0e88270a15320d43fcc8450ff1429e3258716a14b167435b50a3906642864248846a13f12b42578026a13b0b4c34a509b86220d6a84cc1d1057e08aa84bc4f908fe0ffa84ac4fd0a1630f2849c481090a34421ffc3d507fd) (ReplayFast.packedGroup 6 0x13c386876f0e621d340598e7f030e38f473b90b722e639ca8c2c0790e221c3c1608275052609e4008801714de019412951838e221c3c03980751c56397c51482c1004209e28bfce1722fa0ad4027822d22eb02cc3a687310ede0ca402787110e1e08640a781c11cbe0b0413c4afd80f239fc72691591c792b2e09d917d0e7e394415a804f045a1c443868b331bfe456c0388e5f06f62b2c57e917f01660e0c06080cf1cfe38f48ba8e171c9a06243998e77230306cc2bb5175838e0ad4027870d22ee435c7158e6f030e176473b821b216e45d47394e7f8302060c7158e7f1c2d435e38691771c56061c73b84e589ca15ea57ec8230e221c341bd81c700e20ad4027822d0e1e1d2c3a6872f0e621de43b7814f0436176473790ff1ce2185413182811c96093c1c68de50652063c70b81490272138473a4acb904644dc388870d1666456c72f8dff0e7e394409d80d701b6035471e8e731bca063c1c180cf23022b2c01c90d6959737fc36786bb064a392c1408afd1cde1764571833115952bf66ff87130e1e43fc85c8e711cda112c30a842d15f94606389870f0d961b0c2f885fb21fe1274225803b00c945fe038817f031e02cc06b8e3ca2fb1c3c22e846122f739c487f8e6ea2f3118c23284671ce239bc30a83950a6a104a8bbc07b1cfd45d6027807108ae0ad43b787310e9a036c059817f0eda1cbc3e5917308de11cc7388e6f0c2a10ac1ca840ea2e71c342bb857b0b12139473a83f11cdd45c601b90ce800701d413f80d9000545be87f8e86a2d71c44386916aa18700e48614743811a0b643a1916d90861e328b5c18f0705018e01b8062a2cf00dc078806ca28701fc23280d08eab1d543c9c8310e991cd639a8792a27f1e4471a81891c151e460c281871c41000e157870f05b21e443c58003009a01443958e151c361ddc87f82630c2a387272ec0e701be37ba726ce2b030a385a711ce29030a3852704c07902f644fa594c18f15db1c44386838d06f529be388870d017203ac59448478e221c3412d8a6f0cb629aa3afc70f0e1a28b4519865b14551cfe162832b8e221c341bd8383031e0e3209dc7130e221c3c09d8e0900f2450c4c482c506560a840e882788657262416280571c1201e409d87110e1e1c34165875f06f60e0c17682f3019a06740cc819504463a5c7118e37004a1094748853514ae2aa4556832b0e3a211c39f881d0d211d7e8a1898900ae39347048aed045a08fc3af8df49313450c7268e5d0462450c09d87130e221c348b3817f1312391445482a122d30b041c151679cba1c4438691671cf20aec8b48383027638241478e6b056201d4027819d03323a5c711913d01661d34398876f0652053a8b4c13b1c12459c73c88a91c8a2bb4388870d01ba37d4029803506f60bb40335167a28639747048079027609ec38987110e1e0b2c15082c104f2004401082131c6e01cc8b3915301c6039c06f8e451d2a435c6fa51678e220b043878e0900f209e400b8aed089e44f4068819d1d2d454e156804f0e221c348b251439c1204ec13d87110e1a0a4c14b8e6b1cf201d4155915302fe06740cc818f1d2e388c722913d009a038c8a18e5d046a45963c89163870a0dea8a1d15302fe382409d82931cd601d414b8e790556067474b913d0332388c026818f1c8a038c05987490e561e2c06580c504f607248a182d9045a088a8a1d153031e3914704813b052e450a8b0c2c5070545660bb8732a2a7382409d82971cf2454c6fa80df00960a4c73582ab04f61c44386837b10460e0c1c282c51cba09040e382d90f161cac3b582190652069c71151539c1200fc0298aed00c9453e02980629c1304ec3898e0900fa453a704c13b0e2638248a7c2a502762ccc4548e45028a37d4890c04304954296421875c9c1304ec59982bb0e221c3c146827900220084109813b166622a436786bb064a05f408e4b338e261c4438782a3054e01f41608af095db04ec38987110e1e1c3405a80b901760dfc1788aed05460a9c578c1cb04f12bb609d871101721c3405d837f05e2227e075838c8277456c735813b113e22a473c827f1c1203ac8ad8e6b113e22a473c813b04fe382403c827d1c9a261e01f817b013922ae421874a9153063c388870d05760e2c1bf489f9c8a0df40cc813d1c452276388870d16651d7e01a80668e671c440b3c07b02cd0df6388870d22960dea109c1951451069e0808132827704ec388870d034e0e0a09dc213130e04ea0d3c1a7058a0aec72e82351cf1069e388870d06fa084c0d3837a8427228444e821322b639ac38786cd0d8602e40ce8199032a063c74b8e231c6e03fc3af8e9121fe22a20d3c38522b639ac388837d15da1c3c590825d113e228444e821300ea1c348ab80bb019e0aec73c8733034e3a5472290b71d2e44f48b0879091533a2427884c916210df6109915b1cd601d4388870f0e1a453c45488ab15e22cfc12e813b22a60e141be80bb019e0b1415d8e5d1cf22bac39981a71d2a391485b8e9722b20ca47114533909220a21bed15b1cd61c44386914f070604ee09d837d0e1a1c3c59f859d0e222bc48ad8e6b033a06640ca8e971c4638dc57585350a660d641958617214a4484408515b8e221c3c58ac07d1629453e8a98385130e084c3868075229e3a5c8ab80bb0182033c15482c50576397473c804f22b5)) (q (ReplayFast.packedGroup 6 0xb2c5944abb88d603423c5c4770aed0cae165800305920caa3b5c71106f51d5601b80688e93040c109473184c602cc45587788e5700e488045d78e1e398c87f8e60881f013c15780b30e9a1cc43b787490e561e2c388870f0e1a2b2c8a985d3108e0dec55d83850cae0b7a1acc07d05821c44387827504f6454a16dc8310edd02a63878ded21fe37a2053c70f08ba118472a90ff1ca5019602680b30eaa04c2001c73f027608b405391750152019472a870f21fe394c2308e13009a328415787110e1a2bb41bd818f22d60e1406782c11cda393c00180751bf602cc74087491cae1cac346878b05bd019620791750276029c39f87110e1e1c3436586c310462bb41bd913722d6030406782c10bae43fc21285f100260e6416d8e1b1c320fbc0328dd685b70e14116832905b604fc0328de285b7013c15787110e1a053c3b5872b0f162b3407380d906b2176463a8bf90ca6096c16d45d7a2ea1c44386837b070a44dc411804f081e02a409d80a7055e08b470e85d70652071c10c876b0e561e2c57e8acd855e1c4438682d905be096c3298bfc8f4721243d1498781f216340de472f87321132207c7110e1a0dec8ba840f0e5e37f470a472f881e02a48ba873f02761c3c36586c30bae43fc2f8872f1bfa393a399c0cd07051cbe38790ff0e5e0b043998e608e5f1c3c87f807f0e221c3436686c3070603340ce842509e2009413c8e611cd217642648d748baf37f4731440f815245d409d80a7055e08b439f807515da44dc2078e1d1caa01340e38329029e1db4397877904c609ec13f8e091c05103e39f917515da45ac06780c104aa0e1409d80a70e1e10940118213081e2b34709440f8d861b2c38790ff0be2095411687130e1a103c355847b1d0242dc89f85d7130e0d6474384630005261e38787338bb20ca463745d784aa386c6fb84610005103e157822d0e1e175c70d85d91b8638d4207827f1bed175e194915c86b31c3c03f90ff0842380421b8e8285bb1de48b682dc815342e409d845d22ea029c11687110e1a2bb41bd9137031e45ac1c280c10582397470a80a9000637dc8ac8e0b06b209ec13e89871c210d6630a8077055e08b41ac8e348abb0cc45e040a9827645d4576916b0582397470a8615019e063c388870d06f6029c38780a90e6645640d98b331bee15dc13f8e21167e157459040a9815204ec8ba8aed22d60b0472e8e150c2a42e422e8077014e0abc11687130e1a382c89f90b70d56175c70f4e5da2ea2bb48b582c1031e1c3485c80a702761c4c3878e5d030a0ca45148e23227e185485b86ab1c661a3463b4a29820628a22ebc68d0bad39768ba8aed22d60b04388870d06f60e140c7819f2172013c09d845d080e01dc05382af045a1c3c194813f22be378c30a8003029e31446e9876f22b21cc46ec874d037e3974059515fa2e22bb28aec70f0e1a31ec63b865718dd42e609d9175014e1cfc7098dfd1c9e1854566cacd027e093c6f04e6d8e1a06140c48e271cb646043994acd9c9e1c4c38786cf0d760a84723832504fa2b341988ae49bfb0b041954dc18ec20b72650c0e701b2395c7408dfa8baf071c02787110e1e1c346ca85d70e561e2c8b182de8ebb1c3c7138e310bb243fc71645d78e921ddc059815704c9175685087f68a6f3a0c2728e92837f06fc6ee43598baa175c0e38615055e08b438987110e1e1c3413187770e561e2c1bd838505b6195c59f8d9919420a840fd853706b2076c6e085bb0a671adc29987f6811700fc04e400780ee001c027819909ca39a4388870d030e45940cc84e51cd214d40c38077009e0014059800781a6037c85c8de2800b09ec03b804f0e221c343a5874d0e5e1cc43ae87cb0ede086c0028007226e0e0c0ad840d018205b4213808b014637f271ac075009e071c56582630eda371e421877899bb0ccc6284afd81be03646f6915f1c051e4e3c9876e8cb306cc1c644e588e61392207c27d04f601d457e82af045a1c3c386868d193e0b4c16a825b19ba371c6c88e6d0cb203bc740840f0166055c2ae8e35216e0e32207c07900ea2bf43a5874d0e5e1cc43e5876f1596394c72a8e47072a103c01f915c9cdb01d457e8e571d0638cc56584611cda1dba87bce551bda2b2c06f90f6a2eb06648b9c055034d455e0c0816f0166023c86bc74910821d0264fc7110e1e1c3464f8653193542e602a803700c93a0623291569ceb11742308e809cdb1cc40ab8e6c8e6f02cc39b87529cdb1d3405947bf8aee139a3b9c7730fde1efa57ec04f00a2394a565c1c70435029e39f813b15962bf406990d700aa457c7288199230a397c0e391771c56015406980a7056a013c11687110e1a379406e80e11c7a39cc85b82531cee00fc8b9872f0eda086c2e985d9070639bc06790b907ce39b427083fb1ce945ce03c917d0ef21f2c8bc91571ce2185429a8263082209ec8aec4270141455e03c870f22b9435e70b90d7027e379286bcacb15fa034c029915e9cff0e5426483d695fb2b2c03c813b22fa1cfc72882b5009e08b457e817f0332065470b8e2b00e645d257ecacb00f21cfc728813b2306461472f9157018e033c73f8afd22fd39fe0e3917d056a013c116870f22ee38ac73f821b0ba6176473790ff21ae39c405986150e961cbc3e584e51cee14d4209838f07c5139638684e49cff45dc715917d056a) (ReplayFast.packedGroup 6 0x1ee41acc8430f950bd603f842082a31c3c22a84511cc1023e17a80d080cb383c59f806501a6037406f80d501c238f46fc82bb115201e4720846915790196032873f02a20196032808f167e1c342a887b722020d6485b8aec86b3193c00180731c1e1c3c72b8e731d0614dc11b90ff030a3a2c22e840f06b239923dbcafd02750196032873f0e1a383c032871105720e0a032c47b011e2cfc3868e0f1c0a15dc2bd84c50e261c4457e813b08ae45243558e450006102c27284d90b2e45ac16080650d1a1edc0c281571c2608dc53647b788ae01cc72183fd046e103c733406580e605347288e4d1c2e03fc1948064881711ec38986ab0d961b0c386870f1ca639bc2f882370d1a2ad2047c08f0e7e0fcc04783d31c0a2cfc039804b0d961b0c3868711081604ec2f88461156e39143dd88310e9a02cc0c081571c7a000c3db90b71c72176411b8a6a8f6f1b0c1e986cb0be21c4c72b86ab0bb23272205c3f3011e2cfc3868e0f1c0a15dc38787b7081611641f78e5900fe109416483990d0a3a2473e47b78e1a1c3c15486850d3a395c1568e7288170fcc0478b3f0e1a383c702857b098a012c387871105920dfc3428689070a1a2c2e9869d0816395c73983d7046e1f0416f87ad0f29102e1c783951cb63a2a047c08f02a30ae4566408f9c0a2cfc0398e0f0096380c09d846107e6327c55b87bb10621d340598181011e22a471f82bb21e5023e7028e03027611840398e0f07e6327c0258b3f156e1eec418874d016605440ab81810f6e21043a0814d0e1a1c3c3888407193638ec040802b011e102c70f89bd216e05f255bc70d1c1e15dc55b838f072a396472dc70f1c0f01fc2124c9f85520acc15a8e4f1cae01f407d8abd9046034255bc4610e1a383c2bd84c50aee012c1eb83f50bb2381a55acab5156e196c55e4c9d8e22327c64e4e45855e0ad47284e05819e2b326fcc70d1c0a42dc6fc4c9b87a61b2c361870d0e1e1c4470185f11cb642dc71f8e451c72185464d4e5b9d163a5430a8e1e9c7b1c3471e90b71ce538ee3868e5b216e38ec7048df89cb738147048e649c071c343878e029c3f0f4c36586c30e1e1c4489d8e568a6f14dc70f4e5987ea0fcc74685871d15380e15e8e029c87383c3868e5309ca11cc709857b09b2050472c4e079cb2161c72b4b3f8d961b0c387871115fa14ac74b8e8f21fe3a1c7348e07227a06040ab8e43115239dc39f8003167e396c2f885d914d544f674b8e0f0e1a1c4489e91611cb544f6159846100e6012c0e391010bb244f472e4e0781aa03847034e698a5643d4734513d846e39da89dc5f11937176464d4e09856e3822880ce0f229143d6707870d0e2245a2879d0f311523902879c07f0e1e119407d8e919d22109286bc02b012142e606e80df217238fa747c52b0a5e3a3a85ec23705be43d40a74dff81be03546ff4e898e1e3a2285cc8a91ce13a2603f842500323a2273ac70f0e2201f413c80171ce93a26387807f1d12108273ac7130e1e1c4403e827504f203440e58e749d2300640684acd8e1a383c5664afd9c1e2bf2744c49501a139d607782a69c431c4403e870f058609e401284710849381e7038e811d251d4e3a980b29c3b388429a8e1c9cd7175c22e8e6a9cdb1c3c89d4dfd834e37f471b4e0f828a063c0cc813f1c1d398e73a8e8908b23a42730d16f1d1d39768a2821a9cab43d416f482b908a20ac35b4e4ba2d6390a723c6a90609389606680cb0e1a1c3c34485f90d09386e231913c8f271e4c10e48ab8d520c02396c70d0e220aec5174009801202cc455872c9c331fbc3be4e158d3e1a02578c70f0e22392c72f807d15e128ce0e58a329c1301e43878711051e09d2701c69f0d09328686b80b2852700fc14981cb04112cde3a580b2911f01f44474a338e1e1c4403e828d04ed092e02b824a84c301d413042138042084a50cc2b704f1223e3878711111d1e9642287a4913b1df43f78746811701e4076829701151cde39b87d6911f074415f82788d770ae411140638172031403143258d421a12125c2b91431069e387888f11ce069c11686bb0d9e22745ab832500861d2459b8ca11c4e38ac11c824b1bb122761a381a6911f0cec0d3488d8a762f320d3c70f0e2228cc4478e091c2a069c3878a33111a04fc44e4837907220da0d3c70f14663824446818f034e380a3a8c751016538560c58e11820605aa705c8a91665382670487491c49382609e870f146622340a28e0310e2227644e8dd89c071d247054e018fce1fd442847db908a1f6a3bbc77721e60b626fdcc330a8631726e1c71309221aaa519c74914652b2e37685590e3d28ce437870d0e2228cc0cc8382946721bc38687110706382c0c7813d1c4928be0ca8382945b19741c64a1d806a03a48664871832645da437c2c90576000a3afc2c907050d76188835c8cbb03ac704432b8e1a1c3c164846b0d3a1a120dfd15b05961b2c361870d0e261c3c388832b159604ec39f82af1b8628cc50e8a25145a21c4437875f0ca619742f88a2f21fe1aac6fd81bf0e9237f20dfc1571b82037c07181be9bfb38a430a8e309bf7208c44ec89d00c5370e165873f0656370a6fbc067113b02e4078889c9b8708d411d82411c8e37846bac03900d1328611a8e2697f342f46ec4b3f846a396a57ec70d05922b36388838295971c44164870d0706))) (q (q (ReplayFast.packedGroup 6 0x201e05d8a6e8433013c10c409180e20242131c07504c5056e039815a82bb01cc0ae408d80e202321ebc05107ad086e027821a843b013c10e4131809a04c2206c0770819099603a8264882701dc20947fb907220b23fac839100d1f9641c87e48f9320e43fd4783908a1e0a3cfc8310f3d1d9641887648f6721043e447b18f661ec23d5c7b30f551e763d9879c8f131ecc3c447f38fea1fca3f3c7f50fcd1f7e3fa87de8f8f1fd43e34813904a204a404c82510111f1641287c48ffb20943fe47eb90921faa406c8491019200e42488028f5b1eb440d47d78f5a1f5a3dac7ad0f691fbe3f788188fdb205c3f647a1902e1e823b1c8430ec51ade41786b68fd720a435b454f8fd6153a64fc2c10cca0dbc13c414f809e053a64ec0e9006a453a35dc0570d75326e37d9138992f01f48884bf980b242c259fc0f92191107603f841c814b01e405240a180f20282111c0570445107e03f841e884701fc21146318e1e18c2115c0570455089e02b8226844b015c112422980ae08a213cc07d04f109c603e827084e701f4139427580fa09d257ec07d215509de03e82768e531c3439446358e1e18d21f1c05907c504ce02a81328273015409c406b80a601aa04fc079013d027603c809c814701e4051413780aa04da09ac0550269174636d85d089871b7426146338e1e18ca31bc70f0c6d18be387862e82cb01ec0b2416380f6058a0b4c07b02d10f9602c83e487cf01641f343e180b20f82031c40700c5087e03e821e82a3114c0a840a9800a02a2578c6df21cd2bb61cf90de959b00ec8674abd80ae426255bc0051be92ad60028df2955b00146f84aa7800a37ba552c0051bd929ae0028de894cf00146f34a33800a379250cc0051bc526f60028de0931300146ef4847800a37723e9c0051bad1eee0028dd28f6f00146ec475b82f61d6a3bbc77704c51e1e32387168efb06348b947798b62009a3b7c63d0e2d1d7641287868eb703ac03c809f214e02723a7c64b0541102e13187790efa210c3f7878d0e8e0b64046838508151d0613f827d1ed91cb68b68778807300e486745d78b1a127a1f4c1910b1206e20bfc05907d102ce07c849c80cf08d411c8f2480c71cb489b882305761c34388838300c6456c05f821f002201dc454817f033206745198e0904f6019c00285d71bad018e15d870d0e220e0c0cc870f0166018c3a08c510eb6094415d870d0e220e0c0cc870f18a21d3c3adc0051bae0ca46f047418166069c15d870d0e220e0c0cc819d1c3a14d409e8e4a80c702cc15d870d0e220e0c0ce88a90e8209440314741800a2fe43a0474f806a208c6fb40b391520aec3868711070602fc0bf81990166094445482bb0e1a1c441c180bf02fe066403180b28e9b156458840b3800a375c6f0832901651d2e3d687d28e8300146ee81a70e1e05f46e9816f13ed175e0028dd91bba2fe46ef8dd301fe00bc0b780d7011a056c3a088410eb502ce0028de11bc60ac430a80b31be91396011800f0799087e387871114310706026804f1c2502ce03b804f000a1c3c38882bd000e37bc032845101661d34418876f09ca087c0e081c704f2378a272c2bd0e1a1c3c2e98e14884b0ae4386870f0bd63852210c1c904190f4e228845d1d290c9601c90b482d71d3c059414d81f611a406840e5899233e2058cca10121019e128806680db00d48674065800a37740728dee80bf00ec128806c800b1c343888e0f22c2383c386870f0e22017c03f800502d6008c3e58424800b0014707870d0e2201948b48e2880cb44040028e2b1c4e08dc387805f21fe38b420381a70d961b0c57e813b000617c43ae884714562ccc74083f31c65017e0328e0f0e1a1c448b48e0f0e1a1c443af805e814f162427640658e2201ec7078e1080bf00146fe400788d60c92002ce0f0e1e019400280d301be03848808dff1ce601e474090b9000e04ec00184e51cde119c3a58e5f0c2a017c5534007859211ac55e400580ca383c8808005089e02c457e813b0e7e000c0a683d308c2029c3a58e6b046e001a208c04b2179102e0b681b687a7001470d840b0e1e3a54749846108ba108487f8e8a829b45f473c4005a20201942088afd02761cfc00187b7000a0904003c04b00b61b2c361870d0e1e1c445338aad154e196c12d86150ca62a9487b90ff0be100168808afd0e7e1edc001813b0822102c0328073029a383c02586cb0d861c3438787bb1c0a1d2c7278237155a2a9c32d8653154a17c41e985d7000e388c05980051b811f2e06783828f7743d47324411881644040328e0f0e1e39cc57e8e790e7e000c72884e51cde1044233874b1cbe185411c8aa68e970b0473a44e58e7e39440018e790d961b0c389870f0e220f4c2ec85f11b22325c552823309ca095430a825b1ce22c7c74082a289cb397c1608af08817102c229845708a22bf473644118e1e45ea205c47b220201943898afd0d561cfc4c480030f760fcc8808afd0e7e2624001840b0f6e11ec38986ab00e60534707804b082202cc0c38e4d09ca39da208ce0f0e1a1c443a588430f9610448b48e5e88231c3c87f8e7100ca01cc30a8411090236523e0c5db105620123ddc68d04822aa23dbce4513111e4e05983590e9514de3c980b2829f0ac40a743258e1a1c3c15e83248843113c3868e0f0aee398c74190b30b0e39ec1fd8e84881f) (ReplayFast.packedGroup 6 0x21a64348119069622f26f8c6df1be139be17c838c9cdb0b041bf4e678db61e1a40ac5a90b4e009a1afc94106be1fa4409870d102a257c72689570db61c5c323853f122520563868814811f0b940474e619bc61ca2725c7ab0b250d7e1af8e47924238fe29e8940920b19c433780d10f56125c2c948e58ce203423d5c1b1035603421afc6dd06be1c343d588690e2e190c2a689128f571b7403880750e2e19043228e3f12ae391c451435f9c9625343d5870d06be250440ac53f0a7a244c490863d22691eae03980770aa215944a08933095214e21afc95f1cd2244c1af86b90dc21bfc37b89331cc225921afc95f12c6392c4a6870d00ee01d4394864f0592186c341881508d61ec43d5859306be067c482838905a6239445183390c96399a735c2c90d0539863868e63106a203c7304e698a7e2502733cdd912c93996386876e9cc714043834e619c9a1e1c4ab4e5f8c421c5a72ec2f30719396613586309c97392c38685431cad23ee36d871686bf01cc03a835f06de23ea72bd1351241394e17986aa9ca3072c1394e4f8c7a191c4af89571c9b01dc03a8e3a9c9701dc03880750a8a151c2a1891310d22484325863d0c8e228c4af89570b3a1874723c8150f120a240f281191179391641b88109c7f01dc03a86410c72255c4af8e3b8b3a18726fac1e5117937c631f8716945f0b041b38a2e9bdb01e407580d09b23445c068807902f91cbe17a872f1c0d1d5e0b38f8c8263013426488250eae04c2650c6df0db6083a455c5ab0c5d1a8615e86a108d61a0a3bcc64b08950b7605e80bb103216ac34240e1849a22aa02fc0f300bd0356081818b02ea058a046c63b05b90006000808d1c7a3c6406a81451ff9037618080cf0939035671e8f19027e37d2046c001011a034c3bc80dd01c203546508d91000a390c0a4813f1efa3d842c6818d071606f26f1c6b90e2d36460028e431ef51de63bc8ded1be202323bcc08d01a600041c5818f037a1de48b8858d1e8e050c71d4779811a034c000818f071606dc0bd91711d4e036c7a2408d9b22378c04645b38b661de26f1c145194136460468d91027e1df47c44d91800203dc0468d910716063c0de858d027e1df40a48fda9b2300046c8808d01ee0aec1c5818f037a04fc3be818f02923f6c2c48e3f1fba061c6f14e438cba05ec01e829b052e44d46fe4e3f9fb211547ee408d811a38fc6f6cded1dc937ae15d8302811b000407b8d91056245c45528deb031e0e2c0db816d02f63a9c0468ef905761c5c14c824d05f939062b2858e9b2338fc7858d91028a3fea1d0c3a307421b5a6c8cd911c7f000471ec0f3105938ee3be8ebc9c7312ac2614de18536378271ac66f0e5138ce23a83e29c5f03ec7234e2b88ae3dfa711c6a50e2d387e0cd81329c3b18f431a4e1b8cf21ca270bc01b1081385631c8e138cca18ca6f1c2b1038e01d402787511c32378a708c2bd0d3e0c02707c6a70e2d3826354849e9c0b06741bc4e03831e06da6ffc36d01a1053615d819d02991dde0ce87769bfb047c092810521f937e634386850b5618d26fbc66701a105be3218716800300047f9816f1e4a051409f8fff0efa3f0a0b7c16f1be3034c416416fa07241541588a1d1eee45c47ff816f011a1cac80e4001800237c478c8145027e3ff46fac77d1f7137ce53783cc9be345c47fe813d22ea3ee26f4c4771bd11dee1cb83e08eef0b2486a42dd8b4a18d2036c6390c69000600082ad00ea071c036827f01b2098c3bd82db046a1ddc19b814e80db000416e8f69046a37c40368145143a3b426f8ce2f1c621d6a16ec2dd1be204f48ba8f609be30b7450e81451bd937be23983e09bdb04f48ba8ebc8ee31e843b84de98e4e2062046c281011900067f780012069379e35187169bbb00941e5406d80da3fb26ecc6d90e2d206616486868e83043c0f68026881737941bc42dd800208d4036c06d19421d040368001081603e406f81c7055637646ee827f04c60b7470c8747090220626f1c26506ae0de2205c74100da00040c781c70816377609f877d1ec1102e06f82ab00ea09fc015840a8e8301b43a08ca1827e3772420c19902651d0603680df0002071c03a818f01d63282036c001038e0aac03a806d0e823dac13f80d91bc51d063a080d922e23a9a3a0c1c7055601d43a088411d4d1d0607890c30e8137660e382ab00ea3dec420c27f1bc51d060e382ab1bb21d04420406d80da2874772484184c60cdc420877a9bcb0b24394406d80da2a946f5875a9bc7098c3bb877b05b60cdc10c4de1888202826efc6ff0e5137768ba8f969bb301d46eb877704fe3db2650c65d02f609ec3bb8385036d0b7615582dd04c5227639382c907010006000889d1941374e2e683cc8d6f1f9c35b489d84761cac80840019ba63fec00081451e151d0e1cb83cc8003374c7fd80e3143a3dcc0b7838704fe0aac03a874300021dda046c02f038a023444e82629baf01d413e81c50eed374e8b88d919e1604fc3be8fac994309047854a6f873a0e6c36b429d853a1c5a424c37906f60b24422c6ff0aca1ca2421c0f90935210616d814e8eb700f43ad477785561dda3a1c0710e8502c603880b09073013c72e4537809e14da418c0d722ad20be02c90e8905b00dc8664411855a1042414c39f21d5209622d8e7e9037010c87c481980e2435a40bc2b11c69)) (q (ReplayFast.packedGroup 6 0xa2a304c06f0c12219c03786d920aa21d6324871690cf42ac305460980de42ac304885f10ea23c44338894913716ec436c7c91041219e19788c690bf01e403e864904060a923ecc07900fa0bb42e1c1f7053d01be03785c311f240d442f854111ed170e29d88f682ff185481f415390421fd419485dc81071f643f084cc80df01bc0a99035018202fc0bf8083224d05fe00d800d0a32047a0a9c06f11a2251481a854110d901be468806f12a214ec4a2406f82fe01bc0a985c310ce247429e893e90cf05fc03781530b86150c29d891890c707842e045c39936046419888b682a7054c0378ff702fe385c8648c9b10c6030c05f807b125215cc7c6415380de05fc70b801b001a054c43385c31fee01fc03d807d0002006c0068535023e02fc05a800d00f6326c4968863037243340d18f8306523fa2433c0bf016a01f403d88672192326c44d892d10c606e412d815503463faa433c01b001a170e4948c9b023d054e0378867224e15442e180870e52054c294893f0a862462450c4810d1d219e37d86f7125224b42aa893a90cb1a0c42bc7290705170e82a86d90e2e3fdc06180c1017e01fc03e807b00020e0c30986f70e52449c34b868302a617d4479864c8aaf155c7b184291ebd155e215842d1f9901be03784c5018602fc04386f7224e15cc3948153098a14720a9c6d920aa01fc03c801b003a1c5c86b84bd0982046434b8447063a1b5c30f85c30c99021e06080bf0705020e37b838280df131406180bf0ae605fc70b80b5003e003403d83e1219a06e47f8812f1f0601bc433855310c901be0c3807f00f201bc03e815502a6228442b893f0aae068c7c88f571f2e3e5412b82590106021c1ca80089f073e0c0a28eac9fe304bc7ce81451d853e360aa8f8d06523fc286bc0c3016a435634e849e9fef030400e82230bfa08aa479c0c3016a01fc03c801f001a23cc1e6844708963fd6351849e91e7030c05a807f00f2191c2ff8fdc91ab0c041c6417f82fe236429d88dc90bb14748934757827e3cca0bfc8d111e2385c06180bf003e01ec81a885d11b2055485e88d521aa146489386f90dee05fc479857b0ab61d5c7fb84c71fe9435681a90c98036003408f50bd8a2e3a22468c8d1217a0cfc42e854111b1430e25585650dfe13aa85ac07f00fa023403c801f001a18f485a4e138c72384a85ed035067e2372468c547067e217485e854311a142f608c834b115d42e636990fca16b0f3422550b18ffa1e6a855c07900fa0bcc7fd503580f201ec81a47ef8fde1d4284cc59d0b75415606080bf22a940d60d9817ca03b21b42a089449fff178c36b4ffd8e761a3a7fdc64505453fce40987a89c2701fc03e8e1290eb21d4457834910f121d6199833d10e93fbe890838c9fdb15942c84fdd893e11227dcc0791f5b01ec0be4f898ff621327c0c6650d552a663208716881f2a641d88a8083af075c0ec86d6844b0724122822487af11641ca83d7081e104a7bfc45d072a17641eb4f7d8dd61c727bdc0f71eef063c0684f7381ee3db60c880d09ed711d41f34f19856e0a340e582709da3063c15d838b06f139de02a8e768b7f16742df4e97808e37ca74ac96901a201ec1b44e878d223a1639d883a9cf718dc31e841c9cef01642744e7388ea1ca2715ce2b1f0211747bd4e4d8a6a1032723c3fd07f23f3a715c4511c5538fe02181229beb0aec1bc496980fa0b0406849658c7a18c24b1c4411d25257e086873892af3b1430a8ebc929b011c013494185e2192c396c0950545098615582d90e5a0982499c5d10c8e192405249218d1a0b7a489c193021204d245ec4d9114711cc1f343d188da0f42445c367192d21a614d830781da028217fc30701760bfa3f4c38d029a165a3c0c59b0b75049640187f68243049400781208ebb194c38e435f86be25043ae853b12991d7643489651282146474344a385820e02218c6390e2d0f461cf83e286bf0f441af88a287a310c443489650db20f444ab86490e2e38fc36684c312410f4643489650db201dc03887810e2e192c322863f1226258c4af83b107a10d7e218835f12ae1e04499807100ea130c36a84a30fd21d7473d8df505111e0621886cd117a130c1d9892086bf21a44b286d906be25a403b807100ea17fc301896311160b441438781101a39cc7424933926624823ccc4c30d8e449a218c4311c7e24841e089570f32228c32583ab10d2259436c8717117b1c3c4af859d1c9a21662dc87d58f9220423ccc4311c8e01141d5885900de0f041dd89570f3222f40898027062a39ec3c087d5101a1c3c73b4e7b80e201d41448e6983b643f23eac86912ca1b643c0880d1cf51e6603880750f0b079414487850f321f2419086b30b7d10c6734891287a3120472687d508610f1e1e3801307a13a4e07780a09d1f010421c83990791393e36985d09267152448989330c7a393c323895f1022255c746c59d0f923a2e1d985b89d0b186c7424e898df6449a72bc6e30e0d24ce4a0853d1cad14e6189836889470d7c4b4807300ee128c25589411266156c29c4e7386be25a403b80750c8218ec73989629d0f14f44904e8592be3a0e38787169cff1b2c38b4e7d901a1e02434c869128139ee72787169cf30f042e84e779c9a257a434c5410a7a21a44904e758dbe1c5a739c95f0c37194c30d4e718b4a18ba3eac80d0fa9) (q (ReplayFast.packedGroup 6 0x18f42d884190c5d45a607b82fd21d60c128b2c19907011d8e0e1821903d21d8c3b65163808202728afc4f709f644f62808d448ecb00ec8664747855a070c141913d0e8a1d1c3b2873503ce0d0c16c4b378192031c3218b36a2a701548a983ef07e63f328aec6bf0d7213c27a6c3eb1e99456606480c70d2e1a1240bc1c3102d455e2c38572a2ab3b8477383eb1dc544fe156913ea2a701540298eb922930fac75f51459d0a1a3a89fc2b11e291a8e06480b70d4612743238610a27b0a0c04847378e6e122289dc25b213544e632b85daa26f195c7be51118daa440636484f0a1f30fbc7e750f5819202dc21e892309391e363b1878ca1d7191438b4817845e205a873c4c11faa130484050d7802a002c36f86dd0245412e0318aa4a0073d142168ea8a00340041f99002a07b1b4436284ec9fab00540058e7502453c46308860f0b461742704c0c7016e1a943088649060120c603988309ba71c0481e46b58032002c6e946af8d6a1abc26549618dc61c6a4a4c64b01361132491c0190016190c32083ca923f07942e048918ff21f8a444cfd511b522061a6887681071bd4252808309711fc6252912c898f1b64878412b898e1fc402c8055025622041f983f9027e13047e44881898e04ac3f8805900ae014c4408f090982435a440c4c7025614543f8805900a6220423f84851122222447688cb0c0a17e432188e307aa29ac8754889825e2222448c9350c0a17e47044889898e14543f880c9018a016402a80531d863aec2bc833b11221c9c76285d9111218144b0488180b2015402988db125604bc19d8ebb110a0f542fe894a82571fc402a80530032002c8738f1102560f3444088db1236412c4a448818032002c3f88f11079a247c02a8053090a248c30288771102412c443492380aa014c49188ed12b6412e1d983291d7122462fe85f91121247e78886d9123e17e419d8fd5890a23b248fc22d0032002c1e6860b123e412c19d805308fe0ecc4658a6702dd247e48f888082573f543f841278256049c0044fd587f243d2788c6031e223f5444250f5800a006400590f9079a43d430190e8a1f304fc02c805521ef0fcc7e450f58032002c1e690df0791439e3f886d900ae015402989bd21ce0fe409f8fab21021c5a873c05700a626f402c801500163c240918e752102435e1f58f06a103006400585c90799083e43a820e898f131c3f8805900a6435c7a883f321013f562ff8891890a2242263c7f121ae015402c84e91faa0ff42634fd591a60fc47ea4f118bea17fc788848511da085c4b050518df640f2825c8df042e2552119c22f04663ca281ec05900aa12ac276491f923e085c4674f1191b6085c4a54e099106234c10b8930966f18f434144c780b201540298f511d86131c7a047f18fe2016402b805500a6435c2748b371ea23b0c7888f410652131c4694b378fe2449c3f890d700aa016427480c9016e1be437b8e09207a181424f904b166e238a81ec88310ee22241ea8fd49c13032405b8057047209048288e092079435e06480c5224e3a2437b8578a0fb050c75747f18fe241f406480c50aed41f60298ab50db240fc83e4ff5819202dc7fa507d80aa014c83e503f816e032481f507d9fc204fc7a6504b8ba6032406380b700b2015c24f868720a241f42ec9090966f015c02a8b369fab016402b80551faa0ca48254f8d8f62214a45dc28d05f91fc638684f30db2032405b8f8d0fe240fc87490c9018a02dc08c81b88fe3326c2fe86050c06032405b849f018a016402a8053219206f40dc87f111763f4409f8f3c8fe3067c02b8053125624c4497858507161fc412987f903b61e0245dc3d511c60cc408c88baa187220c09788769f1b439c7c690d69fd306f48644f8da1d2032405b85ff093e17d438686d9018e006400590df07923fa438b863b0d063e348614fe980ae014c7f48f0ca1e719241018e4f9c9e43f286fc6471ce9435e38686d921be379c86b50eb9cea43a68748331067621ca874c877068e22b286bc01900160f347f4801900160f3402b805500a6435a86fc01900160f3406480b700ae0154029849f21bd439e06480b700ae0154029801900161814301849f079a437e7f490d79d7e3c347998329119e0ecc46f4fe980b2015409f8fe91fa1432602a80532192435675f813d1dcd43260a2813f1f31430e46d8543119d40fe6f3849e9fef015c7fb8241047e40327fbc05700a63c1411d8eee8d6f1bc435b912c9fd7150c4404f8d80b20154029801900160ca475f8fd11fc608e42ec8f8d079a3fa61f78fcc9f1b17d43018888966f41441948fe09073032405b90d4902f0ab441c421b83860ad410d47efa1c60f8a3d6c1d50445057629a815c8ea301340c487508eff03ac0bb809c8eeb12c4330c3a70dad0b5e0828011062a0472167c0510bb201dc30a81c7059e20e410d88170eea0b543d68660859f0b3c131877f1b8e1eb459b82d70cc10b3e16882cf0fde19827c1c6df214d3d8e1bc80d1127f06d449f4f5f82fa3d5e081873892a3144c7f6877d218525162498e4a927f124c2c9493b8e221c5a335c66b125b1bf43944929876624762ce85b892330ec42dc48f9831e25a247bc617229a1c6a479c70d0e1e04ec340c2c90d0123c60be803d01412166329859d10b2185a468c6510b42185a44ac64b01360a8a433c1e1059a) (ReplayFast.packedGroup 6 0x17ec11147d5a492152c3ea91b913a214f48ed52739faa2dfa8edcbc11b2e27dc8a091daa3f714ec4fb51b98faa29d629e85431afd27c629e854313e11f5692487d4928b27448a091b88fab23ec93e89d10a9629d43ea894493a3119493947d5880e27442c9858f0efe13cc06780bd235e47ec29e9281164a36344fd87d50366196c17e85fb1b254a0672b88350ff20d1494281b325014a168dc89c6a50324a466151fb8a7a36748fd89fc93a314f42a489d10b26341c0d9928aa4eb14f42a48d08928b49f42a58e8d0922164c29e927517891dfe8f2807f1c0e1cbc00980eb12761dfc04e86c106d206ac4a25275933206cc8f48b769d1b14f49424a75a4fa152c203927525224a4c248858f14ea193c238872f013614f44f9859d0c2e3a344084a7589e6394c35582ef0a7a4a0472b88350ff20d146618a750b3a078c2dd529385ea11942388e530a7a1524945927ea52349d493e854b0a7a15245de8bc513322e2404d8491089a163c1d584f3247348e448e5275a4fa152c93a853d0a9236744fe8d090922164c8fdc1b323f54a3e32d86eb0e354a2e1a28ca4a4fb49f4941853d25154a361998adea517150c944c33318954a1e1998adca50b15245c451b5912a099c8da52838a8614f46c1528199960d04555527f8a92341a93ec53d0a862eea93dc53d0a92150c67e52798a7a150c6c252778a7a367293ac53d178d49ce24882f4a37312448dc8593071646c2938c6fb0dad46e67038013237224fc04e526f8a96267a936c54913b949ae2a489d8971b15245c647d58b3a079430b87d5213149a62a189ac9cc31c4473052678dca2d52932c5a10cb646a292dc4910b2622cc92d8b72a4c70cb456f5261819606da92fc543140d496e49f925aa4bb0be4355525b835a0dac06852598922164a92bd11f07194956248858ea4a71bdc394525198660cb4659524f8a9a2e12926c333187119861d28660a48f00940099246a497168432d8616a4931b6449d5247874e0e642e886010411274e1e485d0939b274c92389cd0a8a278a923c5470a9a33aa4e9c5490a86152c4e95245807e027a921c9ed0a9a33d2920d22f196d47fe8ff91eca47f42c4190523d865a318291dc5b9247342a472b5237874e16d291ac47b0b1d48ce19e8a3694f70d1453d51af88ca46ba236c39f08da107a918c65b1ef948be1968c36a45b0cb462a522b94920cd45ad52298e220bcc15082a323620a7470386c100460da40ca81648e5b023c39680d0a44f1c3437f86d6a44b1be42f852238e0217c2910c6ab05de183290fc6dd21e1487636e893aa43701fc84f84c30732044401350838cb6420a90cc3330692298290bcd6718a615647f852158e0e395c37386e91891484e1a88cc6a4230cfc5ae520f9c0e1194226520d819a0e0255ccab919c1482e2ac8d62a41320443e4891ca40f0334099520584ce479471a8e0706c60ddc1cc8e95012a1254226520383663d7a900c0230026048a8ffc34523fb0ccc60051fb868a33328fcc333180947de1988c54a3cb00648f251f585da0a9a8f3c4b1004d46d68f382f3236a46c400c8e06a3e747445e851f1901a20728f7c6ef0e3947b65b991eb86722d2a8ead1d516f147a619c8b4ea3cf026c03f84711c0e00641cc8949092a03440af818f02f947960648e06a3c70e9c70348fb8e2223ea8dac09b00fe0bcc72991b1086646d28f0c6fb09cd477623882c323b9477e3618716a3bb09e40128e06a3b70d1466351d98cae2c1a8ebc0f9093d475619c8b50a3a711c434251d18a762f128e7c7751c0d473640f868ea397121434750838ab6420a8e4c6eb0cae1c6a8e3c53b173947168e28d54a1070f5484151c58cae353a6d5c6530cb636aa8e1c12f22493546329865b1aa147062aa85591a4116062c08736a37f1bdc71a461d8b3a187449451bd9bc638d28ddc04707992ae61a08345157146e6248872ea36f156c7f851b384ce01fc17991b11c0e00641cc91b3236b113424a8dfea3670bcc8d8807f012a37fa8d8c48d235f11c43554945858225144b451ad865a23ba30ec7d50c3946ae3288d52a3530f542ed51a787c217c28d2c4f3224d468e3298b0690270cb462e43c39026213c38e4205878608142e851a1866631628cfcdb3233b0ccc62e516f9c8a44c253dc34914f5458641a8706a273074415f8278a1bb0ccc6194fd586722d5a7bdc6e31c6f1ba45ae42cf85560b3a3a0c1fd0e8138c637591389c5b208c7ea4e298e261d6a490c0e7124104c60c481309c4f03d4416441181be10420aec18702b9388615d8f7a81c303ec070482580a220920cbc19722dd06360c681349bc306648b0489d833a2272447c0ef1bc1201e0768806800b001486e435f80e61c3c03b8e3121fe38b403a8e29111e389c7108e370d961b0c1af519b8e2241760ca81669ce318ec73850518a2a414257ec2bf15f941563889054a0b7417482d83ef1e3546662fd83e2a32f0f2c261435f8bb217c41af519585960e328c9c519224d464628c8798a31f1b9c383518d83c21e0273dc2b90451092e73d86308487090c125518b838608c410c518988ee0674393857693a314f42a5854913a1461e37886e70dda372a8c2c5c1230721b434851818396083255fc061157d45fe06d8457016145f636b8a6f22f716bc013517986d20e0a8bbc5e91c6545be2378576a2db))))) (q (q (q (ReplayFast.packedGroup 6 0x1e6e2a2853b1b061e6c8ed8d108f37194c32383c1132a17440ed8f7d06160c847fe879a9efb0d2c62a4dbb890a44326c1cc530666366a468d19d092a43fc3888407253a360c6ec8d6f0c8e0bd4689846508e217d46d6830b0dde23446b08cfd1afa120483f48d18a7e23446854dad989614fc60d4d839b0636ec1998c629b07125494e8f7d1b0612ac8ce90ff080e14fc6d682f50846344460d80cd00461b8c185813311a213c43808d0a9b5b12ac36d8711080e191c1e08995022e174484a830b0dde0ccc4688dad0bee1c048708208a12b0d2c6304d83a512360a7bed19d092a4a7432984071ef9234646885a1240a204429387fa9efb3df42fb909506660cbc558509598c242545834f7d9efa48f41998c5aa53b1c446c0853f1a1e191c6ec8db70666317a92dc6530dda1c72356c6530c2e1ab438e521da43a150c2a389e8a43b35042a58a02a3f747ac8f24b2d8db62cb28f5c5430a7634d28f2ca751a8145f63888027063245f28f0c3d51c6146fe24286eb0cae15648864ffd890a3ff28cecd730a76420e1988c50a05b0e642114da188e21ca26b7c4ab23c1343629f8d0c99a31f546634b2d8c8e24ea4cac64723ca1b4c2d483a72542381c08180cd08ca4a8c0b248138c8e487224ac4950dba204c4e8924b1cc2164c17a8423019e033401280230026047494e81752559204e6b68813111b22345e04813a4b60bd423884651ada204c4f190831ca603340678db3237e0e02409d25b08460e94009802521fe35b424a89950422420c409836f1ca635fc6d98b2d1b4236d48f085f903ca35bc6d4855b07aa40b2409ce5310263342841d25b1ada4674729c5450a76340a6dfc54723f535ce1988c5c9adb12547298d6d0a3227442c74d6d892a394c92582f508460e941cc84c308e217fc27990ff0bf247848df84071ada344c95a92b30a7e35f48f58d609adb4ac46b98d6d241648146c3853f1a2935b66b68d9f210635ea6b9cd8f1ae636fc6368da70aa612a42d0830b0d6d4ad62a2853b19f247ac680520b8aaa482a959ccfb23d6342a958cbdd17922f549578baea3c314548f052af8ab24812729c4950dba1c4472989d10b26492c17a8423019e0334012802300264a7408e81750e2e1914956d2a107021b2471a4e539ca6496c688d2ad0a7e14ec68852ad9b06151468346b38d660c8291ed23d0a7636ec7be8daca47b364c7be8d9c9b1b363429d8da499ab48f466a52ab807a48b6076809ca37b48b4665516fa2de360c2a08a06a2df14ec2a389fa9ca71c4492d82f508461194012916f1c6a1b241b792ab0b26394c0ba92a10c8a46f2955c351194d4a665c5921b8a7e2eea8b7d25b08460e9c0098023004a0bd42388465019e0d2c8f290ff092a101c94c929d1336486c279921122de4a9c8dc92a98e02148a953cbcb177f14ec5df52a5978e14ec5e952a380fe045c013839902f21132950c369058209ca94fcbbd0a762f224cdd29f133615045dd529f8a76151c4cc529da2820472689cd130a761514684529b98b214ec6265299a4b60bd494bc0cd019e0e02689cd130a7e3612653d295194e14fc66052958a7615146525293a1521c1a948c9c70a762722729c0cd1ca5496e24a924b8dba4926321893aa48f0cc461251eb8dda167432d924b07aa20443fa85daa38f1c0436b50dd867e2d1a729c0bd08ca06dc2c94cf797a2151c4d04a9f953e27742a28a06953f15342a38d109327264c653854d1391264e2a28547138525164a28b8b0a9a266a4a2c5450a8e264a24ac94508462a7c24a89958c82491a24ac495132a33c454f8b091746108c1cc8013004a0bd40678d490422079467b8d570bf230cc6a7822b0c0a2a6c1d891ea99ef265424a90dd17452a7e24a899505ea11c42328ba30c8a394c9284995932a25163219249128926564a28495080e0bd4211846508e246fc01280130bf217fc8e389e30422265417a91bf05ea11c423289e308460e642ff80cf0bf200941158605153e33dc6a9cd330a7e33ba67bc4071ef92a7e6a68cf7161e30e46a98a9f076207948f5c217201d3df632d924b229a3df28e3c2f5019e25148df920ca36714fc67b499597522e7c5c28ba124960ec49044945a3d612544ca8643238e46cc4a292810c8646cc4a28495066648a6615853b185946d6581853b160946ce32191b5236648a28dac2f30c8646d28e3c9950c8647ac24a8b9b24b625148e3525b892a2e6c321838500fe0bcc8d7925b238d26568f5849505ea4a44232899506664a1660a853f1855493e2548b00932b2e6c92789952282471a4f1c6451ca527864f0853b0a82278a4f0cd2f0a8e2782917ccab0a7632b28f5c49523d648bc8fe8cb6a45f12548f59285245d4a4669c928b8a7e33d2942c34523d54a0669c853b1a8947ae24a8ba716e612548f5516fa2de492a902d24b229a4a3a3eac32d18a11dfe29e8d96892b1f541b784950e2246fc17a872d8c86376224ac49513a21f5494086430e5a164c902877ea50314f42a48c19194a0ce46834e618c8a24ea338c64111f512563ea927b240a479470383991cc219c44f8864312761b041bb8e95092a44ca902c643250238d24f8c54b13e11cb632191e50e2201fc49d91bd06ee1ae41ba92050e5939863218e60a5031ae449d47d58faa190c9008422a4fb14f42a48cfea3b70ccc60c51b98be2) (ReplayFast.packedGroup 6 0xb4c32992c90e361a4c4298583240b1ec4985457f85a614ec2ac857f1aca194c34988270f6206949854cbb8e221cb490292e70a8614ec6558cc71976212c3fc811916ee079484c4cbb9976331c37686530e354b362cc92cd261b150c29d81191a754c2e1698388a61314ec6c753078a764bfe2a18b028e9b15543a652fb8dda1bbc5a652e78a763322902c55524094b8e32982d320dd4b36952853b068633321e1c3c3236941fe1a1907ea36b167430c428983ca0a2484e9098a2bf3a4c0be509d8f1220022ccc36f0b3142362a1915e9987150c84e4cb5822e0eec8464a9d8a762c8a54dc53b198516662cc83430b3214ec97d45998b324c1c29d8337169d166608c85991137150c9844599a59a057c03d92e30db224ec32186f7092a1c44189837511362a6c87e912703b61cac0ba8179049a17f428e8cb524a61544269856d02561b5c068859901fa11ec2a1915f153a16ec84ec53b1a612a763fc881f213a46d254dc54311364b8c36c893b0c862a6c1a68a9c95374b8c36c893b0c86125430592cd00f61bdc54d9253224e154409583130db21c4428e84d321fa1b5c87081150b5a436254dd2e30db224ec32184950e22226c54d860b06264b3437b864f25fe178c89386d90a3a4b9c87e8115079a076c0bc844708f61a3c40f87f921320cdc61752e98a7634ca44dc31325c61b6449d8643092a150c44d4cb58c864bfc59b86830e8211ac973839d088d32c623d8446913732bc65a8af3196612142ce889b21fa076c2fe85bb19621fe432891cc913729c497481e111361a52966d2e325b24b3418d92ed031e06f4091803d017a004c0228e0701f2111a984c53b17354c1e29d8b7690bb1bdc42e53058b421bcc3289303842e1772980cb73066e2d2a966d2cd25414bfe23886611c0d4bf601284b4a5c70dbc97147d58faa2f0297dc33118094b8e29d849525ea151497152f98ffe1f1c20252f794de0f2a97ac6d90e224bce30292ee9027204c5cd52f18e224a841b48021004a12d40eb52ef8c9a1c5a976c17d007a048a3d7c73b0f5d4bae625833719812a6e54d834d19654ba616982d114e14b9e2589226a5cb3a1434a52e3950a0d3465252e188de0bd296fc2d10d214b7623282f4a5b7101c1d58444a5b30c4c8828af0a5af2e7429e8bbaa5ab34dc1698b029027204c65552d38a76150c69d44a389460da2968c48521394b3e1698690a59b00440108122a597200c40e4daf8ca236ba24ac495165a33a2964c81d21421c82356c81f103a203c85086aca4f7194c377871a9a5f11bc20f4ce9a4f633a2675ce6f14ad33a667585450a7633a2675cceb0a7e34ba963c53b195548ce963833924654b1e51a834f168d4b1687f84e6a587140c6304e378e0e395c71b52c18666296285dc77d21754afe95f8bd10a062e9a95fc50b0a0a2e7295ec50518594aee2a192b98a7a33021a0c341065a0cbc53f52b5868a0d241998a4e9fbb01e403f80b501863f728afc53b1a6d44f689e85030a1e457c695513da27a141495a513da27a348a95bc07b003a4a8295ac4f51ae1483e907844ca5671b8c37486e518e94ac617a92af88de11c492952ad867e2d3a951c33f16a14a762d086510c314a2637486e716992e0e5ad83371705125608c8494a45748ac5e3855317711256596849523b548ae2ac85551755483e20a849ea40f48ac5c151db97124a628a2c52309852e262a2853b1711443e05a80bf037a3ee286cd08d004e42fe0b092a0a11b0c6418d8026a0ff0cc41a38a4e9ca71ba43738c029b7706f40be4a9986862a626b7d0ff05ea481c2784a9986960cc46084495892a2a641b78b2d252a0cb4689c5450a7630621a0ca6306823042688d20f089533ee1988343180d2a6659683311b592586067857292231b6c54c47ef866223ba2bbc33118c1125624a87ef1222344c24a87ef122225842bb834b1a2115de1e283bf0ae212ac2a890d90256044467d802721c602fc2bb4cfb8db61c4418c85a90dad258624a87ef122215c42628cfb12c219c429d91452545258667d87ef092a244468686710696258267dc7ef0ae23df424a89111ca6467a488d10f23b642fa3f7c7ef1add243e1988c808fdf36ec1e08cfb06964a2433884990a7615141e283bf07821b6c3888d071a0a243c48887ef0ca6121467c855909f2424484686810976168c37c907f22f94a266dd83c11ca633ea8a2c5451a0a143c3298485228a395a6ddd29d069633ec3388b2d2512394c32992a30ab21bb46dd4ffd9ffa213a951cd111efa151467c529d8a7633ea944c5451a0948f61698cbaa40b156465d51db8db61c446f3910e99f733ec6b7519d8c8237626b7cb2d1a2533ee67d8d0d8662312a67dccfb06960f043888d110b9237623f7c3c5077e1b6c38884ab1ade04443f786fb004e0c6436b47ef8b52168c3f74cfb9a1a0d2c3388b2d12c32584329853f1a223df467d855b0dda12a438d884d18360c2c3fd85a10bea342a84ac46b093d258629f8d0e8c37194c41a8833101e428430d852912c134366868d7ea0ff0c6c36b4d0d965a34327bec4ab0a2a130a6c1ccd506660d1460348d188ea0f8224ac49508de06742bb4495863e1252409c32d18551e6e13e8690892b234487f919d080e12546b788130bea344c29d854519f24abc6804495892a4674468879b0a7636744cac33318ad)) (q (ReplayFast.packedGroup 6 0x166654d85990a1e32f495b87111f12473c87e81db06a6472c84c87f7214248c428486df123634fc6c08fa6a39f141427e8d22a397142454b4f8995363e242cc51c18dd235ca2ccca9b0a1e166408c92a28b33143c2cc8ca69537143c27d8a9b17a146de02383cb229b009410651298dda4486097912921bb38042664a9b82322a6a287c53b0a1d42fe5108e6f161542a619f8ad8a10707844134dad86a24372287d0830a1e36b48418cdd1b5a42a41b7908322422c9c62b86e9217d36b66d692ad210544863719287217f079441350a9a10636b46b14b8395322e0a841c53b09f636b47fed1f7178936b608c85431b593fc619f8c509fcf1b9c3748c3a9f4f07b40fe80269b5b2a6c6d68f8d867e30ca6d6ca9b1b5a143c7c4c6e31ae53a460ba91049b730cfc6004daf94960ccc5324dad8b324b4a6b9ce69104d1fee18586ef0ff52a6e54d8d729b5715fc38e4d8b8c8611326c4c53d1649360625885ad238d35ee329927b229a18626b9c4fb2501335666a8bd09ac72ddc1a291e896ef47e45bb4d61a37a2f126a3cc5324923062686c27d2369338619b8ce099af366c9248d0699a72b641998ac299770ce46594cb1a41246d258dc0e70d1a0abc6e04b13867e158257bc53d189516661b78598904f1c1c85490988b3316644138af7257214f419c8c4a95ef209c54dc4fb2505209e2cc8cad09f60d446a247ed867230aa2ccc54309f64b1c19b8c370ac30d4460044fb892a13ec2b08c590b3234f408c8331179116662b084fb092a161629e8d7a8ac313ec2c285611ae62f322b0c1190b0a13ec8f2416b82d61fb42b04585904e13ec2c28c9b0b31244e4898d808b33334c54d853d0b31244e29e8d428b0b12544138af5023213ec975853d0b09214619d8a76904f13ec413885119a614fc5c58331183521462c1882795ee0dbc2ce84fb0e221cb458d8cb119a6209c5898ac8904f13ec58d8827187a0cc45d6482789f62bdc388872d16360dbc6588cd30ae21254376855b10a2079448988270ca61d3465d8c5e90a313ec57b836f163632c4388872d19a6156c2b88b51179e214432981e11226290409785fd0d023f9a669cd0d177521465d68bcf25f62142658cc6306622f4a58dc7110e5a2bdc1b7857109f60c4c96c891321fa076c08c8175071a0b2c8908ca7163614f469191b718592c6e58d8d611b123602653d2791a8d2bde27d8d63194e13ec6b18cb10e221cb457b8d8b19a60d0c5648bad179e156c169865325921a42669c34317a532f601090be95ef2bdc66b8cc1197a2de466981e50dda21462ad88509b172eec58d8d811b0a35840f282d31b13194c2bf4b1396262cbc4298ade8aff1674425884f0ff21e0c407873b0b7e0a2c30b857f0d25214e37684a90ab6214a6b0cd611b02496c6c24d63823233a408c84fb1ac62c1658d853d1609358e27d8cb11b124b640af87110e5a15c41c082c90576358c29e8d231a8e350c2ad92e29b13330429e8cac996313ec6c48cb11b15329e6539299065a36b26c5cac924c62bda658cd8b19f632c26c5c59d180e330465e8b7909521bd43f5c1e506161fac3fb90989b13046442e4d63866e312a689cb7919630cdc5a8493d8a7a24f25cec07f1d212a6e29e8b9c8e9b36ac6d78db88b0b30b419b8cac810704bc04144fb8b0a13ec64d85430b330cc491444fb892a13ec2c28af51936226a2c2c4950b0a2a6c94f8331253516163a6853b21061d342cc853b19621c442c2872d0662344a2c2c5590a760cc456e8c5303ca1fcc2c24cbb825e17f41058fa699630cc461d45998e9a166429d833118ad2e262a18d588e9b16643888cb10e9a48ac65d872d171132ee29d8bc1178616143298ffc8e9b13ec2cc831325b2244c87e817902ea076c08c8571071a0b2c890853b19761d346744cbb8a8634d2658c599254a166498648538616214a431c06125f2218a58ec7c70ffd2bd637d86d90e220c4c08c92d921fa05e408a8175071a24ec15d824d01c21a94106864d0602009405e83cd153b473c2234a9b89f6166424a831325b2244c87e81750ae20e34890853b1b1e31346b1920b1fe1244e489813700420c6c95048539f1249ea428c653104f1c6c3f9c5d521311f5601092ec8e9b1c4439692170b3a194c3ea87212592212c34987f9101e11ec3a647d58a8647023a6c5bf0c2e0eac203844689f71f5427d874c8fab13ec2c1474da52a0d0c5c44583823233a227dc49509f6160c54d84950a761d322c1c4fb092a046466144fb8e221cb427d853b0b06332227dc53b104e1fcc27d8343158d13ee3f9882709f6150c3ea88531efa0eac42892d090a70d0c5cd48278fe64b3408c853b25fe150c69a81a50ca6472c90288268fe74b3427d853b198e194c3f98f7d0756472c428c86d12391fce2a18caa89f71c44396849509f61fcc29d8d8a8fe713ec24a859926122a6c29d920b163a36246b181a50ca61bb438d920510a51d361a18bbc8b0b2b2c6b286530e4115fe04083ab080e32c227dc7110e5a4b342bf8af5153a1d3429d8b111642069427d86ed0ca61c6c42887f3090a161257ac53b15e915fe96687110e5a32ec29d857f0b07423408c8343178515fe29d82d30afe160c6b28653034a1c847c683888b0715fc169853b0dda4b9c3ea86530e36213c429873b0f621a4c2c18388a5cf4b9c08c91eaa5cf) (ReplayFast.packedGroup 6 0x36745e28d9b03ca0b4c32983b323091c6e6c4857f8d5a14f46ce8c550afe366a356c53d199517766af85dd196d15fe377857e8bbb355c69c8b0d0e2215746ad86431cea0d0c5d3455d85a6194c35686908a1f42f424a42898d5a1a3a04bd2b7092a159442283770dfe0dd4327836f217a025c3bf8495256e15941bb86ff06ea2114327836f217a025c144853d1ac10e268d688c48513125485e836f108a193c21386df0a7a335c6658b2505a6460c4944097961a249465b890509f6356c2c982d3033e1a443d783888107020c04b82890b31132e37a85dc85130a2424a87111bb219340d986a507190a2e0f287f285130a2414584cb0a7a32a419b8c28899714f4254855b0a7e44a460a428b8a1e152460c833719490a26144853d23650a2693a8d3a812f020c24a84cb051206cc14584910c86164c0ce857b019e11bc23b8473088a112424a84910c861aac17c92490d72444c04b83cd0c1a00948dc428b8b6a0a242ae87dd233e0a2c2ad853d1ab630dc329812f0e351f766cd86531a7235a4252849503663154097871b0aa214842c8471b8dda437438d4289851216d63bf8d568513125438885b50c8639d42a787110c8639d42488288851714f46954289851614f40408b0d05122e9a145c081164a2f14144c1e50512057c0bb85930af611dc35582cb21324274145428986d2095414445b58aba16d429e8ccb164a35a46cd82d30dda194c3ee8bc503ca36aa3eecd690dda2c94665857f8ca60b4c38e8e690afd1c8637686ef188d16d66958b0d196e356c3768d390ab62a6c0ed81e521fa2e9a2aed2771abd153e3218491089235b4237872e899732f424a87110e5a132c3f5815f0a9e157c2ae853d1a4e30cc376855b095244822aecc510aba16d424a455f9b3214f46ac454f8e221cb42ce854f0abe14f43908d29186a1bb42ad84a9025e13343f1882b061616d45d247218366194c35686afa32a1a422afc1b30e221cb42af86af1646359c62986ed094a17742da8bc28d5f194c49487f70ff2428440f868f08f61c842a891408abf34845818d3718561bb42af83311735157e329838d21fa0b2c0ed8daa8a9f153c29e8b0f1a5a30e425486f50bba16d45d4454f916635aa265c7110e5a153c29e855f196635645848d551a4e156c25484cb03b6079487e8ba28997349c3768b0905a61c7c425884d109e1fe43f2873b0b82132c1f586948abf14f4388872d0abe1abc5858d290ab61f743f981db03ca43f45d247dd9a521bb438f46af8b3a14f432986ad0d221a3c3ee91cf16021bb42ad871b109621343fc882b0fca24741f586ae8fbb1ecc1698ca88d5b194c96485290d591ece32986ed0ab61c6c964884b0fe61a444078d0c8abf32e419b8c388a9f153c6b28b211a6a12941d984b90fba1ff42e0891f03b643f45e0454f920212542a7855f0e221cb4664833718a5157e32989290fee1fe4850881f0d221c74376923d1621153e388872d084e15f40b6854f1a4232ac69b87b325aa194c348881f25921ab43fc855f123a0eb420649019ad63664459cd3b094a0ecc49487df8ffe1f7c25c48918af6122c2cb47eb892a06cc96c92ec8bbb16743f545b5836643f41c6836b049a03841809141059b02f42bd408381060b342ccc5990a7a4a2a2ccd27f1a710b361bb8cbd256e04d41b784950dee1c446ec864d059a14f429f8cf115f230544868ce70dea2414254855125ea2a0409781e1099a224484c42cd8e22376432683c70a1e15241d98ca5183233e457d92f5150a04bc16686a51f7d143e7c48caa810716d41b780830a7a0c9e65b8337186d020e2138ccb1b2e34e45928d690b3a129404186b90dc21bf466b8c551b260b4c3288691103e208441587f5064e1772041c94306ee125465e92b70e2246f45e286df25e2166436b91e506ea15442b491e30a1e0eac04145b5892a32f495b87110db21bdc97885990dae0dbc6578017001600642da89010a7a23fc467832d1b4a22ca480d0d9120132be36c86f706ea1c4465786d6810734e46b4808318a947961ba84fb02ea164a86cc33711ad3e2619b8c2a995f057c36c92b7092a1c447c490d90b6a00441e68cae920b241439451ada35a242a8e7c4a7249d436624a815f09f616bc86c91a10ad2478c022850ea3431ca42c9867d0f55467e25384a91a553e2653783a70a1d369687e85fd041932be28792af1c0d16660af87110d8e12d400c8a6f074a0dd4287c4fb088e05dc04985930ad2034227dc4930916034224ac50f092a166427d8da5195e04642878599092a161469e4cafa3422f222ccc50f092a14ec62685990a1e12546578333253d32be08c8cae9b1b0cfc1a58b52995f143c24a8cc2979b150c65745998a1e13ec24a8d8c8a1f13ec28783130b323e248cf8bcc9f13473c2888f88a39f47948e78f890b324a340f2833318c647de3718826a3cb3e242cc850f06264a8a8e7d1cf06963e228e7c50f062616647c4836f23a93e2627d85990a1e0c4c2bb8bd08b3316641a58f88a397079491f85bea2f728ec7378ba49adf4b846b74f898a1e0c4c2cc853b255916667c484fb0b313e26287831309f647422ccc53b23ed143e287834b0b31143e28784fb0aee16626c0c7010dae31762d6917a9537194c169857f0e3516662878d8102322a6c2878599067e31726c0d2a3153516662cc850f25ad))) (q (q (ReplayFast.packedGroup 6 0x25c2c8815f0af5243e27f8d268abb32a4694855d1a5920de18992b7010613cc24a8377106e15941ba8e77144120de08c80830fda0a2e145853d09fe34aa3f6c08309e6432a3d9cce118f114b624a8313185113de24a8597092a06ac1c080cf0af6163a1dbcb0d09ee2c62145cd3909ee35a2041c71101061b741db87ed0e2e0a2c296864d06960dbc24a81b30dba1c446648513251248441c68e0f22821544390c71f109a20dc72b452d892a020c3f686dd1122144c14583b70696492424a81b325120dbc383883321421f84296838d059648443fd8af9225d14b69448b57158e2fac2968bb285171fb4388849501061b7438b87b3051619340d98cbd092a06cc28c87208eff3f3487b8eb88e4339bc198834714c50a2e24a88910a320dbc145833118f10a2e28c87ef0a261b74924903503660e3416582bb06da13ec8a08551121e1c8438f884f0e760a2c3bf8b408f671c4404186dd0fda1c5c1db87b30c9a2c94664c49503661c4465ec5971c1e0e32592c7ed092a020c1db87b30a322c923d9c7b311231c4424a86dd0e2e06cc2cb8591087a11040ce84c302fa12ac1b788908f671b7492484950a2614645db8bed15a22fa45e2836f0f662fc265cc4ed1c3e139a5e1cc0d025e32fa5bbc6e30dd231fa589c53f17212be65e1855b17691fb657c834b0fd92c461a58dac95f31fb41db8dac8fdb0edc3f68af90d922c4257cc3b70e22020c36e8b7724922be408b87ed0956130c5c186fb25ed2be658987ed15f22dda657cb910a7e2f0257cc495185212542c88597033a123c2bd489191222be2655c01712d130a60d5817509452dde1db8b830fda2aac24a87111bb219343f68b1301061b7404b8b771efa05d45e3c43d0b2d2dde24a80830e2237643f6864d0dba2c4c593c09715f2057c2bd848b02ea165a592cbc50a7e2e52591c0bb01720e0255ccab917d1025e24a8711094606740d5809696270edc3f690cb17052c468938b8295f305d42c84aab8d92449a54dc37706ea1c4424a86dd0e2e4adc5108017254205d42cb843d0f320e22510c4fb0b1e165c2b487aa8fdb125404183b70a322e0a30dc39707c9185e2ce8616876f0464041c3b701063e3429e8ff08a5b156c29643b7892a1fb404183b70d820c4c30d8a21249214f474683331165288618981b306de1a2c5558ac3069242fa30dc7ed076e0c4c041836f0c35265625384a51acd0ede3f68083076e28844ca8cd30a7a2a6a4cac36f092a2aac29e81b3132a1b8c841833f19d526564ca8bc6955706cc55586e321062be47378a5295f31a2c0d9833322f52aae9268ba894430edc0418a210c37186c29e8af906662f0c8d18bc68c37334c588861b16962aac61c461b8dd20ccc5d28ba90c3638da588cb9b1a762aae0f291f694430dbc3f643b78b3a12543f680830dbe2aac9248a2106de2c4429e8b2715f60edc91d4b118a7a06cc737833f14ae2c4462b4a21892a06cc7378b1315b20cf45104b13892a06cc737836f067e30e45298b118dc6420a555c7ed01062aac19f836f0a7a2be662991a318ad2aae8548aab067e30d41b78c390dc6395c30dc7fb0c36209a555d1c11855241629e88b38a9230623f6c8b30fda0c4c55580829167020c3f6831323fd1fb645980830fda2412563ccdd17811fb63f68aab8a7a358a54dd287158d241604188b323fe1fb648287ed0a7a1b7c34585490672351a3f6c6df24921fb429f8337182924166dc86df0a7a49242a48ca4916722cc041890515360d1429e91e895370d148f64905810622cc482853d16ed24168fe8b729167020c38886df11664bba47bcd370a7e33ca459cb13116614f41a888f692033e9c87e48f7999a331c8d18cc891672c4c459853d242522ce24a8b13256e22cc29e83770672235c6b986e10dca3f9c627856506ea13ec8d048b38a7a470460247fb8ca63a1c72b477f8ca61a4230dc27d0c3514b62549114812f24040be40838106025c29686c124921662296c083012e0c4c459836f0a4e1dfc24a836f0d59149e6ab8ba7186e356c69c8d5f0b3a1bbc32987fb0a5a149c47b47fb8ca61fec408884d0c2e14a493d49018e2e11042c948b38626219e3f992410a7a46f23f9cbc50a7a2e9a3f5cde70b2d1f762a48ba28f5f00340914097892a42f404b45bf80c23bf2169c653125217548f7409786360b4c04b8313099616fc189854e8b7f14f4668454f8a7a2f02265d2511745025e18d809705a70d943f54097812e0c4c184853d0b3a132c58882d315b9132e26583b32395132e2ce8bab169e0b4e25286f50a6624a204bc313012e2bcc561832d15b10a2632891a8812f204c98083431952300425484ca8107020c04b850f0b31025e041850f0b6a1ebc1698097051214f47fe4289892a357c69c854f08f612446ad86530511153e4928495256e45042b1819d0b7e190c88f854f0d56024c3bb47af8b6a0b4c36f9249012e12543cdc5bf0d5b14f46ce8d9b18aa194c356847b12521c6e3fc91cc8d5b45042a8927b10961fe449445bf961a357c69c8c371ab6194c2df847b051116fe329859d228215446bd927b2592212c3fc879b21310b4e04b85dd0efe025c2ee84950e220b4c3218e750a9e14f40408ccb164a36745e281e5076616fc3fb880121421e2491888671b2617ec55542d3812e17746c480970bba1c6c356853d0bba) (ReplayFast.packedGroup 6 0x339e4d8854b18650f2602283c8973b03e455d4b8399ce31e46758d2b031e1ca41648b8306f230345ce8d39017a06dc1a1834d16ae297c1898af103ee0eda69cc2c91a5b1a0c2fe834d14bd34ae47588e70ad234ac6868c0c9a5733742c48ceb224d2e765ce8d21986633ce29e8c50973b33ac47588e7173a1ca471a82c9031e34340688c0d01f2163c28c8cdc973b33ac2c48b9d18a2162c2b488eb11ce33cc71086ab0c8614fc6104d0d836a2c82679c56b11d6239c33781b511c933ae37b8c7919cf2e0c472c351181919be33788e499c307dc5784cdd86a231e25ced12718f12e0e0d98b43936215046284b2186e60dc40684a99854e0a94171827890a702ec05e868490a3032c06686848fdb18c457e85f080831804020444b80f201fc22540e981d20282338c1b31cdd139e6c191d485fb2e0c54c8dac85cb06bc1c6406996421fb2020c041168601a417e820305ca2bc41018641054e214c15286db0ce221445ce42e58082190403482fd04060a9c8798af121fa1a7c2e283150232139c73882e499af06540be4cd38846412a338c4491c1e382c3384cd182fa040c71f4cc9808a048a24dc0b70192126a293c4b107510d068c3852685cb0a9415382e504f10bf65a1834080d32d0c02083410c821b6c49d8717022a01a417e87ba997b0d4c65ac33f149d32ae0ba8bc7831e128a17ec2fd178d32a612d8284994f010c10449d380c210020dfca33037e1eea331c6630c61139e32085d1008a139a2c0c07f0b01139e32084e713a5328e60890571ef20a048104c11982209f41418f7498233dc413f901a973b190436d86a90e2e396c17a83bd089928a638b8a2902f928de15b827085fb28dc15d82fc9687010432086db0e2e2d0c36d86410e2e2e740d7806b0f7622a45e3ca33037f456c0df827f14312e7636d86710e2d2d0e1798b32967b072c13b419386760d1c5ad4109832604240994b27832a1ce258cd04d1e8e08dc83546718e9205f22c0c399004d139e1cc85d085271a24164873284270bcc15340418c821b6c03c86710082046414981b30e2e084c411803f04062c648a085970a42159c2b19256852732740bd86410db61c5c4238525028e2ab2109c6410db61c5c36790fc8393129c2528c3a8083139c0e4817b0ce21b6c32087170d9617440208e791cba201c05041c98ce21b6c3208717193a201c0bd8293143201d401f870f0d16211c72e838d0412028401281c90426109c4de904b0f6e013c1588e811c0e00140c08aa700ca113c2c047bf88ea13c2273c64109ce17cc33886db0e2e1b2c2e88e8f193a05ec1c68e7b2095139e01f8671193a190436d87170e1e139c0d98e5d071a082458c80250392450486d904a89cf19c436d86410e2e00fc2738807014205ec72e44e78ce21b6c3208717007e327404d8209004200941098525155a44f4976838b035217cc41186c30d9a1efc2738ded091a1aaa273d1891c66139a510ca2115a12c961d2841c9643142c95e46718ce20dea166c0b905992c662488e929613208c38b4b03924a150c4a7468985921a22580c47307c525ae4b58b4295f32ab473a4af59e4e41941f790688f7f032c06783e30f7d2b1e08790ac95370e5c3904a7fa5a6329a51bc0bb01720dfa510cb6f04b62fa24b5cdcf04b6328a4a9c6350cd209c24a3c10f004d1c8618a8317004d138e371872089af138c26b86d6921f02ec05e8688914f159c2c948a5955a1c5a448c5070a1a3512433c2c104f1214e320852c90a30334736483792a6251c2a989389027026c22447eda58630da3d9d2b30e0d1ebe24083fe8f37214460346ad8d5a0cdc1a68a628d5b304419d8a7e8bbb0d4460945b5a0fe28d419b8a36820b041408386d68aff2d7419e8a4a8abb040c0be450388fe140a296c6db1d05149e3728d768683149c1a04503875e140c83a43418682481a293d2b52465143e36d84ca89ef0dac6ff44cb8c7e3a0a1dbce9121f90e2628384ff1a59025e0418511012d0c6e329910c812f020c279809711220c6c1c4850f0b690e2624a808309e6025c0d98591063615942cb849111220e2428786ad0a4d0e2624a808309e6025c0d98591063615942cb849111222bd43cd431b892a13cc0d98591033a165c245836f0af506c684c87f7035742843ae41778a0e243a04bc08309e6125404b8643092249242cb858f0d8206ac0d884a302ee0c66224872f082a436a0d8c49524921b040d581b10922190c1ba8569173a0e240bb8448812f025c288808285a7006c3d74097812e2e0c169808309e612543888dd90632469436386c9098630a45e3431985a60c6404b808306362c2429e8b208637125485e859d0a0e2b0c5878b0b16022b644298b02863312543888dd905a6020c27983b7217a0c6424a90bd09950c6636a83190636045c26183bb087a438c2c7819d0af5132e36c8b26876f125485e82d3012e020c28384cb102613fc2ae42d3812e020c279849505a61fb445288a7076e2a6c65a86d509850ede45388a509e60edc4228fed1c820dd423587aa85a7025c04187ed09e60b4c4334389a54232ac1b442d395361b5418484c307120eac65a896b2396231a04bc083023220dc04b850f0bba13dc59e8b4316820b4c57444f7906e020c04b850f0f6620dc18980830232025c287857f0bb9025e279852d092a13dc24583130dbe)) (q (ReplayFast.packedGroup 6 0x9f47ae4f039eb209fc7d14e9f828a04fc7c9497f80260f8a01dc03b229d255e0ca8368904b2d4456f81e518b118ae369862b22f1069641281a5034625da412ca77034225fa0b1c10d02c51ee625591c688b3191c1e0844a84c3039c130440d8a721f6403743d780f201f47fd4359818602fc28c85150ae5097e3238fdc84bb3a7c12e8e9d04fa3a8212ec27f05023bca0aec36f05da01ba0adc0c1017e01bc1bc413192ae3ad2093cf030c2a3c4a044c4c1079902160c280ff072a11642648535026220941eb87b9214a0d640ae815b081a097412f80850112049a29cc07d00f614e274fce9f1de20a0c78a4dbf827a3b8a656c6451bb127166568547138927b6949891c9377497c4f649b9937632542a389b89377150429d89ba9b0b27f42a38d8490b3113422483ab080e2162660d2910a8e1504660408d80fa01fc0464d7f81da027a501cdbf140615046bf48e98db623a2137caf1008609ba7bfc2470be135162a38d449ef3105c3174f758be2181a7b8d0ab00dd1efe3df87289ecf17c43064e9396960cf451d44378692294a077c43701de119424e4e9183661642299c5330b7127fe4ff8a089d1f08ac1294e8d8ada38d235fc6b90d7e015402c84ec855f039c157426f84d609bc1064e7b8de64c0a73cce690be1074e1628b390446074c87e4e6d83c24262734c2c50f590e961d28e069bbb1c3473a478d9df60fd481442d9802237720f3c3f920cd03a61e084c28097012c02680511d7500b606f82ab038a00b413e823d05b21e340f34035806a03a2731c9290a0a4a4a72cc5131c8301142614e3f88ee1a12331c5ab0cc538de32b86eb221938ce24884449c530b141114e21858609e270fc46707cd37fe2c780f90b211d963b28b5303be2b823b2c1e303c22b0200ec0d1003a088a0cfc7650982067c0a3468585921a120a3c13d028a051c7604de5804204726dccfc51d6e0fd47e04d91803e0f2a0cfc19f0eca13042cb8db90982165c2c884690dba36426dcc7110e1a42cc6f0904b071936b60eb82709b5709fc15582d89b4b17346b34d9d83ae325a6c8cd91071936667568f8b07ea3e1a6c9d19b0f6d364638b843d1c1e03ec24e4d898172033424e4921801e36220cdc19b02711d8603a80731ecd0abe1578761124109860e2827d04c1362601183ca863b0094011831c8ecb067c3b28d8381e60e3218ec31d14dd35ee91f891e9aef43c42bd42bf8c7e37620e8c1d1057e088a621c63b188535ce50e82529adb19141504d6b858e08a26b4c19902710d166b48bff068a2d226b4c33906662dc26b3c04704213596237841c89d71b5436484ea9ac71c3c31e8dd88e37194c38d90989ac312041d8886d8d1e21b42dc47718ee20d52503d2930b8127fe4bf89ff140e0cfc4d64d2da35e199c3174a019012213a4ffca010c0627fa500ca011a59357e8509136940317f450087fd8ffa213c89b47fd8cae166c3fe88091a731cec2dc8e3107d61a3a696c605140933ce89b85d50f011abe32986e30eba213c39d86ae99bb436c9624c6f808e1602136c45b08aa118c844426784da099c24a47d782f205923cac7d70f293146078859683b309d413881d90c5d310e2d286309707015c029800b002e0be41298601042122e633286308bc3085c2f048ad916a2e0c45688b51706221419f88c5117204aa5c1c34b06622214477812b0aa6235a4a7c3310686232245ac8b50662234a41bc8370255249e24290c89173154c45c4837910a20dc2ac8555124d252e4118dd8927b24ac3f7c7ef118924ae1a5833f1159246e2a884e291b704942ef4885910a253c19f88da910b22144a5892b20a224f448d494b929604ac02c805700a6132409f8f089297236c19488859706221441180c9016e016402a80530c0a127c4a58fd11d760fe41fe8fc921ce3f4a4a5cb83110a181406480b7093e17f44a586030032002c8a983d5079a41444954c338c1618ec6ec4b838676236a58cc63f1cb11cbe17a864313a21cba4f8c7151c51248615789208cc718e433149e181361de2475c9f113c1081632582048c5b18b48ee47738c8e39e20c6c1010319102621e9134824f0134093421d8bb23dfc3b9821c880b0bc417180d08807102463c840306a20dbc60644039706100c62888e719e630cc2c9856b0ad214fc2a08c21136210141b88d9102221ce2202c409080923a6324893a902f0114883811e8813100c5c185970a323482201c4090dee100c6a387c38dee3792201c7c3181a102437b84031842122c24888eb11ce13ec2b58d2d0e511f0e2018c210926122c47588e7164110262018c210926122c47588e71642101666e8c0c8807100c4a884088807100c34e8c6e880731bc3278c771886100c213847b093a34e405d80b901a603ec07a8c790d0604e4202851908131524619440598ee193c69c8c7909fe174c21388e918a20bd42f585f50bfa319c52f83b100c2449458c8f291e1e10140968409102e1f0c3fc85c09a731a3c74286e71cc531be6378d3918f2125c20188eb11ce2c844724d478b0e449a637cc6f1a73494c2c390ca98df31dc23d8c79108a310c37385010e0e20ec39d869505962e0c1c688e48f8b07dc87e440388f615a423588450e52494c4968c430dc231e463784ff07aa1c1c41d88330f8a1f842018c51095204fc2674d2b81f60e32675c64f0d1d) (q (ReplayFast.packedGroup 6 0xd3e04b8bd6825b19b40d38be7069e2fac3ee84f30d262fa472b883b0e761a5416588bf16fe196409648bf8d263f545f446938fba153e28c854f1745128638e84a10d2522967ce83ca8fbb1f745bf8e91025919b623d854f1746163c2c9851917d219b409647e38c9624ea096c99f0a822f02094c12d025200221a7c7e3117e23043448be90a321f0c5d1834f0a922e4427d83730f0f2d5c19b8b7e869f1f8c3448be90a2e2ecc929864f0a322e8c4528787069d22963f1868917d214645d187c3117e2304725926e8f0f1b64386912f17be1bc41ea878717ae166c1d98fad024a16e23f1c8bf118237fc2c8858f16ae1f8c929833f17d11f8e2358f7685d32c2426141a7995e069c3448be8834f0ba424886430fba2dfc8a081a71bb11f7619b8b568d130cfc5ab466d836649ca282c6f9224d13f62a58ba2892f1b740b741a7933e1c440d38b6b02aa2f021a7c54917210ba6174849117221f740ce86dd1b9e0d3c174848f1aed0d3e36e834f05d2161c24b8dcf0956396486688a4869f1f8c2888be885d30d3c27987e317d213f42828bb305d22e8a1a7cdcf0fc62fa46e688350ff219b430085fb17ae2f7c2cd8919172216e41d583b31c662e8c23786dd23be0d3a336ca450fc60d4c5f442e9918222fc6e785970fc615942b184ab1cb20ba435586890e0217a433680a70f5643ea174c1911ee6447c174434f9b9e22fc46089d3069e13cc6e787e317d2154490f84e317d50d3e2cb8dcf1d150ba6174834e9d17064436e8d7693a712ac2898e590632130c2cb817b0776197487d8f8922ee13b23f1d0bd0bf22ecc4e9851917461294279855117be44b43f187f90bfe2f5c2cd8e8a9f5b166c2ed49d393a617fc5eb49d38bf22f7c5d983d51146274c5c884910b2e181452284ff00c2459c79f49d38bf22f7c1ea859b076224643ff87c70c0a291427f89d29b9f190c6574dcd9cae2fac2b2918f17653726834907a957312141ff4a7b8b7642c448b434f957229ec522834f16fd37166e28dc90cb637326e2c6530cae37126e5cdcb1ba219446e74f5b8e0213b2455c673115618dc31f8afc9e07166c8e48a011c6137e632b886c9a47143428384ff1a451cc6260912880eb01d43984089808a02226f4d1251e063d6a584c58f21761642080c4ed020232e2555c0450982441c0914917861a0c8244ec22b04a51e5e0ca83808d671724305469b955643f234cc3ab1ef90b7631e893a832f18ec7f640fd83ca1fe43cb86b30b7501ee23b819d02fa01ec44e869924ae03f438a86991f5a0b240ce872702fa227403d82dd0d36065c69584488d371b6c36e87150dbe13ec894844c85bb03f40be86dd0e2a1b7c0818727033a0b2423b873906ce37e4900841c81fb1a647d682c9033a1c9c0be889d02061d2403d847707060d942bd918905ba24ec38080fd0dae134c69585968d330674393878b21ae2274393817d0e921a6405b84770c9e2c2488e91590c7a12742cb84f321921a6c583896f0902245234dc9710902245a34cc0b70e4e1b646ec82dd22b217f431f8e1107190b7639384771bd2236434440fd98ba0b7401b86990d3603f27d6cfad0eed35ae2f58d6aa25f1bf42b490d98cfa1ca2459c46f11652a6e02c8a9a9f973ccc2158f309513155c7e5440fa1b2103c5445129808a48041e6512581023c0c7d082831f6500ae015802f00623bd2890c3a107c144560088021023d38161628e04a1ef02ec930440f875e103a873c115021e317286ec0451be543661d9840ea17f194c8da50b388ca1072726c45b1c9942a601e817ca14b096c94e509d820e479a30cc6191fe60d6a844c10302c910b62168f449b83040c6e0508381d6335601e809e89cf139c66a507d83ca33ca35cc6b90d86429a7f3c02504e209dc161916c9f13124428985970b1e1aac0c8808e9ec719147c44df78042003c106448389061a3a1d3c3a70845236638784308cd319a46fb467f91b219fc4228fe68cff19fc46cc6e90dc6315a33fd07d0cfe1ba462548d78c960a9a459c3991c0d19fe33e867f0dd20d447f3856512a2236446b8c2b180a0dcc1b78f63116541f637286e9189d41ae2a48d009f3b008c009811c96632d04598848315fd3db603f846f1ed93bae8358f9d027e3baa835c145027a3b0a2bcd0ef0af121d636d8874a0d338341fc8f3e9dd316ac2d286069b83062c0b242ab80e20aac13f8dc090db166c4364147828e3ba282bc6490ba14136176838ca05b06742bc4d458c7e09ac31a49bb9376152c6a2501b8c7a192c24a4fffa5064a02409c64b10253dde1648f76887310e481647d782061f5a072c53501c93f067e091389177429c24e42b7856e22ea7fecdd90c213fee15d83009fe303cc035422b858a08aa7f6c5a50ba10e8e2f4857522ee1a0c30383a30c7617422ebc0f90d3a11ac2eb4fc18c7e0a9a55dc0fb15753efe59284ec833713740cd4abb857a2aea0ebc1d704f13e9e06680b9093d3e8e39a82de9f370b240c78b9c9f27004c866494d94de25321d2c46f0749029e05384f09f1b179c7ff4f898c8623c27c3c0d10cde38d423486aa9c1b383479a83f320e938361f583ef1e95224628888909bb7010c08f4cff8a8233fa6eacdd51bb604fc7064dd5828a04f46ea4f5d89be135436b4ee99eba3ba409f8f9a9ebb052483e4f59867231b2781cf030502) (ReplayFast.packedGroup 6 0x328606280b700aa014c45681190372396a495c757125609fc06280b71941222644490c8994304645f3c1b907191d5e104805900ae014c3ab88c5110a146c1fa86b504a63faa462c27f002a002c462475784fe00540058757118b196408f4757841e016402a80530a4a0fd435a90fd0daa2f9a107c0150016048a104c22d1046002c00b820f0eae328438b85cb04121842107c22d1046083c7048e74841f083c462832f11dd0826411800b002e082472c820c92ab09fc41180c7016e002c00b8e75071a0a644aa830092b3016402a9110841f0cf44ac42098016005c10782089c5b190c73a420f9046002c00b8ca1041d25661a988ee8eaf1d5c11c8ff692ab2444106488787de401a43ec8230db242f4302816f10fa208c8ce487d8676220c27f887d2186015400c800b0796221c1d88fcf0676430c471494f84b632c2484c3d50ca23d0a481c3f91d7523fe02c805512aa25641ea86511fad238e02c805500a6241c2c6877e91af194496748b18136235a430c6491bb109fe13f88611161232609f8fd291630d4419b88ee90d721ac2a0894291331294378859b076614ca430c0c7018a21841c048818b360f542dc81251c61218686588610c0a180c2fe888111c622c485e851911a60f5444c48b18192031405b849f11123fa244cc8df00b20154029801900160f3446783b31e5e04fc7e44881866e09fa430c86104fd21ee46f891d11cd218619b888084ff09fc4a788b084ff09fc43d475780a63fdc118861d846a3bca13fc0c5016e015402988c903fe240c13f8147036e046447f86b50a0e0ecc7e7813f1e6909fe46481ff0eae391405b80c703ee0c0c44c89030dbe208c02980190016022430e8907076623fc08c8861013a24244c3813f1dbe3a6c13f8edd0e2e18f4728498780b201540298eaf12170fbc7ca490980aa014c0a2813d02e705cc74c490780aa014c47ece9f1d7223d609e8ee08c3b006446481ff011213cc3ab890303ee226406280b7130e06dc32e8119088e113447f84070c7a241c04188f50c39232602b805304a6232419f890b0c06391405b80c706061d5c3258e2c8eaf240c7228909019202dc02c805500a6006400588fd093a0f2c1d884810eae1dfa716c823226a38b272cc6451ce923d612d88f49c8b39647224e5b8a46051a72cc33f11913916485860510f721ec19d88c89c7f1944347423d847a3c3a71bc59b0b7138ce37386e911a518d61228f74858718bc31a82c31b59383616086c099fb033c42b44ed8dfe33f42764dc9833a24b41bd4bbb9f820a7a22bd22b1b922eea157c457055d37fe078838c99531e246544dcf88ae118c22e90869a7f34fc2a192e89a7f35f429e8d3e9a8b01c403b8f6888df11bc592437f817e14e41bf4bc18dce2f02544cfb31f8e18547e145578aae2a247b0842f1fb1114e229845708a241e20c8c5970322163a68acd4508e22c62131c1c70562098a687c58709310d963a68db081af035c4ed85471a1d058e0ca836502c533be67783b31a29373635480fb1c2211ac45d4dcba0323dbc13f901e9b932f4c2ad8bac9b8b44c4722929c939327248694dc1a486152c9364ad195d20cc45684dab8dae041c4a64d9181f6127a6bbcdc51b9535b6686838c9a8f008c72d4d2d8892458c22249198b36246235bc4f90952154c35b4cfd8dfe0e5c5ef83e2995f00346c84beb831e102a4e5c9cb0a82332a580c54113452726580903c88b713bc7df442b8e6a1d420b5c0730a6a116c0b541f983d607e401340b18856114405840d78a8a1534502409181ae02424e2c9c50a96150c4e44be9848e44e414f4be78d9213b2360c6c90d821b3c36a81d68a17142c5a84bdf8ada39ca5ebc10b026d0436086816897831ba43718c48976712142408cfc915716ac45545e185ba17823dcc6dd0f712e8e06c8daa972318e469640978b6e025a041c5b7010519fe2be867e837f2ccc0df4b7f8e4e38fa5b5c6431c650afe38782be96af0bcc6b648b98c7222e21a0c7050681084e3228212963705ec8414b1382ea3702584c6ff1d191d860388760948b12ac72c474781b21d1a4a9c63912a5274e22b8b1a933f1be48d3421d856a08721dbc313076d0b3e23082ce86831b8c1a0428b8a220a2a4b1c643236122fe021912a86cf0d9c0818b2687eb22fc70683f507e20fb479948bf917e258c1fd83f71e79258e83883fd1e5d22fe6e49072911b14642c747dd822e044462e4787858a08a2349c47b0d291a2658e90968bc31f8c24a457985ee0b922a7c1cb1c4113f648c83b125f10d3e32b8b34834f06442bc412d911a04b41a7899f0d122fa4893851909f904b63448be9025a15440d38be70dc21bdc37d86f916ae2fac5d98bdf2392195c42687f5117e0f542f08a44869f0d3c2a78bc10f0e1a245f486d921e21a4c0be90a90fba258c2cb434f869e04b42a7856b1ead0d3e2a78bc10d122fa436c90f10d262c4c323834e8d27153c5e0870d0d25153e4e98bdf0d122fa437c812d1a8e1e1c2cb86890a9e2fa24e9cbeb0f0e1a245f4812d0aa2069c5f391c9109a1f944e9847b0b2e13cc28c851717461fc45d949d3834e2f9c09685511c6e2faa460c657221922fe3448be9025a15440d38be70dee1be45f58bdf07aa3c0c3018bd68f0f06cc3c347dd8d122fa428c853d17451a4e29f853d17222e8c336c64b2269)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3dda43dc00b1f0d20560058814803b002c00e440580161012439c00b164121ae0058d0c90b7002c5ce466f801619ba2c0c00b0b0121560058ac689ef002c27b472180161c8227dc00b09f520f600592569073002c8be4837801623e2411c00b12d11fbe0058e94811f002c04747ed801637b23d5c00b0f551d0600587408eef002c3bb414d801605323e7c00b223d1d6e00590ac8eaf002c85740d180160342013c00b004d1d2e005909e8e7b1f8c16e80968e3f1b7c46c46b584b61862351c00b019a362472545b38c9643c22c5c00b225e2c82294c2411e0d12fe005893f2282122c590449b8c8643c2243c6d3062a325c45c446f8e1a3962209c70d1c590b962d587ec84ff1c34107c6d9214d07660ec909883bb192c04d82a483b332a4400412b85821c340ec812b1b39016670a80591171062e005837316421014172415982ae0564004414b80424bf2095c6c7164a11bc70d412380162c8417b8d6c81931b7446c40c78c7624ea062c00b0b6502de005890080b316c46b240578e96104a02ac18b02ea06da029c3bb098501261c591688033002c08a8946802f3b8409e81391d7100567e58ea28017002c02b8059018a208c13f80490db2005c00c80150d3643f457885190da637f446281b3228e014c2fe92250e4e37342c940538032012400b827f002a1a6c28c894b2102002c6fe81b30296012400a801700321a6c28c88c521fa1b244a586a515e2032406380c5016e161c243849c802b006402490bd0032012400a800b00a6015402480c9018a432c2bd405580320154005801504fe048c748811c82471c2402440558032012400a800b224e014e28c81228033012400c801721fa1b2406380c50256154457888571072256434d81dd0a3900660248015001622b48288122802f076c0248053002e42f4469887d067624d444185fd0c0624c44978cf31272432c28c86a2802f015444285290b1609fc02a85290016012435a820f0e7a1b6441180c90032005c8538d63041a381c12684470eb60e32243cb3710ad083e0248823019202dc24f872d0935015602988b5009241441074053904612fc0248487016e031402a80530eae051c08c81b91cea449c36384c30b9a0eac37c86e12196076c00c800b21ea0f2c491888d1ac62cdc2a887cf0fee4284401871f12ce25c4144896c8f9f21ec2e0812f11fe256a3abc4870092146425f85299c62077608c80c5016e06e40ee44bf898a09fc00a800b115a12fc0d9811c890f121c26280490a3a432c294473d8092208c35fc5cb1bb11a8e12688c4890f083c13f80150016047c0d984868cab0fbc8214529906e0122144c5a1051112fe13f84870f9e43a2243c27f071a09344aa4209827a3b12094ceb3027a3b6a024c0490252046449e41dd80aa014c0a384c1029504a625f827f00aa014c094852502e70e2c0a34129809204a413f81b3097e082417c8823002a002c86b81230e2e420448380c9016e0cfc467814b076612746e988de8297241c02c80532192240c1f583f91b7d04a63f7804904fe208c0948925160606cc73a9081120e0ebc1d989151ba62572094c119009312fc13f820905f2032402a8053002a002c024814b12de04a408f81470a2622146c889268297082413f8049097e0be4064805500a60054005811f0252051c2898d91067e2222094c049002a002c351820904fe047c25584bf05f2031405b805900aa06e405386c90e022bbc30340498016005408e85291c660054005811f041209fc05b84bf05da027417c82cb067e216c46988ed0a02012402a8053029605140b94049904639d419f88d30a0212fc13f820905f223b4176889710aa38cc16580490e0e20d441d87f90e761a543488481090e11f4465892b1ba6239c43d88df140e19541d683b503ba04a20a5c7070d7e20f439e814a8d7f016402a870710761cec34a847b07e6240c2608fd28a530054005811f04fe12fc49b88ef19420e2c411827f1cea04bc25f820905f2032405b805500a6051c26088e31206261c24e8587086a05147758ebd0a52250a104c2090ead162e2a28543121912fe25f827f0b1621ac32c8e310a49162e2c582090d7e21cc44946bf90d6162c25f827f1046032405b8659115a127c24d86bf214e2e0a435c58b0d470054005811c8b1712fc704827f0d460e342c6858b1cee208c36f87170cb2014c02b825303b607fc4358511140d38c64118ff52269382625f86df104640fa351c4bf0dbe208c35187169ba7208c86f492b904621de31e8e74897f082425f875790ee224a25fc757125609fc411805700a60054005865904a604740ff8e75097e144c6e944bf897e09fc4958659001600543ab811d126e38242608903025e23ba481c05900aa014c8a9877f12063f42704c9370eae015c029825303fe208c73a8e0900b20154477812f1fa63b041f98fde9c1313cc27f8dd3126d12fe28884be9ba7374c71c89230c0d12fe3ab892b04fe208c00a800b1c12076c25f91410b1e04742898e7503fe281e19f8e3311be281c41383b111ce18f446544bf925638240ed875704fe208c02c805500a600540058659023a0e3473a81ff0b120fd41d584bf1246181c7ad8e33067e281c46f4e0980ae014c1294873869621ca43bc33f10ed24ae4428757041209fc06280b71256224c3f78119037239bc864848512dd) (ReplayFast.packedGroup 6 0xce464349479cae20cc85086e30672251a56fccdb0bba1ba438388351406291619c8ce294071e943fc892915e520e6380851309562914261811302020f74501883906f5282636f8a9b112d20e636f85391071280e2068a9b016d26e638087051412149450189b9081a2b7a4dcca03092a28243828891137130b629c889294130464501c9030a22257650191a31b0a14ec2a08a08916743fc45984f0920730b4206812312061c343828523067e39d43268af712ba12bc0298e76985730ac2a5853d135530ae6158541134d30b64818b01067e34846b283511ca6398c6004bcd8672323429e8cb296030cfc08c8a9d86a22c0460249c5985e150c62c49b995ee2c143748707106a1fe43d28bcd23f624a489d8c8292072714206836f024623b447c82f7071a06bc47589c50dfa1034476836f11f20bdc1c681af0246257418486d3062a009c1ee8ee10982149c4dc8a03080e0cfc704898304b6240c1ad49c58dfa1c3466089c5185a3504897831306ee14e437e83750aca1c3436f90f10c9a13ec2c987ed1539350618986df21b930b624a88ea938b330438686df138a15944248c2d08821c5a4e2c6fd0e0a14944e2910f15bf3d6c01183dd1ead260e4c1854715bd330608c895106a23302579c33915e5323619b8cc699070ce46414a75960a323453a825b12c132366a0825b1917322c29d8c8c95ef48a42a18af69a7b330c69e4d41a3d635027bacd590a9628527b9c653259d3dbe56c854b1305257637e870d095e1b7c87e86d703fa2572257c6d5095e12b405b4ef39a0627dc29f89d89a0715042a68d029cd70d447294a11867a28422aec1b30ab9377e37e8729071a19f417b88f899ff3b8487e81fd1de5323e5e5854317412c2e5c785491741284690c8b58937f3554585913b191d0c1e14b8306931726cc508898b227626fa4eac9d50a9a33fa284c5010a1234a2678c333080527a6678926b13d133c62a5854d19e134c6234846b10ad281650289eb0a8e350a502c5430a962812422ce6b108933b61858bfa811f0c4c0474b038ade377a146c64516062d5a047c08f051a255a41ecb091079333e93e8ced0a7e34c241ec8bf017206bc41e4bcd86722f346674eb98dd2499a70ac6e51d71264e70a89929edb2bc4189812a9ed30cfc1a88f61980215245ff4f5b8e823b7a7acc199033a13c27abc4b119713bce46281009dc31b5418b8cb89dbf43f408a87209dbb02e41c14e158672374e76e85471c2930b61a8833f1346152c60049c5938a0ce46e98c2d0a8e269a6fbc33f06a2268a579cdf715e51e5e1898af10f2e44126fbcc83227632ca6edd0fd1bee376a76ec9a50a8a26b25cecb9d182a15344d34b9d8a9615244d24979973a152c4bc46b586221ad275cc6e70dd231026bec53f0a8a35f2753cb0305413a5636d864121e20102746c0eb05453416589910493f30cfc74649db9a0a276c29f89f89a0b15342a08d049d1b0d446074e8b877e39de18a80269c970cfc722c34b16b114ae36e852a996b0d4465a4e338a9a150460c4e1b867e386a718c9750a9a294270dc34b146938562a68c1a93e729642a3897493ab27cc29f89d49c1326bc6f8c54718b137b642883829ba7152c9344dbf8d8639d266dcf5919b535966b28c2e9b570d446044d818672336a6b6cc2f0a9626ba6b2c53d189934362a28b70960b4c1c5824ca9820a047a650c5650b25325636d864721e131be176865898bb14f42a48d04829b16440a68596973b2a042a6897a92f315244bc45a98b4e16a40134b83819602e41804b378a8215346804b218eee164a581d245054527262d389c8958f2ab44884abba2360412503c7111c5927960128987802608324b8cd310a8227924b7c00f014125b625584f092d31d2c36b40278236009a4b3c48f01a1258629e85431929257608988ac92b715ec2c94959807239ba4aac19d01a1009e0898026929b152c29e89f2929714843f4494799b21d7466d4893862643f40f681fd19c21b7c38888c51286225c44985ab022624c24a1c8c5238d01a695f833300d124f637187e90cb213cc16587070d27138c41d85510e761a4c8a049398962225a49bc1b5126b0bdc1c641ab835620ca498c31321fa07f4882892f8206047a495c7111ce9120e3298482924f063c85181b885d312ac17449258a2638e2174c51305d1248e04d817c922b096c1e1490d84420e0a483c7fb04fa42fa3f4c1b3206a1fa474848778e1e21da33bc70f1be119d633a867701a120be1d0882e80b3199431c80588ae715cc205475985f61d62481cff31c7504ae844910480b304ac02c41419bd2050412e480d8fee20348da452b8956225a266c4a90a561332480c19d12c20de247fc5931b12102a0dbc0bd019a06da2b6c56d01a110a62ab813f002b00548018429085e3a9a47cc15b10e523be2b6887291db1bfc2b690d8824744bc09148e784b6194494e91f1259d238e37b92530f86238c20548b58a32432a351c19909e1110605f80cb019a06540c786a3116a11040be48e3819a1a0a45fcb0910e5002e00588be91bf002c6d541f9801607e2469c00b1ad91f7600587dc919f002c7cd47e980161fa2465c00b1ed92316005909c916b002c72548ad8016317244bc00b1b01224e00590e68cd3002c334488d8016450a444c00b129922160058c6e9107002c55d487d8016)) (q (ReplayFast.packedGroup 6 0x1dec223497b8a9614f44fb48f79a6e15044f5467f98ba23da2cac67f130a25f42ca897b24ca15044ef459599f215044e742cd859a16524c9cd7d1a0214ec68549858a7e15344fe89ef24ca27d24becb3713ad25ee68492651a011b9e4c2854115f519fe373867f0a8214fc4e744e789ce32942a089c292e325f429e897a923b1fe4407891d25b6185a4a6c94d12e10c66248831924a9262e61c854b136d2416482928492d3197404e84930b2d25764d685411895252e5a585491691251e3828e94927b168432d8e7a89cf153429f89c6868b1c1427385450689161669e8cc30b09240e5618543159123e664e805f054d23962ce853291af0da44ab908890ab191c788482ba1b6111a041c51101050f161df83c51055020e1a8833f01060d4c527482b8e4243f22b2c5a30f7115862928cb8822f44541898af12542081c4974111822e044440a4083867e020c47240998bee07ec32487fa81070cfc54e833f10562c44077893d0232251c04c808303fe15943d9883b10661cec85085610232235c41c853d18a623e4967483995b214f456e4083867e251c04c882b162224f408c80ef0ac214f4041867f0e0d020e0418855106a20ec41987f9101e1cec85088392132076c2b289691206468c57590a518e9215656a8c0f181621545f940838232020a04cc94710562c4449e811901de0cfc0fb85650f6620cc8508ce11296152404c895c92d331c49188c7e92bb308c60f9137184d252e61a8c31226e30e246bc11911ae30024a3c33f1622251c08c85610a9214f460c841306f5251e588894702320cfc3008082928f1b7c730846f06f524f619f893d06a2301c2a18c00927b0464588490395a63dcc5fe40838106359247ccc530ca2313a44fd11b244d211655d811e8acb1bfc2b28845019a227a46bc53d198a48c4666489f95e2102a449c4851c7d215612d8dc48adb15bc2b6482b90560cfc472482b86a220aa424c1f705df191417787fa907331a457088d718c920ae72988390e0e20d43fc8e53162203bc19f8c011806302c25285a110560c2487e81db03fe1e04604483f9c66269429f89aa90732c0458847fb85420a9c55e8d728fc337dc19f83510a8230122d4c77308b216a2374c02f0dd11f6e2d189c88eb3190c3ac47d986de23e23d8c4911b1518ae37f8bde88eb01cc6a2436386c6383210fc713054e087c15242ab81b20aaa1d1c47507450216164862a80ef01dc04247478a7213da374c23b0e8d167e8ad8d9c85131bc4144452f90aa3b7a1d6c3ad0b3e16e2124c0451bf9068608d8ce105da1ba429740ef834207dc57881a103ee1c1412482ed0b861ba40fb82ed0b861f642fb852f078e37f432c852501dd170e01e803717d2094a297c2ed03ee046408d85c317d2227c04f424983420924297809883571c0436981ab0e41026632581f70f8a0c543ed8dfd01320a9c3d882a48fb7077445887b185c209e2374c1f70e9e44e42e1452f8342092432587c50d9e44d2077c7c50da61b540fb8f5b022a03bc2e142498a5e3da2077c5fb17d217bc12483a901de0fd2297c1a10f8a17dc08c811b0dd214bc18b86c90d9e1b542618ee1195e2822374c1a1023604642fd86e90b860b2c17087b10c9e144473589f91d0e1c1a3d8cdc906f11ba60fb8be904423354360c0b906f1170e3e281f704a6287486685c301761b0233ec6d30d921b541d491d30be1177668189d8879f01141e745af9092063c6c48ca08a5f144c4c9437f8dfa1c341bf45098cfa21ca0d0c5f70bf60682266c3b3182912e62d7802683430684382890316ee14bc26685090e0e20d43d289f9097224c44a586e8897317742a1854b0972252c4c544cd8a5e06844818b770e0a1c04266840d11261ec42888707106a1e942ee854b131619647ad914707ba12c42b386a28f6310343808a051eb600941ee852519fd1ba624a8a048bbb26fc61a452f899a14bc18985dc8d630db4844452f8342240c5bb85110e0e20d43d281191316150419f8c52899b06844fc44b9965e36c462f913b19310dfe456896886c314e418981130a550ce6060837e83570f742f841a186c2240c37483390626144425c81a1127a43f4498910506da13320d0cbc10e0e0cfc41f87b1035630346338ae501064c2c0d089b08973144429783130972177687e910506da0464266c11302c912e62ee8a4517821c1c41a87f915e2076c84c8d8086731c1428883390a42133425c893d23460cfc67344b98a22468c472851123462f0438388350fb61fe44a38cbb076616e435884b8899b2f042888adf0fd23dd419f8c391cc631b219cc5110ff60ce449e91a3067e2d0a19cd1a311ca2f04579870710661f8441a87a506720d7465f8bc3099a331a3fdc33f023226dc2a08c568dd3240c1b0851117821c1c41a880f0ff21ba441c833f1bf627143fd90bf1252209c13e8ad890732f0438388350ff220e44838929067e30e2483cb891b6920e66a685431b4d1ba608c895c86c326e44818839185a0d82297c33f187231b42a58083136d0d862888a0306c2395c49e88350ff2203c19f8ce71ede35b4483909886c30d8461c853d18ad0d863748707106a1fe43d2880f179a157c4948c93161e0c4412d8e3b06c214bc69d4bcd9a9a14f46c74a0395be395c41a87f9140636ac47289290ac1280e56f8e57106a251c5018bcc95e7) (ReplayFast.packedGroup 6 0x35a44dd81b5035a048c0b38c0d0e66047c01183cd07c20fd459f849d1c0e109c1c8802898cf0f841fa4c5d8a42315e6b48146919f233c625c03722e2360c8a748cf9896003c30890fd0d9e437c6e04855802a049c5ef82311521037687e86c90d9e1b542d186df1bfa25f40068013008a2fe442a80dd071a233c73c4c4b801e18442e58908951717b41d090e322412426290888585162be214ac5ed0741003e0078755052921ae86f860a8dcf22141cc81f507990a56007829521fa2bc4367831510d6182c11389090d0238846b4837112fa37f434190df008a00f405e846b08e23844545825d002a1b9a545ca8b17af090411f82392019242687e8315001e089c34d86cf15e22f5c1b1897d0a3a37f486f8013008a00f41f28c3912120e2c2c492530e66381c625825d179a049c00a8231143d312e1d38a8b885204fc6f48a1e92130f942c98d2f18962f34093801504622a2c54789091505312e74f813f166d30e606e8c198b1a0e325efcef91e0218547784bcd9dee3bec1f58ef490d70a54007807717991dee5ef8f0c82c72e8c2078c3880ef2bc487e83151c4217a42f58dfd007a0114009800d1ad21a6c28e85f50ba61b3c36f816316fe3034897886b0ef6381c1c68dcd1832005403b8eeb11ea0394207823117bd30665d1840f1d3d30361648dec979b37f4009869b0a3a43f436986c90d9e1b54578800f0dbe2f06734899f225e1cca03bceb11d923bdc77c8e9d1de201dc77f43a7847e08e480b900b0c2a404214ac00f0dbe2f0437c85f5179a0e3460a8201052a178c164811f22d6041214ac00f17822f3410086f91672449c28e838d0b12494c2c685f5023e008c14a87110d961ccc4cf42958402047c01183cd02062ce41c6818d0ba61b7c73a81051f060a7414a85e5074e276c2148c0d1832307c6258b0f1e3e3b1476b8f551e8601dc7a44c4b87f230e609f877e983f3d3c09f8fe298331a343298ad317462a4a606ca89027e2c3c7658f2b1e4a3c5403b8f22979b003c5e08c0d0bea2f3460ac3231bb52f361c585e30df2080436f811f179a0412606c5f505762ce460689878602376c05e86d3062a261c4cf4c0d84020a6437c8b390dbe047c6068aed0bca412c0824c0da44a1b2c73a4bdf9e0e0fac7844bcd9c4a0df2033c06717873cb430a8f14925b030c3998509125a11cc73c4bc1801e182c10185cb040e045c5e084c78716131c4694bc18dbe0e3457091270d863762570c51d036a02745704ba38472195632a83f907e6410232ac655208d2c3e7518ea907d63a920bfd03302fe40e2580cf1d1ea618547a34add93b20f9c1fa490b9e420fac7914127824e3c2a3e6c24f006e37f23cfcf4b02863afa007c38515ba24dc30185fd045a0c7c2e18931001e1a6c8658d69049a07f4122824f167a1a041c680d50e66047c1f38023079a0fd459f849d1c0e109c0148149072304fc87c8fd280532e0c01487cd0f3e0d540488ec107da3aea048c14306523c3a014c02907da0e4476a8f471c9a3d42014cf3b1e823b3c1c98e4c801f2b741c285c3126217f4116831f0e122c040078e1f0b1a161c1c68b1520ba09341738251048e1a8487e8dfd24a6215c5eb8013005200f43998d891c0e109c0488145027e242c74f4091970602443cf83550e8b04c4140c13d06523b6a048c7450f9a3bac5878ba3027a024475882811d692e8e7718ec71dca0e447264b839e2e3ce430a8f30801f2b7449b882d15ba44545808709126e180c2fe8107001a003c009803d008602dc3678b8311392e2609f8b370efd2e0e2e1860307162d0c5bbc64d1ce923d647a877e81cb3cf47a28ed301ca3afa5a1c44721b6164a59bc3f907de3f42587ce99027a3a6a083c5c30dbe027408f8dfd062e041c88d824d037e1b5a580c60315f70114579c9c707992b7628e869b2196170c56e4ae58d9e3762570c1bf0e2d2b7e82d8af517463aa256ec931049a2b56493838c95a73d3c7a286151e35037607d80dc958719349168446957f2a9c53383eb14d52aee6bc8d9b0ab6374254ec11b219929163298b34942b13042c6838d049a43f436a86d3062a103401383a9086a4b72506c11b1417197449a809c940b143427f8d70940712bc26183bb022639dc05b49fd8932424c7a5908f0ca62afa395c647226904ae24c83f481d31cac095860b04061734074849907ea0f9c429c0cf11a904ae0d0824d071a249c0c7812a90a31be44c2885310a206e48a548d5817a43bc46a42d784861aec16b90fc930b1b7c4c249f9834227e24c2c539062612e44c246858d0a27e61b68f6c8d0b234c3e58733031e06e434280bb10ad12e62d684b893ef228c7b59252917722ec18049ef852a39d23e0c6510f811ad62d086510d6927ae376926493bf120425049d99b22475c1c64743808e1d0a399c0cf0e651f2e0ce87cb20591f061ea87c093af2dfc73c49cf9a9e35246798d588baf431c24f85d719f914ce1d984a50a650f162e683c49393011404489c78046047a4e2c1a1136218424e1ca130a96355a4dfd0ef23ad26e645e83a89363130487949a58dbe1c441898af10b8e261625e86d692fb43cc10182488b870bb467081f70b8637f249fca0b142a33cc50648d3871a2e0c8a3477b8bea1be428c90bd0dbe1c342d9912f06de376c03786d50da6234c439849301da24fc3938e7915da))) (q (q (ReplayFast.packedGroup 6 0x2bb446886369463093400649d7946e1ccc40c824a88370884068841b11561cca4c3c5fd1139232657685e90c6d22167b586368a070fcc4644237846e3c341fd9042846f0ff41fb8f06801b1d5400640c7a12634746ad85031b6d003600786df11b20034063800f0c2209240cb400d818e003c38786df0d3643f457882490e12147436a86d31bfa065c00680130c1608dc0da81ad0cea2f0211bc0c7001e09240cb860b1bfa004c34d851d21fa1b4c36a870915e21c3c36f82371781058e0bb8163179a00541188a850a7a2a0211bc673057e234a063c237001e0c4c36f8043023e040c1b480c704dd19de31d8e748bcf2bb42f48e708abf2a445838a92899b3cdc7a68f408527133460e4237846e18442e58207040607d40078ee90c1e1b7c1498c970c610a4e3878292846f08dc00786df031e157c89390cb0d8a1be43998383218a206416085cb0c61157e11b838b0dbe157c10182070b962b822afc00f057e305211bc38d001e1c3c36f8f19046e18443078ee9040e310c149c5e7195108de36f82372196234c10190c4846f0aec007870f0dbe1c2433b88d3167208dc10385c7195108de3058673130d003e0078237052645c473742938eaa08de1499115001e08dc11ec2f90bf6227211bc29315e20a4c11b869b0516221488a82770abe003c32e823d194638a43a18a30847b2ab406e4237910a0a4c88a82770abe003c290851d0bf217fc2c4858d1ad2275c11389f10c861a5c3528dfd24a6004c3e684231bfa004c12481771986058c033840f170508ce11e82331dfa08dc810423da07608f480a4ac7808a32a2391c7230e05273e77e902f07e640aa4acc73308e638d22afc293001e0e342af90fc910b0a4c007870b96ae0d8c87e4293801e0a4c4ac8d748cdf0f8438590ee88df06d433742938526003c23789cf05162ab436f8de7158e18042fd81fd110a190c1e3811f00460f941fa4ac7801e11bc563864118292b1e007829308de22144e7c605158d11be149800f0c8a22140078645052636fc8934293939e003c290851d0c0a17e42ff858d182a1b7c322846f12760a4c4f14ac78bfe449c3648dda93af14842ff8ae51bb5079e0f3906c939f003c73783231cba376c2ff852105162b1a353c4910d4e1c5c96e904a938743f44bdc315113924fe7238fde921b243478742959c3e0a545fc45a78086438436b800b0b4e0832486d04507f2413a484c5cd197521ae15882b51e3d1f364fb873307cd1dee1b8887a84833c847938f231e5a3a8421785d919dd019e11a823900cd05fe093824102fd1d0e3a1823504723ca23a1cf0f048240ea32ac9091e1d170e787904907e6413a2afc6cf01bb1a9473a400f801e1f34625800e80ef355c1d78d1a801f003c06e90fd0d9e01dc3a18117919e270a03bc07713ae03746fe803d0026003c2e1824921fa0c54367840d0dbe17f4301889d05ce045c1b9838b121a2d0c4f441778caa1dea08bc07701ba43f418a85fd113a0e2c03b80dd15e243f418a85fd113a0b9c0078383033a157c6b48eeb12f6349c2ad8d3481bb01dc00781db03fe233c06e89c300ee003c86585fd022e273c2a5893e822f355429e8d9481bb01dc12681ff03ee233c49880dd03fa24dc29085fd0e12041a06ec00f0a3a037450985471b6503768658ad480ef01dc08b869b0c22183c2d1800f02ee2ab436f824921fa2bc406e86d50d9237f400983f507c202f44964743a1be27a208bc077001e05dc55686df1906431203bc00f0a4214746b48117049243f43678dfd002600f43a1807710d630e465f8cc395e21ccc7038cc0997f100c9588cbe8e8725f43058077822e14846fe801321fa1b2436986cf0daa2bc428e86df00ee2f0208bc7431986081c2e581170a421b7c2638ae10719330e60a8743840214844be86df0e12182c59c8cc3078e0f343a1864b21e21f8c1ce8c0d0be1330e1008cc30e220c4c1b7836d06d6047c08189ef22f1330e28e8cc30b1a06d4290800f12fa182c59c82011ad21b7c08f801b0046162c6068733133e381c3658f83053a3302661c97d0c162ce4100838d05320bc4290851d023e006c011858b0dbe30343998e7f133d33066108cbf86762a362148a8c984310a46104cbba29a0f32659c44d05e9275e90e800f8dbe003c4eb824f21fa1b3c633c6c90da600dc65449d78eaa003a46ac0231013004c08f400f801e1c1429088cf222a235407781ff081a37f40228e4f0c8e22744e6838b0299165641d88090b29242682283ef2091235600788cf0e0a183c2d1852105162ab436f897d022e242487e8dfd01ba1b543648013008a23542cb81b50b1e24b41f089d691ab23544dd838c91ab0aec46a8c66992702ec6494ca58e663e9c851849e9213003c46785cb0e0a2422649c0cb037132367d48fa10c2a3e92350c2bb0b0e36243508856990f0ea42f483a7024e08c45ef4c838b9639d2486c71709f61932467c7050c0e03bc308403980723fba014c4671b21003e00788cf005243f418a8dfd0a4235a401b890d0bee05cc44e490d805237f401e8037008a004c6b4800f0a42233c20690fd0da61b245788607028e26ec0d68c83024624341294c838c0e091c62e83f515da111c6e04c5d91062fe42f849bba1de26fc6334029919e08b40078385063e07fc0fe8245049e07dc30389310a420a2c59e8c5d081a) (ReplayFast.packedGroup 6 0x276421a84670751007e0008207003e39bc1df80e90a4600e4556849721de210c2fd824503da063c0dc80b5004e008c09a81ed004e0e5c2e18399073a08b455686df0646237c39187030e4a10161728166877f0004103801f1cde063c0dc80b5095e03a48a2420781d2148c01c8aad003e2444074860d001e007c2918039155a0c8c06e838d192643bc58990d1031e4414335838281d3007c302801f001e000407491270bfe1b1c36189e50e5a046c8cb40e9803e17e400785ff13ca0f9400f800f01d2000426087090dbe2afc10384bd21c1081e2ff811b041903a6354838d192643bc421916b0e59007e00f80e9040e0b3e0ff8606840f03a400f860e81d3081c00f8001224e432c36386c901d1081e00f8207049a148c1c68c9321de1a0c16790d124a50b3e00089f9124d081e000800f0dbe0b3c0fa82070b9e0efc49d806f004d081e167801f0002003c291885307ce276410381f510a61c242e585c7134a10141c6818f19264344432440581160924013874b19660ea2167c60b003f0b3c00080ef003e14142068a03153d0b96281813f1fbd0b3e00f82e50b9a0b3a172c01f001e0b9420281f50002046c21080a50646044c36f89bf07ea11660df8a8a8843130c22c874a880b000408d820d004a26ec62b42e5803e1414007800104920b94308838983ea0d8e1df802685cb00040078249003e141408d861103ea1d2c8844249816a0304180401f801e000436f85230bfa1be42fa84c104920e340c78c9321de1a143f6870d003e4bba148c177046a2e8c7918af507d63c82124c001001e148c2fe85f509821be4045801f0c9a046c10684211bb20094669401f8dbe046c25e820d004a43843898d10801f00040d0800f0e16007c124869b0c1d09264d8860a803f000400790fd0d9e1c2c0d0801f10ea0b94148401f8002003c38590fd03420924324864b0522007c171c38d16360d8c14f42918d36184200fc00f21fa0c5400081a10d760bc417186d30e16148c260801f00fe2bb401392250a1219f2094c3a717bd007e36f82f1001e43f436980010492068457886cf0d921b54496838b09820a4408d864b1afe0c5435d870b093235a41c4812908f20f8400f8405033a3bac2148a871506154c54244798da61b541d48721085221fa094c23100c204a21c4c389151a11e42f48bdf027e323223ccb8917990e261c580611d6204f476c42a197462f32124d0fd062a2bc454c824906c60a82124d0fd02361b4c367870b034235fc3b9820f0c21003e00081a10406003c12483890c8a44d436191930c190e26000800f040606843054249801e07c410180010342182c100c2f30c8a39740c78c9321de06e43f680f905461aac64f890e801f0004007807f0492080417986451cba46bc4e881b510fa1aaa100c20103e201fc01383990e96130c172c51913890926007800103e201fc013839904920bcc04582e4849300040f8820100fe009c1cc874b098609241c68713031e0e221c8d0ef07190b96178829903e201fc10181a10dbe009c9078499218a101c2918dd90152299c1f58aa6801f08040f880010dbe003c17290ab0c8a39743a58479127606d44338ea707222daa23cc18f0c8a324c87781b90fda03e41518e0b0d560d8c7c642e58002068410182cf05ca130400043918776009a172c00f040600040d082e50e260e340c7838907221e643084391800214643084389840207c436f81b9016a12e43a5832309861b5c37c852285cb003c0f880010dbe0b9438b838d12761b34705880710ce130c753858d08890b9600781f10002092410181a1059f141430842498002148c1c686f9192643bc0c787ed0546382c4c2886680731444502400f80020bcc14c82030342184417181f10446412c6ec40018dbe003c38780010072319c87e40398072000210ec4f7192e18dc43e838c8003003c36f88d9000100367e284111f790006518800d001e0b9400091150492261c0cb8606800300340ff81fd15e600020b3cf3f1d823d4c7a88f4709920ca410e40e59e1e050c7594091829204fc7d84001801a0b940fe80e5012200041fa40e5938e0f92000c00f0e1e1b7c290870900021f341f283130741000636f8a310a420e3400681f703fa2b84007851d10ee02940f687090b12063c387822b081a24dc0ff8d690c2605dc1c482c105920dac0b38b8904820e445c484cd02ee10a400080e5059e0fac14983291d750b3e3bf8f2f1d9a3ce478b8185059d0e2638786df07120e463128ca887131c3c36f80d108f2187c6544091801a07fc1728607001a2a040078a31071a21dc49b849d08ca11ac2c68b3f05ca387c23d8d69224e432c3708091071213fc2838d29069e3492172ca31001a003c2d585fd0a420e4412490fd15e2094c3648dfd0bde17ac009803d07ea195457e82e50c6e18f485946558c7e47d21c8c00d0bee07f45798391001a07f42fe8521001e0fd42d5870f0dbe17b46544391801a003c20685f70bfa0a2c2908d69150221dc49b83c7093a362433a846908ca119c048c22d048a19541c88f3f1d823d1c7a98f510122132410e4a81946226fe4df838c9463003400782f905ee0bb41738a31222a092487e8af1032e1b243698a371bfa004c5408a910c0e1a6c28e89d793ae1f6433c83730ad2215a548c40d05f217f429083f5048e317443b8d889503)) (q (ReplayFast.packedGroup 6 0x2c60668856815f0d042ca8706815b111c2148c2481570ee4004802b04a60b2c00b800121fa1b3c73a86a50daa130c28c800f062a2bc413b81691ad211ec2c68a1515da387c2f480ef024603fc0198a130a82365a019c745027e05147cb8f910c2a3e7a015c3b90002005c00490fd0daa130c28c86cf1cea003c6b48127071a16242c680331222005657886df21fa1b3c0b7868b071a197406a81b5035a0c5413b86d30d921b542be83850c1a1a5c49688570e5e0aa40158cc1025200540e0402b815e02ac0568e2b1b9e09b4015903121224184845906f04fa02c2094c3a702520e72019c009002e049c1c681ad15e2000487e86d50986003c0b481b50a32183c2c58383055218442d480d50dbe1b4c36486cf125a0bd460685b70cba0c5413b858d077200ca094c23b0251049e00490fd0d9e39d43528017024e000436f800f00122bc487e86d509860ee41df81690716164c2b485190c2216a417a860f06e20c040768b7f021a0c5401382770da635a46608c8706aa0cfc2018854824f003c00b800915e2234c0da8301019e000487e86d50986035428c86110b520bd42db82bd05521b3c72186df07720efc18a8277006735a418f8cc108422f7c5c18131024e00cc11883290ec510861d3842106a90efe353858d01f6234c1b883008773000400b800921fa1b5426186cf062a1b245788319048e0e3444e81ad0b120b142f5885686331b7c73440ff98fa31e46238c810dda194c25040098002005c00786df001205a418c81fd03da0be449b8027013a06fc07f86050bf6379c1dc858f064629bc39287028773000426080fe871307b40a7c5fb045503fe18c800905f21b7c0f68001001e05a425781fd002e24dc04e81bf064639bc261858d048a17ec89a86970b12146407f81ff045a35a4345857d070a0e245769237009605dc09a86d706521c0c5c4836f0fb22c3c43584cd01aa113c03883bf040e036c3a887370e6a454421782df029e414a1c4c31900120be436f81ed0002003c0b484af03fa005c49b809d037e0c8c73784c30b1a09142fd91350d2e14640b780ff045a35a4345857d070a2c4c88283890e061f6422783b9002a0cfc0cf4015802a108619f8403827e05562ab89dd19122bfc683825b02aa3e121dcc57d0382100a1c4c001002e0c8c0078009063239bc0b484af0986162417c86df03da07f449b809d037e163412285fb226a1a5c0b7802701fe08b46b4868b0afa0e141d08177026a0ca41dc4319801e05a40048001002e10842608389008e46dc4b483188843005c59c800900021b7c21084c30d8e1b3436884ad224e44d448886970c1a379c2f8866f0b2d10860048017001e0004191811302d235a436f8b3902a212f428c80e10f6210840df89110b4e18342f68177052238c4215c329026b1dfc59b813488432ce40a8842113ca24445338aa700c60fac05444218f62108c59c904b0d4a44d2155ced51e3a3aac79482ab1d810036580813f00190c6632183188557061415543bf830e062475643b98772113c6e783e708a6307a1dcc1c1085217720e0c1c1002b2b4c00a812710d60e7407382df0f2a12221cecbc31e49070609f8a8903820fe47d584111f6907067d784111f75067e2148d1a82a31a9c60c4009801e000400481690712003c0b48001002e002402384c102a224dc501809f0c9a39d40cf81bf0716211a0a8c4c10dbe4312004c001001e00240a841698a7201ba0a8c4c30d8e449c3668e750b961844326840d140503fe13982770176033c3a340098002005c00780e102261b7c00f8d69073a07fc0fa85cb167224ec8788e75167a01bc0b488d306be1edc5338aa70f761f4c0e089bd1432009c2c487910062036c0a880ff0562071c1c78008873b146400f8d69097a0c8c089811b070a1b7c3088607119e08b40f6840d049a24dc091802709720e3422c81ad0b12440c0df871707523e343268415162603443b082a91712133455d8207073a0fac791868d1e850e76790868d1e71081e5878f4f1e4e2b7c75f846301b210aa070c08b1459007e2c6838d0576038200bc00f0002007c87e8af11ad21b5436786c9062a01bc0138017040e13041cb8e750d2e1a941c68c9321de43b40c78856840f007c87e8001002e003c578831504ee1b5410384c286ab10a452842078002046c87e86cf092e029418a8af11ad21b7c29186050bf237646f382270d4a1f341488b8904ba287c2a28a26802f000400f90fd062a003c578806f004e1b3c00b8e8b07762dda00bc01f21fa1b5400084c30002007c87e83150236003c578806f004e1b4c36786d51ad21b7c291871701d2005c3018a0b130e19342238aed17120e2c0f4d155040e23d200bc01f21fa1b543698001062a046c0078af100de009c29186df0d9e1c5c0748705071e35a425b8385063e214c00b864d014a16dc2fa83e7044e070e0bb8b89179a2c3c11881c3005607a43b387690f421ed41aa83290efe3afc21783b8802f007c87e86d50da6000418a811b001e2bc403780270dbe1b3c38b80e90b52005c5768447158628b200bc01f0002148c2d4860b15e243f418a800f00de009c36a86d30dbe1b3c38b80e904ee1b246b483a91cf210ec4288d6b0e4e2e241b98177179a13341188017071609745118a270aa6289200bcb8922aa005c103c13d026b452475d40e98932) (q (ReplayFast.packedGroup 6 0xc1c0be819514520a6432680c50cb21464384824d0cb206cc0be81950e9228a436b829913ca12d2055c65903662bc487e86cf1bb221a40be80a1832a257a048c0010012046428e405d81220026004869b224e1b0c35f800100121fa408c8d23022a043c6b490cb0d36141402b86df0c1608b4122805d1ac617843408ca50f9a1f2c1fa86e7015d0176004869b00ae1414305824d071a00040bd8175048a08b43f481191a4635a41c280df09320fd45768f6b08ea24340278039027e01743cf40399fbe391c76040098012015c00087e9014200e42e683bd04be3b7a01cc05700021fa401c80ab014102be20285c281572ab4308840d14061fa473a863d119e3ffa050c0010012037c2e487e900722be2004c001023202ac891913d155a002486f8009000202ac891805707ea02840ff8aef0bee2bc43648add11463dac06780b08143002400090f302d214bc05583f50232448c89e8013004600946b48aad00ae1b7c3078a8b0bd2179c1ed8313014221cc0d7814681430fd4576912311a606bc0508429015e34744fe8d1a815f0cfc1a98a50815700043f48001023244f455680570932437c004c0010fd20004004811905162ab473a8f8300ae18446b481691eb602ac1fa8aed088e05ec0a340ab8c0e16b430889d901d2119c23586c70daa18d487e40098002015c00481b31d22448c2348d2b0939002602b84990dbe000408c828b155a1c5c3088607081a3d6c004824d03ee0e3432681af07ea16b40128aed07b60872004c0570c0e1844000840d1eb616b40128af107ea2bb42f485ef04a60bb451b800880af02ac02b8001015e449c2ff86c30e5a037e08c83c6815f000408c80011d2a015c14583c7155a38b202bc05701571b7c46c8001012217e408c851d036619c432c82eb04521a9c2c9819d06fa0372048c0010232148202bc6df11b2000408c87e91a462ab472c84950122015c2fc87cc80af024400081190fd2348c5568e750d4a0e3436f88d900ae396424a8b3d1bce24440ba89f1031a02ac345822d0bf609141f3890d089e013c155813f127d02ae30689e50bda25641f04091800204643f48d23155a1b7c6f383f480af1b7c000868b070a046434d828b1d2a2ab473a8de70d4a1a5c321801f21fa17ec4bd401f87ea18342e985ef0466243420790271e6a41dc833821b056a037c72a400f86261ac495040098c6e1932000c00100122a743aa82f71bfd002636f800911b2003c0048001003e011404884c100ae044c87e8af11ad2103418a8e8b004e1604303817304a60e3445580af124d015e00f8045001e07dc0008009012213040ff840d140602940f68027072e0e641c78023095e181c6b4824d048a3ba4116870f0c260e1436f832306fe3e3431b888b071a063c05589371046113c2be805681b70cfc41f40ab834e036a048c01f00020244260869a8123007c022800f0c0600040048d6307960e3c4908caf018a0b642c085fd0c3608b43878613070a07dc122824d014a0e346b484c1224e432c3648dd901fe15f449b821d089e1ccc58983690c46015e23a80570097012c055879f00ba049c760405d82863ca476a8f53030a0aba02bcb3f0096015c072816709fe050c6cc8db91d7a3b0c74c8187055a03640b5405788ea012c02e8091029204fc7e28d991fb63f9415681870a6a015c3a940ff992643bc0d3868701b7126406d80ff01ca10140a1812787e23aea07fc3fd05c9036e3cf80ab82920b9200fc00f001200040558ee9003e43f40cb86d50c0e130c87e8315081a009c36486d515e21c3c2918e750c7e02bc1298a3711920ea431085f0815f24dc123841b035a0e3200fc00901563ba4007800103fe181c20684af0986000400781ed03fa10340138023095e174c6b4824d048a07dc11680090e1e0e1436f8523003e39d449b8a0d02460e341f481ad064619d48448459075218a48bc8761055204d40bb832917122c3c26682070312115406d85368157003c11680090e1e00041c2831f0e0a17f46b180ab21fa2bc434d8d69081a1b5436983150a3212640138987057e37641238a37015e2bb444240af875204d40bb862117120ca45e6886b0ee2462a055c0010012003c38781f703fa07b40b4874b004e16c426186df0e120c8c36b400f80121b7c46c800f001200040558611011a0f140cb40ab800243f418a86d30d921b54578870f0dbe1a6c18c84c1032e0afc6ec860b02d2009c0558aed0bd2167c31b40ab8da61b541d486212449003e00486df11b20024387800f0cee1842007c00f000200243878c3316721c3c2d586f90a0a17d44c2851913ca214c4cf8673002f249c469400f80121c3c31f82031ff90026000800f001243f40b486cf062a39d4013801707763a2c326823d00120004007816921fa005c74584c10d361b3c73a8315004e0eec32683970da61b2436a831900571a5c7b34017802e002487e86cf1cea003c0b483b90056094c49b86a505ce03fc055847110e6474a055c017001e00240b48001023643f418a802700560ee412980ab01fe2bb43678e750d4a282c36a84c30a3213cc1c786d30d9235a425b831f0be2181c2db85a915da0e149708729038602bc77940ff815600ac1dc800904a60b9c00b800121fa1b3c73a86a5001e046c36a84c30a3205a418a802715e21b4c36483a915860e8c2fb83e71146) (ReplayFast.packedGroup 6 0x24716800109561b7c2068a0309be044c05180a501ca002a051c3dd01a502460518009012238b430740d7882a2762048ce2d0002024406b40f78c963f7206bc5a90c21028e0048e2d01460b3c052c5a90c0d028e004840d1406130400084ab01a612e41d4841901de45ba004c0090002326c4e6409f813e08fc11c9012810b05dc09a829106520d5203bc6fb1c223d6407b917311a61c9c278402da2e613c2004c9cd005a02141268001095601dc05283d1005a021417682f701460b9c206822d0596002424c86df15e243f408d86c902021c843038247074604346d684c3032e0f6427984e110e6035c056819f1aee055420183291e25035e3d9883b0e76035c34a8485176615044ff40a5939a01dc016808500120004255840d049a181c87e83c502361b2436981970e42059c2934077810a00b400480a5000210341ee80d305ce0f7c616870105da126436f824d0bee17941d190fd078e1b546d685251122092c077846d018e423c83a905f210a185403b40d3897239dc3dc40a5810a00b405280010e02093487e86d5062e1582052c085081a000425c87b9062e0c5401380130e023b8436f802d05ce0bdc00484c10a4e091c0e085091cbe19f2042c0851399027e77d82311e190216004860f005a0004004811b06c20214048c3230aca1842042c61121fa0c54000808507ba009c42f806e810b43f4089811b00021c0416b84ab197226c41248084805b00b44e640858e420c5c4208090805b021400080090dbe046c0e18313062a0c8c129822b0442029401681a1177618fc04f90f11db90296369811b081a1c841ee811309561b2465c84c10a4e0c4c05e80cd0836059a016c009010a070c189832304a6046c20687210da61b24089822d000212ac24c83dd044232e42608527063e0e1457e811b014a044c2558cb9098200b48ba896d033a034406982f50c2607d4598833f130507d657a905b1bae40945e681e787de40a20e1c113023610340008aef0a56181a042c3910386021419183150226002400080270c1e1b4c36484ab07ba32e426086110a4e065c17a4085801243f404281dd840618420e1c0b5017e2f9a042c1130236000400481690a56183a004c00900021bec2ff86050bf2326c04282f305f6376c0b486d5062e0c4c45f87331012058e3e783e31eb1021600485f900021bec302838d192608a40c790ef0fda17fc36f8de719360214369816312fe32a2042d1150dbe43f46ed8043040219144f182a319521994517808482c71df41e380010daa0c8c278871f25c2058a0e0c701115a17c20a7cb25073e01c43de859e8203011454d407188da198c1e8400981ba0022007c1770856003a015c2371219003e0bb800f07e60fe482c841120c5003e82d841115e9002600781490002003c29284ab071a324c0c786df00e20e0c37f800903a607540a74009800201c40078525071a063c64983830dfe1df425581b9016a43bc42186df0012094c87080270056039619183a0805705dc09a83291ba500260008071001e14941c6818f19260e0c37f877d037202d48778843005613643358008805712ac27891890d56190401584b90c1901c61c686df06262bc472c88d91a0901760bb813517122c3c89f84cd00e2039410387511f46242a007c38d031e06e405a8c930002003c1c1877d00ba011437f88170956044c0808a0909d90176000838d031e324c00783830efa43bc42187ed1c7222441fa805d11aa466202ec1d30e861bfc22d8355038200e2007c38d031e06e405a90ef1086324c3f680010dbe0c4c1b78af122e6003c3ab81ff0c821f6c0e985cd0d561b5c32781e703ba01740e18235046d07763a181dd0abd079e41490e509d107761aa855703830ca4486400f95e20e3487788430dbe070467081ed11b2003a0e1c1c303ba0fec1fe906483bb3c9c1fb8f208387079c79441c1871a063c0e086450c723db20e0caf10086000436f86ab0c1a178c38083611951069e38790ff0d861b342c38e8109e204240be41838302060c3db88710fa5062608c8891155904a67078129228106162cb859101f6383c234849c82e71c7c24a416ba1fe32e40118cdc82cf35bc01184228293130440b414385721eb2098c0cf017a0c02094c5670ac61f3a093c5e51eb903fe38785ab128503a60fa85a31285039622f84551e79037e1fc83f320c500b612e80df07f20fcc8319059005a408a06fc25d15ea416c0168dca815714442838b0c8143028423f8485151d02865578481150d024636481ab07ba46244b6405d8a22143455840098c1e244430640018012000408a91710eaa24d4866405795e20e0a004c00100ba002404881190a3a196402b8115014202ac1018603165a191c26340ab8002015c004805d0122046428e81150142196415d80ab052e03b412683008163067422040ab8002015c004805d0122046428e8115014219646b182bb0646043c81a81b30dbe05f40ca874909f63e0c0558592815f36f40198c6481571c241268df30b4e0e9422340a18cb20aec81a81b31ac63b7c57890fd004a219c36a86cf0da607746ec80a1223205f4180888f088610ec2fe89b90b250246000805d00ae1b7c04881b30cb20aec08a80af0c0602ac1018307060202e42e58a288157045405540af80020454087805d0012024432c90350366015c36f80ab0646))))) (q (q (q (ReplayFast.packedGroup 6 0x1df40bd8063037e22cc0b3824d0122113200bc38d049a234a00ac525031100360048001001a396400a81190406043c32490f310be1d5c87e8edf072e1b246ec8560802b003400480010dbe005c08c8e89214e12641e3801500fa01e403f80b5017e0304061840d0a72182470b801d00520a7c0428323024d00a61c580151f72002200ac0090002005c08c800d0dbe429c1e386fb003e005401180130962182c44b88ad07ba0c4c73c852708e2062c01481af10f900a637d838d22960bc43bb86a2802f005c2068610803f3b7c0f88018802f00343088015801200047ad81f70f8a0bb40128023096204643648016801f1214611400d801a002486f8582801b00540048173001a1cb42c18008801b00240078015071a06a40d7800102d220f43998383106e21f41628009071a1df434583850dbe04640bd88910a4a1c7c7168de7078e0fd4015803900e20ca40068c20802b003c0b480090002005487e810f022a00a424a80c5003e045436f86fb071a1b5c0ba81cd118900a60048015022a046408790fd001e05a400086df003e1bec744838d1be606a40d7817b0bae376401487410016182c59c84d50382142433a8c0c805312c43ba86d7088e16c4326401f8dbe184430389391eb5005618986d30d921b5400781690012000436f80150c160e340d781d3125a21f408a81aa802b005418a83170d921b5400780010646005e4c382530ac217bc303400f81ba05a400780150486002400086df002e043c08a824d041a32ec04881cf0c223a2426b8f5d0c16070470881af00d9005e191800e802b0464004400f8dbe388c00490fd0d921b5408a810f02d23b7c578811900021b7c00780150286182c0d583dd00ed005600490fd000205a408c8af11dbe043c0078315146e1b4c16585fd05ce0bdc00a802902020f641cf88730d0e18dc0258081002e42342428695103e1e0c53a82871609005e02e801f002d017602e858514ea2c1453f91fb050e39f485f405d9b460ecc6a1404b888e33a200ad0fd0d9200040b48af105ee1b541c58014803f161453a8a7f23f6194c65840179b460d9464c8b2f129e36c200ad17509e20674477914a801f1b2436a80a50ac1002600786cf21fa1b0c3668001001242f400b81f7040618441798e5d166606d400a860d0bd2370c66a4017801e1b3c87e86c30e1e1b34004800101c2018c87f80151eb20df200ac77d014d003e36f8017122243ac00486df002e05bc00a800f000246dc4928c14802b0024033838d035a003c0e9877d002e039400081b5117e1b7c0b7868b217a0e1457890fd00ae1c7c3998b1b0daa1b2418b82c905821c2c0538101124a047c00983e30be6379c35580150b12007c0a080aa801f0024033838d035a1df40da801701ca1b7c0b7800101ee49140ff81f703da07f446283890146379c00784f70ac60ba449886390cd24972007c009071a06d411681ad0efa039400088bf0d160e1482e83830e66325c16487610d5618e400785750292012a007c009071a06d41168001070a249408f810700461ef400783f502ee2c3c1f4824101b20172033c38b002e2444033406d971207a2033c01705e6002417c8067000205a40778c1480cf0004004801705e605a417d88bf0dbe05bc17582f915e243f402b87330daa1b2436981990ace3d640a1859f09d6053c03681510b25005e0048001217a005c06b8066814b0f7430340678012019c0b48017000242f41918043014a0434069860e821b42f430840a580860e343be8001217a07fc0f688c50c0e028e38080a480cf005c0b4800900020c8c0218067071603bc6ed80d3014503be289814c814742f43074067849a005e87e80171f06019c1c68b1b054e18fc17140678012005c7c180ef000242f436f838b014625f4308401781de43f418a86d30d921b545788009000242f436f8169021a0e3418c8c970efa19740da80a70202184486f819709de183c2f4892d093a00240008925002e019c4bc410d81de2bc4004800105760e2c18088d301f63282077c009000203dc17680ee81ef103487e86c90daa0e344e1877d014b029405340ef801210341c5810d05ce4aac57890fd05961b4c36480010dbe03dc6548ac7002603bc86f85f7029a1a8465085930ace015a077c00900022bc420690fd061242f4303812301de1ccc7038135088e11ec08b8131185625340aa835b0f4e1ea43e4873b12521a5447b415592d6096c3778a45168104d60008009217a181c0778dc0826332442a589c0821b000436f85131406028a07bc00115e20e2c1738937081a43f418a86d30d921b7c43b80a31952004c4eb812300ae362445340a38a26061200bc44713d1002600486cf21fa010c386871100022b54121904b002e326c3998d47023d005e00486cf21fa1c443868ad50116000400b90550d861c4c38786cd00c6059c0b590ff0a4a1304226848d014606fa00bc0090d9e43f400b80d783ee077200bc00920aa1b3c87e86c30e1a1c3c38886cd0002038400b81ed00c6059c0b590ff0a4a130401380d7157d018e55281bf0486018a004c009000203a664d88ea81cb14e41eb806e80cf019c0bf40d38dbe03a2052c6df014a010c19181ed0bca250a052c5ef04a5028e7ac87ce80130024475409182623642004c009000238b404880a501a6028c30740d38a7203dc03740a58122) (ReplayFast.packedGroup 6 0xc8c18a8317022e047c01b8487005a1b7c38686d30d922b1c09b80ef0b32432c4fb851d0456102c2b49157010220fa015d0cd0055045e02b83150d921c3400086df022e1814865851904560c8c08d87170c7e049c8668deb04a5049e05c80bd0ae5045e02b831501de0c8c80e8127022e0bbc303411781de015c80e8315024e121c3034057829e235408b83cf0dbe44543e2805701de00046b4859921961bdc4fb851d026243f4127806d02a3161c47f414f8236044c3e2870d0dbe053c86586f7097a1b5c0ad80c4829f03bc00e854d0a7e27ea09ac0ef0b31016602c8c97026905262b687be828712cc44f41418336102a09ac6c5117104c62c48bea82570cdc4da412999be0cdc639412781560d8c40b4117879202aa086c6310c6616c420e41078c7e3772080c5a50c76023436f852f21fa0e641cd86c9058503fe334863080af18e4332805700b21aac3628a371171015e02c90b300ad03de6a9853d20d503ce23d891c81df009c00080830dbe038473281191ed103962a8923481c300043f040598cca016439440dda11a244a02ec63d00b9032695080c92111035e8aa900107f2221a064c0cb04e6255a063c2610d2102be0848199094502b64ab838080cf130457d4053818e014c83a40338a322722013c0010dbe009c064803311b2019c73087970dbe2364730831315e2441450380cf05ea02ec0bc871112220edc8ba81190002020c1e3882d0c0a379c12280ad0b2e164c29084d9010100ce06b806706262bc40f6822b004e45d400080c9185207fc3e287110dbe0374882879702be02ec067882d0c0e42f46ec83e70af619342c9873d087a10d48818681015e00cc6368c690cae0382019c3370066336206ec0670626009c00080c918521c4436f80e501ba376416e8b23252e02c424e895a81cb019c57880c903fe035c85e860681c303840a2820881c3401480483ef1dd903760338af103fe035c30340a58b1a457a015c0a500560b1c12940d78002035c06485fd004e019c08c8313185235a42908147105a389c16640d7804e1b7c03387110a720c4c5788f5b03fa043c49c40c9804e019c29c831302323d6c3e28495019245b467440d3896249c2064c0c90c0a00042fe881905924832064c02700ce0c4c08c85250f8a125457881ff0a723d6c38886df049e10c438886070bd23e342f0839b025503062fd8848810b166c2ed81250b75007e042854306ca1d3400f8906810b02146a891c481671ce46dd40ab83fe065a00ac5b11fce0052053c0bb017a1a1a052c2bd060502166ae91ab1ab10206215817680a7014c0408d4a80af1b1402b4081875e0ecc68b405387620ecc67a404b98fa0cdc672402d819602e40154027804e20b40008b22804f00b4000806706262bc40f681fd009602043028027023e040c251819d031e1642013d1270d8e14e40138053010a16442cb846916461272040c06706262bc40fe802d0096146408f81030f8a0da488287110dbe1c2408286271bb1012e033831322ea2bc40fe80010102012c08f81030946028e0c781468097020403383130f8a1c4401680010dbe012c46c879721ee1faa025c067022614e457881ed062600b404081fd0e96009c0298001009602160db90f701660212025c5971b12012a042c19107010206033831315e207f40ff81ed0f8a14e436f8081023e1484081910501fe2364303408180ce1304016831322ea2bc43e287110dbe020446c91051626379c2fd8593117a01b2040c0011646380c033802d22ea1304289811306261f14000808100da012c36f80cb1b1201e43cb40818a722bc40f6802706261c4436f83a10bda1c0a03cc70f0edd00a6014859325c226e2014ce1f005100b60008339005a1f141898066805b00b4475407799362a7a016c02d0002019c18987970226032c02540718df24aa2031c6d51d16130a004c6df105a287407980bb001100b647580c900590176387913480af18e44a9862e805b00b40f681fd004e16c4011874b0e1e000436f805700ce0c4c36b805d004604dc0dd8063004604dc72d406780020dea031c709028d017641680b90095015e000802d03da07fc0fe837b06261c3c1b086df0e96009c2d886d70df6181a025c165094500b60008af106f500ae1818e8e80534b741d4401f8cae36a200ec9dd0a82341a00bc6eb069d005620c8e1c801b34642a68a0e80130a7c153863f03ad00060009171071a38f4000c009000200340d987e90cb20054367837d21fa159c1219141034e412a00ac0090002003432c90bd206a1b7c38b81290162005400b88750c210056004800d0cb20aec00090351eb624dc00a80230962034457781330ac60f6488040178dbe40d432c812905761fa40d9830101f603b48a08ca10aba134c26d80570646169a00ac009001a196415d8001023240d47ad8937004612c406881330ac60f648a084f109f6223436283c70a4d0036004800d0d9e43f408c8015003a17fc1018016803b0004004800d0d9e046400a90fd20aa00743e2801f167200a430582f31cba05ec0df40298d961b0c38686cd07ba488c712878b005900760008009001a1b3c08c8015022a43f482a86c30e1a1c4c38787110d9a005c3028cbb13ca00740bd80631a22059a00ec5f900020e343998162802f0004004800d0d9e43f4361870d0e261c3c38886cd002e)) (q (ReplayFast.packedGroup 6 0x123444688370c65021e043863d0e1e0bb438b8937071a1af40dec73310fa20dc4b2410182020ccc74941b7869604b20d5c54712e5069e70c82628343124491040df81be26320cfc70f0c9642d438b86bd04d634544a084f6832f25742a3853b13550216042831311ad064685589e31cba062633381b510f9061619f8b4882ff0c34676417385b2359a0b7c47b0e3505ae51e8ac5231a2ec20b4cdaf069215fa07fc63901960b0407f416786964a8a0b2c59b23c1058e5c68b9e82bf0cfc1a585011699057617b82e702ba0342064c36f1ee20324737415b9c82229426140298b3600a20acc0090ea90126454804882ab002459c415186de377a039c07302b1023e29c808e82370bcc146404985760122089d035097d04460038dcc81ef09145f440db86222d82069c6dd0995030609e8846817f2c9c4b79202810706cc4784035806a2c440418035018204440a880c1022200d438280db017e3a5404c80d30db61924878808301ee0d240a740f781ee04b2088c0830e0a036c05f8e950c9200d436d90f10cb206cc176811b01a5030628780be81330bb404c408381060ccc19e80bf0c9200d408985f7068a0bb43fd408386660cf405f864901b600d436d811121e202cc041812d0cb21fa417684f301a6468c52540bf806a030405f834b024d02fe0608035017d05461a5850a829f296409ac54514a1030606d8035022202cc041903503661fa4279833f1c8a046c060836f06962b045a2825b06a6371451a812316a9046e1a5811a82572e4c2a48ba4824f2d242a28b5081ef2d2407b8b50823704b43578b5c822f0dc413a411394721514520400385da000a088c94701b5041e0889056820310dc5a540f79ef62d743838e850905034e50880d281df0d4c9608a4081d30d4c70d40df8a822d3a069ca610666291a064c1ad08dd03165d28543179d0306678812c817f0ccc8ed40b786964842059c63b0a5902ae15a917e806b000401a408d811a1d6c0cb40a58d5a0d4465e409d882e0342042c00904dd01e6406909880ef19ec33c80d080cf000401bc0090d5a00d61a98009196900ae31c8f8080531bcc10b88db2319009e54a85431545007629d8a56802725c42a0854b1529002600485fd002604640778001003a332c29e8cb6803b004c08c800101de00a41934013800203bc4e58337001b26d4005c54118a9002600086df003a002c85e8035221e3d6c00487110626034c3e2800c8013007401a80010012002c85e910f1eb6004c01186050dbe009c38690cb1cea01e4471856f09ba22f41bc80bb037a431c866802b016500d600e800b217a03a2005c01d00162bc40f683130f8a14e438880090dbe009c1ba86f706ee00d48828e51020602dc4448661006e178446b403789f61f5c223400b8012002c00e80010dbe009c386860521961bdc4fb81191cea01e44718115021e35a428e81310b0e2c9c88c817d219a00ae221806c8017007401390cb00161474000801d006a009c30288e300161bdc865870d0c06002436f85870066211446a803d1055002e00e80270dee432c302870d0c06002400086df116a3e0c03b81130236019c25e802b0646002c3308037024e027484a84468057009c00e86f70002046c004870d1f0622d430290fd062a00dc093802a80ef1bdc05f83590815016657a80df1215012e27d8448806b1b7c03c8008805314f419b8c54804b129418887c0803b009c00e8413001100763038c9500130024013400d8b621252004c025001a00240878af103fe07b40ed83130a723d6c08c86df06ee1814099824f0e221bdc1d090cb04560f1c482867f01ee333c040878108f6343c3fc8729103e33aa004c027001a0004386801d03ee1f1436a86c9062a002411582531cea0a6c17083791da2335a00ec70d003a1b7c0148024805b1f0c341402581de003408c8598803b009400e8ce8804b003401290bd023204d2012c027001a1b7c0168e131eb600940608058805b012c01a801d01de2174016404b806a0074387800d01de000430181ff015644f4291804b21fa0f2424c839b020235a4364800921263f7c09f8f4a806b009c00686df21e218fc08781150c76236400e80011ad201dc87e86c9062a2c9c115803502fa04c48658606806b00d4434825280ef003400083c70c0e432c37b89f7049e2c9c0988053814a01b200ec119001b009c00e8af103da07f418987c50192003402988d70e221b7c37b8ca90c4e1c5a029c3130a721c4436f81130e96031436b86f7004d00360778dc101de01dc36f801d06262bc40f687c5019207fc0ed88d913b627540298cf3001901de36f801d06262bc40fe853903da1d2c38887c50192044c06286d703fe2364860406387aa0212029cd1f0a9a285a00ec02700a603bc3028dc1003a014c077860512a22a7a029c053139a014c00e80ef00ed014e00e80010b5d00de4809252805b0f1c89e851b0932014a00ec01d11d635a4000801d0376046c016860521961bdc4fb84990982049c866806c805b03bc54f40298c064bca00ec0630dee432c014801d078e00b430289f70e1a000436f8d6902620544422803700d9018e0778599003b000407788b509ce00742a6812a80af02ec3604029805203bc30185988053180c01680ef0002044c08d901d102a2bbc36a86c91d16018c3908131005100b608380570002) (q (ReplayFast.packedGroup 6 0x30da11ec3b3090237e211dc5cd078d08de37986eb190108ce0d6875e83eb0c4c0fa423189fe44b2115c33b066228f209bca55068e0d345a68001180502f62348954807313046644023817a186c1f28e1f004604dc01c422989760f32110c0111bc9087638e8bf08323064449b89668437220c23b85928423192c3fd420d939e1e341fe83f11ded03c627f85be807703c401d420994c60cc452441d19ad607420a0c6f70281081e24a8b3c8397072c10880092301080e1018c3681ff03fc8e442038a7a3152100c1e503c22d6c0048a62807f00fc14e820c828306640a040b9819a02e406586a91175052e0a590e0818303043e941ff80aa2f1a0fecdf5057602e418241f785320bfa0e8ce0524a502b600481d1058a02b20fac2bb015906fe0df8a7881eb01ac07a8c50805b0de4066856b005902f61f383e5017a3e4a0f8cf9d07c907b64518f6b0e5103de122865501ed071e02781c683d3103c47e41c7838e0ac403a402d805a494a0f1c38b03c5070e0e182a0838303bc0e041e39d1a3a9a0eec55903a5041e1e0810683af38048e441c183822ac20e9c6ed251e280493241cf988604b20dbc1b7046208fc76d41c3846205da0e0c34717a105be674810114fe47ec325809b03c605bc42c41bf876629c20dec53b147d06be0d7834d068e2de20d7ca41068629da0d4c1af1db204fc7c74195832a06a20dbcff904723b620d7c13d028a3ac20d4cbd70c3a3bba0cac23b046208fc78240798ca201e20c2c3b11bf105a60f2807882cf18f405e8417091634b2031c1e500c5057e4948125051105763ef8e3682a31bc4494812524c9052608b8e3682670ec43448918822f357c3fb410b8b3629ea079c0f3112503fe2ea8e3681e74b2c14440e1a04640941f98bcc8193258c69640c581f60344247830081770d240804027804e14ec29e8a96813b4aec91740938cea259203dc54317490056000801480d3026c31e91f503ae3342025c09306de045a00ac0e1002a012c32c82ed01d1012e0b3853b00f50056070801501d2027432c87e90ce224dc16584f31c96020c0ca834b030a012c28980bf09020dbc034404b802a0d2c025409d82ce00541a585450309012e19f894a802b038400a809d00961fa402e84f31c9606dc8d181cf016d027636e924b092e126c0748e6f035221bc1c1407b867e070a025c01500ba012c05b8e4b036e14448d140778ca61d7452280f31095012e070804b0352005436e873d01d215e4037805d0b6e0dc4439807b02be01da03dc6dd021501de07080150dba1cf4074857900de21cc1b8804b035201740db807b00ee0eac0e089ec80ef1bf403b407b81c21b7439e81b70e0a38544f683ab02f604cc363914480ef05ec099404b81c2005436e873d01d215e402e806f071a0aec4399175059601dc03d815f009501ee37f84ab029101de2bc8873071a1f740a887250e4e11cc7bf404b836e392c70a870710761cec348865103e90056070801503661fa4279804b00f64964064891b02d1012e07080150fd213cc32c82cb0096392c05b86931cad01a69729214802b038400a81a9035e03a4169806900ee190c0e982f901761dec05b8b0709c6154404e81bf0c9e03fc42b409d816e1b8c07481b71cc6196c2fd833f186101de070801505a6392c0628069035206bc03b80b702ba47640fa85ab01390576070801505a6031408bc1a9035e01dc31e9113037901de31e911300ee21ca062ce4b00d206dc06291a3016d03160708015036e01a416981af10e603141d589ed022e23b40e0411786963ae2062c01501c206a40d78495022e0b4c1b88873036e038424a80690e0a05ec09986e10dfa1bfc38388270a3e031441a81db182207b448141339a6204cc223401581c2005404980b700d2395c41a81ed0203226c96b409386de01bc0494015802a0eac08080b7036e01a491c410181c21254037801507561c341c6837106e603a40db806922ea05742bc89ed03ba110c0e081e90e2d005608080e103e218f42258093016e392c00a806906da2c1c8ec864f03ea16ac04e896506ce445a0fac34b254d005672580e103e218f42258093016e1ccc0fa80150dc601a4583870723b2193c41a824b03da16ac95341f5858209c451787d4812718f4889809283e307c4080ce6f020107c60f880b71c9601a43718e57106642843ae81b683e3038438291750a4a077450e8146818b38548b081ed018904060778543020103160968e150e0e20ec39d80c483db0ccc07e8838818b03143488651191d050e1f08bf908e64502085c6ff0ada18ac085896c8267232c6d0410b8266042c0a141e98ada18ac8ae41dd86de0dcc7af414391da050a049c36f06e63d7c04980770fb1075e0d781a90c96026c17691f5112a09a4068841713c2204c42d916d2375074e321911281771b0c6f1409d8cea18f44b2862f04ce0272025c0e10b6e074c81a863d022615a42b587d90176024c24991330096011420c83cc83a7025c08985690ad6480c04987d8839f044c2b4856b0fb20dbc049920280f706cc92c84910c8640d492e8777012601ea05fc0bf010507361b9837110e621ec3628b908193032407440778c7a01dc7bc41c186964a22064c6430922032492e40e181c20cfc0e041c386962d3a0e0c34b01bd01a63828068837f18f4737836d06d62c1c327875924ba) (ReplayFast.packedGroup 6 0x21c8f9849124ba0624590408780d217ec094863900122d6c0158bf116de1bbc07389190fee42843d1909b04aa0874327810c80d300245ad802b17e22dbc188804b025a28842ce80690c31012e0048b5b00562fc4377822d006e0bb404c8bdb009631bc82680c3016603445f680e9010e04b40d8854d03b61d3c0734087a09a31bc043863f03c503a61c28357018e04b431f80d3033e078a063c653018d0346015804b016600dc637904d126e002404c86450bf6046c0d0823324961fca059c037209a063c004809917b62fc412a82c1070609ac096800916b61bbc1e180698ca6196c5f685fb025100ae00488c7006e1c3401580690246077c5e84069806e00ac1b8836f001202cc38688c701a218fc075818d00d244d4073854901d106360048cf681d70344059803700560dc4826818f0012231c0c8860681a30024059802b118e00dc1b8904d031e0bb41b7870d0c0e19143fd81eb04f20a8c0758de30ef500ae01b836f0012012c01588c716b600dc51081cd0366030c2a580e912a22edc0c6812f01a204a40f883d5162a3eda068c1b5035a0dc489780d0839b002402580b3006e231c73781230c0d012e0048bd100124742015c009006e231c015812902462f442a380c30a8a012a015c0b3006e174c015838d006e0be4303402b801200dc46381f317da0be4015863901f207320f9c5d301661a2c30341d983b22f42059c037013217dc09480090c022fb45ad836f16de02cc0968a2106221684328861883c342948f8889280d30bb4004866d1162225403481eb04f1077e2a2801f0cda039a025c04b01cd07662a280e6838f44dc5008288838b29840048b58834f30041a68a52832700546c64187816e32020c1cb5d068e090a007c47f001d06066098343069a2d740048a6482df2ffc1a1834d169200245284169969a002452a4157890a230209dc53b18a9041e242831a82032bc4882810300e903a611f8ba681cf491c5ca40e381d2064c074820881bb35a47b240c381860cc419f833b134200244c040c3936a0d2c1a9898d001225d205dca1b068e2b0205ac54b133902ae19883371322152c5b940a9969a2d742ad8b4e814b375438b40a38e22399c16e80971b1a31ac1988bda806f00dc17e409b981e195c605409581362c8c1bd809515e2010c189914f03fe45d40a3409d856e07d204ac09b164601ac04a809d05761d0c2da409d81360e048b280a2812b026c5918e29058a0e04008914f0129026e86580a4812b0664051408b947a0784562407d9ff60e3203cc6e5046d01d6090811f00862bc2027ce751991013626f84d5105d010636c85e0803f007c0264027861a079484c825b0fee1e8c1ad401f808209ec4758ce90002040400f863d0c86191c80d804f23f629d406e8585004e079403e8fff0bfa01e469f401f8002040400f807d1ffd007e03a80270002040467488eb008209ec6b18dd90bfa47ec24a8a750e1a1814301801f02d2161203ec33315ed01d6000810100ea0d247ff4075808209ec116807519d223ac6b18dd9092a081c53a8d75143101d600081010082077c67488eb04f601d47ff8d631bb2125453a8b151c9101d600080ba809f33a402088eb0c7a190c323901b23f603742c2804f00cb0b440f081d8808301344758ce9160a01040328fff002a1612032cb0511d633a40268d63041e010413f85850006009c03285f901ba00040b7406599d201344758d63041e09fc04d8b3305e6007c47940038bfa18143408002809b0274026832d15ed0146458854f1129013e4b08c8a809b04040048027066a2bda018c6ef122900be27a87f0800f21d4002c70f0e1a00142fb86010d021c34388800306f500163878711000e00140f98866800b1c443878007227201fc8cd835f0d9e1b2c36186cd084e192413d8241077a23e46c98989137a013c01882a70f76412c01784330c5a00145538ab7030e02aa018c7110e1e44e44de804f00fa109c13d8439012a10fc1478aa5154e28cc22880e7045e0ab40188ab722ee1ddc5358ab5072a39340c387928063193c34689d30d562aa40ab8a6c800f1b2c102870d0e1e1c4403f864904f6001c15289330e9e10e421f805f1152412c50c8aa51312019405a8de1084a07141e9813b0fa61854159804d00e9001e32485cd0896001c01882a30ef2113423280fb05760342018c5cd0e1a01fc213827b011600c40288e81064a42dc5338d9314322a9455a832b0e7e0e4c726813b137a1f4430a81a680a31c3c2e6864900a100c603f864904f600c405440b58306211a054c70f0b9a014622290ff193a2afa018c08b1d020c946c98a191466211c552832b0302038c55b873f0c2a11740e389bc800f01fc003808b1651001e06680cb0b9a01fc213864905461de422686a9000e101c7178325156e1eec0548a671b262864028846100620acc4188847035a364203fc6db00fe248c08187e3164d01fe04d86490db6382c38b40418db616cc03f85cd13c2252423280b50366475c2ff8040816b248c08188e9164d01fe03f809b020e192436d87170d9a1b0c36586cf043e43f41208021199101fe03f80b5018640d4855849f102504a61228128818f1d74427873b078606c40638a44848b09141988c72848b00045f1424394960cc45324137826e08ac19b833b000229ca120c6db0ba21c4c36b423f8662)))) (q (q (ReplayFast.packedGroup 6 0xf5462240838002020c004808f003e035c2a3811912ed035e00483370a8e04644ba40d5837e0cdc52983b314b5023e000808306760d342a3808f13450216042806680eb040c06a817500e9023e08c801e810b00240e8815515e1020e041800900021e6a041c34d00120cdc52c403382b200ca027c3c703d100ce0198119003e00cc20980670bfe04641e3804f08f617e486586df0e1a42f44fb911d1ad20624929403380ce17fc86580830066019c04190cb0982007a041c0670bf2432c37b808f0626020c0f6862b02c9020e047806706ea17e4578822506ee020c027847b219600040428139010205e40338009116a069a047c04f08f6019c86586f700020404047408580ce013c23d90cb0002145c28a808501ad040603385f921961bdc0f6862b07c6145446a408380ce17e437b84b7010607b431588d507c5020e03385ff2196040401980828203002403385f9009e11ec3c384b70002035c04290bd1ad2020461540d780ce432c37b8af1011f050403681310375021600480670bf2013c23d87870bfe432c00081bb0a3a035c58481a505221a7c5818df5062602140478100831b0a4c1d883af185d015e02b8f21047240da02bc2350a51013e02786df0e1a379a027c0670bfe17e486580010012013c02b88bd0f0e066c0c6851502b2020408681a71e660ebc2098292831b056403390cb009e17e402b88bd033600040bc81898b1201b20bcc51d023206ec036405780ce494c34b892b00ad059603386f70dbe1c3402681ec80af002403385f9009e1bdc00080570816063c0cc8179193605920bcc0670dee00042fc804f00ae102c0c78199003e019c00490bd02cb01ac4fb806c809f019c2ff870d02ca0f1c2728643009d059603384c1219502ce3018164802b005463085fd18b605e462f859b19e6318c1b78a7b016505e600a860518c105961a38a5880fb05e438b829b1ec601f20b0c515003d055e3758156829b12a42ad81d70461000e3878002819f0e6c11440cd819a033a092ce4b17d9048e0a6838c807b00f44b4410d80b62e22067c0cf1a61042609f8280808f011c48440ef81de29f419b8a6081df29841988001148d01fe0fd807f0069020e25b801e80ef001c0e0800717a2344c0028bcf0c0200545e44007800a04245e740059a2600c40028bd1002a2f24003803503f603ba003c0051a262f4400a8007179100160188083003e00c403b8bc90c92486c5c58005226901de5a8868b1a2616dc00a8bd10db204345d686f500ee2e2c6b4812f090212641d884ff1fbe1cc47e640778062192c2d9807717a50436689801501d22f42071c59b0cae212c426884f0ff21fd469c4007800e00c60718a4125462f44301803101d3326c00f4031a5462f445e481230e1203a45e58b51175a0f54097810d03da35a439892a317a200c47e483b11ac62e2a086c0e917962eb41ea8bc9021a2f3c5e984571e05048e0748bcb16a24a8c5e88e89175a046e1ea84ff025e008e0118d691fa503a69518bd10bfa03a2018c123092a1c4408d8ac9021a2f3c0188a4105a204b4348881f0ff239b400f8bc90e562512091c12325462f44564810d179e00c4520812d016601942fa8bc8824704345e7803114822f2c08d812d15922d4498287f510424b7a08dc031148204345e7812d25462f4456486530ca22f4c5e585f517920194059836f035d00c69518bd10bfa2d4408d8bc9021a2f3c564812d179619440918bd300620492091c10d17962f3c0968ac902462de44738125816612544cd4123a5462f440868bcf025a2b241b780b3214a20443fa801f0512326c5d6411ba546180c5e8410da5462f44084c60501d103ae8c68125127903a652080e386762d42065c577005502ce06580b316c9032e0048a690002032a068c4c3003d032e642833517ed03266b491c281670cc45fb4069a0fe16d4034833b168d00e601c8ae8814b11cc73940a38756220204bc65702ca4b2c347409383261c1401b40879ac604b2041c2bf025901ce3b28a351436079452d4069869a16d201cc20118d500ae01b802b0071012e01b80398002038a015c00900722f6c015864711f6002401c8bdb0c0200245b7800900962fb45ad803917b600ac32386db15a217dc09486b51d0604b2015c00901ce00e45ed802b17e218042fb8bed0252120400b403980e600e400481d88073002403980e700d2012c01b893700120ec42a680c3036619643f4808304a204240b0803911f901ce00491f3006e01a4004804b00562fc44638b5b126e01cc5f6808703661964051809706da13dc38a86bd082e086c3174087806e24dc3778009045a0d5c1c284f7018e059c0964073926e0be432186710922032427b406980d21c3c004804b16de2b440158bf116b6442c0438bed016604a42d580730c9e024c0658199031e034431e896504e2004486680a481a3024c0ce80090056021c8858733006e039c24e854d018645048f9409380122d6c0158bf100962b445b7808717da02cc0948069221616ac39988c7006e451c411809301ce15142a68bd10cb2030a039c00916de012c568802b17e22d6c3778bed0e3a212c3d2909b04ae09641ae884f0e761fe44618b350d220b5413e85c108fa0eb41da8073178902ce32b8cf3226e357c425881d0f4a1a4413e909a810f00ac399910b00d2002446380370c72) (ReplayFast.packedGroup 6 0x401e80210036432c7448045169a2d7432b800516a6180c51a80672392074c426884f025a1f9439d802f25be2d2c0698ac080cf008474490cb0151001601e8021219601145ae801b1d122d34033800507aa025c0728f0280cf00848658b5d00363a248df8b4c808b008400d850521963a24022811b1771011601e80450042006c2828e8900ce180c08d8bae80cf046c115403d800200f4010801b0a0a3a2408d8b5880c700045f7403d80423a240008bb48043008489386c701a2008489386c7063e1fa42618120804300842ff803d1d12141430d86050036449c3618cad063e018c1158c3e80c70c7c1ea8331041601cc27f902a80430cc401e802118d2180c035403d8756008400d91270dc214148658e89070a166c198806718fe00f457380fd03ca247c53d880510021e74190830f00d6247c400878903ca31142cd822d011e018c4f585df0cbe08643b682db1b8e1e3c1328785050a036416f403d9d1200841988067188a432c63f801b0b3616dc1d591270dc21b142828083007a076c04785bd0fee2004401879d13d63eb448b8c770c9e2c645fd40838042019c035c34701dd019e89386c3195a3a24282861b0c0a00ec19885b7063e449c36186d9041601cc6f3820c807b449c361820f05da413428282d922e22272010c331007a00841d5801b00ce01ac07f80e51bf101ae744803d003601ac61f814d189901ae893802100ce1b0c2e491350fd20c7c0904067810616dc01e801b00d6019a041c03d00420eac00d8e8900b501ae8df80b318b1019e744801b187a055c2aa8c3a80bf26a48df89ac80b70524029cc3f237e316201ec331007a432c301831f030500f674490cb189200841d5801b18da166c2dc87ff0f8e00f463184f9157100f600d90cb18da166c01083ab0b721fdc40191270dc23a2462483d50bbe08547d6864f051231ec34586d9218a1ffc3e38053007a11ec27f83fe80a7006c74490cb18920f5402d84ff080100f68658c6d007a076c0f2825305da2baa01ec9370fd2432c74485050c36006c636859b063e449c36286c914f608345fe824d16320e340b98167031e0dac3f74021a24e1b1c8658331007a008463187e90986262a01ec01b0662449c01e91bf008a014c89386c30d8e034426187e91cce2e72029c6c718b21fa42618d6c808b1ff400d403d8662006c744803d0ffa30fa01fd07d15b500f61988e890c060d1c52a40218afa034200dd1270d8e006c068803d0a0a0084022860500a601142ff8605075600f4282803f068e00f2029cae3065e28aa01fca5d007e2aca022c505008a1acc00d91270d8644d400f404580420eac00d803d0a0a432c7448603008a014c29d8d8680a7014c48f853b163d014e3fb90a100a6079458b8acb1675014e400879d0fee4284190830b18822b2c63a404598b6367c595803f861607946bd40218042180c00d803d063e449c3618505225219b44c94021a24e1b0c43a85050c16449c3618cac803700f418f91270d861b1c3f4803f003619b443a815a8037449c363803f098601143f4803d063e1414744811d0042369402986030c36006c8b8805f00ce0cc4632406780ce0cc4571406783ca083202fc03f224e1b1c02987e9007a0c7c301815b09861b0c204401ba24e1b1c01f803d063e1fa42618045023a006c0914053a24e1b1c01f84c300a61b0c28286d90d661c5a029d1270d8e00fc3f4803d063e1b0c2ff872d02b5013e3028ff100d606d41c6403f8fd2141402785050fd200fa027c54b0a7a27d201fc9e70a8234ca01ec001007a3a246b4403d8a0a017c027805316aa00fc5d091270d8e130c02287e9133a3a2408e815b025e13fc08186b91f1600f40b880dc80bf014c2828b55009e3a243018a4301ea0322029c5050002001c0298545171d015e2a2800680a70004003804f219614145f28559224e1b843618d630e5a04b40838be0809f14147448c411762002419d8aa0807f000428280b50fd2150c003403b80be00ec1c6403387662202016c5ff0e5a2d4c0998b4880333e741f0401380ce020c45a86f70dbe1c340098043064600fc00c8ca911ae171c4f781ca803300fc29c8375005a004c19180670dee1b7c04190bd116a1c340a580090eaa00040428d690066376408780190b9622244f2860b1f0644bc3d5804f00ae0cec0c6403f8026019c37b86df010642f445a870d0296000486580090262014c6ec810f0b962c9c01f817c80a7004c021808300ce00243aa90bd0dee35a445a90cb00661b7c38688d51952047c2e384e50c16035c2f1806d0b0e494a016c013000200cc00486df03ee43c2009c009000200cc57881fd0106019c38680131f06000486586f715e204c40048755010a42f46b488b5032a2184027401380022bc40048755010a00cc17f8195005a42e4041800900ce22d437b86df0e1a04145938013010600240338755116a42f437b8d690002432c098804f0e1a37640be844301aa23f2016c00900ce020c3aa800121961bdc5788131217a35a436f870d0bea07b40808105164e399c0168dd9022a1724029402d8e1a1b7c03386f70202041404190bd0bea07b400090cb026200243aa8d69116a00cc46a8ac7011a00b2080c067010642f437b85f503da0004865813100121d546b480330b8a1694016c06d005a161c3e140d78bd237bc929408f98e2)) (q (ReplayFast.packedGroup 6 0x46001800b0db2001c1a190bd0022181430180171346303c6048c030e7a13fc5ff801d8762246458e87ae802f002c00886050c0642f40018007004214641b78017135e26cc4db89a90066269a00bc00b000e008428c8603217a19640d9903505ce09441b68d690e6223f4900814300da13ec0c64011801642f400187110db2174c00c806912ea29541b787170cb2090c35280ef0c16071c31d8a5e8007002c36c85d3000e006400190bd002201a443c89750cb206cc6b482bb1c7a03043e687170d4a182c35980b110ea031403640118686180c008801711c230244d78c6d18de15e4027804910e5005e1a190bd002e2fcc6098c03061a22d444c8c00802f42f401084f30a3235a400b83b30392057200bc9a718de19640d98ad904a209340f281a88023181430190bd0db20d0c38c86eb0022166c3fe8c0f007a05fc62285190a6630d2008cc09135e19640d98d6904a2452c06080b10e2d000e0058011003a1814301800318c6317c3fe8c588007002c00e86050c0600442e980070686000c6078c091826026c24291bf10da300c34c801e800718143018003002e007c29d8c9b18a646fc01f8052802f31fc5fe8aeb03c231ec2a28d63184d000e30286d90006429c00b8545184d005e0078545002e308a00ec019003a2962008c00b0db200643868011149a296401390a70269009e003800b003202ec09a8d63192a297c0138a5a8023065c0038343002233ec29d8c048023002c302870d0db200ec176904d214e0dc424c8045005e093c8678a1d053e004432a8278808b23742a288cc805f062c005904d0ba61b6438686f72196180c8538045014a01841768059255e45d40bd842901ee2c3c01786e902ed01863be810c808b41341768921159a0c740228caf03f100ee00585790c06432c37b870d0db201bc4398373255e0294066803b00c20e341288065063a0222032d17300d90186037857910e6033432e8731088d0116129889d0022033c0ea403b80161bdc037857910e6033405292af06e6180c865803b0016180c86580070cba2aac41691750852307456b81e5005d00ee1c6917304a201b426083c68017001c1a58037009600ec04c80450016030c64a857901ce0dbc02785450195013e1b980be8017001c1a5800a808b001c1a5800d000e0d2c025803b0c0231f40c3865700f2174c01888f3006e196473382cb13be039a01dc04b006e174c003834b0c0e00d4338800c806b001c1a580318276032a003c0df003228d401a80370c0a17f430181c516aa2d4c01890cb0076001c28c8044807700d401b8019146a18140e285fd16aa180c5a980310a8600ec5a54035803228d401a86050bfa180c0e28b5516a6013c3fe8b5c809f15e436c870d009e429c6378126809f22bc1b9836f168a21cc560804f1692151405f8006809f358c09681e1000e01262b48112806b006451a802b012601fc30085f7024a2d54288913110761cec8ec80b7192a2d2401a8481114207bc71f864f06de325c0e74045969614f45a7403b916a01dc29d8b4e8063166c5ae811701c647242dc83ab07662d2c7be80a8803308b40348c4b068e08b40348019006206cc03b804b000a13cc19d8061008a013c01d8dd900922d240328b5309fa0ec42ce8863025a0afc05d4065845a17d42ff85cb0f0e126404f4049845a01a400c80310366012c36c833b068e17845a28e6700922d4a027c70d0ae202a455a4049868e08b40258d63025a1b6419d872d214e2d6403280ba808b08b40348019006206cc0258161000900c602586d900d200641c69175018200c4022811101f601a4025838d06761aa436c80c1000a02e415d8709068e22bc05e925310ae3bac18087e30152145c24c404580c245d4060833b068e001486a803b000e145c28c91410aba48046f78cc900d900ee242847f16b21cb45a4403181da01f200cc04b00d200141108121098200c464d85190076324c8778ca7044600640ca81c30d52024201dc1210096146464990ef0442088c8b58875103632b410784990a2a006426091670386012c09085150a3243bc00c84c122ce1df41078cad10ea028424c881b007604347998049008900c628a8d690eaa088428c80c10062013c1a68347067601dc4c68b4703463764714838d053206da027c0310eaa14546b480c10a3204dc2608f9d0b6a37641078cad071a0a6c24c806d03e237bc57688d100e21ca477584290486156c54240318a2a35a43aa82210a32329c0d4804f068e0cec018898d00e6068c2fa8227036d013e28c89f3066206ac01840498db20122022c2211c5216d40ed85151ad21d542608f9d0a32011415f838d031e324c87781b90fda45ac00c80f90426083c58780810142294420f842c808b16d428a85191ad213043aa838d031e43bc32e81b9003203e40408059161e0a0c05d403b81c22f341fc81e6805f2d2460e810b17e900b62e68e968053326c5c240058036001400080210bfe3a240168baf0b36181451e8b4d042e432c5dc91270d8a1b0c2828cad04162b14045816b01d600a43fb8801025a200c3c486391cf6193c3188255157a0a1480a82cb07da065401d900e805b001400086050042006c2828e89005a046c51a402d800a00042ff86050042449c361802d00ee32b4027820b06761d94078402d800a0004010801b224e1b0c19d802c800b) (q (ReplayFast.packedGroup 6 0xc4c87e81db00020014388801300463abc0848181001a0fac771801180324a5c008400d801600040028edb06261c440098009063e3b9c0068ee3003a29742ec83d51dda05a434e80a708d6145c24f401d801600242fa85f914b600741d9871b0762294c52f805d14a1008e1fc83ef027e3e540068f988037130400d402196464a5c24f401f80262f1a007c009001d00160098004803b0024077401580020c4c03a8bc680230054008400d802a003200dc0150059006600a83a08017002c02540178e2e005636f8002802301341f040078676001a007c01306f62c8c04e4007800608b40258001001e001c11690bd002a006400b8af10036004428c84ff0129006e00d801715e20c4c8ba800f0002001c85e801500321c64116834d09fe02543848519034e007c6ec8cab0b96007200fcaf100860c4c8ba80010dbe32a449785c7178e007660483b311f9006e116875480331c643b540178002003c38c837a8023011c7c1823a801f000c00980010301001e003800f0a76004200ac34d180500461a68c06801f001c1a6833b18090036233804d0529002e0048002800f00040014005862602b2001c00306620cfc01580050c0a0042002c00b000a000c1988337000e2e04008833f0056150c5b98c9b0bfa2dd45be80f300ba04b2005c00500060cc419b8d0d000f00440018331067e00ac301800306620cfc01580110bfa00140038bd917c2002c5c981330a922ed464d8ba4801700440018331067e00ac006800706de2db438685fd17c20014007812d002a2ed44fb8d69025e0f541078acf162a002a00acc9b00f50036002800306620cfc01580110bfa001c5f08063001a2ed45ec813303ba021c5c9400780060cc419f802b002217f4002800717aa00545ee81570aaa2ef200ac00306620cfc01580110bfa001c5ea8005001a27dc6b48baf025e005a003c00500060cc419f802b0afa03a4002801100060cc419f802b002a1bdc242836f0bfa15f44fb8d69000e15e400c88b7176221cc379859b019a0074096801b112619440a9401d9ac6476a00dc59b16c604b432886b51ac23f8c5628b8705da014200cc00306620cfc0158005025e005c008800306620cfc01585fd177e001200bc4850afa0f540798fd1025a358c24c400780060cc419f802b002a00442fe800506de005c003899d131e166c18886b71331005e00280030662151c4cb401580060cc419f802b002217f40028015025a150c00b8c9b17421ff45d44017802e1bbc3fe81070ab22ec200bcbe501e62ee200ac00306620cfc0158d63002217f4002857d090a12642a18015002e1514014401797622ee40c28b86802b000c198833f0056358c00885fd000a15f4262812f1ad200547e883d500ae2e3a00ac8a324563f82008c003066200640de8004801b00140018331067e00ac2be80e88017096c7db40078a8e00160018331000e006419f802b00ee01a40028519147614f451f400780060cc419f802b00ee42f436c83370c0617f4003800b16f62dd427f83d5025e00345b980ab0a9222645b883110e7a2d7a006c5190045002e005800d001f000c198833f1ac600aa006c00306620cfc0158077000a146400386050c0642f40b1812b001a0dbc0078b99170e08f45dc400f801e2e140138ba8801f0ecc2a48881172d00360018331067e00ac03b851909e6001c30290bd025600345cc8549170d0036006801d1709003644c854901b5002e0018331067e00ac03b80050a3213cc00386f30c0a180c85e812d00160dbc0068015001e2db45d289950622004200acb6317562e6418884a700230ecc472400f8ca2000c379833107aa04bc144880510161fe440787e71252185c26784d10a622e6a006c5a10de62d9c5ec8baf004a2e7a005c12d00162f745ec81c7175d002e0058063174a05445da400b8ffa2ee40af8ba8800f000c198833f005618142fe860300ee42f419b801916fa2ec45f08bd50dea002c1ab836f17ca001c063812c800f006c28c80068017000c198833f005617f45b4833716fa006c03b90bd17621bd43018bd50a322e841d984a50622239409680079ac62c2a001c0190006002c003800d14b217f462d400d8016000c29d80110a76006452b40078006002c0038343001e006400d8519001a14f452b801b0a32003429e80118bfa313a007d07f0bfa302a006ca530bfa30c2005c007069600dc00580350fd20032005c007069600c4003804b0696000c09485f70016144c006803718de19640d98d690072094412681a880170d2c1014003800e0d0c005801f002e000c008800b000e007c1a18017000605b46e9800f004216dc00383430016007c00b85d3005e00540ed882505da0842017c5470005008600383430016007c00b8003001e180c6f8400f800e0d0c005801f002e000c00c800e803f000c0b68120802f42f428c88b5000a449c609907f18061b1c30286030986303c0518c088023151c67d400f8a8e2962001c0070016000c008800f00321b644ba85e1029d003e36c8605002e0dbc00785e1135a26cc4db805f0a86326c4d3400f8c0a180c00f8c9b001e31a40298c6c801f00840078c63183630f4013c3b11101003e010800f004e309c04b8c16804f0ec4099805b1891008662f8c450266308a00bc603068633ec4d18c09002e300c0208c9b1ec1005e099804102dd) (ReplayFast.packedGroup 3 0x60004009837b22ea00040028313002605640a3801f16460152002c00b062643f4388800100261c2400d80af02b2005447e800b000200240038005149e1c4418990fd0e12006c0ac8015001a051409e8387001e3ada002c00b0e220c4c87e87090036001c0008005002600240578159066e005447e8011001a006428c80170b9606fa00cc007028a0004002815902120c4c00980af21fa00240d281190031005600580010026005408c91910375006600580070002004c0048ebf1d5e003c0108eb70bfe0e1c0df401180161c241f583f90032004475d401980161c2419480111e1100360058709000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33976 : (runProg 6 (evenMask 217) (s33976,get4 s33976 0) p33976).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h64 h74 h76 h91 h94 h95 h100 h109 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have good : Claims4 f s33976 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3783,Z7461,(R u1 Z6 1)⟩,⟨Z907,Z5037,Z907,Z907⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5433 u91 91),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u116 Z2705 116),Z6076,(R u116 Z2705 116),(R u116 Z2705 116)⟩⟩,⟨⟨Z247,Z4150,Z7827,Z247⟩,⟨Z1082,Z5138,Z1082,Z1082⟩,⟨(R u36 Z2042 36),(R Z5508 u91 91),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2873,Z6632,Z2873,Z2873⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4438 u109 109),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1231,Z5268,Z1231,Z1231⟩,⟨(R u12 Z2252 12),(R Z5727 u109 109),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u121 Z3058 121),Z6805,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4919,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 (R Z1604 u91 91) 95),Z5349,(R u95 (R Z1604 u91 91) 95),(R u95 (R Z1604 u91 91) 95)⟩,⟨Z2463,(R Z5820 u109 109),Z2463,Z2463⟩,⟨Z3527,Z7030,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,Z7518,(R u65 Z31 65)⟩,⟨Z950,Z5063,Z950,Z950⟩,⟨(R Z1921 u109 109),(R Z5460 u91 91),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2748,Z6224,Z2748,Z2748⟩⟩,⟨⟨Z296,(R Z4224 u109 109),Z296,Z296⟩,⟨(R Z1124 u94 94),Z5160,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2082 u100 100),Z5583,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2914,Z6720,Z2914,Z2914⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z4571,(R (R u74 Z489 74) u76 76),(R (R u74 Z489 74) u76 76)⟩,⟨(R (R (R Z1313 u10 10) u30 30) u58 58),(R Z5288 u109 109),(R (R (R Z1313 u10 10) u30 30) u58 58),(R (R (R Z1313 u10 10) u30 30) u58 58)⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5753 u109 109),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6831,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z770 12),Z4950,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1700 65),Z5377,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),Z5839,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3585,Z7203,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,Z7605,(R u65 Z68 65)⟩,⟨(R u28 Z987 28),Z5081,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1966,(R Z5476 u91 91),Z1966,Z1966⟩,⟨(R u126 Z2809 126),Z6332,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4300,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5193 u91 91),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u74 Z2177 74),(R Z5625 u109 109),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u121 Z2953 121),Z6760,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4631 u109 109),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u28 Z1405 28),Z5310,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5770,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3372,Z6866,Z3372,Z3372⟩⟩,⟨⟨Z811,Z4977,Z811,Z811⟩,⟨Z1755,(R Z5393 u109 109),Z1755,Z1755⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5859,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3651,Z7241,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4070,Z7686,(R u36 (R u12 Z161 12) 36)⟩,⟨Z1044,(R Z5099 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1996 7),(R Z5492 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2848,Z6468,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z341 7),(R Z4348 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1209,(R Z5216 u91 91),Z1209,Z1209⟩,⟨Z2224,Z5648,Z2224,Z2224⟩,⟨Z3018,Z6785,Z3018,Z3018⟩⟩,⟨⟨Z631,Z4698,Z631,Z631⟩,⟨(R (R Z1472 u30 30) u61 61),Z5329,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,(R Z5789 u109 109),Z2423,Z2423⟩,⟨Z3472,Z6911,Z3472,Z3472⟩⟩,⟨⟨Z877,(R Z5013 u109 109),Z877,Z877⟩,⟨(R Z1813 u100 100),Z5409,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2638 u52 52),Z5980,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3716,Z7284,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3789,Z7473,(R u1 Z18 1)⟩,⟨Z911,Z5041,Z911,Z911⟩,⟨Z1873,(R Z5437 u91 91),Z1873,Z1873⟩,⟨(R u116 Z2714 116),Z6100,(R u116 Z2714 116),(R u116 Z2714 116)⟩⟩,⟨⟨Z265,Z4170,Z7836,Z265⟩,⟨(R (R Z1101 u30 30) u54 54),Z5142,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2054,Z5540,Z2054,Z2054⟩,⟨Z2877,Z6652,Z2877,Z2877⟩⟩,⟨⟨(R u65 Z424 65),Z4458,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5273,Z1235,Z1235⟩,⟨(R u12 Z2258 12),(R Z5731 u109 109),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u116 Z3105 116),Z6811,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4929 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5365 u109 109),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨Z2487,(R Z5824 u109 109),Z2487,Z2487⟩,⟨Z3534,Z7182,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z35,Z3833,Z7547,Z35⟩,⟨(R Z968 u91 91),Z5067,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1925,(R Z5464 u91 91),Z1925,Z1925⟩,⟨Z2755,Z6248,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z304 7),Z4249,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5169 u109 109),Z1129,Z1129⟩,⟨(R u57 Z2095 57),Z5608,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z2923 116),Z6726,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u12 Z497 12),(R Z4592 u109 109),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u28 Z1349 28),Z5292,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u46 Z2297 46),Z5758,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨(R Z3258 u128 128),Z6835,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z787,(R Z4957 u91 91),Z787,Z787⟩,⟨Z1706,Z5381,Z1706,Z1706⟩,⟨(R u121 Z2542 121),Z5843,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,Z7214,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7614,Z88⟩,⟨(R u116 Z1006 116),Z5086,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨(R Z1974 u110 110),(R Z5480 u91 91),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2816 126),Z6356,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4318 u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z5201,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2207,(R Z5629 u109 109),Z2207,Z2207⟩,⟨(R u121 Z2957 121),Z6765,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z4650,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1409 28),(R Z5316 u91 91),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z5775,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3382,Z6873,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z840 65),Z4984,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1760 u100 100),Z5397,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2598 116),Z5866,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3661,Z7265,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4103,Z7713,(R (R Z191 u76 76) u100 100)⟩,⟨Z1053,Z5108,Z1053,Z1053⟩,⟨(R u71 Z2012 71),(R Z5496 u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,Z6484,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z361 71),(R Z4355 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1215,(R Z5220 u91 91),Z1215,Z1215⟩,⟨Z2237,(R Z5709 u109 109),Z2237,Z2237⟩,⟨(R u57 Z3022 57),Z6789,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z650 u109 109),Z4707,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1498 u94 94),Z5335,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2435,(R Z5794 u109 109),Z2435,Z2435⟩,⟨Z3496,Z6926,Z3496,Z3496⟩⟩,⟨⟨Z888,Z5017,Z888,Z888⟩,⟨Z1817,Z5413,Z1817,Z1817⟩,⟨(R u116 Z2645 116),Z6004,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3738,Z7294,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,Z7495,(R u65 Z22 65)⟩,⟨Z915,Z5051,Z915,Z915⟩,⟨Z1895,(R Z5441 u91 91),Z1895,Z1895⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6180,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨Z270,Z4178,Z7847,Z270⟩,⟨Z1106,Z5146,Z1106,Z1106⟩,⟨Z2070,Z5549,Z2070,Z2070⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6672,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4524 u109 109),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u57 Z1248 57),(R Z5277 u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 (R u12 Z2262 12) 36),Z5736,(R u36 (R u12 Z2262 12) 36),(R u36 (R u12 Z2262 12) 36)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6815,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4939,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),Z5369,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5828 u109 109),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3548,Z7190,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,Z7565,(R u1 Z42 1)⟩,⟨(R u28 Z972 28),Z5071,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1947 u54 54),(R Z5468 u91 91),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2767,Z6272,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z316 7),Z4262,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1141 7),Z5176,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2123 121),Z5612,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2945 57),Z6750,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z519,Z4602,Z519,Z519⟩,⟨(R u28 (R u12 Z1397 12) 28),Z5296,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2306,(R Z5762 u109 109),Z2306,Z2306⟩,⟨Z3322,Z6857,Z3322,Z3322⟩⟩,⟨⟨Z799,(R Z4962 u91 91),Z799,Z799⟩,⟨(R u36 Z1724 36),Z5385,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2550 121),Z5847,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3619,Z7223,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,Z7624,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 Z1015 116),(R Z5091 u91 91),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨(R u7 Z1981 7),(R (R Z5484 u91 91) u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2826,Z6408,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z333 71),(R Z4332 u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1195,Z5206,Z1195,Z1195⟩,⟨Z2214,Z5634,Z2214,Z2214⟩,⟨(R u121 Z2961 121),Z6773,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z603,Z4668,Z603,Z603⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5320 u91 91),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨Z2401,Z5780,Z2401,Z2401⟩,⟨Z3388,Z6878,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z849 65),(R Z5004 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),Z5401,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2611,Z5872,Z2611,Z2611⟩,⟨Z3668,Z7273,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4123,Z7798,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,Z5117,Z1070,Z1070⟩,⟨(R u71 Z2019 71),(R Z5500 u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2860,Z6512,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z365 71),(R Z4364 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,Z5234,Z1222,Z1222⟩,⟨Z2241,Z5713,Z2241,Z2241⟩,⟨(R u57 Z3032 57),Z6794,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4726,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u95 Z1588 95),Z5341,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨(R Z2448 u109 109),Z5800,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3503,Z6955,Z3503,Z3503⟩⟩,⟨⟨Z895,(R Z5029 u109 109),Z895,Z895⟩,⟨(R u36 Z1823 36),Z5417,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2665,Z6016,Z2665,Z2665⟩,⟨Z3759,Z7329,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,Z7507,(R u65 Z27 65)⟩,⟨Z938,Z5057,Z938,Z938⟩,⟨Z1903,(R (R Z5456 u91 91) u109 109),Z1903,Z1903⟩,⟨(R (R Z2741 u54 54) u61 61),Z6204,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z292,Z4202,Z292,Z292⟩,⟨Z1115,Z5151,Z1115,Z1115⟩,⟨(R Z2077 u100 100),Z5569,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2907,Z6714,Z2907,Z2907⟩⟩,⟨⟨(R u74 Z485 74),(R Z4560 u109 109),(R u74 Z485 74),(R u74 Z485 74)⟩,⟨(R u121 Z1279 121),Z5283,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,Z5745,Z2280,Z2280⟩,⟨Z3211,Z6823,Z3211,Z3211⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4944 u109 109),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1692 65),Z5373,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,(R Z5834 u109 109),Z2507,Z2507⟩,⟨Z3566,Z7197,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,Z7582,(R u65 Z64 65)⟩,⟨(R u28 Z978 28),Z5077,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1957,(R Z5472 u91 91),Z1957,Z1957⟩,⟨(R u126 Z2800 126),Z6300,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4282 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1161 71),Z5188,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2160 u10 10) u58 58),Z5616,(R (R Z2160 u10 10) u58 58),(R (R Z2160 u10 10) u58 58)⟩,⟨(R u121 Z2949 121),Z6756,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4618,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u28 Z1401 28),Z5302,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R Z2321 u61 61),(R Z5766 u109 109),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3331,Z6862,Z3331,Z3331⟩⟩,⟨⟨(R Z806 u76 76),(R Z4971 u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1737,Z5389,Z1737,Z1737⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5851,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3644,Z7232,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,Z7660,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1028,(R Z5095 u91 91),Z1028,Z1028⟩,⟨(R u7 Z1990 7),(R Z5488 u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2833,Z6436,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4340 u91 91) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R Z5212 u91 91),Z1203,Z1203⟩,⟨Z2220,Z5639,Z2220,Z2220⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6779,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z618,Z4678,Z618,Z618⟩,⟨Z1464,(R Z5324 u91 91),Z1464,Z1464⟩,⟨Z2407,Z5785,Z2407,Z2407⟩,⟨Z3437,Z6903,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z856 65),Z5008,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1802,Z5405,Z1802,Z1802⟩,⟨Z2632,Z5968,Z2632,Z2632⟩,⟨Z3707,Z7278,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4132 u91 91),Z7822,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z5121,Z1075,Z1075⟩,⟨Z2024,(R Z5504 u91 91),Z2024,Z2024⟩,⟨Z2865,Z6532,Z2865,Z2865⟩⟩,⟨⟨(R u71 Z369 71),Z4396,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1226,Z5258,Z1226,Z1226⟩,⟨(R u36 Z2247 36),(R Z5717 u109 109),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u121 Z3046 121),Z6800,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z683 74),Z4910,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u95 (R Z1600 u91 91) 95),Z5345,(R u95 (R Z1600 u91 91) 95),(R u95 (R Z1600 u91 91) 95)⟩,⟨Z2452,Z5814,Z2452,Z2452⟩,⟨Z3519,Z6988,Z3519,Z3519⟩⟩,⟨⟨Z902,(R Z5033 u109 109),Z902,Z902⟩,⟨(R u36 Z1831 36),(R Z5426 u91 91),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u116 Z2697 116),Z6044,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3776,Z7398,Z3776,Z3776⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3784,Z7463,(R u1 Z10 1)⟩,⟨Z908,Z5038,Z908,Z908⟩,⟨(R (R u36 Z1843 36) u52 52),(R Z5434 u91 91),(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u116 Z2707 116),Z6080,(R u116 Z2707 116),(R u116 Z2707 116)⟩⟩,⟨⟨Z261,Z4154,Z7831,Z261⟩,⟨Z1088,Z5139,Z1088,Z1088⟩,⟨Z2044,Z5511,Z2044,Z2044⟩,⟨Z2874,Z6636,Z2874,Z2874⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4446,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1232,(R Z5269 u109 109),Z1232,Z1232⟩,⟨(R u36 Z2253 36),(R Z5728 u109 109),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨(R Z3069 u91 91),Z6806,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4922 u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u95 (R Z1605 u91 91) 95),Z5350,(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,⟨(R u46 Z2469 46),(R Z5821 u109 109),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3528,Z7173,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,Z7539,(R u65 Z32 65)⟩,⟨(R Z964 u91 91),Z5064,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1922 u109 109),(R Z5461 u91 91),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2749,Z6232,Z2749,Z2749⟩⟩,⟨⟨Z297,Z4235,Z297,Z297⟩,⟨(R Z1126 u94 94),(R Z5165 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z5586,Z2083,Z2083⟩,⟨(R u116 Z2916 116),Z6723,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z4578,(R (R u74 Z490 74) u76 76),(R (R u74 Z490 74) u76 76)⟩,⟨(R u74 Z1322 74),(R Z5289 u109 109),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5754,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R u95 Z3255 95),Z6832,(R u95 Z3255 95),(R u95 Z3255 95)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4953 u91 91),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1701 65),Z5378,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2535 121),Z5840,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3589,Z7204,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3868,Z7607,(R u74 (R u65 Z69 65) 74)⟩,⟨Z997,Z5083,Z997,Z997⟩,⟨Z1969,(R Z5477 u91 91),Z1969,Z1969⟩,⟨(R u126 Z2812 126),Z6340,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4305,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1171 71),Z5198,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u110 110),(R Z5626 u109 109),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2954 121),Z6761,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z4642 u109 109),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z5312,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5771,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3373,Z6868,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z814 1),Z4980,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z5394 u109 109),Z1757,Z1757⟩,⟨(R u116 Z2587 116),Z5863,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3653,Z7242,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4088,Z7705,(R Z188 u76 76)⟩,⟨Z1046,(R Z5100 u91 91),Z1046,Z1046⟩,⟨(R u7 Z1997 7),(R Z5493 u91 91),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2852,Z6472,Z2852,Z2852⟩⟩,⟨⟨(R u7 Z342 7),(R Z4350 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1210,(R Z5217 u91 91),Z1210,Z1210⟩,⟨Z2225,Z5649,Z2225,Z2225⟩,⟨(R u57 Z3019 57),Z6786,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z646,Z4699,Z646,Z646⟩,⟨(R u95 Z1484 95),Z5331,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨Z2432,(R Z5790 u109 109),Z2432,Z2432⟩,⟨Z3489,Z6912,Z3489,Z3489⟩⟩,⟨⟨Z879,Z5014,Z879,Z879⟩,⟨(R Z1814 u100 100),Z5410,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2640 116),Z5984,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3718,Z7286,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3791,Z7489,(R u65 Z19 65)⟩,⟨Z912,Z5043,Z912,Z912⟩,⟨Z1879,(R Z5438 u91 91),Z1879,Z1879⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6172,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩⟩,⟨⟨Z267,Z4171,Z7841,Z267⟩,⟨(R (R Z1102 u30 30) u54 54),Z5143,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2058,(R Z5543 u109 109),Z2058,Z2058⟩,⟨Z2878,Z6656,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z427 65),Z4462,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5274,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2259 36),Z5733,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6812,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4934,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u95 Z1640 95),Z5366,(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2489,(R Z5825 u109 109),Z2489,Z2489⟩,⟨Z3545,Z7184,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3835,Z7548,(R u1 Z36 1)⟩,⟨(R Z969 u91 91),Z5068,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,(R (R Z5465 u91 91) u109 109),Z1928,Z1928⟩,⟨Z2758,Z6252,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z306 7),Z4252,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5170 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2112 121),(R Z5609 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2928 u128 128),Z6727,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u12 Z499 12),Z4594,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u28 Z1351 28),Z5293,(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u46 Z2299 46),Z5759,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3318,Z6836,Z3318,Z3318⟩⟩,⟨⟨Z788,(R (R Z4958 u91 91) u109 109),Z788,Z788⟩,⟨Z1712,(R Z5382 u109 109),Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z5844,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3596,Z7219,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,Z7615,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1008,Z5087,Z1008,Z1008⟩,⟨(R Z1975 u110 110),(R (R Z5481 u91 91) u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2818 126),Z6360,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4326 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,Z5203,Z1182,Z1182⟩,⟨Z2210,(R Z5630 u109 109),Z2210,Z2210⟩,⟨(R u121 Z2958 121),Z6768,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u12 (R Z568 u10 10) 12),Z4654,(R u12 (R Z568 u10 10) 12),(R u12 (R Z568 u10 10) 12)⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5317 u91 91),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z5777,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3384,Z6874,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z843 65),Z4989,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1761 u100 100),Z5398,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2599 116),Z5868,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3663,Z7266,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4114,Z7719,(R (R Z192 u76 76) u100 100)⟩,⟨Z1058,Z5110,Z1058,Z1058⟩,⟨(R u71 Z2013 71),(R Z5497 u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2856,Z6492,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z362 71),(R Z4356 u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1217,(R Z5221 u91 91),Z1217,Z1217⟩,⟨Z2238,Z5710,Z2238,Z2238⟩,⟨(R u57 Z3029 57),Z6790,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z651 u109 109),Z4716,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u95 Z1581 95),Z5336,(R u95 Z1581 95),(R u95 Z1581 95)⟩,⟨Z2437,(R Z5795 u109 109),Z2437,Z2437⟩,⟨Z3498,Z6940,Z3498,Z3498⟩⟩,⟨⟨Z891,Z5018,Z891,Z891⟩,⟨(R u36 Z1819 36),Z5414,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u116 Z2646 116),Z6006,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3742,Z7295,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,Z7496,(R u65 Z23 65)⟩,⟨Z916,Z5052,Z916,Z916⟩,⟨Z1897,(R Z5442 u91 91),Z1897,Z1897⟩,⟨Z2719,Z6184,Z2719,Z2719⟩⟩,⟨⟨Z288,Z4182,Z288,Z288⟩,⟨Z1108,Z5147,Z1108,Z1108⟩,⟨Z2071,Z5550,Z2071,Z2071⟩,⟨(R (R Z2902 u54 54) u64 64),Z6680,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z476 74),Z4535,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u121 Z1268 121),Z5278,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2269,Z5737,Z2269,Z2269⟩,⟨(R u126 Z3197 126),Z6817,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4941,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z5370,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z5830 u109 109),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3550,Z7194,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z7567,(R u1 Z45 1)⟩,⟨Z973,Z5072,Z973,Z973⟩,⟨Z1951,(R Z5469 u91 91),Z1951,Z1951⟩,⟨Z2769,Z6276,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z317 7),Z4274,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),Z5178,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2125 121),Z5613,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2946 57),Z6751,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4603,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u28 Z1398 28),Z5298,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2308,(R Z5763 u109 109),Z2308,Z2308⟩,⟨Z3324,Z6858,Z3324,Z3324⟩⟩,⟨⟨Z800,(R Z4963 u91 91),Z800,Z800⟩,⟨(R u36 Z1726 36),Z5386,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2551 121),Z5848,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,Z7227,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3886,Z7635,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1017 u92 92),(R Z5092 u91 91),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u7 Z1984 7),(R (R Z5485 u91 91) u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2827,Z6424,Z2827,Z2827⟩⟩,⟨⟨Z334,(R Z4334 u91 91),Z334,Z334⟩,⟨Z1197,(R Z5208 u91 91),Z1197,Z1197⟩,⟨Z2216,Z5635,Z2216,Z2216⟩,⟨(R u121 Z2962 121),Z6774,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z605,Z4670,Z605,Z605⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5321 u91 91),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨Z2402,Z5782,Z2402,Z2402⟩,⟨Z3390,Z6880,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z851 65),Z5005,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5402,Z1765,Z1765⟩,⟨Z2613,Z5956,Z2613,Z2613⟩,⟨Z3670,Z7274,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4126,Z7799,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1072,Z5118,Z1072,Z1072⟩,⟨(R u71 Z2021 71),(R Z5501 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2862,Z6516,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z366 71),(R Z4368 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1223,Z5237,Z1223,Z1223⟩,⟨Z2242,Z5714,Z2242,Z2242⟩,⟨(R u57 Z3033 57),Z6795,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4905,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u95 Z1589 95),Z5342,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R Z2449 u109 109),Z5806,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3505,Z6965,Z3505,Z3505⟩⟩,⟨⟨Z897,(R Z5030 u109 109),Z897,Z897⟩,⟨(R u36 Z1825 36),(R Z5418 u91 91),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u116 Z2693 116),Z6020,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3762,Z7347,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3825,Z7508,(R u65 Z28 65)⟩,⟨Z940,(R Z5058 u91 91),Z940,Z940⟩,⟨Z1909,(R Z5457 u91 91),Z1909,Z1909⟩,⟨(R (R Z2743 u54 54) u61 61),Z6208,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z293,Z4220,Z293,Z293⟩,⟨Z1118,Z5153,Z1118,Z1118⟩,⟨(R Z2078 u100 100),Z5577,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2908,Z6716,Z2908,Z2908⟩⟩,⟨⟨(R u74 Z486 74),Z4562,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 Z1280 121),(R Z5285 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2289 u100 100),Z5748,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6824,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z749 71),Z4945,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5374 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),(R Z5835 u109 109),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z7198,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3862,Z7584,(R u65 Z65 65)⟩,⟨(R u28 Z981 28),Z5078,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1960,(R (R Z5473 u91 91) u109 109),Z1960,Z1960⟩,⟨(R u126 Z2803 126),Z6304,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4294,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u95 (R u71 Z1163 71) 95),Z5189,(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2164,(R Z5617 u109 109),Z2164,Z2164⟩,⟨(R u121 Z2950 121),Z6757,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u12 Z551 12),Z4620,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u28 (R u12 Z1402 12) 28),Z5306,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5767 u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3335,Z6863,Z3335,Z3335⟩⟩,⟨⟨(R Z807 u76 76),Z4972,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1743,(R Z5390 u109 109),Z1743,Z1743⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5852,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3645,Z7233,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z141,(R Z4062 u91 91),Z7662,Z141⟩,⟨Z1032,(R Z5096 u91 91),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z5489 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2836,Z6440,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z338 7),(R Z4342 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1204,(R Z5213 u91 91),Z1204,Z1204⟩,⟨Z2221,Z5642,Z2221,Z2221⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6780,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z621,Z4682,Z621,Z621⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5325 u91 91),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2413,Z5786,Z2413,Z2413⟩,⟨Z3441,Z6905,Z3441,Z3441⟩⟩,⟨⟨Z864,Z5009,Z864,Z864⟩,⟨Z1803,Z5406,Z1803,Z1803⟩,⟨(R Z2634 u52 52),Z5970,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3708,Z7279,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4138,Z7823,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,Z5123,Z1076,Z1076⟩,⟨Z2030,(R Z5505 u91 91),Z2030,Z2030⟩,⟨Z2866,Z6604,Z2866,Z2866⟩⟩,⟨⟨(R u71 Z370 71),Z4403,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1228,(R Z5260 u109 109),Z1228,Z1228⟩,⟨(R u12 Z2249 12),Z5718,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u121 Z3047 121),Z6801,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u74 Z689 74),Z4911,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u95 (R Z1601 u91 91) 95),Z5346,(R u95 (R Z1601 u91 91) 95),(R u95 (R Z1601 u91 91) 95)⟩,⟨(R Z2453 u109 109),(R Z5817 u109 109),(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3521,Z7022,Z3521,Z3521⟩⟩,⟨⟨Z903,(R Z5034 u109 109),Z903,Z903⟩,⟨(R u36 Z1833 36),(R Z5428 u91 91),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u116 Z2699 116),Z6052,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3778,Z7417,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3786,Z7467,(R u1 Z15 1)⟩,⟨Z909,Z5039,Z909,Z909⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z5435 u91 91) u109 109),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u116 Z2710 116),Z6084,(R u116 Z2710 116),(R u116 Z2710 116)⟩⟩,⟨⟨Z262,Z4162,Z7833,Z262⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5140 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u36 Z2047 36),Z5514,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2875,Z6640,Z2875,Z2875⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4451,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1233,Z5270,Z1233,Z1233⟩,⟨(R u36 Z2256 36),(R Z5729 u109 109),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3071,Z6807,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z716 7),Z4926,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5363,Z1606,Z1606⟩,⟨(R Z2479 u64 64),(R Z5822 u109 109),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3530,Z7176,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,Z7541,(R u65 Z33 65)⟩,⟨Z966,(R Z5065 u109 109),Z966,Z966⟩,⟨(R Z1923 u109 109),(R Z5462 u91 91),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨Z2751,Z6236,Z2751,Z2751⟩⟩,⟨⟨Z298,Z4246,Z298,Z298⟩,⟨(R Z1127 u94 94),(R Z5167 u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u57 Z2086 57),(R Z5600 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z2917 116),Z6724,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z4582,(R (R u74 Z492 74) u76 76),(R (R u74 Z492 74) u76 76)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5290 u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5756,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u95 Z3256 95),Z6833,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4955 u91 91),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1703 65),Z5379,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2538 121),Z5841,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3591,Z7209,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3875,Z7608,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 Z1000 116),Z5084,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨(R Z1971 u110 110),(R Z5478 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z2813 126),Z6348,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4306,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5199,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2189,(R Z5627 u109 109),Z2189,Z2189⟩,⟨(R u121 Z2955 121),Z6763,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4644 u109 109),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1407 28),(R Z5313 u91 91),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5772,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3375,Z6869,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z817 1),Z4981,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z5395 u109 109),Z1758,Z1758⟩,⟨(R u116 Z2589 116),Z5864,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3656,Z7244,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4092 u109 109),Z7707,(R (R Z189 u76 76) u100 100)⟩,⟨Z1049,(R Z5101 u91 91),Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R Z5494 u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2853,Z6476,Z2853,Z2853⟩⟩,⟨⟨(R u7 Z343 7),(R Z4351 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1212,(R Z5218 u91 91),Z1212,Z1212⟩,⟨Z2233,Z5650,Z2233,Z2233⟩,⟨(R u57 Z3020 57),Z6787,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z647 u109 109),Z4703,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u95 Z1485 95),Z5333,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨Z2433,(R Z5792 u109 109),Z2433,Z2433⟩,⟨Z3491,Z6913,Z3491,Z3491⟩⟩,⟨⟨Z882,Z5015,Z882,Z882⟩,⟨(R Z1815 u100 100),Z5411,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2642 116),Z5988,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3719,Z7287,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,Z7490,(R u65 Z20 65)⟩,⟨Z913,Z5047,Z913,Z913⟩,⟨Z1893,(R Z5439 u91 91),Z1893,Z1893⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6174,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩⟩,⟨⟨Z268,Z4174,Z7843,Z268⟩,⟨Z1103,Z5144,Z1103,Z1103⟩,⟨Z2059,Z5544,Z2059,Z2059⟩,⟨Z2888,Z6660,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z430 65),Z4514,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5275,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 (R u12 Z2260 12) 36),Z5734,(R u36 (R u12 Z2260 12) 36),(R u36 (R u12 Z2260 12) 36)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6813,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4937 u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5367,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2498,(R Z5826 u109 109),Z2498,Z2498⟩,⟨Z3546,Z7185,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3837,Z7549,(R u1 Z38 1)⟩,⟨Z970,Z5069,Z970,Z970⟩,⟨Z1931,(R Z5466 u91 91),Z1931,Z1931⟩,⟨Z2761,Z6268,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z313 7),(R Z4254 u91 91),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u7 Z1135 7),(R Z5171 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2117 121),Z5610,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2939 57),Z6748,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z500 12),Z4596,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u28 Z1395 28),Z5294,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u46 Z2300 46),Z5760,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3319,Z6838,Z3319,Z3319⟩⟩,⟨⟨Z794,(R Z4959 u91 91),Z794,Z794⟩,⟨(R u36 Z1715 36),Z5383,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 Z2547 121),Z5845,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,Z7221,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,Z7619,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 Z1009 116),(R Z5088 u91 91),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨(R Z1976 u110 110),(R (R Z5482 u91 91) u109 109),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2821,Z6400,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z331 71),(R Z4328 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,Z5204,Z1193,Z1193⟩,⟨Z2212,(R Z5631 u109 109),Z2212,Z2212⟩,⟨(R u121 Z2959 121),Z6771,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z599,Z4655,Z599,Z599⟩,⟨(R u28 (R u12 Z1411 12) 28),(R Z5318 u91 91),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5778,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3385,Z6875,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z845 65),Z5002,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1762 u100 100),Z5399,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2602 116),Z5869,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3665,Z7267,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4116,Z7723,(R (R Z193 u76 76) u100 100)⟩,⟨Z1064,Z5112,Z1064,Z1064⟩,⟨(R u71 Z2016 71),(R Z5498 u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2858,Z6504,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z363 71),(R Z4358 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1219,(R Z5227 u109 109),Z1219,Z1219⟩,⟨Z2239,Z5711,Z2239,Z2239⟩,⟨(R u57 Z3030 57),Z6792,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z652,Z4718,Z652,Z652⟩,⟨(R u95 Z1582 95),Z5337,(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨Z2444,Z5796,Z2444,Z2444⟩,⟨Z3500,Z6953,Z3500,Z3500⟩⟩,⟨⟨Z892,Z5019,Z892,Z892⟩,⟨(R u36 Z1820 36),Z5415,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u116 Z2647 116),Z6008,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3754,Z7301,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,Z7497,(R u65 Z25 65)⟩,⟨Z917,Z5053,Z917,Z917⟩,⟨Z1898,(R Z5454 u91 91),Z1898,Z1898⟩,⟨Z2735,Z6188,Z2735,Z2735⟩⟩,⟨⟨Z289,Z4184,Z289,Z289⟩,⟨Z1109,(R Z5149 u109 109),Z1109,Z1109⟩,⟨Z2072,(R Z5559 u109 109),Z2072,Z2072⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6688,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z483 74),Z4546,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u121 Z1270 121),Z5279,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2271,Z5738,Z2271,Z2271⟩,⟨(R u126 Z3204 126),Z6818,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),Z4942,(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u1 Z1672 1),Z5371,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u128 128),(R Z5832 u109 109),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3551,Z7195,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3859,Z7572,(R u65 Z62 65)⟩,⟨(R u28 Z975 28),(R Z5073 u91 91),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1953,(R Z5470 u91 91),Z1953,Z1953⟩,⟨Z2770,Z6284,Z2770,Z2770⟩⟩,⟨⟨(R u71 Z318 71),Z4278,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5184,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u109 109),Z5614,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z2947 57),Z6752,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u76 76),Z4610,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1399 28),Z5299,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2310,(R Z5764 u109 109),Z2310,Z2310⟩,⟨Z3326,Z6859,Z3326,Z3326⟩⟩,⟨⟨Z804,(R Z4964 u91 91),Z804,Z804⟩,⟨(R u36 Z1728 36),Z5387,(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2556,Z5849,Z2556,Z2556⟩,⟨Z3641,Z7230,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3915 u91 91),Z7637,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1023,(R Z5093 u91 91),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R (R Z5486 u91 91) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2829,Z6428,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z335 7),(R Z4336 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1198,(R Z5209 u91 91),Z1198,Z1198⟩,⟨Z2217,Z5636,Z2217,Z2217⟩,⟨(R u121 Z2963 121),Z6775,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z609,Z4674,Z609,Z609⟩,⟨(R u28 Z1416 28),(R Z5322 u91 91),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2404,Z5783,Z2404,Z2404⟩,⟨Z3425,Z6882,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z853 65),Z5006,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1773 36),Z5403,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2626,Z5962,Z2626,Z2626⟩,⟨Z3671,Z7275,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4128,Z7808,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1073,(R Z5119 u109 109),Z1073,Z1073⟩,⟨(R u71 Z2022 71),(R Z5502 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2863,Z6520,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z367 71),Z4370,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1224,(R Z5239 u109 109),Z1224,Z1224⟩,⟨(R u36 Z2244 36),Z5715,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u57 Z3034 57),Z6798,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z679 74),(R Z4906 u91 91),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R u95 Z1594 95),Z5343,(R u95 Z1594 95),(R u95 Z1594 95)⟩,⟨(R Z2450 u109 109),Z5807,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3506,Z6978,Z3506,Z3506⟩⟩,⟨⟨Z899,(R Z5031 u109 109),Z899,Z899⟩,⟨(R u36 Z1827 36),(R Z5420 u91 91),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u116 Z2694 116),Z6028,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3763,Z7380,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,Z7516,(R u65 Z29 65)⟩,⟨Z942,Z5059,Z942,Z942⟩,⟨(R Z1919 u109 109),(R Z5458 u91 91),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6212,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4221 u109 109),Z294,Z294⟩,⟨Z1121,Z5154,Z1121,Z1121⟩,⟨(R Z2079 u100 100),Z5578,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u116 Z2910 116),Z6717,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),Z4564,(R (R u74 Z487 74) u76 76),(R (R u74 Z487 74) u76 76)⟩,⟨(R Z1282 u91 91),(R Z5286 u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5750,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6825,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z4947,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R u65 Z1695 65),Z5375,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2512 57),(R Z5837 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3570,Z7199,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3863,Z7585,(R u74 (R u65 Z66 65) 74)⟩,⟨Z982,Z5079,Z982,Z982⟩,⟨Z1962,(R Z5474 u91 91),Z1962,Z1962⟩,⟨(R u126 Z2806 126),Z6308,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4295,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),Z5191,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u74 Z2166 74),Z5618,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u121 Z2951 121),Z6758,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R Z4622 u109 109),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1403 28),Z5308,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z5768,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3337,Z6864,Z3337,Z3337⟩⟩,⟨⟨(R Z809 u76 76),Z4975,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1744,(R Z5391 u109 109),Z1744,Z1744⟩,⟨(R (R Z2584 u52 52) u58 58),Z5853,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3647,Z7234,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R Z4064 u91 91),Z7668,(R u36 (R u12 Z159 12) 36)⟩,⟨Z1038,(R Z5097 u91 91),Z1038,Z1038⟩,⟨(R u7 Z1993 7),(R Z5490 u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,Z6448,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z339 7),(R Z4344 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1205,(R (R Z5214 u91 91) u109 109),Z1205,Z1205⟩,⟨Z2222,Z5643,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6781,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z625,Z4686,Z625,Z625⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5326 u91 91),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2417,Z5787,Z2417,Z2417⟩,⟨Z3443,Z6906,Z3443,Z3443⟩⟩,⟨⟨Z871,Z5010,Z871,Z871⟩,⟨Z1805,Z5407,Z1805,Z1805⟩,⟨(R Z2635 u52 52),Z5972,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3712,Z7280,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4146,Z7824,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,Z5124,Z1077,Z1077⟩,⟨(R u36 Z2036 36),(R Z5506 u91 91),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2868,Z6612,Z2868,Z2868⟩⟩,⟨⟨Z386,Z4426,Z386,Z386⟩,⟨Z1229,Z5264,Z1229,Z1229⟩,⟨(R u36 Z2250 36),(R Z5725 u109 109),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u121 Z3055 121),Z6802,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4913 u109 109),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u95 (R Z1602 u91 91) 95),Z5347,(R u95 (R Z1602 u91 91) 95),(R u95 (R Z1602 u91 91) 95)⟩,⟨Z2454,(R Z5818 u109 109),Z2454,Z2454⟩,⟨Z3524,Z7023,Z3524,Z3524⟩⟩,⟨⟨Z904,(R Z5035 u109 109),Z904,Z904⟩,⟨(R u36 Z1836 36),(R Z5430 u91 91),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u116 Z2701 116),Z6056,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨Z3780,Z7428,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3787,Z7469,(R u1 Z17 1)⟩,⟨Z910,Z5040,Z910,Z910⟩,⟨Z1871,(R Z5436 u91 91),Z1871,Z1871⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6092,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨Z264,Z4166,Z7834,Z264⟩,⟨(R (R Z1100 u30 30) u54 54),Z5141,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u36 Z2049 36),Z5517,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2876,Z6644,Z2876,Z2876⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4454,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1234,Z5271,Z1234,Z1234⟩,⟨(R u36 (R u12 Z2257 12) 36),(R Z5730 u109 109),(R u36 (R u12 Z2257 12) 36),(R u36 (R u12 Z2257 12) 36)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6810,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4928,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u28 Z1623 28),Z5364,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2485,(R Z5823 u109 109),Z2485,Z2485⟩,⟨Z3531,Z7181,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,Z7542,(R u65 Z34 65)⟩,⟨(R Z967 u91 91),Z5066,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1924,(R Z5463 u91 91),Z1924,Z1924⟩,⟨Z2752,Z6244,Z2752,Z2752⟩⟩,⟨⟨(R u7 Z302 7),Z4248,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u94 94),(R Z5168 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2089 57),Z5601,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2920,Z6725,Z2920,Z2920⟩⟩,⟨⟨(R u12 Z496 12),(R Z4590 u109 109),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u28 Z1343 28),(R Z5291 u109 109),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u46 Z2296 46),Z5757,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨(R u95 Z3257 95),Z6834,(R u95 Z3257 95),(R u95 Z3257 95)⟩⟩,⟨⟨Z782,(R Z4956 u91 91),Z782,Z782⟩,⟨(R u65 Z1704 65),Z5380,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2541 121),Z5842,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,Z7212,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,Z7613,(R u65 Z71 65)⟩,⟨(R u116 Z1003 116),Z5085,(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨(R Z1972 u110 110),(R Z5479 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z2815 126),Z6352,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4308,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5200 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R Z5628 u109 109),Z2198,Z2198⟩,⟨(R u121 Z2956 121),Z6764,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z4646 u109 109),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z5314 u91 91),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5773,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3378,Z6870,Z3378,Z3378⟩⟩,⟨⟨(R u1 Z823 1),(R Z4983 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1759 u100 100),(R Z5396 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2590 116),Z5865,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3658,Z7247,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4096,Z7708,(R Z190 u100 100)⟩,⟨Z1051,(R Z5107 u109 109),Z1051,Z1051⟩,⟨(R u71 Z2010 71),(R Z5495 u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2854,Z6480,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z344 7),(R Z4354 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1213,(R Z5219 u91 91),Z1213,Z1213⟩,⟨Z2236,Z5708,Z2236,Z2236⟩,⟨(R u57 Z3021 57),Z6788,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z649 u109 109),Z4706,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u95 Z1487 95),Z5334,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨Z2434,(R Z5793 u109 109),Z2434,Z2434⟩,⟨Z3493,Z6920,Z3493,Z3493⟩⟩,⟨⟨Z885,Z5016,Z885,Z885⟩,⟨(R Z1816 u100 100),Z5412,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2644 116),Z6000,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3722,Z7291,Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,Z7493,(R u65 Z21 65)⟩,⟨Z914,Z5049,Z914,Z914⟩,⟨Z1894,(R Z5440 u91 91),Z1894,Z1894⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6176,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩⟩,⟨⟨Z269,Z4176,Z7845,Z269⟩,⟨Z1105,Z5145,Z1105,Z1105⟩,⟨Z2064,Z5548,Z2064,Z2064⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6664,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u74 Z472 74),(R Z4522 u109 109),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u57 Z1244 57),Z5276,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u12 Z2261 12),Z5735,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6814,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),Z4938,(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1659,Z5368,Z1659,Z1659⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z5827 u109 109),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3547,Z7188,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3840,Z7557,(R u1 Z41 1)⟩,⟨Z971,Z5070,Z971,Z971⟩,⟨Z1937,(R Z5467 u91 91),Z1937,Z1937⟩,⟨Z2766,Z6270,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z315 7),(R Z4256 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1139 7),Z5175,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z5611,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),Z6749,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u12 Z503 12),Z4598,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u28 Z1396 28),Z5295,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u46 Z2304 46),(R Z5761 u109 109),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3320,Z6856,Z3320,Z3320⟩⟩,⟨⟨Z798,(R Z4960 u91 91),Z798,Z798⟩,⟨(R u36 Z1723 36),Z5384,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2548 121),Z5846,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3617,Z7222,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,Z7623,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z1012 116),(R Z5089 u91 91),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1977,(R (R Z5483 u91 91) u109 109),Z1977,Z1977⟩,⟨Z2825,Z6404,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4330 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1194,Z5205,Z1194,Z1194⟩,⟨Z2213,Z5632,Z2213,Z2213⟩,⟨(R u121 Z2960 121),Z6772,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z602,Z4666,Z602,Z602⟩,⟨(R u28 Z1412 28),(R (R Z5319 u91 91) u109 109),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u46 Z2370 46),Z5779,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3386,Z6877,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z847 65),Z5003,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5400,Z1763,Z1763⟩,⟨Z2605,Z5871,Z2605,Z2605⟩,⟨Z3666,Z7268,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z194,Z4121,Z7731,Z194⟩,⟨Z1067,Z5114,Z1067,Z1067⟩,⟨(R u71 Z2018 71),(R Z5499 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2859,Z6508,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z364 71),(R Z4362 u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1221,Z5229,Z1221,Z1221⟩,⟨Z2240,Z5712,Z2240,Z2240⟩,⟨(R u57 Z3031 57),Z6793,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z654,Z4722,Z654,Z654⟩,⟨(R u95 Z1583 95),Z5338,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2446,Z5798,Z2446,Z2446⟩,⟨Z3501,Z6954,Z3501,Z3501⟩⟩,⟨⟨Z894,(R Z5021 u109 109),Z894,Z894⟩,⟨(R u36 Z1822 36),Z5416,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u116 Z2649 116),Z6012,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3756,Z7326,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7500,(R u65 Z26 65)⟩,⟨Z926,Z5056,Z926,Z926⟩,⟨Z1900,(R Z5455 u91 91),Z1900,Z1900⟩,⟨(R (R Z2740 u54 54) u61 61),Z6192,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z291,(R Z4194 u91 91),Z291,Z291⟩,⟨Z1114,Z5150,Z1114,Z1114⟩,⟨Z2076,(R Z5561 u109 109),Z2076,Z2076⟩,⟨(R u116 Z2905 116),Z6708,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u74 Z484 74),Z4550,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨(R u121 Z1271 121),Z5280,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2274,Z5741,Z2274,Z2274⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6821,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4943,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5372,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z5833 u109 109),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3564,Z7196,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3860,Z7580,(R u74 (R u65 Z63 65) 74)⟩,⟨Z976,Z5075,Z976,Z976⟩,⟨Z1954,(R Z5471 u91 91),Z1954,Z1954⟩,⟨Z2771,Z6292,Z2771,Z2771⟩⟩,⟨⟨(R u71 Z319 71),Z4280,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1158 71),Z5187,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6753,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4614,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u28 (R u12 Z1400 12) 28),Z5301,(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2313,(R Z5765 u109 109),Z2313,Z2313⟩,⟨Z3328,Z6860,Z3328,Z3328⟩⟩,⟨⟨(R Z805 u76 76),(R Z4965 u91 91),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1729,Z5388,Z1729,Z1729⟩,⟨Z2560,Z5850,Z2560,Z2560⟩,⟨Z3642,Z7231,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3942 u109 109),Z7639,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1025,(R (R Z5094 u91 91) u109 109),Z1025,Z1025⟩,⟨(R u7 Z1987 7),(R (R Z5487 u91 91) u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2830,Z6432,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4338 u91 91) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1201,(R Z5211 u91 91),Z1201,Z1201⟩,⟨Z2219,Z5637,Z2219,Z2219⟩,⟨(R u121 Z2964 121),Z6778,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z615,Z4675,Z615,Z615⟩,⟨Z1447,(R Z5323 u91 91),Z1447,Z1447⟩,⟨Z2406,Z5784,Z2406,Z2406⟩,⟨Z3427,Z6902,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z854 65),Z5007,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,Z5404,Z1791,Z1791⟩,⟨Z2631,Z5964,Z2631,Z2631⟩,⟨Z3696,Z7277,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4130 u91 91),Z7814,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1074,Z5120,Z1074,Z1074⟩,⟨(R u71 Z2023 71),(R Z5503 u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2864,Z6524,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z368 71),(R Z4392 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1225,Z5240,Z1225,Z1225⟩,⟨(R u12 Z2246 12),Z5716,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3045 121),Z6799,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z680,Z4908,Z680,Z680⟩,⟨(R u95 Z1595 95),(R Z5344 u109 109),(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R Z2451 u109 109),Z5810,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3517,Z6986,Z3517,Z3517⟩⟩,⟨⟨Z901,(R Z5032 u109 109),Z901,Z901⟩,⟨(R u36 Z1829 36),(R Z5424 u91 91),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u116 Z2696 116),Z6036,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3775,Z7392,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3827,Z7517,(R u65 Z30 65)⟩,⟨Z943,Z5062,Z943,Z943⟩,⟨Z1920,(R Z5459 u91 91),Z1920,Z1920⟩,⟨Z2746,Z6216,Z2746,Z2746⟩⟩,⟨⟨Z295,(R Z4222 u109 109),Z295,Z295⟩,⟨(R Z1123 u94 94),Z5156,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2081 u100 100),Z5580,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u116 Z2911 116),Z6719,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4570,(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1288,(R Z5287 u109 109),Z1288,Z1288⟩,⟨(R Z2291 u76 76),Z5752,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6828,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z758,Z4948,Z758,Z758⟩,⟨(R u65 Z1698 65),Z5376,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2515 57),Z5838,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3583,Z7201,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,Z7587,(R u65 Z67 65)⟩,⟨(R u28 Z984 28),(R Z5080 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1963,(R Z5475 u91 91),Z1963,Z1963⟩,⟨(R u126 Z2807 126),Z6328,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4298,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1167 71),Z5192,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u74 Z2171 74),Z5621,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u121 Z2952 121),Z6759,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R Z4624 u109 109),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u28 (R u12 Z1404 12) 28),Z5309,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5769,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3341,Z6865,Z3341,Z3341⟩⟩,⟨⟨(R Z810 u76 76),Z4976,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1746,(R Z5392 u109 109),Z1746,Z1746⟩,⟨(R (R Z2585 u54 54) u58 58),Z5856,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3649,Z7240,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4068,Z7678,(R u36 Z160 36)⟩,⟨Z1041,(R Z5098 u91 91),Z1041,Z1041⟩,⟨(R u7 Z1995 7),(R Z5491 u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2843,Z6452,Z2843,Z2843⟩⟩,⟨⟨(R u7 Z340 7),(R Z4346 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1207,(R Z5215 u91 91),Z1207,Z1207⟩,⟨Z2223,Z5645,Z2223,Z2223⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6782,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z628,Z4695,Z628,Z628⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5327,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2418,Z5788,Z2418,Z2418⟩,⟨Z3446,Z6909,Z3446,Z3446⟩⟩,⟨⟨Z875,Z5011,Z875,Z875⟩,⟨Z1808,Z5408,Z1808,Z1808⟩,⟨(R Z2637 u52 52),Z5976,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3713,Z7283,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4148,Z7826,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,Z5125,Z1079,Z1079⟩,⟨(R u36 Z2041 36),(R Z5507 u91 91),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2869,Z6628,Z2869,Z2869⟩⟩,⟨⟨(R u1 Z398 1),Z4430,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1230,Z5266,Z1230,Z1230⟩,⟨(R u36 (R u12 Z2251 12) 36),(R Z5726 u109 109),(R u36 (R u12 Z2251 12) 36),(R u36 (R u12 Z2251 12) 36)⟩,⟨(R u121 Z3056 121),Z6803,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z705,Z4914,Z705,Z705⟩,⟨(R u95 Z1603 95),Z5348,(R u95 Z1603 95),(R u95 Z1603 95)⟩,⟨(R u46 Z2456 46),(R Z5819 u109 109),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3525,Z7026,Z3525,Z3525⟩⟩,⟨⟨Z905,Z5036,Z905,Z905⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5432 u91 91),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u116 Z2703 116),Z6060,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3782,Z7438,Z3782,Z3782⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33976 ok33976)
