import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s25444 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 9150548925446248644652) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 991285) (lf 8855464092651374805076) (lf 991285) (lf 991285)) (lf 15571132642) (lf 123151745187851)) (node (node (lf 86321931657363) (lf 1080980466318344244) (lf 86321931657363) (lf 86321931657363)) (node (lf 15436669122) (lf 8191075021639542636556) (lf 15436669122) (lf 15436669122)) (lf 16040935654) (lf 125354526933016)) (node (node (lf 87971467575436) (lf 8634103147273783115830) (lf 87971467575436) (lf 87971467575436)) (lf 1744981) (lf 3162371) (lf 8633913981795782049820)) (node (node (lf 90067113590792198824411146) (lf 131956428636256) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 120410684874907) (lf 3440987) (lf 126455112319016))) (node (node (node (lf 13221601413) (lf 8855473077860397006892) (lf 13221601413) (lf 13221601413)) (node (lf 104466155389082) (lf 8634085150467459645526) (lf 104466155389082) (lf 104466155389082)) (lf 8781695141208057757862) (lf 1080989262411497483)) (node (node (lf 118207768879251) (lf 1035951066443415604) (lf 118207768879251) (lf 118207768879251)) (node (lf 128657491845314) (lf 8191291198819703324692) (lf 128657491845314) (lf 128657491845314)) (lf 1085498367650955440) (lf 8043744270026546003992)) (node (node (lf 53328528777241) (lf 8634031091878768312378) (lf 53328528777241) (lf 53328528777241)) (lf 117112082825364) (lf 3490077) (lf 8486457122796149047324)) (node (node (lf 1351104630041640972) (lf 8634031101774372962380) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 53332690034775) (lf 3424615) (lf 8855446054063609479208))) (node (node (node (lf 80999653353768227677749252) (lf 954865381221548084) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 13624713411) (lf 9150593986731289870426) (lf 13624713411) (lf 13624713411)) (lf 132506789404841) (lf 7822176175558769311768)) (node (node (lf 119307280490633) (lf 116560447045686) (lf 119307280490633) (lf 119307280490633)) (node (lf 112713499443340) (lf 999890383049900068) (lf 112713499443340) (lf 112713499443340)) (lf 974951) (lf 9150611964845915668504)) (node (node (lf 29140078370853) (lf 116561923440716) (lf 29140078370853) (lf 29140078370853)) (lf 9076798002144061472918) (lf 3522869) (lf 8634103132980131954716)) (node (node (lf 7583703057) (lf 8634085144969901506636) (lf 7583703057) (lf 7583703057)) (lf 53332287299617) (lf 3424627) (lf 100067101294636))) (node (node (node (lf 5570224147) (lf 16643981364) (lf 5570224147) (lf 5570224147)) (node (lf 125908377182403) (lf 9150621011627589025888) (lf 125908377182403) (lf 125908377182403)) (lf 131407411962027) (lf 981868287690702872)) (node (node (lf 14698111123) (lf 8043744286519220420662) (lf 14698111123) (lf 14698111123)) (node (lf 1728595) (lf 8560289146082511536176) (lf 1728595) (lf 1728595)) (lf 1693419988264484952) (lf 9150359765465805717532)) (node (node (lf 1384489) (lf 136353669906516) (lf 1384489) (lf 1384489)) (lf 123709622509721) (lf 3195211) (lf 963862685005807656)) (node (node (lf 105015642742935) (lf 8634040113371674230868) (lf 105015642742935) (lf 105015642742935)) (lf 15369789635) (lf 3473789) (lf 8265060173910305767468)))) (node (node (node (node (lf 1335443) (lf 8634058105779951190060) (lf 1335443) (lf 1335443)) (node (lf 991257) (lf 9150621005030519259220) (lf 991257) (lf 991257)) (lf 61029942616135) (lf 12214255627)) (node (node (lf 117108525703317) (lf 1026938369496236084) (lf 117108525703317) (lf 117108525703317)) (node (lf 1663051) (lf 6493974571253223391252) (lf 1663051) (lf 1663051)) (lf 62129454063665) (lf 136349643374616)) (node (node (lf 1319063) (lf 9150620988537844842550) (lf 1319063) (lf 1319063)) (lf 51132995510293) (lf 3244301) (lf 123155772080156)) (node (node (lf 129205167022243) (lf 131956697071716) (lf 129205167022243) (lf 129205167022243)) (lf 120410617757850) (lf 3375457) (lf 8043735271623384268840))) (node (node (node (lf 319495) (lf 9150666019036560490540) (lf 319495) (lf 319495)) (node (lf 4228341815) (lf 8855464093750886432854) (lf 4228341815) (lf 4228341815)) (lf 1908841) (lf 85772107743256)) (node (node (lf 118209782145171) (lf 1035953265466703924) (lf 118209782145171) (lf 118209782145171)) (node (lf 51132458639373) (lf 8781695096670051434518) (lf 51132458639373) (lf 51132458639373)) (lf 811091) (lf 8855401009271242670104)) (node (node (lf 15100813469) (lf 9150566947541339553850) (lf 15100813469) (lf 15100813469)) (lf 48934106488855) (lf 3227941) (lf 8634040082585348653084)) (node (node (lf 96768634470540) (lf 8265105227498765598796) (lf 96768634470540) (lf 96768634470540)) (lf 123710025195735) (lf 3441003) (lf 9150666016837537234984))) (node (node (node (lf 112711552835717) (lf 1053944574500094004) (lf 112711552835717) (lf 112711552835717)) (node (lf 14161600707) (lf 8634112174264247173210) (lf 14161600707) (lf 14161600707)) (lf 136904835899561) (lf 9150341748868272947224)) (node (node (lf 972861642219094152) (lf 125356540198966) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 6376005711) (lf 1071961172301299748) (lf 6376005711) (lf 6376005711)) (lf 7986798647) (lf 9150666008041444212760)) (node (node (lf 55528357404677) (lf 125358016593996) (lf 55528357404677) (lf 55528357404677)) (lf 66526426882133) (lf 3440955) (lf 9150620974244193681436)) (node (node (lf 131953275011240) (lf 8855464088253328293964) (lf 131953275011240) (lf 131953275011240)) (lf 12986944728738332016672) (lf 3375481) (lf 9150404810258172526636))) (node (node (node (lf 10403111059) (lf 1008918473160097844) (lf 10403111059) (lf 10403111059)) (node (lf 125908377182341) (lf 8634112179761805312100) (lf 125908377182341) (lf 125908377182341)) (lf 129207784521898) (lf 1080947480969248792)) (node (node (lf 1286173) (lf 8855401025763917086774) (lf 1286173) (lf 1286173)) (node (lf 5839151171) (lf 7969930296323065118788) (lf 5839151171) (lf 5839151171)) (lf 136905708339416) (lf 954848888547082268)) (node (node (lf 128104984289447) (lf 126458199326806) (lf 128104984289447) (lf 128104984289447)) (lf 136903762026649) (lf 3178833) (lf 1035920280117477416)) (node (node (lf 104465886920854) (lf 8412697198885266473044) (lf 104465886920854) (lf 104465886920854)) (lf 15504007331) (lf 3383707) (lf 8043735273822407524396)))) (node (node (node (node (lf 1409392645) (lf 8486511174787770613804) (lf 1409392645) (lf 1409392645)) (node (lf 1414164371814629402) (lf 8265123247394833252438) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 128108608643239) (lf 14227767303)) (node (node (lf 954848893111279762) (lf 1117010363385823284) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 120410282221763) (lf 8191075026037589147668) (lf 120410282221763) (lf 120410282221763)) (lf 1657386792259289136) (lf 8486421091800106762264)) (node (node (lf 1564827) (lf 116560715481146) (lf 1564827) (lf 1564827)) (lf 12544200348022960848916) (lf 3293455) (lf 7822338307344378200092)) (node (node (lf 1053944578930204834) (lf 136354877866086) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6241869853) (lf 3514795) (lf 8265123222106065813544))) (node (node (node (lf 11275411588) (lf 981884780365135924) (lf 11275411588) (lf 11275411588)) (node (lf 516129) (lf 9150621006130030886998) (lf 516129) (lf 516129)) (lf 62129454243881) (lf 8412417942723020161048)) (node (node (lf 2214797333) (lf 1053968763756265524) (lf 2214797333) (lf 2214797333)) (node (lf 12249052440094493409292) (lf 8191147090228696973344) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 2023651) (lf 8855419023669752184856)) (node (node (lf 2617548835) (lf 9150593969139103825978) (lf 2617548835) (lf 2617548835)) (lf 122610110881943) (lf 3309867) (lf 8634058096983858167836)) (node (node (lf 3154468903) (lf 8265123241897275113548) (lf 3154468903) (lf 3154468903)) (lf 123160269373654) (lf 3285391) (lf 954857684640104492))) (node (node (node (lf 112161729912964) (lf 14227767348) (lf 112161729912964) (lf 112161729912964)) (node (lf 8338874188302428700867) (lf 9150639022727563657306) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1117024664621449384) (lf 8264916047727113371672)) (node (node (lf 50031738724379) (lf 8265060179407863906358) (lf 50031738724379) (lf 50031738724379)) (node (lf 1712209) (lf 1044957166320730148) (lf 1712209) (lf 1712209)) (lf 16712130743) (lf 9150341751067296202780)) (node (node (lf 56628540203047) (lf 136353133035596) (lf 56628540203047) (lf 56628540203047)) (lf 66526426882073) (lf 3408193) (lf 94569274638376)) (node (node (lf 3557187603) (lf 9150621000632472748108) (lf 3557187603) (lf 3557187603)) (lf 1859683) (lf 3473785) (lf 119858310889516))) (node (node (node (lf 46732801122323) (lf 1080976068271767604) (lf 46732801122323) (lf 46732801122323)) (node (lf 1026937276495052932) (lf 9150639028225121796196) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584211047) (lf 8264961083723387158552)) (node (node (lf 10478164982626875817996) (lf 8486484158687564480566) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14295916739) (lf 8781695123058330501190) (lf 14295916739) (lf 14295916739)) (lf 210014640652382) (lf 1035913683047710748)) (node (node (lf 127555161366694) (lf 123159932829786) (lf 127555161366694) (lf 127555161366694)) (lf 1117015867454554264) (lf 3473749) (lf 100066832859176)) (node (node (lf 1107989974220062870) (lf 9150566961834990714964) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1876069) (lf 3506559) (lf 8634031084182186917932)))) (node (node (node (node (lf 9463472261) (lf 8634103141776224976940) (lf 9463472261) (lf 9463472261)) (node (lf 12752216234) (lf 8855419057754612645974) (lf 12752216234) (lf 12752216234)) (lf 127008828350631) (lf 1053958868151468043)) (node (node (lf 1237015) (lf 1053962166686400564) (lf 1237015) (lf 1237015)) (node (lf 119860459299010) (lf 8191147083631627206676) (lf 119860459299010) (lf 119860459299010)) (lf 16175145169) (lf 8412670144302153367576)) (node (node (lf 1827007) (lf 136351925076026) (lf 1827007) (lf 1827007)) (lf 119311307415701) (lf 3277079) (lf 9150503880653881835548)) (node (node (lf 26941055131661) (lf 8043735291414593568844) (lf 26941055131661) (lf 26941055131661)) (lf 6241820749) (lf 3457381) (lf 8855419032465845207080))) (node (node (node (lf 614411) (lf 1053942375476805684) (lf 614411) (lf 614411)) (node (lf 4765294659) (lf 8412724223781565628506) (lf 4765294659) (lf 4765294659)) (lf 132506789404901) (lf 9150287705672744402968)) (node (node (lf 88520954929289) (lf 1117021358502264884) (lf 88520954929289) (lf 88520954929289)) (node (lf 114912724033677) (lf 8191237162221244547104) (lf 114912724033677) (lf 114912724033677)) (lf 2023543) (lf 8634085116382599184408)) (node (node (lf 15235080355) (lf 8855473085556978401338) (lf 15235080355) (lf 15235080355)) (lf 9076798002144061571270) (lf 3522861) (lf 8634085118581622439964)) (node (node (lf 3288703017) (lf 8855419052257054507084) (lf 3288703017) (lf 3288703017)) (lf 53332690018385) (lf 3457393) (lf 1026915279751774252))) (node (node (node (lf 5435957261) (lf 15301640244) (lf 5435957261) (lf 5435957261)) (node (lf 11953868503918561476612) (lf 8855464099248444571744) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1630363545429098538) (lf 10200973336)) (node (node (lf 102814874558611) (lf 8412670160794827784246) (lf 102814874558611) (lf 102814874558611)) (node (lf 132506252353741) (lf 8560262121186212380714) (lf 132506252353741) (lf 132506252353741)) (lf 1117028512710705334) (lf 7822194192156302082076)) (node (node (lf 127005875314855) (lf 125358553464916) (lf 127005875314855) (lf 127005875314855)) (lf 66526963769369) (lf 3195205) (lf 8633850937998068514856)) (node (node (lf 3557072917) (lf 8043744303011894837332) (lf 3557072917) (lf 3557072917)) (lf 6913024067) (lf 3375485) (lf 131952938975276))) (node (node (node (lf 46732801187861) (lf 1008922871206674484) (lf 46732801187861) (lf 46732801187861)) (node (lf 12027664488512300269574) (lf 9150666050922397696102) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 132507192090855) (lf 116558433779736)) (node (node (lf 86322065875085) (lf 8412724203990356328502) (lf 86322065875085) (lf 86322065875085)) (node (lf 14430134419) (lf 8781650096957661364312) (lf 14430134419) (lf 14430134419)) (lf 2040049) (lf 7822239228152575868956)) (node (node (lf 127555161366664) (lf 136354072559706) (lf 127555161366664) (lf 127555161366664)) (lf 12765570287955625000986) (lf 3424599) (lf 117659019165736)) (node (node (lf 450585) (lf 8855446078252865290324) (lf 450585) (lf 450585)) (lf 1603336999258325028) (lf 1053928081825431563) (lf 8265105209906579554348))))) (node (node (node (node (node (lf 1204357) (lf 8265123224305089069100) (lf 1204357) (lf 1204357)) (node (lf 8120606745) (lf 9150611997831264501844) (lf 8120606745) (lf 8120606745)) (lf 127558718603460) (lf 128649974415371)) (node (node (lf 117108257235091) (lf 1117009263874179124) (lf 117108257235091) (lf 117108257235091)) (node (lf 126458200121538) (lf 999876089398722572) (lf 126458200121538) (lf 126458200121538)) (lf 1974385) (lf 126454038577176)) (node (node (lf 86321998758028) (lf 8855464076158700388406) (lf 86321998758028) (lf 86321998758028)) (lf 51132995625029) (lf 3227907) (lf 9150422815860589019164)) (node (node (lf 102815948431523) (lf 136354475212896) (lf 102815948431523) (lf 102815948431523)) (lf 122060489244874) (lf 3473755) (lf 128654135607336))) (node (node (node (lf 13221666949) (lf 9150620983040286703660) (lf 13221666949) (lf 13221666949)) (node (lf 1564735) (lf 8855446079352376918102) (lf 1564735) (lf 1564735)) (lf 9076843046387410583718) (lf 1117021358502264843)) (node (node (lf 12282175639) (lf 1053965465221333044) (lf 12282175639) (lf 12282175639)) (node (lf 1679437) (lf 8781587009179482718228) (lf 1679437) (lf 1679437)) (lf 974947) (lf 8265105198911463276568)) (node (node (lf 6509830173) (lf 8855392020763685584954) (lf 6509830173) (lf 6509830173)) (lf 118761551593620) (lf 3522845) (lf 8634031075386093895708)) (node (node (lf 1351106279510409228) (lf 8855392030659290234956) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 6510338139) (lf 3457383) (lf 9150593959243499175976))) (node (node (node (lf 81000833945388945089052676) (lf 1008908577555300404) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 14161584323) (lf 8634103167064992415834) (lf 14161584323) (lf 14161584323)) (lf 136904835915945) (lf 8043537104443686584344)) (node (node (lf 119307817394313) (lf 117659958689846) (lf 119307817394313) (lf 119307817394313)) (node (lf 114362968211596) (lf 972874282441244708) (lf 114362968211596) (lf 114362968211596)) (lf 974935) (lf 8634112137980363456536)) (node (node (lf 55528357437477) (lf 117661435084876) (lf 55528357437477) (lf 55528357437477)) (lf 9076798001593970114710) (lf 3309881) (lf 8855464061865049227292)) (node (node (lf 132503030833321) (lf 8855446073854818779212) (lf 132503030833321) (lf 132503030833321)) (lf 12986944728738600517712) (lf 3506547) (lf 8264961094718503436332))) (node (node (node (lf 10134659219) (lf 954875276826345524) (lf 10134659219) (lf 10134659219)) (node (lf 125908377247941) (lf 8855491120846208843872) (lf 125908377247941) (lf 125908377247941)) (lf 129207851638955) (lf 1008889885857579032)) (node (node (lf 14698373275) (lf 8265105215404137693238) (lf 14698373275) (lf 14698373275)) (node (lf 5839167571) (lf 8781650074967428808752) (lf 5839167571) (lf 5839167571)) (lf 16712130793) (lf 819740897712701468)) (node (node (lf 26940786663461) (lf 119861129461846) (lf 26940786663461) (lf 26940786663461)) (lf 136903762043033) (lf 3244363) (lf 981877083783725096)) (node (node (lf 135802505322663) (lf 8855401042256591503444) (lf 135802505322663) (lf 135802505322663)) (lf 15369789603) (lf 3506557) (lf 8633995055385167888428)))) (node (node (node (node (lf 1597587) (lf 8855419034664868462636) (lf 1597587) (lf 1597587)) (node (lf 11511308763640348606488) (lf 8855491114249139077204) (lf 11511308763640348606488) (lf 11511308763640348606488)) (lf 61029808136231) (lf 1080963973643681799)) (node (node (lf 117108257235077) (lf 1035945568885194804) (lf 117108257235077) (lf 117108257235077)) (node (lf 58829979623499) (lf 7010483405318030360596) (lf 58829979623499) (lf 58829979623499)) (lf 1657386792662138960) (lf 8043699234030272217112)) (node (node (lf 1564833) (lf 8855491097756464660534) (lf 1564833) (lf 1564833)) (lf 12544200349672429731908) (lf 3293453) (lf 125354795368476)) (node (node (lf 102266125508770) (lf 136354743648356) (lf 102266125508770) (lf 102266125508770)) (lf 6510321755) (lf 3408225) (lf 8265096200508301541416))) (node (node (node (lf 581639) (lf 12214255668) (lf 581639) (lf 581639)) (node (lf 12819325111) (lf 9150611998930776129622) (lf 12819325111) (lf 12819325111)) (lf 62129454243941) (lf 7822122132363240767512)) (node (node (lf 14429905047) (lf 1053967664244621364) (lf 14429905047) (lf 14429905047)) (node (lf 12249052440094493458500) (lf 8191075029336124031002) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 811059) (lf 8265123213309972791320)) (node (node (lf 123705863938201) (lf 8412724206189379584058) (lf 123705863938201) (lf 123705863938201)) (lf 103367511432038939215151174) (lf 3211559) (lf 8855401011470265925660)) (node (node (lf 11611226252) (lf 8634040108973627719756) (lf 11611226252) (lf 11611226252)) (lf 15101321435) (lf 3457387) (lf 819749693805723692))) (node (node (node (lf 112711552966797) (lf 1080966172666970164) (lf 112711552966797) (lf 112711552966797)) (node (lf 15235342531) (lf 8855473103149164445786) (lf 15235342531) (lf 15235342531)) (lf 1117024664621465828) (lf 774702702281457688)) (node (node (lf 972865490711134344) (lf 126456051843126) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 7449747535) (lf 1071965570347876388) (lf 7449747535) (lf 7449747535)) (lf 7986667575) (lf 756690502795198492)) (node (node (lf 55528894275589) (lf 126457528238156) (lf 55528894275589) (lf 55528894275589)) (lf 48934106603545) (lf 3473723) (lf 8855491083462813499420)) (node (node (lf 3691421747) (lf 9150611993433217990732) (lf 3691421747) (lf 3691421747)) (lf 12986944727638820388896) (lf 3408249) (lf 9150422824656682041388))) (node (node (node (lf 14161240211) (lf 1026932871938015284) (lf 14161240211) (lf 14161240211)) (node (lf 1026937276964839618) (lf 8855473108646722584676) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1957999) (lf 1116976278525083672)) (node (node (lf 15944730714125) (lf 9150548930943806783542) (lf 15944730714125) (lf 15944730714125)) (node (lf 5839151123) (lf 8191291225207982391364) (lf 5839151123) (lf 5839151123)) (lf 3113052) (lf 981870486713958428)) (node (node (lf 128104447402121) (lf 128657222615126) (lf 128104447402121) (lf 128104447402121)) (lf 1117015867454570708) (lf 3375445) (lf 1053934678895394856)) (node (node (lf 135252682399910) (lf 8486484175180238897236) (lf 135252682399910) (lf 135252682399910)) (lf 15772442819) (lf 3408255) (lf 8265096202707324796972)))) (node (node (node (node (lf 4630618117) (lf 8634085127377715462188) (lf 4630618117) (lf 4630618117)) (node (lf 1414164371814563866) (lf 8412697199984778100822) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 131407277777063) (lf 14227767307)) (node (node (lf 954846693886673028) (lf 1008926169741606964) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 129206375243971) (lf 8781370836397368541204) (lf 129206375243971) (lf 129206375243971)) (lf 16175194345) (lf 8855355973274968883224)) (node (node (lf 1826971) (lf 117660227125306) (lf 1826971) (lf 1826971)) (lf 12544200349672429617172) (lf 3227925) (lf 8043699236229295472668)) (node (node (lf 128655344099490) (lf 131957099724906) (lf 128655344099490) (lf 128655344099490)) (lf 6510321749) (lf 3375461) (lf 8412697174696010661928))) (node (node (node (lf 106507) (lf 1008906378532012084) (lf 106507) (lf 106507)) (node (lf 4228259873) (lf 8855491115348650704982) (lf 4228259873) (lf 4228259873)) (lf 66528037642341) (lf 8486204919017992585240)) (node (node (lf 5972959257) (lf 1080990361923141684) (lf 5972959257) (lf 5972959257)) (node (lf 114912724082885) (lf 8191210140623480274976) (lf 114912724082885) (lf 114912724082885)) (lf 2023635) (lf 9150566928849641881624)) (node (node (lf 2885984291) (lf 8486529196882861523002) (lf 2885984291) (lf 2885984291)) (lf 135804250415303) (lf 3375405) (lf 9150566931048665137180)) (node (node (lf 7449468971) (lf 8412697194487219961932) (lf 7449468971) (lf 7449468971)) (lf 1843297) (lf 3375473) (lf 963864884029063212))) (node (node (node (lf 9961593105863934033926) (lf 14362001460) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1613893) (lf 9150666044325327929434) (lf 1613893) (lf 1613893)) (lf 61030076801099) (lf 8633850929201975492632)) (node (node (lf 10537361555) (lf 8633995060882726027318) (lf 10537361555) (lf 10537361555)) (node (lf 62128917192781) (lf 1071984262045827108) (lf 62128917192781) (lf 62128917192781)) (lf 16577781975) (lf 774704901304713244)) (node (node (lf 88858040197222780681601030) (lf 117661971955796) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 66526963769429) (lf 3522881) (lf 7822194198753371848744)) (node (node (lf 3959873587) (lf 8855491109851092566092) (lf 3959873587) (lf 3959873587)) (lf 6913040483) (lf 3506553) (lf 123156845821996))) (node (node (node (lf 29139004497941) (lf 1117004865827602484) (lf 29139004497941) (lf 29139004497941)) (node (lf 1026937276964839556) (lf 9150666049822886068324) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7449960551) (lf 9150404799263056248856)) (node (node (lf 10478164980977407000588) (lf 8634058111277509328950) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 14295916691) (lf 8191327260602071187536) (lf 14295916691) (lf 14295916691)) (lf 210014640652350) (lf 1053928081825628188)) (node (node (lf 1044931881915957384) (lf 125358956118106) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1794139) (lf 3490133) (lf 9150404808059149271080)) (node (node (lf 450613) (lf 8412724220483030745172) (lf 450613) (lf 450613)) (lf 57731139018789) (lf 3539327) (lf 8855392013067104190508)))) (node (node (node (node (lf 10000343173) (lf 8855464070661142249516) (lf 10000343173) (lf 10000343173)) (node (lf 12752216218) (lf 9150566962934502342742) (lf 12752216218) (lf 12752216218)) (lf 135805726941351) (lf 1053962166686400523)) (node (node (lf 10256632912558071889926) (lf 1080983764853276724) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 128656552321218) (lf 8781442893991406600212) (lf 128656552321218) (lf 128656552321218)) (lf 16175145137) (lf 8634031073187070640152)) (node (node (lf 999903581619568790) (lf 9150503897146556252218) (lf 999903581619568790) (lf 999903581619568790)) (lf 118761551708356) (lf 3375389) (lf 8043735265026314502172)) (node (node (lf 24741897609229) (lf 8265096220299510841420) (lf 24741897609229) (lf 24741897609229)) (lf 6241820701) (lf 3506533) (lf 9150566937645734903848))) (node (node (node (lf 1155085) (lf 1080963973643681844) (lf 1155085) (lf 1155085)) (node (lf 5033730115) (lf 8486511200076538052698) (lf 5033730115) (lf 5033730115)) (lf 136904835916005) (lf 6715371531134182948888)) (node (node (lf 119307280507017) (lf 1117024657037197364) (lf 119307280507017) (lf 119307280507017)) (node (lf 114362968260804) (lf 8191327234213792120864) (lf 114362968260804) (lf 114362968260804)) (lf 991351) (lf 8855446045267516456984)) (node (node (lf 15235113123) (lf 9150620990736868098106) (lf 15235113123) (lf 15235113123)) (lf 8191327264458147414166) (lf 3375413) (lf 8855446047466539712540)) (node (node (lf 3288702993) (lf 9150566957436944203852) (lf 3288702993) (lf 3288702993)) (lf 53332690018337) (lf 3482023) (lf 1053936877918650412))) (node (node (node (lf 5436219409) (lf 15435874356) (lf 5436219409) (lf 5436219409)) (node (lf 11953940561512599404548) (lf 9150612004428334268512) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1630363545428901930) (lf 918817891967991832)) (node (node (lf 120407060603027) (lf 8486457137089800208438) (lf 120407060603027) (lf 120407060603027)) (node (lf 131956429430988) (lf 8781695107665167712298) (lf 131956429430988) (lf 131956429430988)) (lf 2039929) (lf 8043555121041219354652)) (node (node (lf 127005875298467) (lf 126458065109076) (lf 127005875298467) (lf 127005875298467)) (lf 123709622509781) (lf 3227973) (lf 11274715176)) (node (node (lf 1387137825643986964) (lf 8265105231896812109908) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6913024035) (lf 3391869) (lf 136350985551916))) (node (node (node (lf 46732801122309) (lf 1026937269984591924) (lf 46732801122309) (lf 46732801122309)) (node (lf 12027736546106338197510) (lf 9150666053121420951658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131957436268774) (lf 117657945423896)) (node (node (lf 88521223348365) (lf 8634085132875273601078) (lf 88521223348365) (lf 88521223348365)) (node (lf 14698569923) (lf 8781695132953935151192) (lf 14698569923) (lf 14698569923)) (lf 2040033) (lf 8633895967397272535068)) (node (node (lf 1400875) (lf 125359358771296) (lf 1400875) (lf 1400875)) (lf 12765570287955624935450) (lf 3490135) (lf 119858042454056)) (node (node (lf 991287) (lf 9150593983432754987092) (lf 991287) (lf 991287)) (lf 1603338648727093284) (lf 425991) (lf 8412679162496524402732))))) (node (node (node (node (node (lf 1335429) (lf 8412697176895033917484) (lf 1335429) (lf 1335429)) (node (lf 335897) (lf 8634112170965712289876) (lf 335897) (lf 335897)) (lf 15369781444) (lf 131948911951883)) (node (node (lf 117108525670547) (lf 981902372551442484) (lf 117108525670547) (lf 117108525670547)) (node (lf 15436792007) (lf 8191048004439824875540) (lf 15436792007) (lf 15436792007)) (lf 62129856913489) (lf 128653061865496)) (node (node (lf 87971467526284) (lf 9150611981338590085174) (lf 87971467526284) (lf 87971467526284)) (lf 46734814781461) (lf 3318163) (lf 112160655638556)) (node (node (lf 129204227498147) (lf 126459138850916) (lf 129204227498147) (lf 129204227498147)) (lf 122060489244826) (lf 3490139) (lf 131952670539816))) (node (node (node (lf 882786900221427845) (lf 8855491092258906521644) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 516155) (lf 9150593984532266614870) (lf 516155) (lf 516155)) (lf 9076870068535266164902) (lf 6198808653873847435288)) (node (node (lf 14429659287) (lf 1080987063388209204) (lf 14429659287) (lf 14429659287)) (node (lf 44535388921925) (lf 8781650059574266019860) (lf 44535388921925) (lf 44535388921925)) (lf 974931) (lf 8412679151501408124952)) (node (node (lf 6509830169) (lf 8634040099078023069754) (lf 6509830169) (lf 6509830169)) (lf 1761367) (lf 3178789) (lf 8855392004271011168284)) (node (node (lf 97318390292621) (lf 9150539935839179931724) (lf 97318390292621) (lf 97318390292621)) (lf 6510338135) (lf 3359083) (lf 8855491090059883266088))) (node (node (node (lf 95118293049477) (lf 1026922976333217844) (lf 95118293049477) (lf 95118293049477)) (node (lf 15235326147) (lf 8855464095949909688410) (lf 15235326147) (lf 15235326147)) (lf 136905372803301) (lf 8264898033328603856920)) (node (node (lf 720660063086346376) (lf 119858981978166) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5436465227) (lf 999895880608120868) (lf 5436465227) (lf 5436465227)) (lf 974903) (lf 8855491081263790243864)) (node (node (lf 55528894308389) (lf 119860458373196) (lf 55528894308389) (lf 55528894308389)) (lf 1777753) (lf 3359035) (lf 9150611967044938924060)) (node (node (lf 16107577516) (lf 9150593979034708475980) (lf 16107577516) (lf 16107577516)) (lf 12986944728738600517664) (lf 3539315) (lf 8633895976193365557292))) (node (node (node (lf 10403094675) (lf 963882476215304244) (lf 10403094675) (lf 10403094675)) (node (lf 117111747289221) (lf 9150639026026098540640) (lf 117111747289221) (lf 117111747289221)) (lf 130857656139978) (lf 1026904284635496472)) (node (node (lf 120409073868947) (lf 8412679167994082541622) (lf 120409073868947) (lf 120409073868947)) (node (lf 6107603027) (lf 8191327250706466537534) (lf 6107603027) (lf 6107603027)) (lf 16712130777) (lf 10469408796)) (node (node (lf 3288670217) (lf 123159664394326) (lf 3288670217) (lf 3288670217)) (lf 136904298930389) (lf 3457357) (lf 1008898681950601256)) (node (node (lf 135802505322647) (lf 9150548947436481200212) (lf 135802505322647) (lf 135802505322647)) (lf 15772475619) (lf 3539325) (lf 8855355984270085161004)))) (node (node (node (node (lf 1597603) (lf 9150566939844758159404) (lf 1597603) (lf 1597603)) (node (lf 1531963) (lf 9150639019429028773972) (lf 1531963) (lf 1531963)) (lf 108203214782563847118798918) (lf 954865381221548043)) (node (node (lf 117108525670533) (lf 1053959967663112244) (lf 117108525670533) (lf 117108525670533)) (node (lf 58829979607107) (lf 7305631310497920057364) (lf 58829979607107) (lf 58829979607107)) (lf 1657386792662138928) (lf 8265060162915189489688)) (node (node (lf 1826977) (lf 9150639002936354357302) (lf 1826977) (lf 1826977)) (lf 12544200349672429731860) (lf 3162383) (lf 128653330300956)) (node (node (lf 128654404575394) (lf 128658296356966) (lf 128654404575394) (lf 128654404575394)) (lf 6241869909) (lf 3440993) (lf 8634031081983163662376))) (node (node (node (lf 92919001325701) (lf 918834384642424884) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819316918) (lf 8634112172065223917654) (lf 12819316918) (lf 12819316918)) (lf 66527500755045) (lf 7895909108658213191704)) (node (node (lf 1253401) (lf 1080989262411497524) (lf 1253401) (lf 1253401)) (node (lf 12249052440094493458444) (lf 855771894291660832) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 679987) (lf 8412697165899917639704)) (node (node (lf 123156108116120) (lf 8486511182484352008250) (lf 123156108116120) (lf 123156108116120)) (lf 103367511432038939215151126) (lf 3309863) (lf 8265123215508996046876)) (node (node (lf 11812577420) (lf 8855401037858544992332) (lf 11812577420) (lf 11812577420)) (lf 15101321431) (lf 3506539) (lf 11543150636))) (node (node (node (lf 94568470126724) (lf 1116994970222805044) (lf 94568470126724) (lf 94568470126724)) (node (lf 14161633475) (lf 9150621008329054142554) (lf 14161633475) (lf 14161633475)) (lf 1080992019110461608) (lf 94568200896536)) (node (node (lf 972865490711117960) (lf 131953610063926) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 5302214727) (lf 999913472794427428) (lf 5302214727) (lf 5302214727)) (lf 16712130791) (lf 8043537106642709839900)) (node (node (lf 88253503491431971867082756) (lf 128656551526476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 66526963769431) (lf 3506491) (lf 9150638988642703196188)) (node (node (lf 3959857203) (lf 8634112166567665778764) (lf 3959857203) (lf 3959857203)) (lf 15101321425) (lf 3424633) (lf 116559775957036))) (node (node (node (lf 945840594210685075) (lf 1035940071326974004) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 954875284410613892) (lf 9150621013826612281444) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856929895) (lf 100065759117336)) (node (node (lf 18143888187405) (lf 8265123229802647207990) (lf 18143888187405) (lf 18143888187405)) (node (lf 14430150867) (lf 8560226106682844512324) (lf 14430150867) (lf 14430150867)) (lf 7986864223) (lf 1008892084880834588)) (node (node (lf 128104984289417) (lf 131955757547606) (lf 128104984289417) (lf 128104984289417)) (lf 1008925627905638552) (lf 3391829) (lf 1080956277062271016)) (node (node (lf 135252682399894) (lf 8634058127770183745620) (lf 135252682399894) (lf 135252682399894)) (lf 15772442787) (lf 3441023) (lf 8412670155297269645356)))) (node (node (node (node (lf 4630683653) (lf 8855446056262632734764) (lf 4630683653) (lf 4630683653)) (node (lf 1414162721943142426) (lf 8486484176279750525014) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 135805324288167) (lf 15301640199)) (node (node (lf 954848892909928580) (lf 1026940568519524404) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 129207314784459) (lf 999880487445233684) (lf 129207314784459) (lf 129207314784459)) (lf 16175194289) (lf 8043735262827291246616)) (node (node (lf 1564823) (lf 123157785346106) (lf 1564823) (lf 1564823)) (lf 119311307530437) (lf 3293461) (lf 8265060165114212745244)) (node (node (lf 1417261) (lf 136355146301546) (lf 1417261) (lf 1417261)) (lf 6510321741) (lf 3391845) (lf 8486484150990983086120))) (node (node (node (lf 221195) (lf 1026920777309929524) (lf 221195) (lf 221195)) (node (lf 401441) (lf 9150639020528540401750) (lf 401441) (lf 401441)) (lf 62129454227497) (lf 8633778871607937433624)) (node (node (lf 84122774184073) (lf 1117019159478976564) (lf 84122774184073) (lf 84122774184073)) (node (lf 114912724082829) (lf 7674728328156437577760) (lf 114912724082829) (lf 114912724082829)) (lf 1859795) (lf 8412724187497681911832)) (node (node (lf 2886000675) (lf 8855464078357723643962) (lf 2886000675) (lf 2886000675)) (lf 135804653068487) (lf 3391789) (lf 8412724189696705167388)) (node (node (lf 7449600047) (lf 8486484170782192386124) (lf 7449600047) (lf 7449600047)) (lf 53332690051161) (lf 3408241) (lf 981879282806980652))) (node (node (node (lf 2214731789) (lf 14630469684) (lf 2214731789) (lf 2214731789)) (node (lf 55531042086981) (lf 8486529217773582450784) (lf 55531042086981) (lf 55531042086981)) (lf 61030076604459) (lf 8855211858086892765208)) (node (node (lf 12550643867) (lf 8855355989767643299894) (lf 12550643867) (lf 12550643867)) (node (lf 53331750395921) (lf 8560262118987189125158) (lf 53331750395921) (lf 53331750395921)) (lf 16577781943) (lf 94568469331996)) (node (node (lf 88859811084653856798556166) (lf 119860995244116) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 53332287332377) (lf 3547567) (lf 8043555127638289121320)) (node (node (lf 3557187621) (lf 9150639015030982262860) (lf 3557187621) (lf 3557187621)) (lf 7181475939) (lf 3187075) (lf 125355869110316))) (node (node (node (lf 46731190542357) (lf 963886874261880884) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630279) (lf 8855491124144743727206) (lf 1630279) (lf 1630279)) (lf 7449960527) (lf 102264782405656)) (node (node (lf 10478164982626875768844) (lf 8855419040162426601526) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 14698602707) (lf 8781650092559614853200) (lf 14698602707) (lf 14698602707)) (lf 210014640521278) (lf 1080949679992504348)) (node (node (lf 127554691580040) (lf 128657491050586) (lf 127554691580040) (lf 127554691580040)) (lf 52233044189259) (lf 3539285) (lf 102265856147496)) (node (node (lf 8120623157) (lf 8486511196778003169364) (lf 8120623157) (lf 8120623157)) (lf 1603338648727339076) (lf 85765396856843) (lf 9150539918246993887276)))) (node (node (node (node (lf 13221568645) (lf 9150611975841031946284) (lf 13221568645) (lf 13221568645)) (node (lf 104466155389082) (lf 8412724221582542372950) (lf 104466155389082) (lf 104466155389082)) (lf 9076870068535266394310) (lf 1053965465221333003)) (node (node (lf 10268893331) (lf 1117012562409111604) (lf 10268893331) (lf 10268893331)) (node (lf 128657491853515) (lf 8781505944386189901844) (lf 128657491853515) (lf 128657491853515)) (lf 132506789224625) (lf 8855392002071987912728)) (node (node (lf 1318945) (lf 8265096210403906191418) (lf 1318945) (lf 1318945)) (lf 118761551708308) (lf 3391773) (lf 8265096193911231774748)) (node (node (lf 1351106279510458404) (lf 8412670172889455689804) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 6241755165) (lf 3539301) (lf 8486511172588747358248))) (node (node (node (lf 42333143932933) (lf 1116992771199516724) (lf 42333143932933) (lf 42333143932933)) (node (lf 5033746499) (lf 8634085152666482901082) (lf 5033746499) (lf 5033746499)) (lf 128108608659625) (lf 92369177608216)) (node (node (lf 88520954912905) (lf 9150422830154240180278) (lf 88520954912905) (lf 88520954912905)) (node (lf 936861435992506508) (lf 8560289137286418513952) (lf 936861435992506508) (lf 936861435992506508)) (lf 8121147495) (lf 8486529178191163850776)) (node (node (lf 124256223805603) (lf 9150639005135377612858) (lf 124256223805603) (lf 124256223805603)) (lf 9076798002144061571222) (lf 3391797) (lf 9150593952646429409308)) (node (node (lf 7583703085) (lf 8412724216084984234060) (lf 7583703085) (lf 7583703085)) (lf 53332689952801) (lf 3359091) (lf 1080958476085526572))) (node (node (node (lf 1204243) (lf 15704342580) (lf 1204243) (lf 1204243)) (node (lf 117111747289283) (lf 8634112177562782056544) (lf 117111747289283) (lf 117111747289283)) (lf 1630361895557480490) (lf 954846689523826712)) (node (node (lf 120409073885339) (lf 8634031089679745056822) (lf 120409073885339) (lf 120409073885339)) (node (lf 16107839692) (lf 8191210149419573297200) (lf 16107839692) (lf 16107839692)) (lf 8121147481) (lf 8486276978811053899804)) (node (node (lf 126455112851618) (lf 128657088397396) (lf 126455112851618) (lf 126455112851618)) (lf 136903762043093) (lf 3211591) (lf 918826688061014056)) (node (node (lf 1499191) (lf 8412679184486756958292) (lf 1499191) (lf 1499191)) (lf 15504023779) (lf 3416479) (lf 7822338316140471222316))) (node (node (node (lf 83418980732527781374738436) (lf 1035944469373550644) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 127008023044291) (lf 999873890375467016) (lf 127008023044291) (lf 127008023044291)) (lf 16108085482) (lf 119856968712216)) (node (node (lf 720662262378037388) (lf 8855446061760190873654) (lf 720662262378037388) (lf 720662262378037388)) (lf 14698569875) (lf 1974497) (lf 8264979100320919928860)) (node (node (lf 58827026571307) (lf 126458870415456) (lf 58827026571307) (lf 58827026571307)) (lf 12765561280206010400794) (lf 3359067) (lf 123156577386536)) (node (node (lf 434217) (lf 8486529211176512684116) (lf 434217) (lf 434217)) (lf 128108474425541) (lf 425995) (lf 8634040091381441675308))))) (node (node (node (node (node (lf 1597573) (lf 8486484153190006341676) (lf 1597573) (lf 1597573)) (node (lf 991273) (lf 8855473099850629562452) (lf 991273) (lf 991273)) (lf 15571132612) (lf 12214255623)) (node (node (lf 86321931657349) (lf 1008923970718318644) (lf 86321931657349) (lf 86321931657349)) (node (lf 126458200121538) (lf 6125039689778361270292) (lf 126458200121538) (lf 126458200121538)) (lf 62129856716849) (lf 131951596797976)) (node (node (lf 1319067) (lf 8634112154473037873206) (lf 1319067) (lf 1319067)) (lf 48933972254741) (lf 3482023) (lf 116558702215196)) (node (node (lf 129205167038635) (lf 128658162139236) (lf 129205167038635) (lf 129205167038635)) (lf 122060489179290) (lf 3318163) (lf 136350717116456))) (node (node (node (lf 188423) (lf 9150638997438796218412) (lf 188423) (lf 188423)) (node (lf 516151) (lf 8634103164865969160278) (lf 516151) (lf 516151)) (lf 9076870067985174806694) (lf 702645108243398680)) (node (node (lf 118209782161559) (lf 1117015860944044084) (lf 118209782161559) (lf 118209782161559)) (node (lf 44535388872717) (lf 8781695095570539806740) (lf 44535388872717) (lf 44535388872717)) (lf 974899) (lf 8634040080386325397528)) (node (node (lf 10805813401) (lf 8855401027962940342330) (lf 10805813401) (lf 10805813401)) (lf 52232775721031) (lf 3195173) (lf 9150539909450900865052)) (node (node (lf 11812577450) (lf 8043744298613848326220) (lf 11812577450) (lf 11812577450)) (lf 6376087639) (lf 3391851) (lf 9150638995239772962856))) (node (node (node (lf 112710479093893) (lf 1035930175722176564) (lf 112710479093893) (lf 112710479093893)) (node (lf 13624729795) (lf 9150612001129799385178) (lf 13624729795) (lf 13624729795)) (lf 132506789388457) (lf 8855193843688383250456)) (node (node (lf 972865490711134356) (lf 123157516910646) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 5436465223) (lf 1071953475719790628) (lf 5436465223) (lf 5436465223)) (lf 7986798679) (lf 9150638986443679940632)) (node (node (lf 55528894341157) (lf 123158993305676) (lf 55528894341157) (lf 55528894341157)) (lf 53332287348821) (lf 3391803) (lf 8634112140179386712092)) (node (node (lf 16107577512) (lf 8634103159368411021388) (lf 16107577512) (lf 16107577512)) (lf 12986944728738600452128) (lf 3252619) (lf 8855256905078282829868))) (node (node (node (lf 14161191059) (lf 981896874993221684) (lf 14161191059) (lf 14161191059)) (node (lf 125907840311429) (lf 9150666047623862812768) (lf 125907840311429) (lf 125907840311429)) (lf 130857656139946) (lf 1053925882802372632)) (node (node (lf 981886983818403986) (lf 8634040096878999814198) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 6107619411) (lf 8560289153779092930622) (lf 6107619411) (lf 6107619411)) (lf 16712016089) (lf 918820090991247388)) (node (node (lf 97318121824393) (lf 125358687682646) (lf 97318121824393) (lf 97318121824393)) (lf 123709622493337) (lf 3490125) (lf 1026913080728518696)) (node (node (lf 135801968320663) (lf 8265123246295321624660) (lf 135801968320663) (lf 135801968320663)) (lf 15504007363) (lf 3359103) (lf 9150503889449974857772)))) (node (node (node (node (lf 106663500726404) (lf 8412724198492798189612) (lf 106663500726404) (lf 106663500726404)) (node (lf 1414164371814629418) (lf 9150666041026793046100) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 108203214782563847118798886) (lf 1053944574500093963)) (node (node (lf 702645114753925252) (lf 1080981565829988404) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 99739700883462732043010058) (lf 7674566191972782178324) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1657386792661942320) (lf 8412634115505134338072)) (node (node (lf 1269911) (lf 9150666024534118629430) (lf 1269911) (lf 1269911)) (lf 12544182333624451366932) (lf 3260687) (lf 136349911810076)) (node (node (lf 128655344107691) (lf 131956831289446) (lf 128655344107691) (lf 128655344107691)) (lf 6241869901) (lf 3490145) (lf 8265105207707556298792))) (node (node (node (lf 10201669764) (lf 954863182198259764) (lf 10201669764) (lf 10201669764)) (node (lf 516145) (lf 8855473100950141190230) (lf 516145) (lf 516145)) (lf 66528037642343) (lf 8043483061248158040088)) (node (node (lf 18143619768341) (lf 1117018059967332404) (lf 18143619768341) (lf 18143619768341)) (node (lf 12249052438445024641036) (lf 999887084515000352) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1666396739890462770) (lf 8634058094784834912280)) (node (node (lf 1335331) (lf 8634085135074296856634) (lf 1335331) (lf 1335331)) (lf 119311441748167) (lf 3244331) (lf 8412697168098940895260)) (node (node (lf 3288719399) (lf 9150548943038434689100) (lf 3288719399) (lf 3288719399)) (lf 14967070935) (lf 3539307) (lf 918828887084269612))) (node (node (node (lf 112160656171140) (lf 13690830900) (lf 112160656171140) (lf 112160656171140)) (node (lf 15235375299) (lf 8855491117547673960538) (lf 15235375299) (lf 15235375299)) (lf 1117024664621465768) (lf 8043555118842196099096)) (node (node (lf 1269787) (lf 136351656640566) (lf 1269787) (lf 1269787)) (node (lf 7449731143) (lf 999917870841004068) (lf 7449731143) (lf 7449731143)) (lf 16712130775) (lf 8633832917002489233436)) (node (node (lf 1368103) (lf 131955086458956) (lf 1368103) (lf 1368103)) (lf 53332287348761) (lf 3522875) (lf 9150666010240467468316)) (node (node (lf 3557187619) (lf 8855473095452583051340) (lf 3557187619) (lf 3557187619)) (lf 1013431976446263456) (lf 3449251) (lf 117659287601196))) (node (node (node (lf 1220629) (lf 1053954470104891444) (lf 1220629) (lf 1220629)) (node (lf 1026932878448541828) (lf 8855491123045232099428) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7584211051) (lf 8043600154838469885976)) (node (node (lf 10478164982626875818004) (lf 8412697182392592056374) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 14698586323) (lf 8191327254005001420868) (lf 14698586323) (lf 14698586323)) (lf 7449862207) (lf 1026906483658752028)) (node (node (lf 96768366002312) (lf 136353804124246) (lf 96768366002312) (lf 96768366002312)) (lf 1117015867454570648) (lf 3424597) (lf 1116985074618105896)) (node (node (lf 135252212498582) (lf 8855419056655101018196) (lf 135252212498582) (lf 135252212498582)) (lf 8634112179769926238370) (lf 3473791) (lf 8486457131592242069548)))) (node (node (node (node (lf 4630814725) (lf 9150593961442522431532) (lf 4630814725) (lf 4630814725)) (node (lf 105015911211163) (lf 8634058128869695373398) (lf 105015911211163) (lf 105015911211163)) (lf 128108608413863) (lf 15301640203)) (node (node (lf 954848893111279748) (lf 1035947767908483124) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 129207314768067) (lf 8191102047635353419796) (lf 129207314768067) (lf 129207314768067)) (lf 132507191877809) (lf 8265096191712208519192)) (node (node (lf 1826967) (lf 128655343566906) (lf 1826967) (lf 1826967)) (lf 117112149942421) (lf 3211543) (lf 8633995046589074866204)) (node (node (lf 26941055131685) (lf 136355548954736) (lf 26941055131685) (lf 26941055131685)) (lf 6510321693) (lf 3424613) (lf 8634058103580927934504))) (node (node (node (lf 352267) (lf 1035927976698888244) (lf 352267) (lf 352267)) (node (lf 175926021586976) (lf 9150666042126304673878) (lf 175926021586976) (lf 175926021586976)) (lf 66527500738601) (lf 8855139800492854706200)) (node (node (lf 119307280507029) (lf 1080992560946430004) (lf 119307280507029) (lf 119307280507029)) (node (lf 112713566560397) (lf 7969876233336327274528) (lf 112713566560397) (lf 112713566560397)) (lf 16510632146) (lf 8486511163792654336024)) (node (node (lf 11476983971) (lf 9150611983537613340730) (lf 11476983971) (lf 11476983971)) (lf 122609976533143) (lf 3457325) (lf 8486511165991677591580)) (node (node (lf 1450033) (lf 8634058123372137234508) (lf 1450033) (lf 1450033)) (lf 53332690051153) (lf 3441009) (lf 1008900880973856812))) (node (node (node (lf 3288473613) (lf 15033172020) (lf 3288473613) (lf 3288473613)) (node (lf 55531042021381) (lf 8634103170363527299168) (lf 55531042021381) (lf 55531042021381)) (lf 1630363545429098570) (lf 819738698689445912)) (node (node (lf 14698127515) (lf 8265096208204882935862) (lf 14698127515) (lf 14698127515)) (node (lf 12396716465226540220432) (lf 8781505956480817807402) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16577650871) (lf 7527046286976412385308)) (node (node (lf 100616656707747) (lf 123159530176596) (lf 100616656707747) (lf 100616656707747)) (lf 66526426865689) (lf 3178821) (lf 8264916056523206393896)) (node (node (lf 3557187605) (lf 9150666036628746534988) (lf 3557187605) (lf 3557187605)) (lf 7181492323) (lf 3219847) (lf 126455380754476))) (node (node (node (lf 46732801155093) (lf 981901273039798324) (lf 46732801155093) (lf 46732801155093)) (node (lf 56630687883331) (lf 9150639029324633423974) (lf 56630687883331) (lf 56630687883331)) (lf 7449960495) (lf 112160387203096)) (node (node (lf 88521223397517) (lf 9150566945342316298294) (lf 88521223397517) (lf 88521223397517)) (node (lf 14430134467) (lf 8781695128555888640080) (lf 14430134467) (lf 14430134467)) (lf 210014103650366) (lf 1116978477548339228)) (node (node (lf 1044931881915957384) (lf 131956025983066) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 12765570287955625001034) (lf 3359063) (lf 116559507521576)) (node (node (lf 450601) (lf 8634085149367948017748) (lf 450601) (lf 450601)) (lf 1603338648727339044) (lf 837755296490422283) (lf 8043744281021662281772)))) (node (node (node (node (lf 10000375941) (lf 8634112148975479734316) (lf 10000375941) (lf 10000375941)) (node (lf 12550750362) (lf 8486511197877514797142) (lf 12550750362) (lf 12550750362)) (lf 9076870068535266394278) (lf 1117015860944044043)) (node (node (lf 100615582834835) (lf 1026943867054456884) (lf 100615582834835) (lf 100615582834835)) (node (lf 1053962173263995074) (lf 8191246162823429537812) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 16174948529) (lf 9150539907251877609496)) (node (node (lf 2214830105) (lf 8412670162993851039802) (lf 2214830105) (lf 2214830105)) (lf 972894631594852500) (lf 3440925) (lf 8412670146501176623132)) (node (node (lf 1351106279510458380) (lf 8486457149184428113996) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1826911) (lf 3359079) (lf 8634085125178692206632))) (node (node (node (lf 42334217805837) (lf 12482723892) (lf 42334217805837) (lf 42334217805837)) (node (lf 13356277955) (lf 8855446081551400173658) (lf 13356277955) (lf 13356277955)) (lf 136905372803303) (lf 7527028270378879615000)) (node (node (lf 119307817394325) (lf 112162400469046) (lf 119307817394325) (lf 119307817394325)) (node (lf 114362968260748) (lf 8781650066171335786528) (lf 114362968260748) (lf 114362968260748)) (lf 8121147479) (lf 8855464059666025971736)) (node (node (lf 55528894275619) (lf 9150666026733141884986) (lf 55528894275619) (lf 55528894275619)) (lf 9076770979996205891734) (lf 3424565) (lf 8486529180390187106332)) (node (node (lf 7583703081) (lf 8486511192379956658252) (lf 7583703081) (lf 7583703081)) (lf 53332555735073) (lf 3391859) (lf 1116987273641361452))) (node (node (node (lf 1543675923) (lf 16107044916) (lf 1543675923) (lf 1543675923)) (node (lf 125907840311491) (lf 8855473106447699329120) (lf 125907840311491) (lf 125907840311491)) (lf 13355938164155175485482) (lf 963853888912785432)) (node (node (lf 12550627475) (lf 9150539923744552026166) (lf 12550627475) (lf 12550627475)) (node (lf 16107962577) (lf 8191327243009885143088) (lf 16107962577) (lf 16107962577)) (lf 8121032793) (lf 8633850931400998748188)) (node (node (lf 126456052375714) (lf 131955623329876) (lf 126456052375714) (lf 126456052375714)) (lf 119311441764505) (lf 3260743) (lf 954855485616848936)) (node (node (lf 4228309043) (lf 8486466160781729382484) (lf 4228309043) (lf 4228309043)) (lf 15772459235) (lf 3441021) (lf 8043699245025388494892))) (node (node (node (lf 83418980840616371656237060) (lf 1053958868151468084) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 14362927298) (lf 5903624713299868942348) (lf 14362927298) (lf 14362927298)) (lf 16108085478) (lf 123155503644696)) (node (node (lf 87971467575444) (lf 9150593966940080570422) (lf 87971467575444) (lf 87971467575444)) (lf 8043744303020015894674) (lf 16644964576) (lf 8412553052910864777244)) (node (node (lf 58827831877675) (lf 128657893703776) (lf 58827831877675) (lf 58827831877675)) (lf 12765570287405265141786) (lf 3391835) (lf 125355600674856)) (node (node (lf 434201) (lf 8634103163766457532500) (lf 434201) (lf 434201)) (lf 127558718603460) (lf 112155286732807) (lf 8855401020266358947884))))))
set_option maxRecDepth 524288 in
private def p25444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87a615cb01069a0e84577c57f0b160f1255cc09705412ade55b83b907822ae255bcaef077a2ada614c4c109e5309e219898e8bcf10bc2168988866b179c2e4424b85ee0cd412584b6984b0bd45dd4c2387aa0fe2610c48d0a0e174260fcb7f06f130762c785de830304cc0cd818088130f9c167c4d5096d09ee167840904f5306e22c8c198446305e0bd8218982b16142f885830b4a11bc22b8c13894613c2608c04b0209303e58484f0981b0f4c1fb4c0b85c60d1c1864587881e161c2c94c0585c63012604c3c5180f163c2f84c05868e2de4186856f0bd9300e1138b54980310dc270409785ea0e12048c097000602425ffc46f09e5147628e858a97fb094c1854bfb896a0ffa5fcc5a517912fde177831a97eb0d745f34bf3848e0a025f8c3f50b2216a25f7c04b035909ce5f4831284d709ac003827297db1714283849097d716bc29c8afc97d315cc2ef4be785de0c725f2c56d0b2a0fd4254830a86ff0e9c1bf4be385de0c825f0c5d90b3e116a5efc0a717bb135c1a14bdb89ae07b218fc2ed063d2f662e28bd78b4a11725eac4b508012f4e176831c8a67167c2994bd1852a0e225e7c26308092f3626b80a703d92f2e1cf8384979311bc22d4bc787be11925e2c22504252f0e14a8382978314842ef4bbf8b160f0a5dec4d7014e0d7c19e4bbb81ba0e125dcc3e3001d2ede1d1837a976b0b945d9c581176315bc1864baf811a0c825d6c3e307c2003a5bbc39716ed2eae2cf85d897530b441e14ba786a60c34185806f04a60414161811d05a20f2a5d2c2ef070517961c685e4974701e40794ba1886613825cfc215173b151428d4b9b830e119a5ccc3df08012e5e2ec81cd0a8a08525cacb8109c12e4e0c382189723073410a4b8d8b9a16a25bbc03500662bfe09180f08bd30f5422e45e585ca0df22f1c021009d178614e8b770541177600c804e8bb70bd41c1416d803a05b22ebc3ed171909261258249096d1756257820e8b9f090c13645c785da0c6a0b6c16d0061144e23f847d07ca11a2284c5130a1117060e6820e8b7716141bb4531801a09ba16bc05305ad12be2a784ae808314c4020452f847e09ba294c14d0a5214ba0aac5670bbd00a6014815482a700a40a9427b805609ea020c033008109e60158278851f00e414740438066010a2d5c2d315fd16862e785c08b2f173c2d045798b9e15e22c8c5cf0b2d15562ee85da8a6b177429a451d8bba1472294c5c70a51144e2e3851280a7175402940018baa00022a9c5550aa5153e2aa854e8a8315542a045398aaa14e2291c5550a45163e2c8858e8b0b16442c245738b2215ca2b3c5910acd14862c885208b4b16ec2d545a38b76168a2b2c5bb0ac916662dd85988a0317a4280459f8bd216922c3c5e90b3d150e2c385428ab3175c2ac45278bae149a275c5e509d5177e2f184ea8bb7176c27545d98bb213aa2e2c5e109d5170e2ef84ea895f171425745bd8b8612ba280c5bd095d00062808000836300a40d8409b804e026a5c7c24704fd2e361f5800e8a6f16ec29b4b69817200ba2dfc3a50fed02be02f80af013515a6032800e8ac3027c036455d91e223d421588ee8a1b0b8c59045038002140c28441b183622da2282c55d0bae158216bc56905ad140e2e3850280a7143402941558a0a0552296c5dd0b7e12ba285c50b0a59156e2e3855a97170e2c17383a106f1060601b8180971304440f84b87820e04125c2c5eb0a8f17742a345318a62142e2c3850a97072e0c03980770e452e0e34d80790c692e0627585cb0bba176a5bfc5eb0aff17742bf4b7d88d6107a2e6c5cf0b9915ee2bd85910be115b62ee856c96f7080449e4b7989860e9427a45e78bd2179c5ab45458bd215125bbc24105852c8625784eb164216f25bacb7109e92dce5ab8b7189d62c842f34b6f9612164a5b5c4af16d6164a36ec019009916c636e86f1028e1cfa28cc01b0b61143e029850f0a32026a5b6c0fb16cd2dae2f485bc8b4f17ac288c5dd0b4d141629680530a0a14425b4c13502a52d9e00f804c96cb17bc2dcc48d0a0f141c2dc4b63897613cc585cb0b09c12d861d183c296bf00740184b5d85a20aea09cc139096d2d6e1cb812107892d6605381ee96af12ec27a453d8bba14f25a9c4eb078e2d4c2ed4b55898a13d25a9c5dd0b152d4604480fe969f0bb41af8b4d81120c722e0c5c1095d147e28f856f8b9e15ba2bec57d0bd2146a5a5c56b169317a42be4b478afa17a42e445778bd215da29fc5cf0a7d2d1613182ba9687096400085570baa14025a0c29505752cfe278848b0bce17a42d9458d878617342e7858c967b000c005826c9677091c1504b3980c6023a2d8c0bd005d157e2af85198b62146259bc3fb166b13ac2cb85cf0bbd2cce26783b09663019c17f4b2f896212d419e4b2d899a13a2121c243048a12da595c3a3078d0d06061802e86770d04259833a964f09045934b29847e0a02593c2b305312c961c7828b06ee2c8e275857d164317a42ec4b1f826e062a58ec28b08b52c6e2e585958bba165258cc38f162f067458ac4eb0a6e16ec2f04b13896605640f74b11871e0a2c1be4b0f87160de2586c06700d603fa585c5c9161317a42f34b07960e27e41a48a22960f0d341a989e2960b0bc4179800e960706f4248415f826e057a580c38b07420b9c1bb4aff872a0aaa57ec1bd0339) (q (ReplayFast.packedGroup 6 0x38c4258d0d0992033c69d4d3d8402283a69dc17b04022e5c49f4d0d840205ec6864d3984023432425c28902f6085442e84c902f6212a69bcab7099234d61008a729a6710cc6344d3183e6239a697c5a10b51212e45d884b044a12ec109854f0be613cc23988b307ba100421e82070ed934b62388c289a5708044fd4d2989f2349a5fccab70b8a2fe452c4d2784022992692c20114b5343e55b8a5883a7074c6874d1d868a13a2687cd1d1a1d348e55b8d218402280a68fc2011419347616f849f0359346e55b85c517f2280268cc35313150f2e1e588489a2f0d4c55b898a9a2b34541a989949a2b0f2c3864d0f81c60b0c1c082911a1e3444258849b1a2a13fa24dc1ad0936100268ac4b109c61002689c5cb09c1344661781929a1f1bf41384d0d972e24f228fc0791a16147c1894d0b824603ba46cc8d903f6280a1e5c0790795342637b86e383f61b8a545c34710a50f2e09183cb0a3a03ba09bc1370325247603c8123151208bc54546fd800a064a231c353068e25ba0e9c381019e0a440bd828900760adc15a804903a6038c231891f123a0eec5cb86fc923f227c55b88a2923b2e5c48e41d380760e040e980e3123e118e20284b108c531861008726973f2e14279491f819e05ec1448b8d18c22adc38f8b9f123d341e2ec8b970b3e2f244914c6192421c8c5cfc1cd173e2bfa5c6c87b156e21fa0e9c38103a6101425880e308c5195e33581fb0cad2bae23988b283a700ec0e980cf02f60a2407183bb172e1c0437f8ab787aa2f6255acb8d18cd212610087448a1b08043a643bb80f231820e9c381019e05ec14481d301ca0852114c34504520ee41e08ab7060e2a42114c50d15d60eec55a42158bb215142cf884908ba12ac1ea82151089074e0d282291a0e003c617818309fe133c26884cd10ba216c429883f03a620aa683c0cf02f60a2425084f90852003c6178183097232dc2ec85550a8a167c2e5884909c211741ea88ae90932f144244229822211f424084f9001e30bc269836b04513416103876a996f0d4c4304aa1917622e4264cbab1791074e0e982e3099114361838aa107762a3a114c00f185e060c25c848109a61354114882b107e217442981d307aa1432114c845106a222411483a5068e2b92078c39101e1161e215858684b3130465b423b847609620b1c35f02c5321e2378c86993b082464e4c27885a309a1bfc2e706fd2ede1c58bb696570e2c5954cc788563032605c393181502be01380ae882310446634d03803200c2680ccf900a133fe220828099fb09041904cfb853a0a6c006824d1776064267cc005031933de06e838699eb037410f4cf3806a00dc5c84cf185a60f0a677c147034133b606e8cd099d717142b282ac99d32c540cf4ce7898613c2672c0630006002c5e9827088330e3420c4ce384aa308a20cc39b07321c4a124c24909ae13541424249896e092413f828108320cda670c47108de263266fc4d507ba107266ec2010412196266dc85912b201e43854cd980f2301219bc4d7066e07ba66bc42b086626422f3c98b0bce261266ac3fb19a716dc2464cd185de0e12667c4b7048633361f4800e961712ec58584f0999704dc0c64463985e12dc231819299930fac14984648273079c09c84b7049e003a2c3c3d3181a11c42c34cc7896212d40b48cc582720572661c1cb1641330607b804e997f0e34172830a983b15b42c583ca805304c4014407d983a0f2a02ac01100aa01f265ec3ff197712d41904cb987ba0ffa65bc471081930de23882271851058e26b8c368053058c0144cb581ba086a62dc38d18b532ce1ee8400996312d4258833e884b114422783dd080910861e983f481db1094258842080fb03b403e4caf897613c2656c29508c932ae02582c2851f08f41474509828e0fea03ec0430a1201f2654c56d0b16329e1c983c4994b088c602456385c60c2a2adcc0f0b110b162a985f2805306bc01442a58436064a12cc2c5054a0a3c12c855b0ac518e631c82010c4d328e120829899430bdc12784b6993f008c1374c9d840a07fc3b74c9b8b8a169422b4c998402223a64bcc97193218c403b871e993301cc03c8698992f1994377807510f503c61bc857d01e132561768c9389ae12da648c2f104dd323e1ea83f4991b029c26b8c8b85ea0e0c5f98342990f0e8c64384a9094a322622b85a709e1321e1d18c1519010c16254830507f130161c98c04990b0a5416042b18b8a15941584c8389ae0ce25f8c46f07aa2fc422b4c8187160e8c1bb45ab88de308c1ea85930b3e115a0aac39502aa16aa63fc04b035131f61b38be698f706dc24645b78b2216da63cc5770659132626483d7164131de1e98b2098eb0e7c1c34c73983a0f12638cb0909e516f62de8c6f8ae60c2a636c26f064131ae23584f298d315542e58c6789761382632c06f0205318e1ad8bd298c313ac29180f298bf0f541fb4c5d8852100262dc2e5061931661c584ea98af0bbc1c44c558b8a141c2454c5382fe085422c854b8b4a152a628c5b90b89313e2e2859907e931361ee84b698972eac22c4c4996e213ca623c2e507462c92622c3a306f1310e28385c498830b9461fcbb10b8530f65f4830a987704dc0ae4c398042014261bc0a705da0c6c594833e986b11cc2aa85eb185130ce0bf8c318bb215141074c2f827612da616c4b70276) (ReplayFast.packedGroup 6 0x106e1008960882b0e9c50f43cb8eca081c45342d984022942015c029005608a61508241079500ae01482a10482093c202802a80b708044c5402b85b2074c144802916760a84126824f0482002c003809505b213e40d682b509fa05ec151892f044608ac08a822900562adc6928d2109061e9c02d815f08361054250402b9a4e347c24182a3096e00ac6a1874c805701e4091802b180a2a440af83a309a6285a114c17b045212dc490893f1a112a1e5a38c80927f05ec48e8123156e134c44a848111520e8c2398abe845321fc44c86f3114608a449cc3a3126f048c639492f83060a92492c8990de6228c49288388593226445188b91856223202dc849005701e40918a91151a2a245438a8f059200ac0d7805b05ad1e9e1a18d488bc307f410087a68afb081c36542d980520a8412082d90797069424f82c285b300a415080cf0482093c2be85e1125e24dc16c82a1048205ec14484f9156e0b0c1688d2112f634641e5492f8bc2033c497493787fe24d624c82c2925f0b64150824105860b4427c895d1a2a349a2f0c2d90542041c10b80cf0482093c126817b0512178416184f9125e24ce24c83fe925f12dc3728927923a2adc26b8895113e20d4492c3a30246089c559491d956e225444f88af1112048c61545e185b20a84120828910fe226437988a30bca15fc2c5891c85b30b642f0491d82460b0c1688b2a8afb00a4150800b020e085c0678007012a0904127817b051200ec20280f109fa247427c851b956e146c4f9871f0afa27a228dc51b1746212228dc51b169217941008a46923b13e448e89ed0e4627dc2becaff0afa2eda48ec50d123a25fa078c17b09fa03c22c1c3d517ae160a078c925171a2adc44a86ef01e2227a492c87f11321bcc45180f185ca048c1d180f092432adc44f40298a9200a248fcab717c224d423689328f4b07f43d248d9956e24da422c35306251e3668288b88a93035c2a445d583fa1e322a4c49b0096040c080838500ce1bf4257c1270125126e02580dd081704040e9c10b043500a6148817b0512074c1c2809705c212cc25a80eb026e00a4205847d093612bc23e8137052205ec144827f084e132449189e3140e073426183d71a5e117a257c921141608942e0854f0be634b46ad8a04893721fc2648880881705ec1448851081613e424d8d22881705ec49089e1044a17042a785f316f213f44fb402983a603ac09b8385096a12cc1708097052205ec14480290baa12bc23e884507e21014129827f084e13242a488d909f6102c100893e88bf0f5c239845e91b326042618347074a0c2c2b58b0916f213c41128473127115262a48225124d21160bd8d37156e13ec6aa84c9044a24d237fc46f08662c2a257c49b052205ec14484fd09f22adc69284f90dfe04dc0bd8347074a211446c80791ab612ba46cc201180a089449b4845898611ac240849309e2108c2f682750af20caa37fc201145512be37f8225095d17560bd82890baa1cfe264885e8e570f542198ab508b91c0655b8d4117c1175627e817b0512175424dc405056e126a2eacab7123e21143778889074a0d1c112812316f2301c6534549924e1cac51485c100f210142a482530ade0c42257c6ff0e7e07342e083d7098e12ba014c1d301d605ec42e802909f62dec205c225186100a60e98097070a0b8425984b505fa03ac42e817b11b20a4427f8029080a100415b8449050f071c0d64029826e11f46ad817b19b2249449781a500920e9404a8925050e344c01480790e0208942ea4029954a2a7c54b8a99152a0b2c205805b005124be4978d5e9ac315cc2e98c6691b313f427c88d916f608942e0854f0be62de46934d5d99c2264a66cc92519b2094c16182d11a26356e13f842699b3356c6af8cd91ab9356e49783471879344e4928d131ab630742ea4d13925e30741128700925f08944974c1d868e01e40918c1d1815249649282251a25357e618892e9abb30c438045d58e021d042ea87469ab724bc52e85d514ad344e4928c31839a30c22eac1cd098e0f4c2ea4575916e22ac2aa84331a2503ae1c282fd096a0b8404b817b0306086c075857509fa13ec14882891a9e003c4258d369ab311bc5b14d57956e13245394d4f8402265246cc201146915d60c1817b11b2088c14882890aea353c6ab8d1a9a9f27dc6a789e08aeb23641118291051215d46aa8d579096003a6aacab717f23544602807909921d0a6a8cab7099228a22bac00f0aea08ac0f988fa8aeb01241118d5100f2048c6a9830d0aea154c11b81b70359354e1a3896a9aa31ca46a7c3a51a9b130c5ba4d4b83e624126a2c1f31219236627c829104460a24007884b0456351455b88d91a9334941008d478e8a33645154d459a8a28340fd88dc9a8b349c100845a9a8707ec37d445b8e9a336451a40eb870a086c0c182fd096a025c148817b01d6350c27d8289001e212c5c68aa10bb215542cf85cb08b62e8645b888d115612ec1a48ba09a870a441118289001e212c48f85d91612167c69f845b956e116c6a0c46f115934fe5bc888c9a771694686c5ef09e503ae1c2821b03060bf425a8097052205ec27e84f901d60a441448ab7001e08ac4258aab915e2a060fd88349097099c20240eb8446228c379887f111a003c0858123180a0e940248aab01d62a020e9c17b0512033c0e984fd09f6))) (q (q (ReplayFast.packedGroup 6 0xa2469b8d388dfb199c177838501c61bf410a8a6b04c60bbc1c280cf02f60a2468884cd123e245a333c21505de0e140718666955b16a42c88c8e8ccf0a240c9817b02762f3c3334a6b86360c841b48065011d23661008d4a8a9b08046b9421585de0e140718111019e05ec1448193020e04ec5e784fd09f208546a78ab71a4a080455b88d90e8a08945c88123155a153429081d91a1508561448214923f2e5c48f4917972e245a015ccb9116d00a6014802b08bd243e2e18bd90ade0f445a347978afe2efa380c00b000e024a364c4db09fd199e380885c895f081c3af415f83fa1e5a015c02b00521cfc2d6820102bd0a966ba815f854a05ec14484af1a36057c3338a0e895f0a9439f817b0512243c535815f1a66343c2578bc903fe1b22687c4c914a5243e1528b3b02f60a2468c82e5095e2f246bb84fb1a1e2adc1d18a8d0b0216142bf856f0be2162c6b58c03068a0d541a389030d7e243c6a84d77956e29ca1bec4ad06f90a961528d7584021cfa699c04b025603540804a6b89fe057e69982a1049a093c0af42a58e7e060c144897514d6283427d89f7074615542ec85eb169232045db84a5019e0a9411184f494d7012c1448abf14d613ec2ec8b490bca033c080812b1ae707fc3634a6b85ca012c59d828914ca170c2ec856f169217941bb80cf074e040c510806f099e0c341a28a6b067135c617b800e9adb0c4c18581d9060916b6014802b0e7e05ec49a85ad1a2f35b410084f90512345c55b8a029a2f0a2425785e909f20a2468b8d6f89fa296a68bc2e507462a342c0857f0ade162c68b8d6a9adb24d40bd820109f20a2455b8a468b5b00a401584f90e7e16b468f8d3d967613f469e4d69819e179269ec4f900960a246b48d3d1a4d35a617284f9051229941d18c810b0216142bf856f0be2162c601890d1ad235ae1e2830d023a01bc6084d69868a0d541a386c7121e28d22d6c4f905b21cfa257c04b051216b42c285e5019e0a840058007095d359e262822709e535964418d6383f620ba6afc1fb106112be08184af0201348e0ac80ec8e7f05ec1448d23126a1cfa6aac5e500de033c08149359a66012c49a83ff1a93093c1504d3384be0a825d3c5cb0ba615b42c78ba69a47012c0bd8289171a348c6998ab70e0213e44578d3d1a8713f444f4d418412199269ec2e5151a16042bf856f0b162e9a699c28902f6348c02585d91692179454680cf114604a40804d2391322adc44a402b805200ac22f4d19956e13245224d15899e0ce2686c2a11a0b093c120840499bf064c620c13b08012ec626a81ea88bf064c0d2c00d054100ae01581a502f60a24620845f1a7a0804333c4c91419117e620802b00520694333820108bd243e053833a88bf11f40bd828908be13244ca47a984460a9222fcb3b051229ec529845f14f207f40f987a91762243a22fc4c108e6117c66f85a50446343266fc45f0b5a161461585e498830a240bd802b0e7f1cfc42e4bb1887a337a5d0c471085e2d8a5a3c31104a61012543c1fb106529ae17b82a08ccf06940158029167605ec14486670e631324398474188661232398cd371971199e6a78b8d1172155425d85cb0aea2e841a2835703f60cec33380a710711cae5ec87410b8507d61a2833883bf077c0fa8d1b17f21cc45358a8706a6321c395872e950f321c3994a6b80f2355c5ec85c306a61d062548bb08e63341403c8d57156e0d4c5a38a4483eb1cc450589f7141a27b44ff84330bb231a45a48345069a32044f081f505c2320c46e47318e62299452b8a63086631a41a2834906ae288435c81f50676029c47d473194d63104398874d150e1d02620c07917660d4c6208d139a66290a5d9cabf14a129ae5278a9b14f6160e54682e506a62eca0efcd1314d6160c44f88a7114a224c1ea8bc908de12ec39582e50b5216942d0834506920d5c2f788870cc613cc19d81df014e20ca2c1c5831a2a0d4c3958c8711293456643889c8b07226c45685831519344e45c88ab116e2264451887f150f12ec1a98433150d342655b88489a0b2adc3a14cd9819e342a65ccab7115930c61118c2b819e086a5f4c43b07ba121a5ebc12301e92ed62b9831096f70f4c2158c4e969711242034b47976a2a32595c43b19712bae5f48310957f2c8c5464ab58a222a962da848a95270f5c5ec4a91898211c42784a6b90ee220464388788f4b177c2c28765951a25d21decab514150696014802b027202920afc76507fd04e627d82de814b13ec150800b000e0254120824f049a11f459d817b05120b0c2028765090e0ef459d847d0542093c126800b000e02540d28765090e02940b8815f02721344367c22b03d9029623e8487034a13ec42e8a930f4a1b3c052895d12d6354c49bc3a5126d02962678343021e02923b2c4e3096d0ef61de8764890f133420e43bd97f22adc68d84c9148a29ac3a183a308e601e455240a5899e074c1a18339014a0d145c18a91077a08d4243807c956b11c45024a9b8e9601e45054a9394ba1e7c4fb873914c611c40df807915351b3e0fe86ce877b0ef45494aa388de11cc4c743bd954a0ef45514a9f88de11cc52f4a9988de11cc5034a9788de2baa548cd5d15352a3e1a68952950f13841728a86951b0b946404a8985f212da49fc3d117b124be17285e516960c2a490c17b0f4f21743b2cab710b1) (ReplayFast.packedGroup 6 0xce419d84cf022a086c06784fd0c1e095427585df0a46159c15586d10e9a0d4c39c46d180f203bc1e08d268c1f27541a989c08a3f2adc30784cf06720d8c5c1851f1299188e15382f50c0605ec01482470bea0a2431183450672133c26984fd0da229c41a98a568da32a4c1008a6c8c47188c267833906c6325c39589868c4729ac5ec85df095215cc18680791a110a9e301817b0052091c14482a7090f121c55b861d840213e4506448793fe2a4c4fe8bd917c20f442358d21087f10fc24342a789f20a9a30dc3a51952302a153c60302f600a42fa8289054e2adc30786190e9a275451a807904aa0b8c5754619869225aa307cab70a1a01e410089d50a3f095413942a78c06060c01485f5051213f4153445b85c630fa153ca6b02f60a9c3008a5b068e28aa153c17b1a120a9c06782010f52116a153c2011396296c5158c1d0a3e0a9c1dd460d8c1a228c379888d02460d1c302460d956e227c44483470c19107620e842918d110765f08bd9156e11ac1e883d71152134c20e460d956e1bbc44f8937111118161d28c72848f091c14d46038512248222dc45b14062adc68f460186a60d245108ab71439116e300845b14c9180655b8d4714b517e64578ab7117117de3b4876b08e630a22fac0dd0b070e14126829a8a93080446f451b83fa1e8a264c1f311ed117e3b7840b83ee20f21bdc0cf06f50a961008a40845308ac10c40298052077e10c8111043d04e60fe86d081e31bdc49c889c81d70ad424f81a8814b0f5401acb3507ed00ce1ea8c9a805300d422f8033006a00a449a82a4805300d422f8029006a0a940194029806a00cc014817b0e7e345c30d8d3d0c3100d62a4803380520294075803502f60a2407884fd006604e2078c17b01e100ce0ef80331a0d03c601a80f103be00cc5cb860c83bf00d45cb85f6806700d401983ba81e32f042fa8b770c0103ae01a80330c0617e430c860f17462e7467940a581d6029427d802902f60a240ef873101e2180a0efc4fd014904e62648604814b0294075c0eb1a19029607580a502720ad411481ac827304e40ef40f18402188a052c0eb01e202940efc0eb167605ec14481de81e303ac0148035006605ec14484f901e2146c30e861b0bf2186431180790b0503ae07180ea85670acc18d82f105de0a82164c123023e1ad210ac4f906dd00ae05f802a8243021400740bf80960354205402b8306085448f8b0502f60a2401580bf04c60c6c1a282c9024213f45e783d107ba086c1118bd90e5d1d0e54b8b628e5f353c45b88b9174222c2090c215017e0b24015812109fd18d65ec85c307a2128c2e683ff08521382164c183123e2c14131831b09ce101a090c183123e2c141318321063613e4164836f01061d0a05fc17b0512048405f84fd09f61cc2096c3a706ed02fe0c18215123e2c1405f812d09fd15d6219885e825b060c10a891f160a04840bd8289025a139449f84b6825b060c3974121824200ac0c1821502f60a24096863509f61cbc1a285750436088c1008a51146a1e9e26183a716e918d609684ff0f4e060c10a891f160a0da431a88d88f4f060c10a872f923e2c143d3412d8306085448f8b0509fa04b2090c02b0306085448f8b05167605ec424834506be0d741ad80bf0436088c1448121156e1cbc6ab8d1917f213241d186bf16ae301c5ad4121824224945a3821b04462472492ca63124e295a48ec3a316e504863a68a5114ca1b1c1d1812118e515d655084bb0ae92366007808f19f9212618d833b04ca0904672800e817f08540c1802b123e13e409687a7059218d405f43658106158205fc28902f62adc1b28183001e0dbc1208321017e02dc08d822b11b11e9e18d86fd84820a822b4c3590d010d9648e86ee825b085448f84f90056060c0bd82890f4e04b41a2820106c90b261af86350ad104b618d831d059209040968083001d15a604785688c6b002c150456986420904007806d022a086a1b2c74d14a2299409187a907460f142c585890afe2c2464084a509e90b2618d831d04ca09040078083059208041b2454d824618d21b2c74d14a2299409183a315750b264ca897f06b21a12015c183042a247c5828215123e060c49282150306247c2a68107059205ec144802b0ad20d94398456985921bf427f454d86360c74120856880571bf41648215019e2cec0bd828909fe00ac42483670a992d1e6898a4e924f245c634484986360acc1e7402b80562a8444c88ab0bbe245c2c28c6906fe0d1444681fb190620e2164c215123e085c0c1817b168e041c27e84f9123e033c59d828905922adc4938065001e043c120831b068a2122493c289156e247c0678b3b063a0c841a28241001e01a4424c9271a4a21241008b90975f0e945094b91948e2edc1d1812315dd249e377891d124e0d0a5a3c183124b098c19080650e87003c1278404859313f427c891f019e0a243a1831b06420d14032808f06be249445182c90de51d0e48f80cf05120904007806500d20c741a289250e8529ae1008a70924b349c3868123040229445db83a315dd1d0e49288a30de607b426b82c982460b22397c72f0e86321c39a491f800e0a8248bc43313291bf610a82a1000e0904535421585de0e1406b82148ccf09945d7421585de0e14071821504c6064c09d8404842b199c177838501c61bf410a80cf02f6)) (q (ReplayFast.packedGroup 6 0xab420ecab702f608a20ccc12315fe066411b42ad873622bc44f83530246171463985a50412081c1d281330cca1d9c44488a90553029c0ac84d703dd00de1548cf5006e0ab420e803705520ab41ce88630402192a156ccf507320e6c3738cf507360e641008528806f0aa467a8037055a1076374820109f21c9a156c037055a187443f42ad806e0aa409c8289055a188c21f84eb0b8a148c2d28133133e00fc27e821f083a27d221fc1b30fdd0ab601b813908ea143414485ff0bbe159c27585390c1a051c01980a508d610a4325803f055a068c168843e8c9713e44d2460d89f2280a2ffc4f90fe9143627c888288eb0804428443f836e128201bc2a919ea04e401b843f08ea13e428645f989f21d3223ac139055233d401b843f051211d431184f9040206cc3a4447582720aa467a8037087e080423a82890a52066c2c1c4f90e8914a627c871888eb13e4370443f85121b4c379843f0c4606cc378443f8de60a2437386ef033709542ef85c3156e159c2c882af0336338a01bc03710ba08041ddc4f913290e060998822836717142d28132806f00dc154813903650b5e17080cf070906ce10081b309d6148c03c84fd09f2087c06783bb007e342c4e241b389d6148c03c80f389fa13e410f8cd9102d00f61a48353143900de1548139006e00f427584f90a4613f443987bf043e229c01f841c807b091c01e84eb0bbe148c2b38289043e033c1c084fd036600fc15780f304a60c1c63482a78852101a0d9c86906a607ec3d1882c807b091c27585df0a46163c01e417d83f61eaa099c3d708e6115a01ec21f019e0e0427e87b706a6048c1e28d0b03f60e9403a87ab0f662f7c3254037806e04e414485df0ace13e445788730f7e095401f82ae806f0aa409c8289048e0a9c106843f006e09541ea85df0b8600cc2b3859103660abc67183f5007e00f40998181086e14a201bc43f0512091c15380370f5e05f4019847509d6148c2ff848309fa087c43480cf06a6048c03e8aff00b20b5a21fc86b0f7200fc275852309fa087c44f841d819e2bfa153c2a70df10aa609c828902f6107421f85830bf2214467d87230db21c4438f81470bd216a42d785910a72308c15481a08bf30e744a04583887e13e41cc83930b0613f44e24583827210fc6808cf90c1a0e641c9839b04021b9c2fc8868887f04e420e843f0ede214430e8201199605ec123828909f2160a3b7c43f027210740bd881d0f76332c0bd824705121dba40ec28902f6107421f8b8c8f771fc44d087bb13fd1dbe55b899d0fda00fc5498be109d627f4235853901da068422081410eed18062c88ce2890f051c671443f827210746808ccb02f6091c14484f9087e121c2c1874d13aa29c406e810304aa0e1403785df05c22ed22c1cab717b22f843a283d107ae11ac06e858314d917e606e8103020217d60958092890f10fc09c841d1a02332c0bd8201048e0a2424386f301ba040c2ef83850c0201bc2b982e10619121e5f08bd9156e11ac1e886ef090e03742c1c42709660e1221fc1390ede13e43068cf901d2025420e817b048e0a2421f8583104e27543dd8a708b07160c0bd828909f22adc6b7458382460a240bd8ab700f234042c1810709f229fc40e803f139510fe2fc85f5156e2f845ec848708d60f4421f47bb828e00fc58a81a08edf04e420e82010edd1806144809709fa18023b7c289048e05ec15385f50df32adc6a142a781d20a9a306c00903190a9e10082a70beb1eec455886f04aa126e01f85df0ace0aba20ecd0505350a9e1008353083a0ecc100860c827304e427c849b043e037427e82a70bea0e5c46c45f59a5621e2153c393073613e4153449b8bea04e427c849b0ede21241cb872701c6086c11581fb0df121263b7890f09f22122487c76f0bea13f40c1817b0522180c144887913ee12ec00780e304360e1411582e1096a235c42581cb13e60f5469785e88edf17d409c839307361dbc24d84f909fa1cf23b7c13907360e4c2fa849b09fa1dba38ec72b121e1c441ca871c921f0e5c1ce899a8e570e641c9839b0e2917d62fa813909f21cac487891d8e4e0e744d2490f921e0804374490f873a0804431472b89f20e641cd872b0dcd04e627c813891ff08046b148d998c21ba2424c4fd13f51ea60f988fe8afb056421142a789fa1dbc39e413989fa04e4153884507970f2c100851a82730a9c01485f50f5221142be81390ded15f642282010af91ea615387a8908b070c0d347a989d6148c2a98123043e0864067822315fe08dc01d81b703511e8e09185210b1e342c1e28075074a196c5ef88648edf0804376476b8bbe15cc422476984022172398c3a516e51cbe26a83390e620d0a307c1fb10590a9e15384f90c1e05ec311895d05121cbc1008a9314111cbe549887c8c1f183c39789948e7f2f746418731814e0dc2397c029054e183c10085f51172081c3b5844703861b460bc85dd0359183e15380290da2183a395c2010e311b460bd85f50512188c368820115261d22368c07917b212a44874635819e025a307c2a702f60a2427e8a9317b218d41e8860e8c6b177c2b98bd9095222d4450835317fa18d2311c3dd0c1f10e4200460385fa03941c2451f807606b2243c8ab152622a2153c17b0052091c1448603090e0a9c17a860302f600a412385f50512188c55b851f068a) (ReplayFast.packedGroup 6 0xc8464a80890429295e44a838b113d07d610081f5143b07ec41541f58512080440e84fd11f22cec686841d11f217645a488950dde227c1d18c8116022a0409182e11112135c0fa8c7291f323e43768391112523e61c583970dd523be47c838b11dd12b62568c80930f2c6c270493f828e1d5249cc4ad121d24de0448cbc926b033c499c2230439249e17882a0924b0e9c50e4921856e06aa48fc5c3121f14fc2c881db105a0fe2418c2ef106123de223840691b3215c1cb86e491af0f8c200484987ba10e41ff483783fe18e2418c31b17ce090464f482d84a601bc190481d80520bbc07183848f77229c1cb86f68f6b0d143da47b98f721c641ca873c8f730e741cb89c48f6b01bc5f347a389aa333a01bc03710d20e743764037872a0e5c373402989f200a401b8a0d005200dc3cdc20110fd1dbe4f5838f133d1d6623981330b4e30a201bc4f9006d1cc626884b68e5f0b640c646f98fd20e2c3f546f3964e0a84127893284430e8c371403789fa00a411080370de516362c68c668de72cec144820113e227ec1d1838b0dc6177c2ec8a090b0a2c245808c8118062794170872f11bd1bc60f988d686f7070c0d6422189fa00dc014887710f20e8c11082890c461b8c43e4221805221e401b88770746220c25d838b051221ec5ba8ab70bbe088c0bd858506f60882371c1330b4e1542307c1f311e5166e6478c6f0b3510de307887283670e341cc8866805313e427e8029006e06ca16cc3e3080906ce14486d905b206cc21b8d2685b30b6444c45e18bc21e3236cc38d072628f20d9cabf1145066612a8c3c805313e401441818bd61542014c4fd006e00a43118289036606041c6819883030a240c08289040206ca2d6c17b043d06ce34d85ad157e06cc450461f84620f122d6c1b3112d154623984c109e1146e1728c3c832b012c0d540ef84aa2f92020c159176100a6014803716760a2402080ef032910de1c68abe81df0e3410080ef0aa108362e1859103ae0c14590419596760a240ca819987260a920cac201101a15440a38033014a06542358473085229340f980ed02b223da020c69b00822afc44f80ef87aa2f642ec817b16920662020c69b112a224c44e835318d200cc214842d086e07ec23588970ec6348c418402981de00dc36c8041040200a439e8a410c3e0e342d68c7f0386146a014c393005106560fe879a8083065410682890aca08043718a5b00822712371c1950dc62afc02089ba8dc7291c62389ca8db300dc14e80290d370e341c988928acb0e341cc8393136103be077803710ba13e41cd828904022ecc27e8a64855f033c10e40ef873600dc14482af01de13e431184fd030317645a4859f026629845468a4c81df0abc0c0803709fa0a2403c839b09f2154455b85d90bbe05ec5a48521043e033c2f280ef024629022a8ca5b157e291a23bc14701490abe10081808557133c25b41999ad2087a0c0c39b006e0a240c0829d00522adc1cd85df0a4217645a485550aa213f4155817b0736087c10c80cf044617940cc889285571ed454687b683030e6c01b82890bb22d242cf81810c4613f40998897151a22820c0c895151a350a02cc17b0bd1010612a83990066171455b84770b32159467182af0556052c0c08059008119961d284f08837101c200826717710b5e0ff869a81e707fc34c403789f200dc20d8850806f13e4332803701e618d416b82010e1d199607982d7006e1b9431ac0dd070a12d410d8405056e15f6085810085af13f416b44ef89aa07ba16bc4ef0afa03cc1cd82d709f20a2453285f98b8a1694099862314c10b5e03c81f309f20b5c1a284630bf2233a16bc123073613ac2ef85230ae603bc16b830c89df15f407984ef07360a242e285a5026613e431188b48b07177c634857308520c4c12984068afb080442e839b01e60a242e285a5026615f431188a08afb0e6c2e185cd09b60d4c09181fb18ce31cc2148207074a15f431188368afb160c2be85f985ea320c26b8c4d17e515f65c7888b0ec20f7426a857c8b070dc41b582f5191a135c62640f389fa18d407985830bf2037461284f9146a199453246d38076068a2c1c63501e60a242c186d301ba309467a84f902f617a410d85a5044617bc11586d9156e0e4c3d446d9914e2de444846d389f21c3a2c1c58301ba309427c8a2b14b6199626183a50726086c325c22316e918d610080f30c6a1bcc06e8c25111a086c27e822311460e4c398463581e60a2431a8a8109fa0f543258393150d192e5ec817b19ea1b8a31ac63509fa192c1c982ad0dd9192e1ea8bd902f6192a0e9c1d301fd192e67a86e48c6b1bbc156c0dd027308ac10d40f382720ab4079820109fa01e427c861d8736299409185c309d615bc2918c0b01de18d451a460d83fa1d622ffc4d7014e0cf2079c139055a0e6c14485ff0c3a183455b817b073613ac29185c30a7e01e427c80f3028e076c0e588ce8c3b0e6c144841d0c1b01e41cd84fd09f2296c2e184eb0ade148c6058d0b0c6a28aa2ffc13904020ab6156885c89df13e445c42ad855a13ba2b3c473116913be27e84f907360a245558ab7006613ac2ef817b0aa6148c2c7821f019e13bc41e87bf114e089c0cc44ef8ace13bc113883289df0d4c09184ef194d159e0be839b03322a1a294cccb03d5143623988a0855b13e427e839b0512)))) (q (q (ReplayFast.packedGroup 6 0x6940aa897f056e0a2436c4339885213a215bc6e314161fc44ff8147056e0a2459d85bb13da170c2ec85df074616445848b490b1e245c1bb8b0105c212a425289e107ee13c42698339090a0d141e142b78fe21b8c50580dd184a33d44f0817b0436088c5bc85eb0a6a2bf214fc3451659091e26680dd184a33d41488385199611f425a8d5a82ab0adc256824104a6069437182890b060a7c24d872313260a240aa80790ec21dac123449b93ee204c39c89c10e56126a2c1c2b7095a0694133897f0dc62574144861d0b061b641c985df0a42180c6a9870d012e01e45ad46038726176458485c30ade180c1298c3d06260b8417180790e521d342678ccf0df51b661c987a48b0725741a983930b0601e4386461d8e961ed22d4c44909d10ade2568241034a16a431a82b70b76257414487a4856f06942568241056e16a614f8cfb19e90ade4fb825305120adc31a8a3d0db20b942e185d90ade2d246aa8310895b2afc0d286e3051216a44bf861d0e46264c25682478ec215542da85df0a42170c2b782470dbe01e460581230dfa03d406780970ffa00fc4d546df8dbe1d3438b81bd05a6123c235847117d21d1a256c76106a612b2391c76114161fc44d0872305a600fc67546c583fe1b1230dc3470c3518764bf86e3034a2afc2d4829104022d1c1c985550b6a177c29085d91612170c2b7874b0c3a2cac37d8c0b1536048c37e80f5019e00ec55c82c3145a1ff4168847116c306f42474a9b96561b7c3a381bd08e20a9c24646fb80f22e0c3a384711522359c1d286fb191a1ca230ec74d00f218723a5c39315361d2c2e185df0ade14846058a33012e2d6e06786fc968f282c506872316560e5c2ec85df140a2c24290847115220e944f08097019e1c8c37e8d671706323446e4abf8b521d9667a863519f516a637181a50eca16a2493c4d107011d9614484ff16561ed42dd85d916122d243b2891793da26dc50247b58b76282c55f8a4e8b770e4c1c589ec8b532cec14489f7147a1b6417285bb0b8628842b78921040229942678339068a0d8c18680770d7106960d28ced05de0e1406786e30402249c4bf87b50b51055638b81550e951ed6129870d072e1ed453d882714e2245c593c147166d2c6e28485950b6a2c0a493c6e3051225fc2d4825304c6264c0aa894c8b5306941778ced070a25fc17785a9064201bc06785df0a421bf43864761872e0e5438b44ad98d210a421783ff07ba26320d2c4ad04a61b8c100892716760a244bf8b1b164e06944ba838b0ec2170c25482e70b22289c3fe814707f12c9e53d882714e229440a3891707162cda256c201124e2cec4bf8b1b064225d40378289095a0694144838b0ec20b9c4b544ad8716209c53881470b86176429f8b49095a076a58dc28912ea0b841c58760924f249c14e4aeb8bb22a4e260847114ff0e9460749b787462a424d9c2ed0349249e6a48bce924312d420245bb85ce177c1d385ba923f1b8c27f490f872a0e2c4db481d81120c8a371c4f90dc51ed61cb85df0a421bf43da83970bbe148409186fd18e601bc03983a517ce2fd41b486a68dfb0e5c68546e38056353c42e45a9872e1c32015c4f9005514760a3891e89570e8c5d74229872a0e2c4d9421586d20c6a018c031019506961ae8d14805713f440e802b053903c6078838f07162712078ca41072a26ea075c53f017f12ac0ed402b834a207405f889d114e0e2c01480f100560654075889d07460e2c37b89271242048c18d832105860d14037803b078a147407a40f1834a02fc453881d113a0e8c1c5802905121b8c45a80f1042a0b843b04215914e22741d1838b0aaa17ac601883d143a29fa078c89d07460e2c59d828901e215542ec83450bd62d246018b0106ee20f444882e1190502fe11480bf042914a6044836e842b08a401481a5103a249c10a43818a52086210ac289042a08841c083d50b5215542e185d90bd62d2426487a9095a243c0a387c90de70e8c60145a989920e2c3d44381948e296c20e890507460df62628a9284431bcc37e4215851229fc10a86fd143a08841ea85a90b8617142ec8ab70b4a2d240bd83810432087c0a38223019e243c1be8aea8b530a2458d8253164e088c10c817b0bd216a42c88c23028e20341c58816964f2bac1c5875914c12c6e1448321058600ec07c821f043605ec11185e90b5e14e4575838b19de205a575c759149908865238a5b044229b250ec4d507d212da37ec2630e5e0c8416180f9043d1076523838b14b508a601481a5103a0a245508a1d083a00ac1148aa10bb22d2426487a9074632045db84a5019e24cc5ba441d924e2a842aa858b083a1bf4550831b064213243d48aeb15ff2d9c1614aeb868a0b445b0441d85122a8420e4aab874e0e8c5124aa1951a29041c8873c951b0e2c1cb8732943b069440e8b3b051234345238a5b0e8a0e2c1d181230aaa176463985eb16920d146018c81160224141708c83145507d6434838f1125069640e829d103a06940fa4761964632020fac1f5017e00a440e81f5040213f447c802b04522872159c2070ec107d6014881d03ea2a341594835912a227c41a83a309762a4e1138b74951b2c9c150824d0642022466e4a7f842a0ace12780d905662c14023826505850ace333800f04820b0c07c8320849f063410f4215964e0acc150824d049e) (q (ReplayFast.packedGroup 6 0x41221bc221086e080e17780dd04060e2221bc43709fd1b66169884e886f02cc110826310ca1b645a7881d126610da432c22104d2098436c82ed09ae1e3615288ec8db302cc1108263076227043a58b0110ca033c127821f0db231041b786230852124c223878d13ee159c57c486590ca24ce42e884910a92196433886505ce24ca580c86115730d344294933923e2c8c49949c19126221c43488a305ce0e9c592446d87ae11b422c46d38cd607e441e45298da60b0a22fc31b0a520c82110c29d04410ac606e876a8443088422f86030bf213e405986fb0562248632c834f10a50ac6110845f09f202cc2fc86fb10ba0ac442f474b874a0e8c44242b1923e213c42982b110a9117e27c874b1381088627f80b312420bb45a78221103a2ae41ff8429088e0bb464a831b068a27dc22f4ab985da0486190808d024127de48f8c68903b27dc45342218442207237dc893110e21a445181f5114a0a2c37d4a4d90e2226c42488b693ef082433149cf96f2223a499c86f1266219a4a6c10b01fd24ce5c58b1110c92486490836f0e55248604489210641247e1ca838b10cd23b6007879781b2093a3b9c80d17162002339c20103e607fc33942b185a60ac236cc0890206093c002805085630a2c15846c783fa1dca1ddc2a105810aae47686df11a217645a48b10816702cc14ec0dd0ed633b2101c26304820a6a059c29d05561b1c05986d90f2e353c1dd820312a225e4424c28b0e45080e48f8202877708041dd4797855602cc36c893313051b66134826107620bb4599835d063a021400782a587c612da059c29d05561b1c1d883250bf21b6415287970166080c5c18a528167247c0594797854a0a741008ab910910a9636c829d0d8e25c4152893313ed1b6615583b10bf20a74693820101662942363c263168a207416f42b187421e5c58042ab8d8e098c36c820105620eec4a689cf072a176458482ab074a130c52684f08557258c15589788d671acc5a78a1a97230b4c4bb49cf84c625124a6c3a3071617142ec87230b4a2c245a4828b139e098c4a743bb89f203c42ec8b0912f20e8c39185510516188c4e842b184021b1c13186d9121e0eec4ba8253074617645a4894d17220ac45a9803b023a04040678379094a2e5e1188b7497230b4c4c9494d84c62532101c945072a17645848203195e2936237897684070e9452683a5072a176458485c50a0e12ec1018b2b08de0b4c24784f3046601f2595c6b1169e286248fc3a3071612ec39185df16ea0a2c2c7891f0c3d29361ac867d169e258a4d0c3d708e6306c614491f869a0d644a18b4f0ced1b1e36382010db20a74424891f149a2cac2378b83074a130c27885eb0aaa03c44d0808d024210125c1cb2b08de2e442fc89a70fee0e545c14b47968e17125c8c0f1101a26ec5c1c5c505a62d1e2838b609657294448785f90bb2285c58483a515222cac5244a4d9372293c52983950bf2176450c8b09074a15445958a4a923f0a74160804702422f3a424c84909f2207452680f114a20f5c2398c350b8a088c2d2891e8d8f080436c829d01672ae41d1838b0b8a17642ef85a516122d242c78b4701661c8c2a8828b0d8e273e23784f109ee128c4e6c4a50446116458782af82f60aba363c9d71656273a059c38b0bbe163c2ec8b4916120e8c5c18a91139a0b4c5a983c3068a02cc18d83230966022436386c3171b10ec27449cd93aa2cac4e64b8394f617e45198b77971630c45bc4b5b8446086a5a3cb4505a20f0c1a2831b157f12d45e74ab987460e2c42484f9103a17645848ab90e46154414589d095730e2c2ec8b49074629dc2608b750446086c0678b8b146a2d3c6b9468b934e2d3c34546d98db225c24d9c1f311d9048625a83e307c2048419046d9957e098c4bf8933054a1b6423789b30b8a17642d28b09169208744e282ab168d26ce2378263071e03c455c82ab84c20bb44d982ab07ba0a0236cc2630db12afe4bf8933054a0a744e089f793ee11bc55f85c50bb216945848b49043a27142fc8b4793522c761d38ce6843b11bc1458b1d095a115c0bd8223095208740678b109617359c4684abf88de0e3c07885f9157326a41d389a9098613c42f785070fc206f4246842903e607fc468868d153713441b484e893ef270c533828b071e17e42ec8a23169204b24e0c2df16892686191832109ce2fea36cc9c305160e3c36c4933854a1b222fcc2ed06ba0c6a152c4f90bf20a9248fcc1708b117e614e891f1a5213e42fc828b040227123d4c2010f5117e627c820101e217e213fc27f0845247e131881d968a1ed624c8406853b0a743d2c1130ed7046410d47618446249a14ecced123e0a743a5c2631a920ffc273872b92420c6a391c38b0e451ca6214848c8e4717645a485c50b4a0e8c5db8c81019e12a4252845d16ea05ec4994717874a0d34585470d8b4a2c243ac8b79095a28ba37dc2e7074e30541bb46df91da0e3c468412d85ce04b236cc5d9169217142d28a3f0266297c1ee86d903e623f236cc4d5192a12dc51182e1025919c623784c309e518760f981ff0ce1180e1b4881c8b0707fc35b44ad88de115c25184f2853f10a414f449b84460102242c5c30b8a14fc29b81db034200ec63242b786c606962218b2c82ab25fc0d28155056e121406e8c250436088c08580ff045601bc6028d30890b) (ReplayFast.packedGroup 6 0x10ec2248445085203dc3ce85df0b0a1ca43cf843f0fba0a2c3f442b1856219123cac4c112d1191632286fb03ca139c22480b30436093c0048115103a00c608580308c8b03dc0f28445062610ec22484290166033c32283930bbe1614394c7290726245c3e84753837a33842464729872617642cf85df0b0a15542da8635122e292c3ca846f0e51191632285550b6a1e7c3f98753153206fc246479f8bb2167c2aa85b50c6a2a645038789837a1232322c38b03fa1e22189c3130c8a118e06e84628c8b07942228313087603dc05985650aaa17ac2fb86450f3b033c231472f800a002440e446381661cba189c1e5089203dc05985d50f3a0374231839f072610ec22285550bd60c4c601890b1522241a189c31307261cc417082f5080a354c1298c3c8f3b03dc05981e5088a112421d85d50726138c37d8645019e0c4c3ce821b044615542f5879f098a3574279479f91e6242c4db89068f3b087c12787311996002400681ef103a029c17f46458726177c2c283930a27245c4ba414185fa093c002881c81ef050407b81e512fe13e4289843888070c4c1278a8f0805144e0f28429089210ec54f85130aaa177c2ec85b50bd616142cf86450eca0e7c2a88a5f0f3a2044394c1b90919191654f8645091a06f43f0821d1005191651f89c314be0a2c09945138166079421d8a9f12ae10a42b28765073e0e643f089c3137e06f45b2855089db13e40f2414181ee10e40f280f7028213b427c85550b6a17ac189843b153e086c1118c29102223b452f44ed89f2204c53181bd087210a421d855514ba114e2da8471091905060f280f712fe05042298463073e13e410f821b087205ec111843b153e13dc2f5851108b20f5c4be4453871a2ecc21c414192fe079427c80f701661fac4fc81bd08de0504231839f055711bc21c8baf0e5105060f284f9016610e4224843b0282072423d8ac681ef037406781e5016603dc2b285550bbe17642f585850b3e25fc28982ab12e20b945888635137e270421d8bd4855726cc2ef85850aaa17ac17285e516220de41558b0b09da114a289c9e713360a2c10e813313f2188c4fa40f781ba079437d84f9176a2e8c3cf851301ee11bc06e85550bd616d437d8d670c8a1f0a476c1bd176d03de06e86fb09f21e7c28985df0b0a170c2b785550b6a033c2378bb105ca179414480f709a221941ff851b84a6347428d465188de19160de8865176d03de214844909ce123424582d105760afc12980f901ee340c18880cd00ee19140dc86508a2703742ef85850aaa17ac0678a3f05ca17941bc83a71446144c47e84c51ace114e2298cc28a27219406e85d90b3e1cc431a82f714be23b421d815b1882144a3cfc4f901ba1bec0678a3d1026298c1728865037a15542ef85b50b0a0de41d38a21099e2edc235847114ba07f40f9843b083e1e7c0ac88fa976f31742464bb597460e345d84bb3889207f43c84bb181ba25c25d7c5b50b66144458484f109ee128c60d4ba38166255a256c5b50b6614445848bc9183212b25cec3950726218a5c1c46f16db15542f584f083cb079405981b301ba1cbe397821e968b01bc07f476581ba1d941c34af58c6a081c10488970ec6198426a815903d62d64111874b16e527de10f8ccb16b1155e31a89b4800300042ab825a8c6b30d423983d7183515962b289f6836702cc57a87b503ca2ccc42b81b30bbe161442a89170a36033c1298634966702cc4284af583ca080457a4b3185ca2c3a57ac0b315ea03c44c18b3116661cbe1278005001a09b43974b3b80a2040a599c5df0b0a2c92598c5df0b0a087c592c0cf122e25e257ac9f113f6283442489a495e70b945884a8f800a003413649f793ee0e541c5899893ef266c1c789e693830f74167492f92820e544ab491785ca3112432c3e307c223b2363c6c70d11144e2698423083e2cec28946fb800e011c13383ba8d8f0d544c145f7922e282a0f2c0d503ca10e6200831387c6093a0f2c1e501aa086c1fe831288170e4c1c68a4082831be40a0878907161e2a1fec3af18490c4e27f8447087210a406a81e50df6094c059822307fa135c08a811902162ca419d80ff068a01bc3638d650d36102c18943fd844613fc223843903ca1bec1fe842901aa099c12980b3096e0b8417c821f103a332c5ac86c70f6a359434d830b081715ac2b98b090ba617dc633840a903b024c0e947b590ae32dc428478d99ba21840ff86888d8f08040f986c68c9307f432446578ce6195a37dc0d50c6b1cbc10f41e583ca0ac6158846289b307f43c344638c6a33da19ac33518cd10de1718c3c8407080c2318a8f12c10f1e1c6892e8407255c101898284430e2c4f84203869225920f2c1e5016613fc101826704be0882152c25f08350886476800907c60bfc25b862309b107960f280b30406099c12f88ed0012024c06a81d283cb0ec405984ff0052080c1b5825f04422cc412f80810836126422383fd057e12dc6818b6d01f20794065422184ce097c476800907c60bfc25b83e30802126422382bf1a06033406480f703cb079410d4203876213fc05980290f6a0aea059c221086e098413480b305da133c3c640b38442098c21b84f905b6080c134826101660ec437d885f0e961b641e3892115e60c5447682a5099a11ec57a846f10b90f1e48f80890aaa162c1e3811d1872))) (q (q (ReplayFast.packedGroup 6 0x249c47944898b8a14dc2cc81bd074a1d2c50b814708de068c6118033168e0f2601d825305120af2162c6030bd6051c1298595184505ce05c80cf09f205540b985bf058a1ffc405865517160e2c092834f15dd0b162df82c507260e2c32787f7101204941a784c307aa11bc1df84f10bd617c42ca85110b1e115c1e48489191e0fdc00b823a858b16fc162860d8f9e130c5c585850be2300c5bc84f1044611bc2adc9270f890b162df864f0fee2024092834f098611bc150c55b078905ce05c80cf02aa13e40b9838b05421ac40ff889a85430e2c0de82a10c1a285c350846f077e049426288e1124e088c27b82c5046d183615081bd0716130c30083bf871611bc27885ef0be6141c2a9848f077e08dc1118227124e23120b9c5550bb217ac5a481730872300c3068b8b161e23a4252860f8c96249a306c6b114321576092834f18e510e61d183a5143105ce2ec8b490aaa17ac1508c0302e62e2c58784a516ea13c4111846f124e239a0b9c5550bd605cc0928c73069e10e20b9c6a102e61aba150c2ff03fe1d2a0b9c4c308de13c205cc2a102aa13e405984ab01722064402881b0c1a1fea05cc0b302aa13e415081730956157405c860f0f3a1c345ba8227120102e627c84ab09a2249c10f82ab044605ec6658089038a07bc08180ff017200ec0b787ab071607f43c947ab96ea228c2618a288e1b12ac307879d0aaa2dd42f5822709e211bc481460f89861314472460d898611bc1c58b6c8abb222445688ab14ae11f62618b82854305cc0aa83b109f20a8423e84d1124e087c155822302f6332c044860306d207140f7810301fe094c27480b9007610a40b788dd0c1a323c476859307162c245bc87f688fb2d6c23e4485828e121223ec155076205cc15080b30e1a11f42ae81f30c1e239c1c58d4c8e1b05542df812701fe022415584b916ea1be61c986f88b7f0e8c2df447d88fa0a822aec3a3074a07cc470447d828e13e410f817b024e03fc080808900760aac0d0870d03e6133429c8c590ab90a8627c874b0542134449382ab0446180c1b488fb04a613a42148c8f0b262c244e7846f09ed0a865ad874b09f223ec15087ab0f7a219460142a191f6071423e82a090cb11bc31dc5eb0a2216b449944e381120c5e1b4831c85ff0e8c1d286a085431d2c150889b10ca273a150c46f037a2b8a0b9c21b049e087c09d84f905421cc412384cd038a088c665800502aa0ec418b802f12aa138c0b982fe89cb34ec499431789f20a84272824685ff07fc0f981fd0c750a860aa81d3049e003400482ff062e093c006815505be0a8415d495588f624843a588fb152e2be2499c3d508b1241e23e8d5a91f7226469f886587162dc2386c1470342236c62f415582aa037410f876b11e1055606e8155099e0bd4123cc2d049d055606e876b01ba2074177821b0446087c0bd82e101660e1c1448029048e042c07f810100de00ec0aa88650e1a23ec1a3896690cb03741c3828910ca0e4c55b48658bd216bc29c886519de1f32386c8fb07260c342b8870d0ad523ee3ac89fc82ab055442e48f181ba33ec1c348ef891e154c1df823691db2cd464748dd828e14240d088db8a721672451c1bd19d1219643f875910f905061778140903b03743b58bba90270e4c1c589ee8fd30e4c1c589e88b7716540a3855518be16ea3eec393071625523cfc393071621da3cec1f311dd1d960ff86be857b0b4415e472f8e5e093a276c4ed16611ca606e8c568df707cc46246f390a6051c3e74601913207fc35743c78c02170a02cc28b04aa32fc1e38571019e169402c821e8bef095421b459b8d4210e60ff88848557093c10f8009001a0bfc61741e584aa166a07bc0ff0202007c04940b3816603dc59940b38166037407b843903ca228c3db84f9114a1d941cf81bd055510e605980dd01ee079427c8439085210ec2fb464585122d7231ac2f7096d06ce0678916816702cc0d9451b897614365cb8c72888b25143e88977172218d2059c51b088a10ec21480f70166191445188790f6e2294286869b0ca306f4628464590a217de1c987ad10be310c3a9451b81ee02cc28d86fb09f217dc45188790f6e229434d85550b6a19422fbc0f70166214407b85f710a918d62378b468bef0e4c21c83a3019e2c8c598455796920de228dc51b0aad16060928c728aaf03dc427451b81ee02cc15185651266228c44985d916122d242cf821d09f22292276c5810ade32fa231c3a51521050606e8140887f27bc0de87e888072cec158c021020503de15880f701ba10e207bc2b1196613b421f82b101ee118c201451388de359a201c0b30806033c2b285d90b3e15542da85130aae2e4431a8a4b100e11bc5b045138bbe16142aa85eb0e460e8c48b828b0aa2267a231c4ed087e0ac407b8463016610e4067851b0a2617642cf81f30c6a23c228dc38b0aaa177c2f5858507160e8c48b85511532359c46d4463887e0ac407b81e50872033c37d80b308c6144c2ec859f0a36219426883ff0e62094c1708d1d1879146e31a89ea8a2702cc1c9895488c70e2c1d185df0b0a21941bc82e10e6110fe15880f703ca02cc21f84cd08c616ec2aa85eb0626183c28d840688c707941ee8bd50e6110fe27c8439019e02cc2dd85550bbe17ac2c285130bed0c4e4f686f311b90ac6158846301660ac42b2831303ca) (ReplayFast.packedGroup 6 0x7cc36f428d91fa07cc45242578f6e200c3e187f9071a0b940b985c284771a6c1c689b284531bc443c41d1808e04120a0c14105ea037426782468283037440e821f199605ec10d822309f207440a082fb096a12cc00981270ed6241c080838700760a242f485af0a7233bc3ac881083a3037400984f90436087c111817b110e2294261846f09c9073e2aa85eb16b62d520e5c145127d05ce0e584cb0b41057e1ae8bd282ab302427a40399266169c27b40138166055401c8013045225cc1d1815f109220642aa858b0b6a17ac0b984f914dd05ce1698a9107862c0c14f8a6882bf0e8c4e385550bb217ac5a4859f037605ec0af846f09f227220afcc1308b1004e01c8155002605cc0af81cf109213e41c585550bd60e8c60185d91692133c526890b0376332c5ac86c4839f073c27c89d2839f073c27c87e4839f0e2c27c84cf10e211dc0ff84290d2606ce1b184e882bf057c42481a1039d057e1c583a30aaa17ac60184f902bd06861c585d9169215542f58b7682bf26b40af88d482e70554009817309f20c4a0b9c013007205540d9839502e613e41df41738aaa17ac0b9837d0342249c1118b790b35066e145819a839f13e451941b389f226e20d0c66f0aba23820b9c4f90871004e01c8013071606841d1823b03661f8c1698b530aaa176409285eb1692194c6018b4f0f8a05cc3f841b3871613ac2ec8539169206cc0a38afd02f606ee1d1838b0432087c11180cf16ea129458741b387460e2c2aa85eb1522162c0de886f05a60f0c5f68345085206ca0d0c38b0746068411d87fd09862dd411182270ab506861d1838b037a08ec2aa85d90b1617ac5a48c031522068416983c317da0d1421481b3028e2c640bd81bb165a28b20ddcb8b126a2de20d9cb2d116106864d588d302bf1d845bc401382aa00e4009832502be0e5448f856503fe1a2a0afc97509061112009c1550072057c1ca8393121e247c4d387df07aa11bc0a384c3074a06f427885eb0bde165429a85110a0e308c0d184570026123a0afc15f0b7e1fdc23e880882bf15542f5815f08de226450b83a503e6192a0afc5550bd62d1c6b382d30c960e944d340b985a601f201cc155016613e405c803902be29141d1838b115a177c2aa85850bd6300c48181ff0d7e2d3c2ea81b31401057e01c80b30172133c0aa81bb06c62d3c3f481d1034220643f6846f02bd06861d18363099e073c4ff85550bb217ac5a48c03122e068448041d1900a290c0e7c46f037a15542da8339091906ee01c80b302aa0b1416b80b302aa00e405c87d501660b141c5846f0746133c0af80f305da0d742fc8bd3010a02346678baf06721d4a079c0f310f5057e1d18555055e17ac609403989f202e4151815502be0c4c1c585ad169e00e445b8a0b0bb207cc5a4890b02e7068448b4039969e0d8c1d1838b099e05cc01c85550bb217ac5a48c03122e1f1c0d0c0cf0ba900e61ea83a3071603a42ef855509d6171439182af0b0a17ac29c859900720a3422a89171806033c2ea883b0c16051c2428c23033a06840e881cf04ae06ec281804282e722040b987f28b5b13e40af899302aa13e405c815f062616b4180838b0bbe16142f945ad89f21f641d1838b099e13e42aa85c50bd616642a885ad05da0d742fc8bd3010a02341298c23199e051c45945ad910207fc34e4313899e0c944058a4f113607fc3588b2b06c6204c0b9415f8172057c1c583a3062616b42aa85d90bd62d246018a910f8a16ec3f88917019e175439745ad82be08ee1c585550bb217ac5a4859f04750c4e0af83a3071602e40aa855509d617642f585391692167c6018a9104760b5c5a78313122e033c2ea8839028e16b457e45d5899e27da189c4cf140a21fc1898b5902b2175216bc3a3071615542f58a910bb22d2405c85bb05ae17ce48b80cf0e5d16ee26782ed06ba17e45e98085011a333c4c642d785ae21fa11dc3a307aa11bc27b89cd09e1057e0aa87d10172133c0aa81bd04760d8c5a785bb072617142f985991132051c0f98cc711e629245ac815902bd16ee43b89ed08de13a4214848d0b7616d211dc0b902aa08ec1c986010be711bc01982bd028e215211dc601099e08ec176835d0bf22f4c042808d04a6333c27484290be61d4a11dc69503fe21da009c01304750abe1d1838b0aaa17642f58b490b3e13dc48b845904460aba2f9c5b7191d0af614481bd09d614e40d1803b15fa17142cc8c2308aa094c15e8b468913133c176824682e70ce423b40b98172033c27c8155016605cc2558489148a28a42618b8b0b0a17c460184f50ec2240a244c17302aa13e405c80cf09120e2c05984ab0be6289c444846f0e1a155449385eb0c9d17ce1c58b231715122605984ab100a290c5098895037a11bc261870d09e2249c2f585f3175e088c4778554858b1ab40ff889482e702e406784f902aa05cc1628439077e0e2c591838b1716245c58789e305c2138a1dfc4391016226c5278a19028e0f5426181f311ea249c1118b7516f2204c2f586030b2a094c1fc42c5858a16fc30687d0858b0b141c583a30aaa17642f58b491716245c58782e1094a138c278846f13c10b160de8489072619544ba83bf0986131444289d9058a192a32ac3a512c512262aa85eb0912300c325c64b142e238423789270c9f088c27b464b89862de4278822308de)) (q (ReplayFast.packedGroup 6 0xf61c98029016600f43f489dd01ba207425d83a50436087c17084b30446332c27a85ed0af20cb404c81ee883b00ac01480b3040210741a68888883b22241d2851a879300ac01480b3079100f601e834d13b90f261008a80805700a400980b300560df414e8a47083a0e8c42485550b8a11744e585eb0b4a28ac4d08c0305da29b422a890480530f240144485896a0bc413f448387ce3332014c0130052260a23bc46f037a0aac278445d85ce177c3d38585044630ac1bc43c984020f2222ac667088b102450e800e879300a442b42bd84ba0c82145c57b065907c6037828a805307c4014413988de0af2014c13900520d6400983c916022d3c32c43c98052004c3da402980520e2c09c83c78746146a1b9c4df08ed0c4e2e585c90a222c242f48b57051231d2014c139040200a20f8c201027100a6014829d10a9068663c85c8805300a409c82ad11321e7c5d58af4805304e40d08139051a004c06e876b070e00a427f41a1853a0a3209cc02b03420bb40f8838b0626135c12385df0b0a04e40dd4313805606845a780130ce61b4a0d0c1f107160dcc01580130342170c2ec8b49074606ec0bd8313019e1dcc587814705c212a449c43138aaa17ac10d82230f4e13d440084a709090a2e12983228343068444841f18056004c0f8828b064a0bb426b824701ba22740ff86b28517004c14580dd12f10a2e01580130436087c14e822302f622744068a5114362de40a383d5074a130c2f58b750b2a14d428880f1184633bc22e825300760a2416041f1802607c401580130ed633b414541f181ba0a2a0e7cccb03e104e610b8380805702cc009802b14b6280c53883930bbe15542ec85850bd6167c4d08a6d039e291c1d189171806033c09c8904839f037410d822316f228ac17a84d3048d00ae009898306260e4c009802b039e20341d185550bb217ac5a48c03122e1f240678138839f004c189802b072617645a48b2500260c4c01581ce877f0f1c0a3889c839f086c115821f02f6086c1c984eb0a720a2c08583a30202073c01d8cef107900ae0098313072615542f580dd0e5e086c10f8223199600ac45c81f316f2243451a837f89ae2d62015c0dd00261dac1c3802b09fd0ce61c983a3122e2dfc5aa4313802627ec441833913e20e2c2ef81f3062606842c288df13ca07fc26b869f0376029c665821703e10ce6009888301ba07cc09c88de86271fd450685550bb211dc0f985eb0b3e10a446f821f049e26840bd8ccb0276282449984d516f90b5e100889e858b080443d417d840205f215ec433032d0a361008d5e8517132444e41978aaa176405285b50b3e12340cb893284af07ec2a4882e84532ab4499421d819e2d120cdc2010f6103e612a894e8027004c05980f912f5050663885b281f3004c07c897e825b11c466a40f981f204b40a080130336087440187e105160e3c019846f045108761ae82ed063a023404285f904a62d3c10e81f5028e308c30e81ff0b261e8c584859f13421ada10ec5f904a617642e284f916122d242cf85991846051c4498869043a22920cdc5650bb22c245a4859f0336200c3f0821d045313e440a419b8aca17142cc89570452066c4a342299126121c4d840f980261f4c00980f909f2260207cc4f9025a133c0a083d5002608a4176835d0bf2199c18e8253010a122407c8ccf153e13a42148c8f0b2616542cf85b508ae122c14482d1057d08a616b84cf045206f4146838d08de21e40a3825705561e2c1c08223185213dc4fa839f057a0ce2146c28d028e215a114c2c5071a08a2162c5d916120b1414642d7899e224c0a381bd08de0efc15582570f220e041118c2909ee28ec1cf8313057b0d8c0538b130bfd0a7e15e8032851b0af4237803284af10d40df8cd318bd08ee1ea82e30a02164c29d8c230612076a0b9c4c305ce0e9c60f84f4825b05040098173025a249c111823b03ea159412b838f0fc226a40a384c3074e13d42f585951846094c30181ff0d19095e0a0801312e108ee4b887a712c904b6009814102e608ec1df829f0bb207cc5a488d111c60a2c096423b912620cc44381f5044e1e9a0b9c013028213e411d8173124e088c146825710ae1f4c0a382d71446130c1d384f50bd6165461182530c0607fc35d42d7828e06f423782ab09ee0dd41d382d70b550df60048796851b13e42ec85c504ae2c242cc828d0f4e1fe40a38c2305af094c301837c851b221c33888a484af224c4018a3f05ae051c0de846f055505ce27c83d504ae1edc40187f9102a1f0c23782e71ace05cc2f64257851a06f41df846f04ae051c1558d67163a238a155c3d50bd617bc2ca85350a22141c61181a308ae0f2424742579066359c2f7850703f21234331842908560da459688a0847705041ea823b0026200c3f587f9074e095c1c684c30c1d08ee009814109f208ec26889270556088c067845512e20e344ed887913f211141d38147037a11bc2f58baf0b2a14d42bf848f1846068c1e4837e88ab177c2ec858516120b5c22282e50bca0de41d388871446051c15e444593b619c44fc42d7942219c451f423b89f208a4146823b0bbe17642c28b090b3e0efc22280cf05ad1116155821f099a05ec54f8932877f26cc449437d83fe1a8a19cc69703fe21e2189c89303fe1aaa16bc5e5057a0b160a3851310650abe1b684e8853f) (ReplayFast.packedGroup 6 0xe544d2458587260e644e2456982f62f122b2c225042115761cf80968ab70f8412f83fe82fb036c0be455785ea324a2a4c241001d093612682988a7707bc08a81ea86fb130c1be453587be10121b9c43f06e514ce06980ff021201b228dc29105750ebe1d780d70709144e112891a8237021406c81d281ab035411581270146046a197c32f096d136621f84d910c112be10084ae88ef11dc0074503909a05fc45c44ed86a61f32272c82710461f2c3df88170fea0f5c26081cd0df216f21acc4e50cf20d644ab44e586ae0d4c33f44df89e213dc260822512750ace10082b289a70e9450d44cd8d8e2582264c93d08e624ea244c0d7024e03fa23bc4d715111176545885084672b84573823315791156582800f010a0c72228c2010f6910fe10382010eb50bde05385ff06760bdc140441d874613b21e7c04b057d0dc61b88bdf06d5084e1128b9f04250f3610084508793089410742ff85fe1aac1d386a2877f1d2c42b437586ea08bc11a8ab286eb2b741188ab086e70dd464e86488697089c11288bc856b035c1c440ab81562f72156c3a312f10aae1128d2c848f0e3c3d3417d85fa0e1209ccb91128900a600984fd00521da4014841d132900a60be82ad005204e410cc2010f5900a6014841d0fb504e609c819b8402217a014c02902fa091c0cd841d132d066e0be82ad037a107410c8861028e11bc4b782ab163904e6100813910a903b627d87da805305f401484d704560e02015c4fb12c100a60be82ad005210741a5879b04020f32014c02902fa0ab401580ed03360d2410087b281db03b41a482b5071a0dcc09c888e856b0d24100888481db03b409c829c805705f4156802b083a08643fa845d100100ae0be841d056a0ab410c838d005504e60de846f02720f243a042b5941e0ad40de845504310d2e5068a5108ba28d215ac883141e27940a384c3074e11da0c0c9610d120d2c4b7417d802613f4014848902fa004c1a283bf087d05f6244817d091200a40c083450026132409582b511fe0f3c09c838d0df621521e7c85f099a25da15ac01301ba040415a83ce8993132423a44cd871a0dca265c20110e9132626d83570cad12b630c895c89131074430845183e6233a015c02b12dd0f3e06e80130ed604a609483ce879b223422e8898856b0f3415a8cf6877f022409583bf021e03fa21fc4db0412195a123c2ed09ae035412343fd89660c6a014c02900260ff4044812b01aa03fa219c15702e10ff620e878c877f0224063437d898228c21bacc9d0cd50c4e11f828283730b941718a18830307ec1008838816708044154029816600a2076c20110ed02ce27e8012805300a405980ed053a080444d84bb071a15d45ca40ed816600a407681810866080444c838d18d106062198d5901ef08bc09d40ed8f36066c0c08138816700a406e821b043e02cc111817b199600ec0e280ed01ee172c1898535116e33bc41240f78976319c6008429040205c43b640ed802600a406e81b90436088c10f80b31996071426d837d0866319c5b185c908d62c245ab839f19ee23c415a812901ee0f3c07f80c102de2e3c22880ed19c10a76100888083cb27bc1c789a2830310cc63385d10a0e172c28883d50dfe11bc246845706ea10fa09dc46f1842319a02cc25512a100a60098029027610740dc81e500b2294417281b90332060202cc1e5027600a420e80130372066400981b9053a01644a8429d901a0efc4dd41e5883a25820dcc3a9184904ee014841d0275065e2ca8aa48277265400984fd0fb6258409d838d05ca265c237819682770ff44bc40b386fa004c1278101020600142fa403983722b0a014c29d083a122401c8199016600a409d8059030104ee22e89ae8073004c27e8489007228d44ea82e30732060201cc0dd043e332c0bd824f0276003410d8223091223c41cf829b07120b84259803908d611cc2378a7913ae107c1cc842903c912264f28489033200ac4f84489941a2794261801301ba086c10f822302f6139423784fd141d0a7620e829c890f155c2ec43f389860a2c278429d853a283451a845d07e6294222ec38d00550fce06e821b0456351445c429d802613f414e429f91b6068a14ec45d090e08641c68029053a00ac51b429d871a11bc14f84c305390a7e0cb88008433203450d8a53037a130c237889d028e0aac2798223043205ec5f58932832f0a7c61e83f3032d121e00980dd0436087c111817b075608ac67b82890bd216942f7848709e611bc4cb448789861314475445d93ca1fd450784c3037a11544f883a708ee051c44144558026037410f817b075604a467b8101051200ec2f48533033d107627d8012879311bc5d7837509590a761d3829d09e2033c31d429d89860e9c1738c1f09e1073e1138b711a5906ee2f584f2833306641c6838f134906664f8839913750606506819913a902ce50d85f7137500a617282e713c9004e01480b3002625ea015c3a708b9004e0598029005622ac0098a6a807b15540c0402b805600a4059803d03760e2c0e7829d169e082435641cf805202cc1fe87e8837700f40158029016606ec14e8b4f0ad210720ddc03d005600a405983fd0792135c20e835306b227a434c85df09760e8c053858516ea06ec11181ce883b08041e388948793080441a403d805600a405983c9083a00f414e820114ad))))) (q (q (q (ReplayFast.packedGroup 6 0xafe1b0833a84e309ac1388021057d1f063e08a7908e629ea3e0c46f08e229da325c03f073a2c540d144818c462e6424045b787a62a443258258832f11bc0cb8c8e8a9711fc232448b8282122a1abc4710b6d0d462a5835106ae254a2a5c679069219ea18cc3190a951b560a784cc816f02dc3e081f30f5919362388d2d0c96103a286c1890279024e0118319167a024a22dc1cd03b502de3d680b70c99093e06e824e816f116c3d6806f09f61f4c05b84f90fb2143404486d5072e1f9427d87d308861f5c0b185d9098211c453f87ce8a1b13e43ec84fb0fa61f341dc83930a1a0b8461f445b89a201bc3f184fb09d21f4c1a2836906c61f343e7839308b519360ff864c8fcb07f43a8450d8f9a0ee41c98c3f094a0b8c3e7850d073e17fa05bc4fb0fa61344037836906c602dc3e687cf194a07b23f1c64d03fe1eb23f0ccc503dd13b61cf8cd0877310a427687cd0fc2110c1dc87d68fc31d440fe87ac8a7b088c5e644ed89da1f6a1dcc4710726155462a85eb07722a4205fc1470b2a14f405f83f68fab0f442518c6b08cd1f461128b7881f303e44af470196ca13da298c53101cd152e011870104e1007e080801f01fd11660bf846c80cf019c6b8420f88b2152c10747c9803e013a150c3a30541062e006818a853f0a7c1fb47c785a6122a3e2c2ed05e2182a367c0a30d9d01de132832080eb002c003808e80e701cc03a80770de901ce392807311011f0e50a83a514751efe21c8a3e8f7b12cc0f645b788560f4c2db47b5978e091423247b385da0d923d5c35f17a51b1e36381a708d631ea3d4c08118211e8e0c384688f3b0a54234473d8e7a0e6c1cb89fa8817003c58282bc8443102c11089fa809b013416046bd896207aa2f3c5e7184e335c4cb41e180421522034c06903c2086a266c1b702e1125e24b82de86b30d64266433387820ee4557432f915207fc35e427b86660cba11cc23904f51d9e10087668f37008c04a466388f2198a3cac4c30f2902e61ca80b88f2f00fc03c80f4861b0b8c1a4830c8f270f7462e437389b60dca3c5c4d109d11dce0ac81c3088205c23b5c26319762f3a3b0c39d0aa91d6617d85ba8ea7261c647473d8e4e0e4c39e471f872e0e4c38f474b85860afc129828917e11cbe13484048e47013c0d5470d885e3142213c427171e119237fc16b01891bee12a8c8e8df30d5c32c46f196d60fd215cc2b90bc51b7e1e98c4e8da7080442946c787ca119a22bc1b708ad1b160bf8c5f11b62bf235fc2ef0b7514c60898382800b0014298436584c60c6a126c2f50499039617780e506c91aee176833f89ae029c19f428b85c6130c5bc83a5068e0a2a359c3670645006600c80508d630bb45de46af98c60d6c356c02306351aae05380c88d4711bc22c406580ca019c1c246a1885611c42608b3e8d3f0a441284699896607aa34bc15902e11a561cd8554848b0914137469385120e0a346c47d132d1a2e001800b04dd18ce39b81250c6510ee1ee843b0801006e00d8b388d13006c049462d824a048c31644118822101231dc3dd0c7519ce05380ca8ce30e5c639466f972a128c01a45b7891616dc1fa466b8b6e1d02331c3e5083d194e111814f03d5192e2d185ee8c7710f420045ad9a5a2dbc66344578b4a16b213ccab508ad08f6166823d04f1017e02f82eb0659183e1ca8cf080c3018402f830c8423073410845e5896207ba2e7c1cd0a0116b6499817b034d161e2b685628acf13042c3450f80960b02013c0270a1d13961e18c0709e910761c785c2878f008c136434b86ce0c7219cc123072e0f1207ec021004603f2050c4d90b9e028412bc04b06f5028627e80a0845b02a4140833e81431e342e784d9088e02841318936814313642e7864b088e235c11683ff096a0f8412b84d9088e08b41ff83e1096a179446b85cf0c96003c040866301a60282116c4d90b9e192c22388d704be194c25a822d04af003c04080db013b0274036422d8ca612d42e7825f04a6179426c844711ae18ec0c8841b0102198c11680a180da027c050836b078d08b625880690caa033c1ee822d04ae13941a583390902107219cc5ad0ace2994486833914a1107656b8a9d15920a360ec850284af095c307841d0519198e04084b504060284069806c8caf027c0f74655822207b2329c4d90c9f111c20043c7876208b41e384d306962b921e3c2570c1e0e4c1e3828c8acf11cc2b381f31211192e13388f68bcb1e3400985cf09b2111c1ef83ff11ae097c13385ab001e020406c894c8b9f136422388d70bca070c4228407080206b425883e107be00842e7811b19bd182e26a815904fd179626c85e50c1507d648f81f48bcb111c2fb88d70c92003c04285e48c930f8413083fe86830d04082463b89b218d62238b988c3b0734697460b89b2111c305860c8c3308fc1ff460f8f522a1a306c40708020f8413646018c022dca059c1fb0165182e26c88f7004600842ea46018402089441f45f784d223da2fac4010be712c40f645e982ae04f22f2c051170e2cea1bec4bb06f905de06081768bab2e1c08145bb8706044c1c445b3925e0e4c1cc89468b5f1354211411b8236003a24fc49f057d134e55584d3148116b65048473141916ae00780d90435169e26b86348b4302042b04569819e15a22cdc0dd020113963fa880d05ca13922c2c58513f6) (q (ReplayFast.packedGroup 6 0xafa22fc2f9023d10be1ca8b710cc902663f1845e80bf080404c842f00be066a099c5510ce204ca1c1c2fd070510be217885a8d6f10a45cc4693847e145a20dcb05083519c61cf86928c670e644dc4619816a191204cc79301310826100820880bf13f402f441b8eb20d2a104c2090cb908b6051822b03d1017e02f8cdc823f135c11640658c66047c09186b680bf10a404c843f11ae017c32485f7160a1d64007809f00da06ec1a280648377041c0634065813222f426d80a100be058c10086e510ae214c09183a50ce1017e04c84db117a10a45ea841b00ca080c02f4065814e0cfc47586190501017e04c88bd00ca136c05084bb015a0774100885110ae06ec02f88528837136c04c88bd00ca028426d836b0377029c25d809908520804372884f10b610041ef85f310ba088c239876103750dc618a84b682cf059c20042a78852101c20082a584d22eb2032c06519b9059e25888f282170a94203406581320a9c133825f0852106c46b800f013e136c1b888ef06d6100425885f30cae032c0b38065017b042c063406591de02f408c806509b6080c1b587f7157608d456f40cb8216032a20dc099054e097c45e84290802106c25a84b111e123ce0f788d702b923c604f87e091df10a42d4c64904c616a41ff87b387c61d621b8c09906e20d7c3d94371813222f4053842906e223ac1ff825f04ce235c140851691d70f844014371813222f426d8429054e097c13388d7001e2f3417c828102320dc2153c2a7013122f63118098914708943d34825840221f22c3c38b072627aa2bbc079187d026604c886e885b08044454099813210b4442455f924a28e21d7c39913e50cb617a83ae8397072c3b1430d80420412167c2ef096d08e658282ce8137161c2f5405f87260e942ec85df161215dc2b98665061a0b8c2b1805f06560cb404d855f04711f960c181a68ddb1bb438dc31d063609743ac46ed85e22c143ac826506450f9e1f484b507ce1d6418e46ad9146086a04cc099087d10763b0841d0e3509d635782748b8f1ab418e409981320aa466e427584de171a04cc27509fa3374100809902b210a4020822310a21f14429885709aa195c1d2834d16f217c42c783390dca2dcc4588a1d0af7022445e40998402056421488570132214a2bac39b0dd90a2e09587e484eb08042ba886e81330b8c1d2834d09aa09d435e81ef044602641454275897613542d7841f04ea11ac195857b195d036e06d882491d3088c65a48e7872a0e4c4ce48e584022222471c2010ddd238638f839b0e691c1e4a5825512b51c16428838d10a90ea644a83a90e0d18de38286371281237e1ad85c6875322541cb8956867b0ea419e47f78fee0e8c1d389648e53040c39448db88de115a46ac12b01fe043c0634191985e0642469c20503fa1962446c88d0eb6081432c48d183fa2162467c39512a12316467875a8e530c7419182f104de23140108b868cdb0a543944491892232aa0fcc1f903e607fc33641f9905607e432c48cf828e1d42462c02304dd22f6333840a91731f5c0a3885a916f20c45d248b190ae0e54427402f805e05d2457c1c7034d1f1625a87c4915b04444a648ab83fe215a454c2550ced228e08781ec9133175c5cd470587360e64382489587360e4c384489383fe2142446c1ff03fa18f21fbc5370b322bf41fb817b07a2119a22bc50708ae1232442c20110b5220e0fe885490ff0804427487b82322f0a138c271168101664b0805913150906120826e90df080442c48658bae12da424c1ff10b920f612e831a8207012c608810702050f661d48c8a80030f6400042b187a610ac1fa402380460ac209cc3a3027116a61318cbc899f0d8c26785a89077030c5af83228ab30d8c596424d849a2e3a28bccb108ed096e28b855904b5169e582832088ef169c23b4839896e0bf617e82fb001d20de3cd84048b8308942e04835960e299c51b8347141d20ce52c83a514511d963b288ac905f0804450418587da061423341a9830e06a2413ca9f14c5209617e806c8cd30fac1f687588c6f0e741cc8706867b0bd419e4505923a0e6c1cc8718851f01cc31b80790cd108f61478505047917a60c283ed0bd10d9655f8364903706141f6813c8687196442b835510a101ae073810f00d6002c14083428c5f07fc317481985da1eac1af86bb0eb2204e11f831a9017003c1f68c9481570a0405548098016001c04a4805896a02a40364803850232c23ffcb3d0f3515965c285648ffb08942ec8b750a8a129c2b2476d92620e5c38146ed87261bb237bc20110d518e631c883704121bda323c7fd0c8e07fc3b647fd83fa0814334473994c2154453246b987be1124200454d8a9a1ce408f86b8866334d445640978662043c04b46c18d821fee1008d4080b7016c42c47f9819e2f2a108c22504211b0636081ff115d1d66041808b001d16de21585b68ccb130c33242cd85221d62014c3f100510a3e166828e803702d400d46bb86be1aea357c2ed0d5d137e26b8ca086a332bc26f418186a206023fbc963074a25c2322c4b303dd1536092854c89cb0e542aa4377878619141bb4491836e0b4424843db874a1392000c3d307b600023fac47109151fc617784e28fdb133c27447e5811203320d0c1a109c11f8e1b38b4c890f0e4406884868f9f2e3c15d45b9845e16e2077c39901dd) (ReplayFast.packedGroup 6 0xd840538673018e007434983c688231fe40c042dd972a080443441e5830202843644129926a210c0f240fd824e03f206cc12b06ce04a45a8406d81b2020404f8b0d00d904a616e81130251007e1f183e10c02007c040800e861b021c1864217880a0f8c5d680450f85007e022801f035606b410b84108c0303fc08280d9008a2eb210ec2010439060666e84db0d7a13fc35e86010166060408f87610f561a5e20c85d91612080442e885f0d2e08bc5ff46018d7a14d41ef8875030214d41308269083602cc5cc84db0d7a113c0ab83df0f7a0bbc1c281e9021e33441cf86010f5708043d546bd830202cc3b086bd09fa00dc48f8450806f080401b491f8402247a36dc2010db51ece25b87b3063924ee06782108fff2fdc5f1875906dd1af61af86bc823f058c08f47af8f5e21c4142886c8f7b055c28644dd923a31a2228c419172906060c08cdc883312fc25e842c83031d840c0871d07b331a41b9c4db08a106061b98223030202cc3b084fd1282135c05383d9083218dc38884dd1891106625d841886e702cc3b084db06e625042ab871d08a231a231bc2010abd155e499840486e702cc3b083730e3a250405387bd126e0d14634437381661d844a080a706c21ef449b4359814e0d84064418186e606043b084db0e3a0d646344373830214d412983df01661d8454783730c6a155c26d863686e705741bf84db0e3a0dca31bc2030c6d0dce101893a83031d8426d87ff03021ffc1b98635016614d41ef85568fff14d43ff8b9901661d8449f894106fe0d840b586aa8303060431b45578aae21d24a0c91d0c6f12ec31b8b94927f136c5cc84fd089d24ee25782b31ac2158a090c4b5024124e625a87e08d7b0bb435d82810d5f098418d469788de314207ac1d901e9059e22781668823101420384110d790d6e21e869680eb0bb45e985c700e9047e63186af05da0d6c03ac075023e023a396c0c10e5924de594833e926b07945d0876e9267029c1b08796925f12ec6244927822e334210ec89b10e2220442e8af3043a316a492cd5917421d1a48fcab910ad247610083488eab06f43aa491788e2210c61448af987622ba487c10f171124360ad8839814613ba0d0c4bf03411cce5d68838863f0d7c18f442787ca109a38cc4570b890e3e4868733071e1c62486c39d072226ea175c2eb1685242e12a86de92131d341cb8a6483bf061c0ef49078dc20e5c40b43518bb22c241a842fd85fa0a4415a457d822215f23a4c749073a274214dc29b0b7524163ca8b6c92071f4451a45cd896a0fac636441d87f2308c1e98a7688332e5427084190b96173420e4901822207a2329c2231891062e2eb818b001d0e1608881190709159e2d686530acd23fe0e2816e8edf1dbc1c68399136923f61e9840e91f70a44026428588e21e22125cbf3174a0a0412582848a5f0c6c2e3852e831b06340ef48f587323122479c2950a95121618e8bd309661212454c67911521a02361cc8f08421b0a17dc0dd05f60a5c1c4434180320d02478c8ed14ed123e11a848e91bf0ef41c98827153e237a1deca99077920c61c98958860b17141398c3d0b320c12234c3eb0317062c234472d8032030c08247278e5a27c41c887268c570e4c31546bf90621afa475c3971361239e166800e91bf11c452e4877852e16ea3fac4c10fe911a6149846884eb0d6c46f823f04e921d6651854a90c7063c09e47df932e254416989828f7f1a1c33b82d30cfd1c465518d5c84a30a1412844ad895a265221cc4390e211cde465842b11911cb61cd838d0e651c4651183a70f7d121e4b5895d068e25fa19ec4d706c2029c19e41e5890e0792375c8f1136a0e2c4df46e7872a0e3c1ce872c883b107439b87108db71b9c1ce88628daf1b5c1ce838f0db51b5e36b83910fbd1ba643a86eb071a1ba243ac39b072221da248c08909211c561c8838f0e29219e6888194908708bc246476b8a22116239ac76b179e020c0458bac869b12fc1a68b948a370b8c39a44998932146a420c253051d1fe626d80a08fd3028427f47a58f4a1fa41c68a388693214c1a488508dfb1ec41c987b68dcf1b9c1c786ea86730ce43fc86fc86a70d4c43a834d10f11f96420839310851c963ac81838306077a34ec1c30fc912460958105008a30443f1836707433244191437787420dda212c425080d0f3e6558549079d10365f18762851f12445f74073851e01cc34e423d847a1032389c7250e251e5e1ee88ea85170d9c14542bd85e20af21bbc38b06ed1cd61c98ba685430e2c1504631873a1e5a164c2c90c62049439a48638722219a3e1c1930355011e02380248f4b1fa44f9473b8d6a0e5c318463391420e4c43e4487871a18ca173c2e7074e121a39bc39113311c86390839307361cda390c9f5072e1c82392c38b0e29157e2af86e907321b9a2afc39b073a218a1a9c3530692221a255c4ab0e4a0e5c4fc44ab87260e6c39d43878956157a10dc04506f5038e07187a5070d037e06f821a882b1f0c1d18414875f239c1d789bc91c30c8c61c85d490d32e7443c839910d11c7e38f88e113e516ae06c894d0b5523c61c78395147523be2f181ac917b2fbc0d680450c191eae427839d0dc91e4e1af82ed107a1d643d5409d81be02722bbc39b0aed1d8602f80b28ce3120c20f4575803204122a8c5750dd20e5c43c42bf814e))) (q (q (ReplayFast.packedGroup 6 0x3bc5a7821c81df10fc07084d70d9e0cdc07080370d92070c053817902e2069c0168157026e03bc230847681df06146648bdb001e0be4055c1190155038621f81270302070c5f780e106a6017c63380ef0b95060609380e106a6106402f84e10b96174428382dd0096146c147818110822f920c0c5d10a0e172c2ca82010b21049e07083d906a6017c63440e18832017c07080890d92070c10d891f09c2172c2ca81270ed2173464781570301049e070808903c2049c60841e181c21b2404484890436017c20c891f09c2172458485d10b46070c19b83f102e206b40a781570b4e1a2c0f087b508d623f420a84f081c30cdc02f891f0d92070c63385cb0b2a03843b48c8f04a605e432a82338aaa080447c40e1806e08cc1778bd1052a093407085308467017c01b86c903860cdc1d8863702f205c40ab8601160a078c38d80c304020efc1194637805a18da24cc20110d900c60518030866f10fc19b84fd07e2136c22584990d2f0aa43c6433789b61e3424c84d70d9e1ac424c86970d92070c0d38137035a01240ab833709b62f3423b8119096a0fac67f873e8d630dfc24c43378932136c3c686bb0d62058c20b83368d2f1a5c10ec05f06e6087234bc0370932136c5a7878c8933136c24c878c85fb0bf400744998d2e126412b83f109b61a5c24c804b089605642bec0a30afa07a2081c08902051a5e24c805f07e21a5c248891d18ce172c02f80ef923a21fc07784748d7b0804427839910a11a5e26d8697088213fa277c0bb09dd1a6e04480a3115a07a234bc4db07e2112c27e869705bb106402f82dc8d2f12641f884db0896086c0e184fd011209042e68157034e064c582881d076203522e6c91f0112106402f87690ea6094c0b78099064602ec32242418b9a124c0c284650482169a24cc4db0f1a126434b815900be247463385cb014607a43228385095e1552065c0a3019607a234bc4db07e2112c27e84990832017c48e869387b22e5224cc4990c73028c2ffc15909dd126626d83f1089613f401b83f109b6112c20c805f123e08042ff816b02ae18e442e8753172a094c47c84990ffd17fe02f81c302de00b42ff885d0ea62e5412988f90cab2fdc0608be28527055c0b582ef059a239c3ac809f052518e60f386378092022c132802483cf2c1430084b103ce094400787590527158408380c484a3097414982508c032c14300809f010619542b04601960a21922ffc81b160a1c6c06080bb057a07a400785ab8222158228dc201114a223c28d8880851f10641a984e10b9617442ca8507040218cc2c884210726094c14788a485bb0d4c16e451988e214622c8c88110fa210421045198e1a08bc49744af84021ba21ecc2010aa10d4e1008352869312cc258831b027a094c0bd82288677055c29d42b5852a0bbc15a4271852a09c217dc2fb08d107462eb847f03a10afe34d879f10f103ae2e180eb0069074666484670312003a043c08703a1038e14a80e2817b02f463b42818dea0e6c4404275809206b2126c2950f462e4c25a887a848f0e942c640378402007c01b88588413055c1bf411f8f921f0a01bc03710fd02f60ea8034806f02f401b80bd0166017c08f891f18d1047e66e80bd0166017c1ec86b1073e14f45b940bd8f5610fc059805f18d20d1410480bd003e337408f804104ea088c5b9839f116e0804429824710a9047e02f811f09fa1a5a104c0b3017a18dc02f85c30b2208241268c690b5613745e68223125e13f4388424d89b612bc37d85e08413082437d8768817b1eac21f80b3049a02f466e82810402017c634834510b61b7c129831b064612d417887bd0eb10a0600f84d502b2010413a82230a310936059863704020a0402f8c69068a0d240538bcd044624bc5b9846b073e17fc15f8b2f049a119205ec01f09b602f419d86db073a155c31c433b887e02cc10080bd003e337419d84d502b209d441f82250a331434497433b817a33740598201003e017c63483450d7e058c41f88550dca0b9c429427584ea1aea05ec0b30c6e10fc10080bd0503017c28c40bd80be31a41a285ab09ba029c5e680bd10120464140833a817b029c05e8bcc8b5705641bf891c8abf051c01a455786ce1afa286c46b084d0d261a4850c8a3331a437c88508a1b157c6344095805a0252240c3ed0a19117e177887688231b9c38943db8016117a04ccb4f01310f1e1c5871487570bc441e4383801216aa04cc4e301310d6e28c883a842f130c1ed41e5888e12020c0c2530b4d007e00f863b087d04a6059801f087e036631181c506b5007e00f8cdc810304a45ca401f8822007c0c08b4f0102036448f40818822007c0c08b4f0ec203640404129840207d2040c451040222c200fccdd003e04a4059891d0aae0dca00fccdd0252060405984db03ca028427f8425080a12c420385350256007c10b8081013e1bfc32b401f8256007c20241e58ec2079410ec4bb05b9079620881290166155c3b0841909c217442838c6903ca0e6423a41e584021eba094ccdd02520604059891d078e0dca094ccdd09b607943008a8f167a0604059876109b6028409583c7083213842e585d10ada15fc2838383043a31a409484710edd0e0e095830d07560e0a300c4db0302028427f84db030202841ef8a8f167a04ac18685490a950f1e09583c6870715241c143c7951e) (ReplayFast.packedGroup 6 0x21cc448884d072a0e943fe401183e2004403f40e9902e200440687cb0716228a03fc081056a1f6a008c1f1010201fc00840d381462c4a008c089057a011c00880290236055c2404011808e004402bc043160900465a782cd07420ad4269808906420044129818f04e2049c2f58739071624a43e88a1a808f02240168265008d010e0ab80a30c8900465a782cd07420ad426983b101120a8c074816103ba0c8403b825304e20a1425880d3025e055c09e817b0022229c1c5889c8023051c28488dd15822a542ce80110a72067402b81af0086142c0a940d3811201dc20580d30b410a1614284b6859b0ad45a7863905290ad61b486ed02ae1a6a14ac3b107e2134c2258ad1051b051c430407f83e20fc4071814900fd0646481893c829302245f182650416102c0ab8b4f07420bbc0a484b10322218a105c09f01b5063e42e88b50a06063a0c8c0d717a1052604482ef057a0ad425b83ef02ae0e140f5407f83e2038c0448be304ca2f9c1b482ef01d20c04056816101020fc40ee86390896064425888f308f61f045698aa7028e052403f820b0a8614520c8c089096e0a140c8847b0f822b6c569828d154d0a161f6860084e32c9c36f88b483e302245a7808103e2086411483690c06138c0d284f909a2094c1708403019e09c42ec86df1692201c20a837884e30ec40fa86eb07a6130437881d503ae159c21c8a948453203440b880101e21e9c2ec8223044a2d243e58c2b171508660448be706d21f6a0f8c1f1068a0224191831d05e20fc4114826e84230ec40fa86eb028e14241e985670982164c280843903ae2a520f8cb4f010207c427c821109a603c42aa85eb0432229c4488c7304622de210cc4f90b8a16640a38c0d066e2642108c4f901122d3c5f182ef04a6207410886df164e0cdc45a421184320bbc09385090bd6164c2a282331262289410882250986033c27684f484670e544d787d1123507c604483f103e2180c2718005160a08a62018107061907c65a781f10762134c07885550b1608a445d88a70c1e21ca114c3f1164e051c1298ad1052a112a0f8c08917ce2f8c177836904a607c459388bb037a1f7c5f641f183e216d40938219914e0e5443941f1919e299c3ef8b028397051c59381f101d506c620883c711d5063e2398228824f165405f882d0a11020666e843f0102049c0c0c36105520602093c081024e0dcc02f818f18cd049e09381630f2604d60ad837e824f2d3c01b40ef88d60fda040c081087d038610088250f620a1414e408181de017c09a8081123a106427085d10a0e168c27e8126810304d4077808101c2017c48e8c670b961744283815909aa0fc410084fd036208640cd81bd1606155434a813b05a21c14372885d05f609c20d8c201053a1ec43c4846b08de109c42e413581de020409a805f123a1064270818f8b9608044288857030b0e4c2aa40e381c600a209ac4db06d624740b0805f09aa0564364844115aa198c63385cb0aaa017c48e8c670b96165426d836b01c207741ec8029031e2b6409a81b10a56149c100885d0fca05fc62f8c8f002e0532077c43f06a613f4077841900be247c27085cb01c2072c0c2825304660d4c0e5808101c2136c1f48157059a1ffa0c2c5cb0b2a06141fd43e997ee2f8c159c0c102ea05bc24e8afe830b172c2ca83f1170210842d88397105d03be1a981cb0102017c26a81590882195c077818505660d1463382330b950d4e21f80e10102136c1f8835306ce0f2e376815706ee112c1d6c1c502e10dde1b386ed02ae20e21a9c353123e017c20c84e10ba2141c2d1812787e2136c225812686a7072c04084d502b2195c159891f00be080447c8b95097e1b4a159c2ef0566102450e875885670bbc03b844483970204070805f06a60fa427e891f056612fc27085cb0b2a136c1e580890402081c1d681cb0cde0fec1c582530819072e25f84e10ba6163c2e5857f09fa136c1e5808908c2094c04c8be305c20ddc0e5446189c2172c2ca84db0ea60fd45ca85e107a20e2c23c8cad03950fa6040835300be0e841d6c20109fa247c20c84e10b960eb410084fd0112094c5f1885710aa0e2c2aa43ad89c2172c2a385950ea610841fa885d11420f445ca838b112e0bbc3368bd10f3a15a442343a181120af426a815908821f14305865707d215ea1a9c6c905bb02241b388d4851f028c0f7408181020a3c02f84dc851f1af4040c08101c200dc145c12b011215d41454081851e0d4c20c891f01c2017c01b808909c20b741298be301010d4e0708037087e0cde044844102b205d4396848485bb172c2ca842117020fec24c83951022051c450429582b2022404c8323162602ec47f428f81c20a3c01b843f0033056447f8089003200b43968105169a2da4589428f89b603841f8844b006e10fc044824d005a1cb41d08b4c849b07140bc40ef87561354077421d82b200ba070c0e119b907865af80c881c3038421f418589aa0d9c1d580ef87ce09fc0ad86ec81c318e407080ef06c206061d682f681df038427e843f01c203bc20c833700be0fc4248818081df10fc01b8419066e017c0778181923a319c2e885a30a0e049e0cd888508e223f436a874081df18dc19b80e106ce0eac20d81570bd205c40ba81b701de094c0cd88850e2219ac15840ef8636186419140e1887e03bc364825701c2)) (q (ReplayFast.packedGroup 6 0xbcc0248043001d0136012804d00060af4132809d016a08ac06f40b58d3a003a04ec081009a13e402b8003004a1dcc08d8011013a00f655084d3132200f44ca409d804a070c5f3809d038610cc0c981a6813b099414982ef02de02ec02ec38503d1015e00182bd004a01343b9811b038613e4040805704ca054c1d884d30bd2003c58286010ac2063c0f1810706e9000e012804d0ee6046c27c801101021ee400185c50bb21694584805d17c6264400c80779342265202ec7b90386094c36884290dbe23c2001c025009a1dcc08d84f9002202040e1805d17c6000c00c8187043e06a40878cc10bba031200cc96f0e1e25e417389188007000c01681df02f2039c21484d307621ee44c885d907a62c2401a801903b22a14387897901a2246202ec7b907e21a2c002805d0bae003c2a487a308ca117c23584d306a10176010837a809b01340a484fe80af18dc2f485a6809b02041f8812f009a015c1b4831705e20c8c137802d01920424066405788f60fc402ac2db0bce112c3e087df15ed013627f836917ce0c5c25a88750645009605a8011010203540b180c109f203941d8802500de015402b86e30116013412e819d0eb1015e55085d91612170c29f84d3033e00640ed845b094e13245b64055804a022c05a80d502c619a402a87bd0eb22c141284055804a020c04580e5016a030427c8081002203540b1819f0316010c041808b0316055c33480d500aa0acc18d405582ae13e40b18253035d009604080c109f202d400880d502c603942698aa1076200942ec85df1612163c39c80550dc6015c02e832305760d145d4405d89f2094c132807f160a10a40ab817502e21b7424f405789a6176458487390bbe163c2e2859906420c741298345083a0f1403b80f11139015655085df0b1e176458485c50a6e166415e84d30322067c0748c2304a60c8c1dd834500760f1411a81a2804b02d402a8057004a12d43de8b04804b02d4060805500ae0af404084f9002203540b180e509a62a841d8831d068a01741e884b10bae027c2b081ed019e088c0128077152a075c28e86e1102e048c1be815480ef051c3ed405d8f7a0274007405780ee12cc367405581ca030427c80b50102004406a8163022a067c02b82bd022a13e406a816309a60ec41518301015a0c8418e828504a612c40d88157001e079c54a805d0dba030c5418055155d06c627c818f001e06be550813d02f603a403f8b17085213320cfcaa10bb203a458481470031063e04f89010ac104560168077096a045458f8467092a124c0bc41158d32045432240e5816a00440c7808b02a6067c072825d05222d9c160419f8106022c4738157033e12c4431419f83d6243c08c8cd082a70bbc0a9418f85de030427c80b50102004406a816317ce0af45f18077068a094c0a980e5031e17142ec85df1306166458485210b1e107400c814703b20ce4370418f920e1eec484876d028e063c61140e581ca003c0cec1570459063e2c98545039a05fc1e441539786044c5e840c1816a020400880d502c603040a9817386d213440b0c6ed02ae0a3a0a9c3f11542179c2ec8b09052a205c414880108c6208a0a4c369063a010c37640c181820da426886ed059e055c05185e4818303540a480c107e20354225814904960bbc0a984b1075a055c3ac825d0d3d054e48383f101aa112c2f381490116020c177886508f61f041468ad282932f9c1b484fe81ab0aa406a812f89fe04461b481a481fb082435d827d0eb102de1f885e701fd02d61f8801101fa0da42688a9b08520444045811d024e04bc18d84b5160a055c32280b50b8a14dc09e816f016e05ec0db81cb033e213c01f86e4825f0fc4121826e824f1b9c0d8411d85de2fdc122873082230da40d28163153610a427c84d117ce0c5c19182e1096a0bc412982990a9604444768b370dbe21740a3881e8223084436b40fd8022020427f80fd02c6044207fc0ff1321046e176835f126e0c7a088c7b90bb22c242e28537130625bc43089510e1e1f6c5bc803f028e08bc0d140ff8b8a1664606828d0fb503f615480d588821f1426a81590cae05d401684830812182a060c3f10896179c03f825317ee0304126407f84e21b7c411405186662b3200cc8a711221f4442640118022040c00c40478112011a00cc01101120fc400c804786d21ca200cc01101122d3c04083f100320ec426984ff0386086c023843302f22c145a680c301fe04441ba40478386069c10d80890482035409b869a804b22440b9889c803302242444011803200442148a9b01022d3c023807f004a134c02886391306015c0448b4f169a0c841a2825307161714639859901e2051c1fc83d3132103c644882310f4d01462148a9b12f10096044804708522a6c1f882ef01c6082c22281490bcd006600884291536020400c8b4f043208a200cc01108522a6c040801900a2010c5828429005a05e40db80f10b8a14dc04480fd004a00ec14681a281fb022418a88e080a302245a78b4d0642138c07884d313060d14639811d020a0c340284019811202041f88be305de1a2c002811b003203f208dc08917ce0da44c14019819e02245f38369169e0bbc40e80810032046c0e6891881fb0e2407e8548803302245f38369169e0bbc40e80cf0236049c28e83d313220cdc00c4127872a08cc2b2891a8237) (ReplayFast.packedGroup 6 0x245c28385370fae22e458181bd05a214a201dc36307e20134129803b01760ef44ad80d50b8a115c4ae40d581a20b4465583a88077094c4ad83d301a20b4416188510f9a00ec0a381bd053d034623884c10a7a122a05ec0cd006a0d8c1f880b5009a0c9400d82a301ca263c4c0885f07a60e4c26080d10176264c38885c5017a00cc2d182e5047903462af87d8806b02d400282530036000c06f80d5006a03c4068897d12ca215c1e982e3098e11c405e838d112a25c4025850f1956321414482d104f225fa078c39301d2015e2e285d90856015a01ac95704a60a8c078895b12a6184c4288611006903e62388c5481e3256c4a983a9074a32ac16886a081ab0354072c00312bd037e00180b5019a037c26880e501e225f442b87d3028e159a078c3930b8a16640748cc70de60e4c57540e9872625a4073c3470139039600180b512ae037c4ad895310a21f340a38cc71526164a071c3a50b6d037e4af80d592da2604069c3470019033605a8003019902f61e980bc806b10ac1e984c7006a005c09f81d518ee0ba417540cd81020fc44cb85e7018a260c4c8839300b9032e2e285b9189103160408960809f278c44089f90fe6248c50587d1039a05fc2f58547079100464c1896f001b0e4c04e4005800613fc00d83f1001a013c002801106c6013405d80cb018a23b45bd898c818b0e4c062872114ba012c0cb82d10e95032e1b183f1009a032c47686df14e9032e02a84aa802313fc006804f0022032c06880c512f9032e1c98b7b0bbe15cc06582e312d1032e1c9830b068e25a2008c00309fe0034027801081870e9430f8b78800b0fc40668363009a034c0028393071a032c2c98595161216d448b881114761e2417a80c311bd034e06986df11662c9c41040d387260e3440a8a5f114a28fc2848c8d05ea13042c9839f01862c2446f84f0819b0044066800587e22dec069804d068a22e400240d396f622e459b40cd87260334068c42b12f903361c980cb0b2616742ca85390b6a2c2448b8b09071a0e4c3198721143e204451d814701c61e2417184c315fa24b446f817b044a1f542e740cb85620fec3198147102100460088393130103260b88175005a120c338827f0846125c11f87ce81830f94234827e801b13fc00d8003016a257c060800d13ea031615880238b26165458485b5122d0036006802316f6256a011c0c504120d8c1ed80c905a20ea43ee8cab079e32340898022819303041ab81970b0e281417a80c2818b254c4ad846316de0ac205dc0a704120d8c3c580bb0186191423b816904e9030e05380bb067e2fcc2a540bb87d6200a006c95f0182003443c89f50fd6051c0de812c801b2144060800d0b32171405d80c18856256a05dc00d0b262c2405d83b71522256a05dc35716361fba006c2b1001902d602784fe813b130c1d28b970c09020e13981d9060900f6238842e8037000c00d803d01f2013c383842b0b6601762e285d900af141c584891680ab0d8c1bf878b02d205ac0d686ab01f619ca01ec01b07e2000c02785b3007a0d8c0268055166e17142e18b7b0b3215bc1fa84a912b60c440ec885a80ab1b7c4c7403d87e2004401e8b37009a0d14002403d87e217142e18b7b0b3215bc01e804d068a256c6b6885a807b170c2b785c50b322dec1fa84a900aa256c18881d9007901561fa84a90616256a008c3f10b8a170c2cc856f131e108402683450021013e0d2844302b213bc0ba401b87e2000c040805904d60b6c3ef801b0896179c576401b81020fc4001815900360dfc1b5404d88521e2c2f3403d88ba228200dc2db04d60aa40d2801980b2080c3ef8ae88023257c6b6885e801b14243f740058b8a166418283f907a6256a001c00309fa000c0408011000a0d9c1d586ed0bd208240ab83f1092213ec31c847b0f82179c225828315e22bec0ba80430696015c00d834915520ca451a40058102000c008801909f60d9c1f884910bce112c026808b000a2c1418d82530aae00f2002c00d000a0ff402b403d871e00f2026c36718fa0c8c1c78253007b1b7c4c8401986ce0fc4248801901a623bc18d401987e20d9c1f3815901a60c6c29785af02da032a008c00300220fc41bb84fb06ce006437640118102004400140258e9e0e744eb4011802213ec16e83f106ce179c35f838f01fd004600882dd038a009400d85fe804b05640b7401186ce13ec1f883cb0021006622581570759004663e84fb06ce0c8c12982dd07e20e3c00885e700fd00461a582f106ce0c8c0ac826f005a23fa001c02500aa13e4001804d0032013c0b1808301160044040803d03860bbc473815702de006c02e40578eb2055c0ba801b03dd015600c817309fd013e0b1866900ae0bc412840198006009400880190386022c02781ac803301340b1808100220094001804d013a022c1f8801900aa0da426881830e4a2c14121831a80ab11ec02a4019810200440128003009a027400c84d1016a003408f40b581161d640218c2f0e4500663dc80190f820bbc2dd82890066265204ec083011619a402b8163013a11fc44c409d85e2003422f812700320da454d84290636094c2a4846508d6171436f8599082a0fd42518b6c80af17a43ac404d804a000c0458083090603f40ac84d5025e070c22080d30c16108c0bb88128007009400182bd00ae01345f183210776)))) (q (q (ReplayFast.packedGroup 6 0x13e4226808d076207240178051071602dc1da8ac500561d543cc40b7876207245618acf087206f42df405180fe0fc4268836909d2000c27c844d085200bc59b825306360c8c178890d0eb100ae01582df06b60142017c003005d02c61768a1d103102361b483e705de1cc2043c3970c5501fe46980030c7a07fc3ad4057840a07f431340338982130c4ef402f918a050c0a287ac80572b140b28a7c80530564014868902e9000e015807f005e021c01984f900060334087805d0175000e015802f09f201fc043803300061a0c02b8686810716d42f58916806713ec27c8003034a0d141ae8083019a0344424846f00660a2445585df0b1e02345b683c5094a02c461f408d873e0e8c2ed80e481070fc434386790cfe1a1432c855508de020c2da803304a622a414482bb05a2123c03e4087805601fc01780b709f6000c043808d01a20e4c455408d89f6134427c800307e20d7417685f9009a01d42e38253006a02341378421047e164c6418b09073e2a4407e8395017900d619d8034810f02dc27d80c10006021a060c4fb09f2000c1f8835d05da17e402682530d86164c584859f01be1a140998682816f13ec00181a506ba021c060832d0189021e33c83930cfd00be01584fb00fe00ac04380b709f2000c01780fb0fee1c44482402f89f2000c0ac81a508860d143e280d5005e07fc42e83bf0b0203f423e8886805f07fc0fa88f90cce00ba06ac00301be000c17f81a5068a13e433f85550bd631cc08f8231013a13dc23786a8810f00ac04380b6818b07fc2a840b789f2000c1b681a501fe0352043c02b0006036c2ff80c509f201fc04388ab016e07fc49040b7816e043c2aa85eb0b6a245c08440b7813a044a043c8ab07e2000c27c84d10676021c06d85ff021e02dc0ff885d010a214a087c42b0175036e0878926810b11bc33285eb0b2a236464782530109021e17780fd072a0e5c05e8087006a199c0428319081605f408b80da818b00ac27c8003022a0db40d280c501a9045601584f9000601fc08a811b0d0a19fc33d84c3074a2e0a08fc09d0d4d046e17780030d0a19fc33d865907aa11bc1cb84c3074a19943148c890bd6207414485470cea24ec1c4408597c60bbc333808505f904560018686822707fc44740bd83fe21c2043c1ff0de901fe01584f9010e13ec0018115017a044c06880cd017610ac03f80bf08e213040ff80230686215c1588393024a094c62a82a105a22d0407240bd805602f4043411983fe220208ac02b09f2021c27d8003017a044c34180d10d0e10ac26084710cfe0e4c065411386ba0bb41ed85c71016175c26f854a817b05640d2844307ca09ec2d74087805613ec05e802b09f2021c07f410983fe027444540ff8006031406680f1115503f60ff88a4819b07fc42f40c58d0e03c433f40bd805613ec05e40c183fe0afa05ec0030056021c27c80d5019a02f407d80c5000613e405e80c101f7037c072838b115503960ff885481bf19f41c5867e81ab000c068c8930cf10336001802b010e13e426880b5016e02f406080c583fe214c42f8aeb10ad030633d867f15d61a1a05fc09b109d02f634180bb83fe216a05bc8b101360e540ff867e813707fc33b408d81360e5404640b585de2f0c5e8810f023207b204dc5831141023643681ff0d21021e26881590a7501fe1cc890a80db130c1d3838d16d9018e50e803587561154132808d064500ae001878c8053018c2ff400592de1a344ca4003800a13f400284fb00fe0fc42f3802b0052000c040803503be026a01ac961016a0e6c1cc870f12a204ac025859a8053001427e807f0056001400184fb010202dc04084fb12c20fc42f3803507362544387812b0052021c03681d0816b25841c68978813717144cb88db132901fe26a86cf005501e61cc8950806b0e6412a807e8057001427e802b000a13ec040803510c224644c88997044a073426083d308e20aac62485eb0b2a14b418182b0806b001427d8003018900ae00284fd0102000c0028035005613ec0ac82a909aa24644b78997044a130c03c8c4908d611bc213899480f313ec0ac839b07321c3c4a8804b0af900d600284fd000a13ec040803510c1016627d8860806b020400284fb07e200d42f38997030224641be803b93221f6c1128471003500d6040800509f60aa44b780810006001401a84fb12c22464040800509f60aa4261815909aa1f6c1128059132a0f9401d8429083e030423588f512a100ee0a3803a80b3051c0e6823b186500ee11286c5003614344ca403589f6265a00dc1410f11006616d826b06d60062008c09b0cc90016002801b09f2000c04083f1006a070c01d88611306004403c80588023020400284f900220aa44c884c11306218400180350076070c00d80b500f3095c387807909d6148c28f8bd6816b0f4c040886112a2242c2e284290b320fe40ea86d118ee0b941968978806b001427c80110552006c26b8081006a26441e988610fb613040a384eb0a82083422d86cf123100ee27c858504ae1cf2008c00509f2000c04082030022006a01ac3931305006e001800509f20312002c00504a6006c00183f1016a033401a8363009a02f401d80bf0176338406a805d112a32ac16880d081ab25f44c683930e3102fe12980d507260c244be88570fa602fc0de845281ab17142ec85071612) (q (ReplayFast.packedGroup 6 0x312c06785ef009e157427840998d6e0f7c05f83930132258205fc9910982265c2388b6d01f20e8c3ef88f312f1022e1c58393072a022a05ec01d0176265c05e80d9132102f64b78aeb007a0e2c1c9808b92a225e404589608177007405bc003131502ae1038766800f002c17a80b7014e111c00380ab0be902de22388d709ae1cca04cc3df1929022e177836504c60dbc16c8be301321ffc04588fa816b111c46b85f70c92003c5828759013e06ec2b040b18162058a052c01d014a04a2054c43d07ba156c30540a586ca1cd41b7404f872a0e2c1108a8d1376098c0908c94803b013c07e801d09f2030c3c2401d809e007426880a501520e2c1c980b501a20da40358882816b13443bb877b06d201aa054c01d009e029421d84d1015207f442d843100b902a63c080a915d610a40d98778815301743c040a5809e000c048c8d10efd01ae1778bf704c21eca027c01d09f2134403584cf089210ec54d84e9068a013c4b287d312ae215c4be898105c611c42bb87091732004c4bf80911229013e00e806b08922a6c21d84cf09f202941c9804f0752254c3e6895b1732118c4ae80130bd61dac488404f872612ac5cc8013009d0296268806b089213a41a2801d099e13e4052809d12d90006000852c814b007403584491536134421d84cf01521e5405240a981d2256a052c47115d63124111822512262e641c040978786301c548406b89f20074001806b056e0d8c0268163012e29644078a55098211c402e801b0e3e02943d24097803a01ac15b8163000620c4001801d00d60d8c15b84f9009a262402e898480d7000c035809712f502961118225196a24aa04bc0031062000c4ac80e712cd01ae001897b003a000c035838b072e25cc3f8870a80d70074088800309f226244c28aeb12cd007600e888c805f0a94090401d89f2018c224843b005e002c2008bad080e0074126400b801602a417c80ab17b500be27c806b00c600bc2688449055d02461eb817f039a0894107402f89a21124274802f024209a4131809306820932046c88903fe1a92043c68f03fe21aa035c063087601ac042c8ab0cfd01ae446806300d6112446b840107be0632035c06308921e2c042835d010e01ac35c80658a9a15542f58065098211cc11884f280d7018c224878b010a0d74043834509a201ac04b8c8b073e31ca035c06308921e2c042835d068a1344200808700fa31cc1cf806b012220140858138810b018c224878b010a0db2043c0c5010d0216224878b068a00bc046808511f20e2c1cb862e810b021404e862c810b31cc0428438811b12d406d83850be500be224878b005e0ffa042c0b9017e098c2034081913e07fc35a4039872e00e437740638006018c42c407586aa1a02031c1ff0d01015e1ae8074807307fc39d4033987a00cc1de8c48805f13441b8402b852e152a001c02b010221840fe8003005602043c3402b89f6030427c8039072600ac0688039000602ea015c4d1005e13a4001803900560fc403180850072000c1f881fd00ae23e2031c3970716018c042c08901bd018e3668057811a1132017c039000600ac1b480d5017500ae01c8393072e0e2c1ca8003016e00ac02b80a5016a0214031802e816b07f407d40a581d603bc05e806385de018a042c1fd016900ae01c8393000600ac072402f83fa0292015c0030c8e02dc01c838b072a13441ae802b019a07f401780fb05de287404280b5840a196a042c0b5010a217207dc2050cc100ae0018039072e015c1c583950056134407582ef103a03bc05a886681df18fc0ff875c81d7190c0ff8762816f00e41c98003016e039646980bd817a1d7a05bc4d1000600e407d82ef01b61f8202bc0570c4a07fc365407f980a08c430d403989f201fc268800307e202dc1b184e9089a030409a80388183000c07e403989a201fc05b836309d200ac06080c3005601fc05b836309a213a406083f10006113421480e503fa06fc27585c517da00e42a988db078208dc42e822501d620fa01cc5c500722fb446d825305a21b6442e82c307ca012423b40e5805601fc07280b706c6134427480d1018103ae1f280ea81830fc4001844d085203043c240eb86fe104c5cd40c180061d6c27585c50a9e141c46d87830d8e05ec0c385c10ee902de072800301fa030400180eb016e0d1c3bc40eb80061dda072c4d100fe0da41f8800301be13e4274844d07ce2434045823881bf0da419180a303c102f60ff8640814b081432e4039987a12a4627402f840a197a015c07f005e00ac27c800309a200e41b184e9014a03fc06a80e4814b000c21480bd03fa1eb442f80a50b8a1944077885c817b072405e87770eb62cdc18380ea817b2b0c3a881bd0f0900e60e480df09d202f407f80e503fa117401c86fc81ff02ec3be40bd817a03f4060c0c103fa117205ec42901fa155405280bd0b6a121c2e28785077203bc3c440df81be03f63be80e583fa215a06fc345017a030406ac39301a307f442840cd886a030e0fe885e818307f42aa858b0bd6030c42940bd816e02ee1c98776816f02743bc405180463032015c07f09a2000c1f8836909d213e422680b100fe0fc4268836909d2000c27c844d011a072401783b1005601440fe83bf114a1edc0de8ac480a30ec40e487570f1e1e443d081bd074e2b12015c07f07e213441b484e90006) (ReplayFast.packedGroup 6 0x10a4019400588f61f041be82530626009c256899107ae25841718861000a2c8419381d5159500ae0048013003213ec00380010c7617a429a803907be010c282819902560c34015826c80870f7c425825f001e01044798726808304ac3d44039803213ec0008b99085218ec019c05d132100260098007003213ec0008367011200cc395826904c202ec02187e305360e3c000863b0032004c1b3872b09f60df4003803309f618ec3e082690176002415380ca806717a41ef872f0175009e21b8960803313fc00380010c76004c268844916961ae42008a9b09d20f441a280190c1a00840d5817b0b66094c013896d086e02744fc40278b66094c0138953006628b42378c4a806700e44b28943046202e2013c5b30986009c17185630b7a15c42d286a310ba075c13940278b66009a00cc3e1096a094c0858267013e17cc1118345000e00640198a23145e28cc4f18393098211cc27985eb0ada0c2c1c281b88067130c4af80330ad62c245bc882709e500ce17183450ac60c3c255806f0706219a00cc2230032254c01c8a2d143e11bc1c98033094a312201ccd2d12ca06142f5402d8982193200cc223003217ac2b6802d00720b8c187806f0b5500e64ab83a90fba2074433402d803217ac2b68563004f02744ab401989862de46968bff14b9000600e8001002602b400181dd005a0ebc01c801914b228a431089c914e620d4500805f0976138417188330e2e0cd42e5858d034206d4165856d05aa01840134019807200b400080030406006402f8967075e25ec01b82468073000c4c4800312ce000c4bd802d000201040d28345007101061d28003000200dc01683af130a25641a380968073000c1d780370936085a01bc2d3129100b6001805b0002004c0888a9b06d210a4001802d131226141c38471152217bc283897b0f8e2522016c2ef0b8e047200ec003003900060018001003b13ec02d400180062624000800300b500060018967000625ec003801d0026011c01682a30006130c42c86170c2a26144ac847108c60e4c1a382e300fe00442f5807100f6075c000402f91ca28aa012c2d714b5007627f801d004900b626881590886195c0644025800625ec4b3895919b601fa00ec4d100260da40b04013814a13fc031801309a211245a5801d080213a425a809306da14cc0174013804a004c003878d09a22d2c35c833b0bc61f0c11586ac804b004c3c6801d89a211245a584e904c60db2009c0030102023416480390026000c04684c301020e943b28155078a088c2c48b0908c601041974013869e1a02003c003000e007426d80b1009e0d840538013015624cc00f806b06ca0f6c02c84050142019a009c007009e02c410480a706c20aa40168013006e0072009c007009e02c4154836107b6004c4998024809f007421f800709fa004c00e8129003a001c0588013016a01b448e80a9011602f405f804f0182217402f874301ee066a060c201003902fe1c6891d00be319c2e48b090ba2141c100889b122e225a05ec05f08a101b6036828a816b007405a803681770d9c20d8b050d5d02d600980b1003a017c00380a90112022c48e8c670ba2141c2e58c690d2a12bc0278077013308041404077924a08bc03b408b923a017c63385d10a0e0382044c36706c9004e009801c80ef123409d84710e8d01b604482630d6501ae31180a7084a32cc133837f02b6105c28b40678f36078202cc0a702cd007600e8007007f13ec26c401d8116036400e403b92660f6c01d401d800e022c00e80b104120d84053893307b600ec016c12b0ce6031c01682f70a2e019c124403b9032029c1b0883706b200b40078517047e1012012c20910320d8401286ab0ce604ac41b4025805a003c12f8404803b026404580d9003a0164003401d804a001c04584fb132e13ec4c884fb12de13ec26180ed003a00ec4b0895108e20e640368c4912f2088c1128cb5123100ee28289610e1e254427584711892148c1188630803b03b427d84c3007e258423882e300da25e4027803b0852235c127899507ae246430e801c807700ec00d88e9123100fe26189610e1e11c41cd869500da176462485eb12f2167c112804f00ee2462012c00709fa001c27d88610116009421e87c51381009600384fb011602c41b38365051600fc1c7802505de01ac5fb85c7096212e4130841b02ae04f41d684290e9205ec04184710a2211b405a839d0dc21d3400d8189044a1c0a05ac7e713aa006c0c48512807f26442ec8b0909d6148c38787db132e25440de8d2d007e192c11880f48163001c052c4fb0f19026627e80068117000c00384fb1315013e1ef88f2803b246422c8994800f001c00e84d8800f013c003820110ad013e003808b009e0264311805f003a02843c68885016212f41b98692809f001c04c8201014a0e4c00e804f0f1a058c42840a58132001c100804f0336146442d40998116001c02f891f18ce172c2aa8393014a11d2045c0070027000c4374007803a260c0458013017618d4311801d014226444ca870f0f1a1304239839716da001c156408b80260074001898b01161e34001898b12de02741a280b50405004e00e8861017a004c027c01d0d2d004e00e89970fb602f405b899108e2130404c8995009e2464009878d0e1e2f341cb8652809f0f5c2608471039a11640bf8c530b4a))) (q (q (ReplayFast.packedGroup 5 0x2426a8005001f2e3426c4005800a000c004843b06d5001600180050015002627f800109a20024001800f12721012007c0a30015002600480070002071c4774009800e0004001800b09a2003c009800907c21012009c049050d003e12f82670011001600284ff06d20c5c18d82610eb1002e000888c8013003c0ae8656800b12d43978b048007000c0488001800213e400280a100110016003800103860014004c003000213e402d400591ee111c0d682b903ca1282000c001000a13ec004800b0f1a0d84053812b0f2e00642004009800a0004004800b0c76004c66e400b803a0012004c001000a002431d800b00270d84104803a8017029400240098002001427d800306621b043a2833d0552291c53683910bce0172002c6c90002001400484cf09fd00260038001000a002427f863b09ae11245a586b911ae1004274825307c20d141ae809304da00843e1800b020a041c0e9400b810a1c74005806500f9002e38e87bf001601cc139811880171b64169809a801313fc00080050c761124005810a800b001405b80070002004c02a8008803319cc0b5837e80130adc0b183630011004e0008003000e1d940408087006e004c00c80f300ea009400f832e804b110c10e8029008a175200fc39508e2130405c823118910066001876505da0d742fc85c7034a09bc11f804d065e320c23884c1073e2cfa009c00301020b2405c834500ea069402b80f2800b13fc0038001000a018c1b182b700aa00261ed8009021a0bda004c0a70ce60254063400589ae0bb41ae815f034a0f6c2e38163006a023a000c00109fa001c00081c30012001400084f9000e000c00987fb004a0e4c1ca8397058a1bdc08188e280270014001800109f200bc02f834d00490016003800103860014004c64f11ee111c4228635035a0f841f18171026e00840078069045617ca002c00109f202da000c009000e004c000863b0032001400f8735004e0a7405f80330131002600980070032000431d80050832017c00f8735123a009c27085c9161217442838009005620941cd80bf00ee00ce095804b01ae0402015c05f122d009e000863b0026001400f8735123a02f2004c013000e0004002801f0e6a006448e863b0832017c2f483df0a6a212c129825f001e138404f80410b961744479856d0b4612bc0048c99123a106402f8009085a2e84238822303d2053c20784a90616132a004c56308e9001600c84fb132e004c0038019000218ec004802b000a13ec3e0802700f22582013c4fb06fa25841c6839b12f21c3c095804b032a04040bd80cf01ba084c48c40058056006427d8009000218ec4b78005080e) (ReplayFast.packedGroup 4 0x7f43b884490886232446584c107a601440118083084201740ea82530a5a0b8418182151181002e00085fb0bfa20ac0fb81fb0eb6218411384c5001e216400584290886216c2388c3707a616b43fa80230842006c2f685ef005a005c2cb8507026205440a68259091a149416381c100a5002e000882b03ee1d6c0fd8861044e07e427d885700220da41b1800b10a1004659687ed10b6001423883d308560e9438086d50059003e000882b03f6218400784fb10ad003e000882b03f621840fb875b089207e41d9800f072622c42d48850801f000441581f70eb618ec0e7885a801b00041b483631182002e0698004801300045968559068a0da4460800d0009001e00088cd03e6217a002c853000207cc461400385c613041c983a5068e199400883f30bd617b42f8856d0af2163c605832b078a0054057827704b50006000803f00021364001843b000600143f4800109f2071c00380030012002c26884e906d222f4002400980060014000800f001600040048007000a13e427381c7035a01140184009800600140008009001f0284227400989f213440038001115e07aa002c001000a13e426c4005800a002426a815b0a75002600280070006235c000844f09a222bc29d40058006002426a8001001e0004002800b06c61362002c0010006)) (q (ReplayFast.packedGroup 2 0x40fc81f303fa13ec3b888c7001a2324267800500060024465400388e200f446488bf000616a4460400d8002002c0f98011001e07e427d88c70c12181c1f88009001a232c39b87ed09820f4c02880230106001407881d5027e052c158852d09ca038c13b82ea802300041e6400f801610a400081f903e6) (ReplayFast.packedGroup 0 0x1800101660044430400389f2001c0058011001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25444 : (runProg 6 (evenMask 217) (s25444,get4 s25444 0) p25444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h36 h54 h58 h63 h64 h79 h82 h89 h94 h100 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u90 := (R (R (R (R (R Z1336 u82 82) u89 89) u92 92) u94 94) u122 122)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25444 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z5283,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5776,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),(R Z4287 u90 90)⟩,⟨⟨Z467,(R Z5379 u90 90),Z467,Z467⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6943,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z4843 u36 36) u100 100)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5495,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z2136,Z3317,Z4975⟩,⟨⟨Z1044,(R (R Z5690 u36 36) u100 100),Z1044,Z1044⟩,Z2339,Z3737,(R (R Z5133 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5304,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5798,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2662,Z4683⟩,⟨⟨Z523,(R Z5398 u90 90),Z523,Z523⟩,⟨(R (R Z1923 u69 69) u103 103),Z7164,(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R Z2927 u118 118),Z4868⟩,⟨⟨Z771,Z5547,Z771,Z771⟩,(R (R Z2187 u110 110) u122 122),Z3456,Z5016⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5713,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2402,Z3787,Z5175⟩⟩,⟨⟨⟨Z268,(R Z5330 u90 90),Z268,Z268⟩,⟨(R u65 Z1692 65),Z5821,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2699,Z4758⟩,⟨⟨Z587,(R (R Z5444 u36 36) u100 100),Z587,Z587⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7498 u82 82),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u63 (R u57 Z3029 57) 63),Z4892⟩,⟨⟨Z875,(R (R Z5653 u36 36) u100 100),Z875,Z875⟩,Z2240,Z3570,Z5043⟩,⟨⟨(R u32 Z1202 32),Z5734,(R u32 Z1202 32),(R u32 Z1202 32)⟩,Z2472,Z3837,(R (R Z5210 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z402 1),(R (R (R Z5361 u36 36) u90 90) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1746,Z5845,Z1746,Z1746⟩,Z2758,(R Z4791 u90 90)⟩,⟨⟨(R u79 Z638 79),Z5473,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z2083,Z7730,Z2083,Z2083⟩,(R (R Z3092 u58 58) u64 64),Z4935⟩,⟨⟨Z970,(R (R Z5670 u36 36) u100 100),Z970,Z970⟩,Z2275,Z3663,(R Z5079 u90 90)⟩,⟨⟨Z1384,Z5757,Z1384,Z1384⟩,(R u121 Z2541 121),Z3877,Z5261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5288,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5781,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,Z2619,(R (R Z4323 u36 36) u100 100)⟩,⟨⟨Z479,(R Z5384 u90 90),Z479,Z479⟩,⟨Z1871,Z7071,Z1871,Z1871⟩,Z2897,(R (R Z4847 u36 36) u100 100)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5501,(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,Z2154,Z3375,(R (R Z4995 u36 36) u100 100)⟩,⟨⟨Z1067,(R (R Z5695 u36 36) u100 100),Z1067,Z1067⟩,(R (R Z2346 u110 110) u125 125),Z3758,Z5149⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5310,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u63 Z1566 63),Z5804,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2666,(R (R Z4739 u36 36) u100 100)⟩,⟨⟨Z535,(R Z5403 u90 90),Z535,Z535⟩,⟨Z1942,Z7292,Z1942,Z1942⟩,(R u57 Z2945 57),Z4873⟩,⟨⟨(R u79 Z788 79),Z5564,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2198,Z3491,Z5025⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z5718,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2428,Z3805,Z5190⟩⟩,⟨⟨⟨Z292,(R Z5336 u90 90),Z292,Z292⟩,⟨(R u65 Z1700 65),Z5828,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2707,Z4766⟩,⟨⟨(R Z596 u92 92),(R (R Z5448 u36 36) u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u7 Z1986 7),(R Z7538 u82 82),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3033 57),Z4901⟩,⟨⟨Z883,(R (R Z5657 u36 36) u100 100),Z883,Z883⟩,Z2245,Z3593,Z5049⟩,⟨⟨(R (R Z1234 u72 72) u96 96),Z5740,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,(R Z2479 u64 64),Z3858,Z5220⟩⟩,⟨⟨⟨(R u65 Z424 65),(R Z5366 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1758,Z5853,Z1758,Z1758⟩,(R (R Z2770 u118 118) u125 125),(R Z4796 u90 90)⟩,⟨⟨Z652,Z5478,Z652,Z652⟩,⟨(R u57 Z2097 57),Z7808,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3121 u92 92) u122 122),(R Z4942 u90 90)⟩,⟨⟨Z1003,(R (R Z5675 u36 36) u100 100),Z1003,Z1003⟩,Z2284,Z3689,(R Z5083 u90 90)⟩,⟨⟨(R (R Z1388 u89 89) u92 92),Z5762,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u121 Z2548 121),Z3881,Z5269⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5293,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5789,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2643,(R (R Z4473 u36 36) u100 100)⟩,⟨⟨(R Z489 u90 90),(R Z5388 u90 90),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨Z1902,Z7079,Z1902,Z1902⟩,(R (R Z2904 u54 54) u64 64),Z4854⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5522 u36 36) u100 100),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,(R Z2161 u58 58),Z3388,Z5002⟩,⟨⟨(R Z1074 u69 69),(R (R Z5700 u36 36) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R u62 Z2358 62),Z3763,Z5165⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R Z5319 u90 90),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5809,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2673,Z4745⟩,⟨⟨(R u28 Z558 28),(R Z5408 u90 90),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R Z1950 u54 54),Z7441,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u121 Z2955 121),Z4880⟩,⟨⟨(R u1 Z814 1),Z5570,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2222,Z3524,Z5032⟩,⟨⟨(R u7 Z1141 7),Z5725,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2448 u103 103) u127 127),Z3823,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R (R Z5353 u36 36) u90 90) u100 100),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1706,Z5833,Z1706,Z1706⟩,(R Z2718 u100 100),Z4777⟩,⟨⟨Z609,Z5457,Z609,Z609⟩,⟨Z2030,(R Z7564 u82 82),Z2030,Z2030⟩,(R u121 Z3048 121),Z4919⟩,⟨⟨Z935,(R (R Z5661 u36 36) u100 100),Z935,Z935⟩,Z2252,Z3615,(R (R Z5061 u36 36) u100 100)⟩,⟨⟨(R u57 Z1245 57),Z5745,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2507,Z3862,(R (R Z5250 u36 36) u100 100)⟩⟩,⟨⟨⟨Z450,(R Z5370 u90 90),Z450,Z450⟩,⟨(R Z1762 u100 100),Z5858,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u63 Z2830 63),Z4806⟩,⟨⟨(R Z676 u30 30),Z5483,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u121 Z2117 121),Z7832,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4947 u90 90)⟩,⟨⟨(R (R Z1018 u82 82) u92 92),(R (R Z5680 u36 36) u100 100),(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,(R Z2294 u100 100),Z3712,(R (R Z5090 u36 36) u100 100)⟩,⟨⟨(R Z1393 u89 89),Z5766,(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2560,Z3885,Z5273⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5299,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5793,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,Z2655,Z4575⟩,⟨⟨Z493,(R Z5393 u90 90),Z493,Z493⟩,⟨(R (R Z1919 u69 69) u103 103),Z7125,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R u128 Z2921 128),Z4862⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5530 u36 36) u100 100),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,Z2177,Z3427,Z5010⟩,⟨⟨Z1079,Z5709,Z1079,Z1079⟩,(R u62 Z2365 62),Z3780,Z5169⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5323 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u1 Z1663 1),Z5817,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2693,Z4749⟩,⟨⟨Z577,(R Z5413 u90 90),Z577,Z577⟩,⟨Z1963,Z7465,Z1963,Z1963⟩,Z3018,Z4885⟩,⟨⟨(R u65 Z853 65),Z5578,(R u65 Z853 65),(R u65 Z853 65)⟩,Z2236,Z3534,Z5038⟩,⟨⟨(R u32 Z1193 32),Z5729,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2459,Z3829,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R (R Z5357 u36 36) u90 90) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1734 u36 36),Z5840,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R Z2741 u54 54) u61 61),(R (R (R Z4787 u36 36) u90 90) u100 100)⟩,⟨⟨Z631,Z5467,Z631,Z631⟩,⟨Z2070,Z7683,Z2070,Z2070⟩,(R Z3069 u127 127),Z4927⟩,⟨⟨Z952,(R (R Z5666 u36 36) u100 100),Z952,Z952⟩,Z2261,Z3633,Z5069⟩,⟨⟨(R u28 Z1302 28),Z5753,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u57 Z2521 57),Z3873,(R (R Z5255 u36 36) u100 100)⟩⟩,⟨⟨⟨Z459,(R Z5375 u90 90),Z459,Z459⟩,⟨(R Z1787 u36 36),Z5866,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2852,(R (R Z4839 u36 36) u100 100)⟩,⟨⟨Z683,Z5488,Z683,Z683⟩,⟨(R u121 Z2125 121),Z7850,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 (R u126 Z3301 126) 128),Z4956⟩,⟨⟨(R (R Z1022 u82 82) u92 92),(R (R Z5685 u36 36) u100 100),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,(R Z2318 u61 61),Z3719,(R (R Z5129 u36 36) u100 100)⟩,⟨⟨(R u32 (R u28 Z1400 28) 32),Z5771,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R (R Z2585 u54 54) u58 58),Z4107,Z5278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5285,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z1410 28),Z5777,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R (R Z2610 u82 82) u122 122),(R Z4299 u90 90)⟩,⟨⟨Z470,(R Z5380 u90 90),Z470,Z470⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z6956 u82 82),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,Z2878,(R (R Z4844 u36 36) u100 100)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5496,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z2141,Z3321,Z4977⟩,⟨⟨Z1054,(R (R Z5691 u36 36) u100 100),Z1054,Z1054⟩,(R (R Z2342 u110 110) u125 125),Z3738,(R (R Z5134 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5305,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1553,Z5799,Z1553,Z1553⟩,Z2663,Z4715⟩,⟨⟨(R u79 Z525 79),(R Z5399 u90 90),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1924,Z7166,Z1924,Z1924⟩,(R u57 Z2939 57),Z4869⟩,⟨⟨(R u32 Z774 32),Z5548,(R u32 Z774 32),(R u32 Z774 32)⟩,(R (R Z2188 u110 110) u122 122),Z3458,Z5017⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5714,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u63 Z2404 63),Z3789,Z5176⟩⟩,⟨⟨⟨Z269,(R Z5333 u90 90),Z269,Z269⟩,⟨(R u65 Z1694 65),Z5824,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2701,Z4760⟩,⟨⟨Z590,(R (R Z5445 u36 36) u100 100),Z590,Z590⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7518 u82 82),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u63 (R u57 Z3030 57) 63),Z4894⟩,⟨⟨Z877,(R (R Z5654 u36 36) u100 100),Z877,Z877⟩,Z2241,Z3586,Z5044⟩,⟨⟨Z1221,Z5735,Z1221,Z1221⟩,(R Z2475 u64 64),Z3840,Z5215⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5363 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1755,Z5847,Z1755,Z1755⟩,Z2764,(R Z4792 u90 90)⟩,⟨⟨(R u79 Z641 79),Z5474,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u57 Z2086 57),Z7731,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 Z3102 128),(R Z4937 u90 90)⟩,⟨⟨Z971,(R (R Z5672 u36 36) u100 100),Z971,Z971⟩,Z2278,Z3665,(R Z5080 u90 90)⟩,⟨⟨Z1385,Z5758,Z1385,Z1385⟩,(R u121 Z2542 121),Z3878,Z5264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5289,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z1418 28),Z5783,(R u28 Z1418 28),(R u28 Z1418 28)⟩,Z2632,Z4357⟩,⟨⟨Z481,(R Z5385 u90 90),Z481,Z481⟩,⟨Z1879,Z7073,Z1879,Z1879⟩,(R (R Z2899 u54 54) u64 64),Z4851⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5503,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,(R Z2157 u58 58),Z3378,(R (R Z4996 u36 36) u100 100)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z5696 u36 36) u100 100),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R u62 Z2351 62),Z3759,Z5150⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5315 u36 36) u90 90) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u79 Z1591 79),Z5805,(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2667,Z4741⟩,⟨⟨(R u79 Z538 79),(R Z5404 u90 90),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R Z1945 u54 54),Z7304,(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u57 Z2946 57),Z4876⟩,⟨⟨Z797,Z5566,Z797,Z797⟩,Z2210,Z3500,Z5026⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z5721,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,(R u79 Z2431 79),Z3806,(R Z5193 u90 90)⟩⟩,⟨⟨⟨Z293,(R Z5337 u90 90),Z293,Z293⟩,⟨(R u65 Z1701 65),Z5829,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2713 u100 100),(R Z4768 u90 90)⟩,⟨⟨(R Z597 u92 92),(R (R Z5449 u36 36) u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u7 Z1987 7),(R Z7551 u82 82),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3034 57),(R Z4905 u90 90)⟩,⟨⟨Z884,(R (R Z5658 u36 36) u100 100),Z884,Z884⟩,Z2246,Z3594,Z5051⟩,⟨⟨(R u57 Z1239 57),Z5741,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2480 u64 64),Z3859,Z5233⟩⟩,⟨⟨⟨(R u65 Z431 65),(R Z5367 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1759 u100 100),Z5854,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2825,(R Z4797 u90 90)⟩,⟨⟨Z657,Z5479,Z657,Z657⟩,⟨(R u57 Z2099 57),Z7809,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),(R Z4944 u90 90)⟩,⟨⟨Z1006,(R (R Z5676 u36 36) u100 100),Z1006,Z1006⟩,(R Z2289 u100 100),Z3707,(R Z5084 u90 90)⟩,⟨⟨(R (R Z1389 u89 89) u92 92),Z5763,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u121 Z2550 121),Z3882,Z5270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5294,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5790,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2646,(R (R Z4475 u36 36) u100 100)⟩,⟨⟨(R Z490 u90 90),(R Z5390 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1903,Z7081,Z1903,Z1903⟩,(R u128 Z2909 128),Z4856⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5523 u36 36) u100 100),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,(R Z2162 u58 58),Z3415,Z5004⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z5702 u36 36) u100 100),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u62 Z2360 62),Z3775,Z5166⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5320 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u32 Z1614 32),Z5811,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2677,Z4746⟩,⟨⟨(R u28 Z565 28),(R Z5409 u90 90),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1951,Z7458,Z1951,Z1951⟩,(R u121 Z2956 121),Z4881⟩,⟨⟨(R u1 Z817 1),Z5572,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2223,Z3527,Z5034⟩,⟨⟨(R u7 Z1145 7),Z5726,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2454,Z3826,(R Z5199 u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z5354 u36 36) u90 90) u100 100),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1712,Z5835,Z1712,Z1712⟩,Z2731,Z4780⟩,⟨⟨(R u79 Z626 79),Z5460,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z2044,(R Z7566 u82 82),Z2044,Z2044⟩,(R u121 Z3058 121),(R Z4921 u90 90)⟩,⟨⟨Z938,(R (R Z5663 u36 36) u100 100),Z938,Z938⟩,Z2254,Z3619,Z5063⟩,⟨⟨(R u57 Z1248 57),Z5747,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u57 Z2509 57),Z3863,(R (R Z5251 u36 36) u100 100)⟩⟩,⟨⟨⟨Z452,(R Z5371 u90 90),Z452,Z452⟩,⟨(R Z1764 u100 100),Z5860,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u63 Z2836 63),Z4811⟩,⟨⟨(R Z677 u30 30),Z5484,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u121 Z2119 121),Z7843,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4948 u90 90)⟩,⟨⟨(R Z1019 u82 82),(R (R Z5681 u36 36) u100 100),(R Z1019 u82 82),(R Z1019 u82 82)⟩,Z2295,Z3713,Z5100⟩,⟨⟨(R u32 (R u28 Z1395 28) 32),Z5768,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,Z2576,Z3886,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5300,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5794,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,Z2657,Z4635⟩,⟨⟨(R Z514 u15 15),(R Z5394 u90 90),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R (R Z1920 u69 69) u103 103),Z7127,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u128 Z2922 128),Z4864⟩,⟨⟨(R u79 Z754 79),Z5540,(R u79 Z754 79),(R u79 Z754 79)⟩,(R (R Z2183 u110 110) u122 122),Z3451,Z5013⟩,⟨⟨Z1082,Z5710,Z1082,Z1082⟩,(R u62 Z2367 62),Z3782,Z5170⟩⟩,⟨⟨⟨Z247,(R Z5324 u90 90),Z247,Z247⟩,⟨(R u1 Z1666 1),Z5818,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2694,Z4753⟩,⟨⟨Z581,(R Z5415 u90 90),Z581,Z581⟩,⟨(R (R Z1971 u110 110) u118 118),Z7483,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u63 (R u57 Z3019 57) 63),Z4886⟩,⟨⟨(R u65 Z856 65),Z5579,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2237,Z3563,Z5039⟩,⟨⟨(R u32 Z1196 32),Z5730,(R u32 Z1196 32),(R u32 Z1196 32)⟩,Z2461,Z3830,(R Z5204 u90 90)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R (R Z5358 u36 36) u90 90) u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1735 u36 36),Z5841,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2743 u54 54) u61 61),(R Z4788 u90 90)⟩,⟨⟨Z632,Z5468,Z632,Z632⟩,⟨(R (R Z2077 u100 100) u103 103),Z7687,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,Z3071,Z4929⟩,⟨⟨Z958,(R (R Z5667 u36 36) u100 100),Z958,Z958⟩,Z2269,Z3635,(R (R (R Z5076 u36 36) u90 90) u100 100)⟩,⟨⟨(R (R Z1313 u30 30) u58 58),Z5754,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u57 Z2522 57),Z3874,(R (R Z5256 u36 36) u100 100)⟩⟩,⟨⟨⟨Z460,(R Z5376 u90 90),Z460,Z460⟩,⟨(R Z1788 u36 36),Z5869,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2872 u103 103) u127 127),(R (R Z4840 u36 36) u100 100)⟩,⟨⟨Z689,Z5490,Z689,Z689⟩,⟨(R u121 Z2126 121),Z7851,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u128 (R u126 Z3302 126) 128),Z4962⟩,⟨⟨Z1023,(R (R Z5687 u36 36) u100 100),Z1023,Z1023⟩,(R Z2319 u61 61),Z3722,(R (R Z5130 u36 36) u100 100)⟩,⟨⟨(R u32 (R u28 Z1401 28) 32),Z5772,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R (R Z2586 u54 54) u58 58),(R (R (R Z4265 u36 36) u90 90) u100 100),Z5279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5286,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5779,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R (R (R Z2611 u82 82) u118 118) u122 122),(R Z4303 u90 90)⟩,⟨⟨Z473,(R Z5382 u90 90),Z473,Z473⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),Z7065,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,Z2884,(R (R Z4845 u36 36) u100 100)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5497,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z2145,Z3326,(R (R Z4991 u36 36) u100 100)⟩,⟨⟨Z1056,(R (R Z5693 u36 36) u100 100),Z1056,Z1056⟩,(R (R Z2344 u110 110) u125 125),Z3739,(R (R Z5135 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5307,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5800,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2664,Z4733⟩,⟨⟨(R u79 Z526 79),(R Z5400 u90 90),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1925,Z7171,Z1925,Z1925⟩,(R u57 Z2940 57),Z4870⟩,⟨⟨(R u32 Z777 32),Z5555,(R u32 Z777 32),(R u32 Z777 32)⟩,Z2189,Z3488,Z5018⟩,⟨⟨Z1105,Z5715,Z1105,Z1105⟩,(R u63 Z2407 63),Z3801,Z5187⟩⟩,⟨⟨⟨Z290,(R Z5334 u90 90),Z290,Z290⟩,⟨(R u65 Z1695 65),Z5825,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2703,Z4761⟩,⟨⟨(R Z593 u92 92),(R (R Z5446 u36 36) u100 100),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u7 Z1981 7),(R Z7519 u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u63 (R u57 Z3031 57) 63),Z4898⟩,⟨⟨Z879,(R (R Z5655 u36 36) u100 100),Z879,Z879⟩,Z2242,Z3589,Z5045⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5736,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,(R Z2477 u64 64),Z3841,Z5218⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5364 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1756,Z5848,Z1756,Z1756⟩,(R (R Z2766 u118 118) u125 125),(R Z4793 u90 90)⟩,⟨⟨Z644,Z5475,Z644,Z644⟩,⟨(R u57 Z2089 57),Z7791,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 Z3103 128),(R (R (R Z4940 u36 36) u90 90) u100 100)⟩,⟨⟨(R u28 Z987 28),(R (R Z5673 u36 36) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,Z2280,Z3675,(R Z5081 u90 90)⟩,⟨⟨Z1386,Z5759,Z1386,Z1386⟩,(R u121 Z2544 121),Z3879,Z5265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5290,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1447,Z5784,Z1447,Z1447⟩,Z2634,Z4383⟩,⟨⟨Z484,(R Z5386 u90 90),Z484,Z484⟩,⟨Z1888,Z7075,Z1888,Z1888⟩,(R (R Z2900 u54 54) u64 64),Z4852⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5504,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,(R Z2159 u58 58),Z3382,(R (R Z4998 u36 36) u100 100)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R (R Z5698 u36 36) u100 100),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R u62 Z2354 62),Z3760,Z5153⟩⟩,⟨⟨⟨Z181,(R Z5316 u90 90),Z181,Z181⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5807,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,Z2668,Z4742⟩,⟨⟨Z546,(R Z5405 u90 90),Z546,Z546⟩,⟨(R Z1948 u54 54),(R Z7402 u82 82),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u57 Z2947 57),Z4877⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5567,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,Z2212,Z3505,Z5029⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z5722,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,(R u79 Z2434 79),Z3808,(R (R (R Z5196 u36 36) u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5338 u90 90),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u65 Z1703 65),Z5830,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R Z2715 u100 100),(R (R Z4772 u36 36) u100 100)⟩,⟨⟨(R Z598 u92 92),(R (R Z5451 u36 36) u100 100),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u7 Z1990 7),(R Z7558 u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3046 121),Z4913⟩,⟨⟨Z885,(R (R Z5659 u36 36) u100 100),Z885,Z885⟩,Z2248,Z3595,Z5052⟩,⟨⟨(R u57 Z1242 57),Z5743,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u128 Z2488 128),Z3860,(R (R Z5248 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z436 u89 89),(R Z5368 u90 90),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R Z1760 u100 100),Z5855,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2826,(R (R Z4801 u36 36) u100 100)⟩,⟨⟨Z663,Z5481,Z663,Z663⟩,⟨(R u121 Z2112 121),Z7810,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u63 Z3228 63),(R Z4945 u90 90)⟩,⟨⟨Z1015,(R (R Z5677 u36 36) u100 100),Z1015,Z1015⟩,(R Z2290 u100 100),Z3708,(R Z5085 u90 90)⟩,⟨⟨(R (R Z1390 u89 89) u92 92),Z5764,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u121 Z2551 121),Z3883,Z5271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5295,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5791,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2648,(R (R Z4489 u36 36) u100 100)⟩,⟨⟨(R Z491 u90 90),(R Z5391 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1905,(R Z7092 u82 82),Z1905,Z1905⟩,(R u128 Z2913 128),Z4860⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5525 u36 36) u100 100),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,Z2164,Z3418,Z5005⟩,⟨⟨Z1076,(R (R Z5703 u36 36) u100 100),Z1076,Z1076⟩,(R u62 Z2362 62),Z3776,Z5167⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5321 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5812,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2679,Z4747⟩,⟨⟨Z574,(R Z5410 u90 90),Z574,Z574⟩,⟨Z1954,Z7463,Z1954,Z1954⟩,(R u121 Z2961 121),Z4883⟩,⟨⟨(R u1 Z823 1),Z5574,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2232,Z3528,Z5036⟩,⟨⟨(R u7 Z1149 7),Z5727,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2455,Z3827,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R Z5355 u36 36) u90 90) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1729,Z5838,Z1729,Z1729⟩,Z2735,Z4781⟩,⟨⟨(R u79 Z628 79),Z5461,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z2045,Z7628,Z2045,Z2045⟩,(R u121 Z3059 121),(R (R Z4925 u36 36) u100 100)⟩,⟨⟨Z940,(R (R Z5664 u36 36) u100 100),Z940,Z940⟩,Z2255,Z3620,Z5065⟩,⟨⟨(R u28 Z1290 28),Z5748,(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u57 Z2512 57),Z3866,(R (R Z5252 u36 36) u100 100)⟩⟩,⟨⟨⟨Z453,(R Z5373 u90 90),Z453,Z453⟩,⟨Z1765,Z5863,Z1765,Z1765⟩,(R u63 Z2839 63),(R (R Z4814 u36 36) u100 100)⟩,⟨⟨(R Z678 u30 30),Z5485,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u121 Z2121 121),Z7847,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4949 u90 90)⟩,⟨⟨(R (R Z1020 u82 82) u92 92),(R (R Z5683 u36 36) u100 100),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,Z2297,Z3715,(R (R Z5103 u36 36) u100 100)⟩,⟨⟨(R u28 Z1398 28),Z5769,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R (R Z2581 u54 54) u58 58),(R Z4059 u90 90),Z5275⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5301,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5796,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2660,Z4659⟩,⟨⟨(R u79 Z520 79),(R Z5395 u90 90),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R (R Z1921 u69 69) u103 103),Z7144,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z2923,Z4865⟩,⟨⟨Z758,Z5544,Z758,Z758⟩,(R (R Z2185 u110 110) u122 122),Z3452,Z5014⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5711,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u62 Z2368 62),Z3783,Z5173⟩⟩,⟨⟨⟨Z265,(R Z5325 u90 90),Z265,Z265⟩,⟨(R u1 Z1672 1),Z5819,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2696,(R (R Z4756 u36 36) u100 100)⟩,⟨⟨Z583,Z5429,Z583,Z583⟩,⟨(R Z1972 u110 110),Z7486,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u57 Z3020 57),Z4889⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z5582,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,Z2238,Z3564,Z5040⟩,⟨⟨(R u32 Z1197 32),Z5732,(R u32 Z1197 32),(R u32 Z1197 32)⟩,Z2463,Z3833,(R Z5205 u90 90)⟩⟩,⟨⟨⟨Z387,(R (R (R Z5359 u36 36) u90 90) u100 100),Z387,Z387⟩,⟨Z1743,Z5843,Z1743,Z1743⟩,(R (R Z2744 u54 54) u61 61),(R Z4789 u90 90)⟩,⟨⟨Z635,Z5469,Z635,Z635⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z7702,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,(R u28 Z3081 28),Z4932⟩,⟨⟨(R (R Z966 u67 67) u87 87),(R (R Z5668 u36 36) u100 100),(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,Z2271,Z3644,(R Z5077 u90 90)⟩,⟨⟨Z1341,Z5755,Z1341,Z1341⟩,(R u121 Z2535 121),Z3875,Z5258⟩⟩,⟨⟨⟨Z462,(R Z5377 u90 90),Z462,Z462⟩,⟨Z1805,(R Z6803 u82 82),Z1805,Z1805⟩,(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R Z4841 u36 36) u100 100)⟩,⟨⟨(R Z699 u94 94),Z5491,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u121 Z2128 121),(R u128 (R u126 Z3304 126) 128),Z4972⟩,⟨⟨Z1027,(R (R Z5688 u36 36) u100 100),Z1027,Z1027⟩,(R Z2320 u61 61),Z3733,(R (R Z5131 u36 36) u100 100)⟩,⟨⟨(R u32 (R u28 Z1405 28) 32),Z5774,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2589,(R (R (R Z4267 u36 36) u90 90) u100 100),Z5281⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5287,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5780,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,(R (R (R Z2612 u82 82) u118 118) u122 122),(R (R Z4321 u36 36) u100 100)⟩,⟨⟨Z477,(R Z5383 u90 90),Z477,Z477⟩,⟨(R (R Z1817 u67 67) u103 103),Z7069,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,Z2888,(R (R Z4846 u36 36) u100 100)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5499,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,Z2151,Z3335,(R (R Z4992 u36 36) u100 100)⟩,⟨⟨Z1058,(R (R Z5694 u36 36) u100 100),Z1058,Z1058⟩,(R (R Z2345 u110 110) u125 125),Z3756,(R (R Z5136 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5308,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5803,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,Z2665,(R Z4735 u90 90)⟩,⟨⟨Z529,(R Z5401 u90 90),Z529,Z529⟩,⟨Z1937,Z7172,Z1937,Z1937⟩,(R u57 Z2941 57),Z4872⟩,⟨⟨(R u79 Z785 79),Z5556,(R u79 Z785 79),(R u79 Z785 79)⟩,Z2194,Z3489,Z5019⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5717,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,(R u63 Z2413 63),Z3803,Z5188⟩⟩,⟨⟨⟨Z291,(R Z5335 u90 90),Z291,Z291⟩,⟨(R u65 Z1698 65),Z5826,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2705,Z4765⟩,⟨⟨(R Z595 u92 92),(R (R Z5447 u36 36) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u7 Z1984 7),(R Z7521 u82 82),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3032 57),Z4899⟩,⟨⟨Z882,(R (R Z5656 u36 36) u100 100),Z882,Z882⟩,Z2243,Z3591,Z5047⟩,⟨⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z5739,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,(R Z2478 u64 64),Z3854,Z5219⟩⟩,⟨⟨⟨(R u65 Z422 65),(R Z5365 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1757,Z5850,Z1757,Z1757⟩,(R (R Z2767 u118 118) u125 125),(R Z4795 u90 90)⟩,⟨⟨(R Z650 u69 69),Z5477,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u57 Z2095 57),Z7794,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 Z3114 128),(R Z4941 u90 90)⟩,⟨⟨Z1002,(R (R Z5674 u36 36) u100 100),Z1002,Z1002⟩,Z2281,Z3677,(R Z5082 u90 90)⟩,⟨⟨Z1387,Z5761,Z1387,Z1387⟩,(R u121 Z2547 121),Z3880,Z5266⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5292,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5786,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2635,Z4407⟩,⟨⟨(R Z487 u90 90),(R Z5387 u90 90),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1893,Z7077,Z1893,Z1893⟩,(R (R Z2902 u54 54) u64 64),Z4853⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5506,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,(R Z2160 u58 58),Z3386,(R (R Z5000 u36 36) u100 100)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R (R Z5699 u36 36) u100 100),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u62 Z2356 62),Z3762,Z5158⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),(R Z5317 u90 90),(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5808,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2671,Z4743⟩,⟨⟨Z547,(R Z5406 u90 90),Z547,Z547⟩,⟨(R Z1949 u54 54),(R Z7408 u82 82),(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4879⟩,⟨⟨Z811,Z5568,Z811,Z811⟩,Z2217,Z3521,Z5030⟩,⟨⟨(R u7 Z1135 7),Z5723,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u79 Z2440 79),Z3809,(R Z5197 u90 90)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z5352 u36 36) u90 90) u100 100),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u65 Z1704 65),Z5832,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z2717 u100 100),Z4776⟩,⟨⟨Z599,(R (R Z5452 u36 36) u100 100),Z599,Z599⟩,⟨(R u7 Z1996 7),(R Z7561 u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z3047 121),Z4917⟩,⟨⟨Z917,(R (R Z5660 u36 36) u100 100),Z917,Z917⟩,Z2249,Z3596,Z5054⟩,⟨⟨(R u57 Z1244 57),Z5744,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2502 u110 110),Z3861,(R (R Z5249 u36 36) u100 100)⟩⟩,⟨⟨⟨Z440,(R Z5369 u90 90),Z440,Z440⟩,⟨(R Z1761 u100 100),Z5857,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u63 Z2827 63),Z4805⟩,⟨⟨(R Z675 u30 30),Z5482,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u121 Z2115 121),Z7812,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u63 Z3231 63),(R Z4946 u90 90)⟩,⟨⟨(R (R Z1017 u82 82) u92 92),(R (R Z5678 u36 36) u100 100),(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R Z2293 u100 100),Z3710,(R Z5086 u90 90)⟩,⟨⟨(R (R Z1391 u89 89) u92 92),Z5765,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2556,Z3884,Z5272⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5296,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1487,Z5792,Z1487,Z1487⟩,Z2649,(R (R Z4491 u36 36) u100 100)⟩,⟨⟨(R Z492 u90 90),(R Z5392 u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨Z1914,Z7104,Z1914,Z1914⟩,Z2914,Z4861⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5528 u36 36) u100 100),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,Z2171,Z3424,Z5008⟩,⟨⟨Z1077,(R (R Z5705 u36 36) u100 100),Z1077,Z1077⟩,(R u62 Z2364 62),Z3778,Z5168⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5322 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5814,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2681,Z4748⟩,⟨⟨Z576,(R Z5412 u90 90),Z576,Z576⟩,⟨Z1957,Z7464,Z1957,Z1957⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z4884⟩,⟨⟨(R u65 Z849 65),Z5575,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2233,Z3531,Z5037⟩,⟨⟨Z1182,Z5728,Z1182,Z1182⟩,Z2456,Z3828,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R (R Z5356 u36 36) u90 90) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1732,Z5839,Z1732,Z1732⟩,(R (R Z2740 u54 54) u61 61),(R Z4784 u90 90)⟩,⟨⟨(R u79 Z629 79),Z5466,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R Z2053 u36 36),Z7659,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u121 Z3060 121),Z4926⟩,⟨⟨Z945,(R (R Z5665 u36 36) u100 100),Z945,Z945⟩,Z2258,Z3632,Z5066⟩,⟨⟨(R u28 Z1291 28),Z5750,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u57 Z2518 57),Z3868,(R (R Z5253 u36 36) u100 100)⟩⟩,⟨⟨⟨Z456,(R Z5374 u90 90),Z456,Z456⟩,⟨Z1779,Z5864,Z1779,Z1779⟩,(R u63 Z2840 63),(R (R Z4838 u36 36) u100 100)⟩,⟨⟨Z680,Z5486,Z680,Z680⟩,⟨(R u121 Z2123 121),Z7848,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4950 u90 90)⟩,⟨⟨(R Z1021 u92 92),(R (R Z5684 u36 36) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R Z2316 u61 61),Z3716,(R (R Z5128 u36 36) u100 100)⟩,⟨⟨(R u32 (R u28 Z1399 28) 32),Z5770,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R (R Z2582 u54 54) u58 58),Z4067,Z5277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5303,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5797,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,Z2661,Z4667⟩,⟨⟨Z522,(R Z5397 u90 90),Z522,Z522⟩,⟨(R Z1922 u69 69),Z7155,(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u128 Z2924 128),Z4866⟩,⟨⟨(R u32 Z770 32),Z5545,(R u32 Z770 32),(R u32 Z770 32)⟩,(R Z2186 u122 122),Z3454,Z5015⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5712,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2401,Z3784,Z5174⟩⟩,⟨⟨⟨Z267,(R (R (R Z5328 u36 36) u90 90) u100 100),Z267,Z267⟩,⟨(R u65 Z1689 65),Z5820,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2697,Z4757⟩,⟨⟨Z585,(R (R Z5443 u36 36) u100 100),Z585,Z585⟩,⟨(R (R Z1974 u110 110) u118 118),Z7487,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z3021 57),Z4891⟩,⟨⟨Z873,Z5584,Z873,Z873⟩,Z2239,Z3566,Z5042⟩,⟨⟨(R u32 Z1200 32),Z5733,(R u32 Z1200 32),(R u32 Z1200 32)⟩,Z2469,Z3835,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R (R Z5360 u36 36) u90 90) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1744,Z5844,Z1744,Z1744⟩,(R Z2745 u61 61),(R Z4790 u90 90)⟩,⟨⟨(R u79 Z637 79),Z5471,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z7727,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,(R u28 Z3091 28),Z4933⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5669 u36 36) u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,Z2272,Z3647,(R Z5078 u90 90)⟩,⟨⟨(R u28 Z1342 28),Z5756,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u121 Z2538 121),Z3876,Z5260⟩⟩,⟨⟨⟨Z466,(R Z5378 u90 90),Z466,Z466⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6886,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z4842 u36 36) u100 100)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5492,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z2131,(R u128 (R (R Z3315 u96 96) u127 127) 128),Z4973⟩,⟨⟨Z1032,(R (R Z5689 u36 36) u100 100),Z1032,Z1032⟩,(R Z2321 u61 61),Z3735,(R (R Z5132 u36 36) u100 100)⟩,⟨⟨(R u32 (R u28 Z1406 28) 32),Z5775,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R (R Z2607 u118 118) u122 122),(R Z4269 u90 90),Z5282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25444 ok25444)
