import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s22867 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1116985074618548264) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62125695672337) (lf 8412724221582542372950) (lf 62125695672337) (lf 62125695672337)) (lf 1585320401457348696) (lf 3539307)) (node (node (lf 1812127763) (lf 12080332852) (lf 1812127763) (lf 1812127763)) (node (lf 12685058221) (lf 96765278486576) (lf 12685058221) (lf 12685058221)) (lf 61030211084363) (lf 12214255627)) (node (node (lf 86322065875085) (lf 1026920777712959542) (lf 86322065875085) (lf 86322065875085)) (node (lf 100344827939107644646129676) (lf 6494001601647080685604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1859795) (lf 1026919677798285336)) (node (node (lf 127004935774371) (lf 8265096220299510841420) (lf 127004935774371) (lf 127004935774371)) (lf 8191327264458147414166) (lf 3162383) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 11543461932) (lf 13221601413) (lf 13221601413)) (node (lf 4094074931) (lf 123152416637018) (lf 4094074931) (lf 4094074931)) (lf 7181459491) (lf 3449251)) (node (node (lf 99516339626131) (lf 9150539922645040398388) (lf 99516339626131) (lf 99516339626131)) (node (lf 15235342531) (lf 7010483398720960593928) (lf 15235342531) (lf 15235342531)) (lf 7315693613) (lf 16644104312)) (node (node (lf 12819095703) (lf 136353133035596) (lf 12819095703) (lf 12819095703)) (node (lf 16040714439) (lf 7969903263730184568880) (lf 16040714439) (lf 16040714439)) (lf 8523800663) (lf 15435874328)) (node (node (lf 2751766537) (lf 1008918473831350348) (lf 2751766537) (lf 2751766537)) (lf 123709622509781) (lf 3195197) (lf 9150539909450900865052))) (node (node (node (lf 614411) (lf 8265096202707324796972) (lf 614411) (lf 614411)) (node (lf 105015642742935) (lf 9150621011627589025888) (lf 105015642742935) (lf 105015642742935)) (lf 1099008066820014244) (lf 3473791)) (node (node (lf 118209782210711) (lf 9150620987438333214772) (lf 118209782210711) (lf 118209782210711)) (node (lf 125908377182341) (lf 7969714092754625363980) (lf 125908377182341) (lf 125908377182341)) (lf 110620845065368920025317422) (lf 123154362794074)) (node (node (lf 15235063971) (lf 131955757547606) (lf 15235063971) (lf 15235063971)) (lf 6107619411) (lf 140754200477940) (lf 1080981565829988376)) (node (node (lf 1417261) (lf 1117004866230616140) (lf 1417261) (lf 1417261)) (lf 6510321755) (lf 3490133) (lf 819747498272145448))) (node (node (node (lf 1433735) (lf 9150611975841031946284) (lf 1433735) (lf 1433735)) (node (lf 8120508441) (lf 1117019159881777254) (lf 8120508441) (lf 8120508441)) (lf 1108012517094375590) (lf 94564040146955)) (node (node (lf 1269787) (lf 12214845494) (lf 1269787) (lf 1269787)) (node (lf 1777863) (lf 720658410730946582) (lf 1777863) (lf 1777863)) (lf 17248952497) (lf 85770362912792)) (node (node (lf 95119098552453) (lf 126459138850916) (lf 95119098552453) (lf 95119098552453)) (lf 117112149942421) (lf 1941693) (lf 8456585240)) (node (node (lf 4228259887) (lf 1008922873220038740) (lf 4228259887) (lf 4228259887)) (lf 1008927826794610844) (lf 3375461) (lf 8265096200508301541416)))) (node (node (node (node (lf 1204359) (lf 98967589650476) (lf 1204359) (lf 1204359)) (node (lf 97318390276241) (lf 9150611998930776129622) (lf 97318390276241) (lf 97318390276241)) (lf 1585320401323098144) (lf 3408241)) (node (node (lf 14161191059) (lf 12080463924) (lf 14161191059) (lf 14161191059)) (node (lf 69823216672815) (lf 118755511042136) (lf 69823216672815) (lf 69823216672815)) (lf 109412288176133265261412394) (lf 14228185172)) (node (node (lf 8117414157133615890572) (lf 8855473083357955145782) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8707854107422429315212) (lf 855774096133701668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 958549) (lf 12214255640)) (node (node (lf 127005875298467) (lf 9150539935839179931724) (lf 127005875298467) (lf 127005875298467)) (lf 9076798001593970114710) (lf 3490077) (lf 126454307012636))) (node (node (node (lf 7231862348606289805445) (lf 11543593004) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 33538661720085) (lf 125352782102618) (lf 33538661720085) (lf 33538661720085)) (lf 15504007363) (lf 3219847)) (node (node (lf 117108525670533) (lf 8855401024664405458996) (lf 117108525670533) (lf 117108525670533)) (node (lf 1613893) (lf 738665112659066888) (lf 1613893) (lf 1613893)) (lf 16175177901) (lf 112157300195339)) (node (node (lf 53328528793629) (lf 123159530176596) (lf 53328528793629) (lf 53328528793629)) (node (lf 1974479) (lf 1071964470836527172) (lf 1974479) (lf 1974479)) (lf 7986667575) (lf 1032216)) (node (node (lf 7046766601) (lf 8486529206778466173004) (lf 7046766601) (lf 7046766601)) (lf 136904298930391) (lf 3162439) (lf 9150620974244193681436))) (node (node (node (lf 95118293049477) (lf 963864884297777196) (lf 95118293049477) (lf 95118293049477)) (node (lf 135252682399894) (lf 1117015861346893920) (lf 135252682399894) (lf 135252682399894)) (lf 57731273252903) (lf 1105944)) (node (node (lf 963870386419851398) (lf 9150666023434607001652) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12027736546106338197510) (lf 7969687075554907602964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131957436235950) (lf 123154362876000)) (node (node (lf 1017906985415508131) (lf 15301640282) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 14430134467) (lf 1007723) (lf 126450683035672)) (node (node (lf 24741897609229) (lf 9150548947436481200212) (lf 24741897609229) (lf 24741897609229)) (lf 6510321749) (lf 3490135) (lf 117659019165736))) (node (node (node (lf 1695919) (lf 94566456573996) (lf 1695919) (lf 1695919)) (node (lf 12752224410) (lf 1117024657439916144) (lf 12752224410) (lf 12752224410)) (lf 66527500755045) (lf 1116987273641295883)) (node (node (lf 10671579283) (lf 918834387998048310) (lf 10671579283) (lf 10671579283)) (node (lf 1777801) (lf 792716004769005590) (lf 1777801) (lf 1777801)) (lf 974947) (lf 963862685005709336)) (node (node (lf 125905424130181) (lf 15301853284) (lf 125905424130181) (lf 125905424130181)) (lf 9002984002601856041108) (lf 14093884496544902529086) (lf 92369446043676)) (node (node (lf 11879702699) (lf 1035944470984310868) (lf 11879702699) (lf 11879702699)) (lf 69825498701911) (lf 3506533) (lf 8855401018067335692328)))) (node (node (node (node (lf 1597587) (lf 8855247897879028072492) (lf 1597587) (lf 1597587)) (node (lf 1080961229026328744) (lf 1035945570495938646) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 141302345441441) (lf 3359091)) (node (node (lf 945840594210685075) (lf 918833286070501428) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 105015575691422) (lf 7010429355525432049672) (lf 105015575691422) (lf 105015575691422)) (lf 7584194667) (lf 15033491552)) (node (node (lf 6375858207) (lf 116561923440716) (lf 6375858207) (lf 6375858207)) (node (lf 1695947) (lf 8781442903887011250214) (lf 1695947) (lf 1695947)) (lf 2007253) (lf 1116992771199516696)) (node (node (lf 8486322024707362447494) (lf 9150548943038434689100) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 48934106603545) (lf 3440941) (lf 10470015004))) (node (node (node (lf 1368199) (lf 7822338316140471222316) (lf 1368199) (lf 1368199)) (node (lf 134153036538004) (lf 126452293746778) (lf 134153036538004) (lf 134153036538004)) (lf 107598678076773038304280644) (lf 3441021)) (node (node (lf 954848892909928580) (lf 1080962874132348980) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125907840311491) (lf 747672311913824264) (lf 125907840311491) (lf 125907840311491)) (lf 1080994217999302828) (lf 1008922873824018516)) (node (node (lf 123705863954589) (lf 131955623329876) (lf 123705863954589) (lf 123705863954589)) (node (lf 15101173905) (lf 999917871512141912) (lf 15101173905) (lf 15101173905)) (lf 16577781975) (lf 963886874261880856)) (node (node (lf 96768366002340) (lf 8855473095452583051340) (lf 96768366002340) (lf 96768366002340)) (lf 16711950553) (lf 3293515) (lf 94569274638376))) (node (node (node (lf 918828891648401540) (lf 94565114265644) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691421721) (lf 1080989262411546724) (lf 3691421721) (lf 3691421721)) (lf 131407143526567) (lf 10470088732)) (node (node (lf 2214797335) (lf 117659958689846) (lf 2214797335) (lf 2214797335)) (node (lf 15503843527) (lf 720657311219318804) (lf 15503843527) (lf 15503843527)) (lf 1974385) (lf 136348502524010)) (node (node (lf 55528894341157) (lf 16643981402) (lf 55528894341157) (lf 55528894341157)) (lf 48933972254741) (lf 893021) (lf 123153758814232)) (node (node (lf 90673421238059478307602444) (lf 116555346821204) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 6241820701) (lf 3473755) (lf 126455112319016))) (node (node (node (lf 9731940489) (lf 100067638165556) (lf 9731940489) (lf 9731940489)) (node (lf 1548349) (lf 882782501033508876) (lf 1548349) (lf 1548349)) (lf 66527500754985) (lf 98965106933812)) (node (node (lf 18143888236557) (lf 954863185017077814) (lf 18143888236557) (lf 18143888236557)) (node (lf 99739700883462732043010058) (lf 891795196571336726) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1007699) (lf 11543085080)) (node (node (lf 6641602578041397330052) (lf 15436071014) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 52232775721031) (lf 17249018081) (lf 7822194192156302082076)) (node (node (lf 11745452199) (lf 9150666041026793046100) (lf 11745452199) (lf 11745452199)) (lf 123710025162911) (lf 3457383) (lf 1116985074618417192)))) (node (node (node (node (lf 10000343173) (lf 8855256905078282829868) (lf 10000343173) (lf 10000343173)) (node (lf 1080961228892078224) (lf 1080981566769725526) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6913040483) (lf 3252619)) (node (node (lf 46731190542357) (lf 9150503893848021368884) (lf 46731190542357) (lf 46731190542357)) (node (lf 14161584323) (lf 7969669054559328321544) (lf 14161584323) (lf 14161584323)) (lf 7584194661) (lf 15435874315)) (node (node (lf 14966595743) (lf 125358016593996) (lf 14966595743) (lf 14966595743)) (node (lf 13893198023) (lf 8191246172719034187814) (lf 13893198023) (lf 13893198023)) (lf 8121147495) (lf 14362001432)) (node (node (lf 3288670247) (lf 112157300310092) (lf 3288670247) (lf 3288670247)) (lf 66526963769429) (lf 3309875) (lf 9150503880653881835548))) (node (node (node (lf 756683911430455428) (lf 918828889097732140) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3691405335) (lf 1117024657037197402) (lf 3691405335) (lf 3691405335)) (lf 1099008066820260036) (lf 3359103)) (node (node (lf 1237015) (lf 8855446060660679245876) (lf 1237015) (lf 1237015)) (node (lf 14295801989) (lf 855758702970912776) (lf 14295801989) (lf 14295801989)) (lf 69826572574823) (lf 1008923973335646294)) (node (node (lf 123156108116112) (lf 123159664394326) (lf 123156108116112) (lf 123156108116112)) (lf 1080987069697327248) (lf 8121147481) (lf 1117009263874179096)) (node (node (lf 96768365985928) (lf 1117004865827848268) (lf 96768365985928) (lf 96768365985928)) (lf 104576584825608357357961242) (lf 3375445) (lf 8855247895680004816936))) (node (node (node (lf 1302673) (lf 8855446056262632734764) (lf 1302673) (lf 1302673)) (node (lf 8120623129) (lf 1117018060370149476) (lf 8120623129) (lf 8120623129)) (lf 135805189808295) (lf 918828887084204043)) (node (node (lf 1677893641) (lf 126456051843126) (lf 1677893641) (lf 1677893641)) (node (lf 8486466157489704943750) (lf 1071938082557460500) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1657386792527921200) (lf 10469212184)) (node (node (lf 99517413499043) (lf 15033253984) (lf 99517413499043) (lf 99517413499043)) (lf 102762974726248130400518164) (lf 2105581) (lf 1117019159478976536)) (node (node (lf 8707709976289488486564) (lf 8486511196778003169364) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15101304989) (lf 3408225) (lf 11275321384))) (node (node (node (lf 11879456905) (lf 819754096684089396) (lf 11879456905) (lf 11879456905)) (node (lf 1423171020843745308) (lf 1071944680097038368) (lf 1423171020843745308) (lf 1423171020843745308)) (lf 66528037642281) (lf 1080962875676033076)) (node (node (lf 85837127663781805736280084) (lf 1035927976699183158) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13691871426) (lf 792721502327144480) (lf 13691871426) (lf 13691871426)) (lf 111830139851395718072385586) (lf 12080021528)) (node (node (lf 8412526040113757855876) (lf 136355548954736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 119311441748119) (lf 3449251) (lf 8855247889082935050268)) (node (node (lf 16040452263) (lf 1035945568885227606) (lf 16040452263) (lf 16040452263)) (lf 123160269275294) (lf 3391851) (lf 8855464068462118993960))))) (node (node (node (node (node (lf 1204357) (lf 9150666016837537234984) (lf 1204357) (lf 1204357)) (node (lf 11215841098488869093392) (lf 8486511197877514797142) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12986944728738600517664) (lf 3285391)) (node (node (lf 3422773267) (lf 123157382692916) (lf 3422773267) (lf 3422773267)) (node (lf 12685058205) (lf 1103512763877933126) (lf 12685058205) (lf 12685058205)) (lf 61030076604459) (lf 1035927978913873974)) (node (node (lf 8117414157133615939732) (lf 8855464076158700388406) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906480325) (lf 747687705076613156) (lf 15906480325) (lf 15906480325)) (lf 135256306630866) (lf 1035926877187244056)) (node (node (lf 100617059377319) (lf 8486457149184428113996) (lf 100617059377319) (lf 100617059377319)) (lf 9076798002144061571222) (lf 3244303) (lf 10469720092))) (node (node (node (lf 11074183301) (lf 123156845821996) (lf 11074183301) (lf 11074183301)) (node (lf 3557187605) (lf 1117015860944044122) (lf 3557187605) (lf 3557187605)) (lf 15504023779) (lf 3473785)) (node (node (lf 117108525670547) (lf 963869282344288308) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161633475) (lf 7969714090555602108424) (lf 14161633475) (lf 14161633475)) (lf 7315497005) (lf 1106046)) (node (node (lf 14966579351) (lf 13691240524) (lf 14966579351) (lf 14966579351)) (node (lf 16040845519) (lf 972874283515314224) (lf 16040845519) (lf 16040845519)) (lf 8523800631) (lf 868376)) (node (node (lf 7046766629) (lf 8855446073854818779212) (lf 7046766629) (lf 7046766629)) (lf 14564384981) (lf 3244351) (lf 85769021243420))) (node (node (node (lf 1155085) (lf 8486457131592242069548) (lf 1155085) (lf 1155085)) (node (lf 135802505322647) (lf 1035951068054077536) (lf 135802505322647) (lf 135802505322647)) (lf 1892455) (lf 3506559)) (node (node (lf 819742003734659206) (lf 1035926878798266420) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8412670172895966150788) (lf 5903633724897170210836) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192058063) (lf 136348502523994)) (node (node (lf 11476983971) (lf 136353804124246) (lf 11476983971) (lf 11476983971)) (lf 14430150867) (lf 136905708437720) (lf 1117010363385823256)) (node (node (lf 26941055131685) (lf 8265105231896812109908) (lf 26941055131685) (lf 26941055131685)) (lf 6241869909) (lf 3359063) (lf 819747499614322728))) (node (node (node (lf 1695879) (lf 1035922479409578028) (lf 1695879) (lf 1695879)) (node (lf 1405189058061565992) (lf 1117024657037197418) (lf 1405189058061565992) (lf 1405189058061565992)) (lf 1108016365720617126) (lf 1008900883591462956)) (node (node (lf 10404098780955983101962) (lf 7822338321638029361206) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1777861) (lf 7969741119849947774998) (lf 1777861) (lf 1777861)) (lf 1153054011731837104) (lf 819747494782369816)) (node (node (lf 125905692598437) (lf 15301689444) (lf 125905692598437) (lf 125905692598437)) (lf 121510599237781) (lf 1810621) (lf 1117024657037197336)) (node (node (lf 7449485359) (lf 1035944469642133588) (lf 7449485359) (lf 7449485359)) (lf 1826911) (lf 3391845) (lf 8855392010868080934952)))) (node (node (node (node (lf 1335431) (lf 7527082324569524437036) (lf 1335431) (lf 1335431)) (node (lf 132503030833321) (lf 1026938371241181270) (lf 132503030833321) (lf 132503030833321)) (lf 123710025179297) (lf 3441009)) (node (node (lf 10403111059) (lf 131953475846196) (lf 10403111059) (lf 10403111059)) (node (lf 1432179319744348190) (lf 7969624018563054534664) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 109412288167125515646877738) (lf 14362402902)) (node (node (lf 4228128799) (lf 1035927978309894198) (lf 4228128799) (lf 4228128799)) (node (lf 5302214727) (lf 7969903257133114802212) (lf 5302214727) (lf 5302214727)) (lf 958517) (lf 954863182198259736)) (node (node (lf 127005875364007) (lf 954875279644983372) (lf 127005875364007) (lf 127005875364007)) (lf 1777753) (lf 3522845) (lf 10469851164))) (node (node (node (lf 581639) (lf 131952938975276) (lf 581639) (lf 581639)) (node (lf 93091568025196665124454420) (lf 126450951569498) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 15504007331) (lf 3375485)) (node (node (lf 117110136348821) (lf 9150548929844295155764) (lf 117110136348821) (lf 117110136348821)) (node (lf 55531042086981) (lf 6494001586253917896712) (lf 55531042086981) (lf 55531042086981)) (lf 15906676941) (lf 1080976068271767563)) (node (node (lf 53328528777241) (lf 125358553464916) (lf 53328528777241) (lf 53328528777241)) (node (lf 1843405) (lf 999907975907491910) (lf 1843405) (lf 1843405)) (lf 16712130791) (lf 112157300195352)) (node (node (lf 97318121824421) (lf 1026932872340865100) (lf 97318121824421) (lf 97318121824421)) (lf 16711885015) (lf 3211591) (lf 1080949679992946716))) (node (node (node (lf 112710479093893) (lf 8265105209906579554348) (lf 112710479093893) (lf 112710479093893)) (node (lf 135252212498582) (lf 8855473108646722584676) (lf 135252212498582) (lf 135252212498582)) (lf 61029808136231) (lf 117656804573208)) (node (node (lf 7896026205551422750854) (lf 1116991672091082804) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14430036163) (lf 7010483405318030360596) (lf 14430036163) (lf 14430036163)) (lf 131957436039342) (lf 1117015861950873696)) (node (node (lf 1351717) (lf 15435874394) (lf 1351717) (lf 1351717)) (lf 14430134419) (lf 1007707) (lf 8456454168)) (node (node (lf 33538393350181) (lf 963886876946251860) (lf 33538393350181) (lf 33538393350181)) (lf 6510321741) (lf 3359067) (lf 11275026472))) (node (node (node (lf 927837191354318982) (lf 9150666019036560490540) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 104466222497946) (lf 720652914045222924) (lf 104466222497946) (lf 104466222497946)) (lf 57731273498665) (lf 12080701492)) (node (node (lf 86871888846994) (lf 7896161326730020814902) (lf 86871888846994) (lf 86871888846994)) (node (lf 118760544960648) (lf 7969849206241004863510) (lf 118760544960648) (lf 118760544960648)) (lf 974931) (lf 1008898681950502936)) (node (node (lf 99517413499013) (lf 15435907174) (lf 99517413499013) (lf 99517413499013)) (lf 9003002017000365523092) (lf 14093884496544902398014) (lf 9150341751067296202780)) (node (node (lf 11879702695) (lf 1080980466318524500) (lf 11879702695) (lf 11879702695)) (lf 69825498701903) (lf 3359079) (lf 9150548923247225389096)))) (node (node (node (node (lf 1597603) (lf 100067101294636) (lf 1597603) (lf 1597603)) (node (lf 8855234388183685070992) (lf 1080981565830152278) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 17248821409) (lf 3391859)) (node (node (lf 1220629) (lf 8265060178308352278580) (lf 1220629) (lf 1220629)) (node (lf 5033746499) (lf 7969660047360073564168) (lf 5033746499) (lf 5033746499)) (lf 7315742821) (lf 15301927012)) (node (node (lf 10805829787) (lf 117661435084876) (lf 10805829787) (lf 10805829787)) (node (lf 1695943) (lf 7969849215037097885734) (lf 1695943) (lf 1695943)) (lf 2007221) (lf 100064014286872)) (node (node (lf 8486322024707295297670) (lf 963882478899740748) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 66526963769431) (lf 3457325) (lf 7822338307344378200092))) (node (node (node (lf 1630343) (lf 918828888023990316) (lf 1630343) (lf 1630343)) (node (lf 134152566636692) (lf 131948912394330) (lf 134152566636692) (lf 134152566636692)) (lf 107598678076773038304280612) (lf 3473789)) (node (node (lf 954862087519248530) (lf 1116991671688183860) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 14295867589) (lf 7969786148149640167432) (lf 14295867589) (lf 14295867589)) (lf 1957999) (lf 1035944471588290644)) (node (node (lf 88521290514576) (lf 136353669906516) (lf 88521290514576) (lf 88521290514576)) (node (lf 1974497) (lf 1071975465952804952) (lf 1974497) (lf 1974497)) (lf 16577781943) (lf 1008922871206674456)) (node (node (lf 792726454291169416) (lf 9150621000632472748108) (lf 792726454291169416) (lf 792726454291169416)) (lf 1117015867454570708) (lf 3375437) (lf 9150359772062875484200))) (node (node (node (lf 918828892453707908) (lf 1080958476085837868) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 8120623157) (lf 1117018059967381604) (lf 8120623157) (lf 8120623157)) (lf 127008828350631) (lf 11275395112)) (node (node (lf 1677910025) (lf 12214550582) (lf 1677910025) (lf 1677910025)) (node (lf 15503909063) (lf 8781370836397368541204) (lf 15503909063) (lf 15503909063)) (lf 1657386792662171752) (lf 136347495776267)) (node (node (lf 95119098552483) (lf 1032282) (lf 95119098552483) (lf 95119098552483)) (lf 102762974726248130400632900) (lf 892989) (lf 125351439925272)) (node (node (lf 97318390292645) (lf 1117009263874228308) (lf 97318390292645) (lf 97318390292645)) (lf 6241755165) (lf 3490139) (lf 11275157544))) (node (node (node (lf 10805715085) (lf 7896026217641687826484) (lf 10805715085) (lf 10805715085)) (node (lf 4094074925) (lf 720657312494387220) (lf 4094074925) (lf 4094074925)) (lf 66528037642341) (lf 1008905281637974068)) (node (node (lf 15944730714125) (lf 8486466144289054965814) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291179273090748661770) (lf 972859989864153110) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 811091) (lf 954857684640038936)) (node (node (lf 8412526040113757855906) (lf 16107044970) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 52232775720983) (lf 17248952545) (lf 774704904928591900)) (node (node (lf 12819226795) (lf 1080980467258097748) (lf 12819226795) (lf 12819226795)) (lf 123160269340878) (lf 3178857) (lf 9150593959243499175976)))) (node (node (node (node (lf 11074084997) (lf 112161729380396) (lf 11074084997) (lf 11074084997)) (node (lf 3691421747) (lf 1117010363788755030) (lf 3691421747) (lf 3691421747)) (lf 7181475939) (lf 3375481)) (node (node (lf 46732801155093) (lf 918833288486420532) (lf 46732801155093) (lf 46732801155093)) (node (lf 15235326147) (lf 8191029983444245594120) (lf 15235326147) (lf 15235326147)) (lf 7584194637) (lf 868359)) (node (node (lf 10671579287) (lf 126457528238156) (lf 10671579287) (lf 10671579287)) (node (lf 14966972619) (lf 999890383721447462) (lf 14966972619) (lf 14966972619)) (lf 8121147479) (lf 737304)) (node (node (lf 2751782921) (lf 1080976068271882316) (lf 2751782921) (lf 2751782921)) (lf 53332287332377) (lf 3424565) (lf 8265096193911231774748))) (node (node (node (lf 106507) (lf 8855355984270085161004) (lf 106507) (lf 106507)) (node (lf 4228309031) (lf 131949851967578) (lf 4228309031) (lf 4228309031)) (lf 1099008066820260004) (lf 3383707)) (node (node (lf 47832447000599) (lf 9150593965840568942644) (lf 47832447000599) (lf 47832447000599)) (node (lf 15369543813) (lf 972852293282758664) (lf 15369543813) (lf 15369543813)) (lf 62129856897103) (lf 1035945571099918422)) (node (node (lf 1335331) (lf 125358687682646) (lf 1335331) (lf 1335331)) (lf 1728595) (lf 8121032793) (lf 116556688949272)) (node (node (lf 1400875) (lf 112158642618444) (lf 1400875) (lf 1400875)) (lf 104576584825608357357895706) (lf 3391829) (lf 100066832859176))) (node (node (node (lf 1433745) (lf 9150593961442522431532) (lf 1433745) (lf 1433745)) (node (lf 3557105689) (lf 1117019159479009382) (lf 3557105689) (lf 3557105689)) (lf 1108016365720846534) (lf 954857688062918700)) (node (node (lf 2214797321) (lf 12214681654) (lf 2214797321) (lf 2214797321)) (node (lf 1630405) (lf 7010483406417541988374) (lf 1630405) (lf 1630405)) (lf 17248952559) (lf 1026906483658555416)) (node (node (lf 125905692565667) (lf 131956428636256) (lf 125905692565667) (lf 125905692565667)) (lf 121510599237843) (lf 2105565) (lf 126452293746712)) (node (node (lf 8707709976289488486540) (lf 1008922871877861460) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14832804045) (lf 3440993) (lf 8855355982071061905448))) (node (node (node (lf 1187977) (lf 112162266251316) (lf 1187977) (lf 1187977)) (node (lf 1548469) (lf 1103490771497566246) (lf 1548469) (lf 1548469)) (lf 13282160193960349040680) (lf 98965107228724)) (node (node (lf 85837127663780156267462668) (lf 1080963973643976758) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 13826089154) (lf 972865487422292000) (lf 13826089154) (lf 13826089154)) (lf 2007251) (lf 954862082686615576)) (node (node (lf 1368103) (lf 16107159664) (lf 1368103) (lf 1368103)) (lf 135804250415255) (lf 3482023) (lf 100066027552796)) (node (node (lf 16040583343) (lf 117654858448982) (lf 16040583343) (lf 16040583343)) (lf 1008928926440472734) (lf 3441003) (lf 9150611973642008690728))))) (node (node (node (node (node (lf 1335429) (lf 1080956278002286632) (lf 1335429) (lf 1335429)) (node (lf 97318524526761) (lf 8855446079352376918102) (lf 97318524526761) (lf 97318524526761)) (lf 1585320401457348640) (lf 3309935)) (node (node (lf 10134659219) (lf 125356405981236) (lf 10134659219) (lf 10134659219)) (node (lf 12684992669) (lf 999910175803162698) (lf 12684992669) (lf 12684992669)) (lf 109412288176133265261609034) (lf 13691314252)) (node (node (lf 8117414157133615939724) (lf 9150611981338590085174) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 13758931085) (lf 7969759141945038684196) (lf 13758931085) (lf 13758931085)) (lf 991349) (lf 1080962874132037656)) (node (node (lf 127005338443943) (lf 954875278302806092) (lf 127005338443943) (lf 127005338443943)) (lf 9076770979996205891734) (lf 3293467) (lf 123155772080156))) (node (node (node (lf 13221666949) (lf 125355869110316) (lf 13221666949) (lf 13221666949)) (node (lf 4094074917) (lf 123153758814298) (lf 4094074917) (lf 4094074917)) (lf 15369789635) (lf 3506553)) (node (node (lf 117110136283283) (lf 8265105214304626065460) (lf 117110136283283) (lf 117110136283283)) (node (lf 15235375299) (lf 720650714149552136) (lf 15235375299) (lf 15235375299)) (lf 16175177957) (lf 954875280248963148)) (node (node (lf 14966841503) (lf 117661971955796) (lf 14966841503) (lf 14966841503)) (node (lf 15101190349) (lf 999895881279586352) (lf 15101190349) (lf 15101190349)) (lf 7986798679) (lf 16107044888)) (node (node (lf 3288670217) (lf 9150593979034708475980) (lf 3288670217) (lf 3288670217)) (lf 136903762043093) (lf 3277119) (lf 8412724189696705167388))) (node (node (node (lf 42334217805837) (lf 954857686116761644) (lf 42334217805837) (lf 42334217805837)) (node (lf 104465886920854) (lf 1117015860944126048) (lf 104465886920854) (lf 104465886920854)) (lf 61029942616135) (lf 94560952975371)) (node (node (lf 963857191810515078) (lf 1116991671688314932) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1630279) (lf 7010438369321756573716) (lf 1630279) (lf 1630279)) (lf 132507192058031) (lf 9060728922)) (node (node (lf 15235080355) (lf 14362329174) (lf 15235080355) (lf 15235080355)) (lf 14295916739) (lf 140754200461528) (lf 117656200593432)) (node (node (lf 33538393350187) (lf 963886875604074580) (lf 33538393350187) (lf 33538393350187)) (lf 6241869901) (lf 3408215) (lf 112161460944936))) (node (node (node (lf 1433759) (lf 1080958476085968940) (lf 1433759) (lf 1433759)) (node (lf 12819194011) (lf 131949851967594) (lf 12819194011) (lf 12819194011)) (lf 9076870067985174806694) (lf 94565113888779)) (node (node (lf 10671595675) (lf 918834385582129206) (lf 10671595675) (lf 10671595675)) (node (lf 1613961) (lf 8191102048734865047574) (lf 1613961) (lf 1613961)) (lf 974965) (lf 11274616856)) (node (node (lf 99517145063557) (lf 131956697071716) (lf 99517145063557) (lf 99517145063557)) (lf 9003002018649834406084) (lf 1153055660864929980) (lf 131949851967512)) (node (node (lf 4228243499) (lf 8855473099850629562452) (lf 4228243499) (lf 4228243499)) (lf 53332690034775) (lf 3424613) (lf 9150539916047970631720)))) (node (node (node (node (lf 1597575) (lf 7822230229749414133804) (lf 1597575) (lf 1597575)) (node (lf 132503030800529) (lf 8855473100950141190230) (lf 132503030800529) (lf 132503030800529)) (lf 123709890961569) (lf 3457393)) (node (node (lf 14161207443) (lf 136351522422836) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 5534689829625983565832) (lf 12819292335) (lf 12819292335)) (lf 109412288176132714901618730) (lf 737287)) (node (node (lf 6375612447) (lf 1080963973644107830) (lf 6375612447) (lf 6375612447)) (node (lf 7449731147) (lf 8781623046772594769956) (lf 7449731147) (lf 7449731147)) (lf 2040053) (lf 963870381587218456)) (node (node (lf 6715398561535624495238) (lf 963882476483821644) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 53332287348821) (lf 3178785) (lf 131951865233436))) (node (node (node (lf 1122439) (lf 136350985551916) (lf 1122439) (lf 1122439)) (node (lf 103915996881045) (lf 1080990361923141722) (lf 103915996881045) (lf 103915996881045)) (lf 1035953273856082082) (lf 3391869)) (node (node (lf 117110136283269) (lf 963869284760207412) (lf 117110136283269) (lf 117110136283269)) (node (lf 14295802051) (lf 7010510420318724866056) (lf 14295802051) (lf 14295802051)) (lf 15906676909) (lf 112159246762060)) (node (node (lf 53328528744465) (lf 126458065109076) (lf 53328528744465) (lf 53328528744465)) (node (lf 1974477) (lf 8781650087062056714310) (lf 1974477) (lf 1974477)) (lf 16712130775) (lf 1080976068271767576)) (node (node (lf 92919941079177) (lf 8855464088253328293964) (lf 92919941079177) (lf 92919941079177)) (lf 15101272277) (lf 3227975) (lf 9150666010240467468316))) (node (node (node (lf 112711552966797) (lf 9150548925446248644652) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220062870) (lf 9150621013826612281444) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 108203214782563847118798918) (lf 123154362794008)) (node (node (lf 18143619768341) (lf 112162400469046) (lf 18143619768341) (lf 18143619768341)) (node (lf 15503777987) (lf 7969714097152671875092) (lf 15503777987) (lf 15503777987)) (lf 1080995317645164718) (lf 123154363039840)) (node (node (lf 55528357437477) (lf 868442) (lf 55528357437477) (lf 55528357437477)) (lf 963886882651390098) (lf 1007709) (lf 1035951066443415576)) (node (node (lf 90673421238059478307651620) (lf 1008922871206723668) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6510321693) (lf 3391835) (lf 123156577386536))) (node (node (node (lf 3288473613) (lf 1080958477025542188) (lf 3288473613) (lf 3288473613)) (node (lf 12617859226) (lf 720652914447876108) (lf 12617859226) (lf 12617859226)) (lf 66528037642343) (lf 12080021515)) (node (node (lf 1286173) (lf 954863183674900534) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 8191210135125922136086) (lf 1663051) (lf 1663051)) (lf 974899) (lf 1116985074618007576)) (node (node (lf 125906229502117) (lf 131956831289446) (lf 125906229502117) (lf 125906229502117)) (lf 9003002018649834291348) (lf 14093884496544365527102) (lf 6641602571436743295004)) (node (node (lf 12819243183) (lf 1117009263874359380) (lf 12819243183) (lf 12819243183)) (lf 69825498701855) (lf 3408231) (lf 963862687690440744)))) (node (node (node (node (lf 873787397950718084) (lf 8412535047308448284716) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1080961229026328720) (lf 1117010363385987158) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 9445746397716005191840) (lf 3424627)) (node (node (lf 46732801122323) (lf 918833287144243252) (lf 46732801122323) (lf 46732801122323)) (node (lf 13356277955) (lf 5903633718300100444168) (lf 13356277955) (lf 13356277955)) (lf 7315742797) (lf 15301640203)) (node (node (lf 10805829783) (lf 13690945612) (lf 10805829783) (lf 10805829783)) (node (lf 1827023) (lf 8191210143922015158310) (lf 1827023) (lf 1827023)) (lf 2023543) (lf 13690830872)) (node (node (lf 1384489) (lf 1008918473160212556) (lf 1384489) (lf 1384489)) (lf 53332287348761) (lf 3522861) (lf 918820091930968092))) (node (node (node (lf 11342520453) (lf 8265060173910305767468) (lf 11342520453) (lf 11342520453)) (node (lf 1098981675319459988) (lf 136347495776346) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 107598678076771388835266596) (lf 3506557)) (node (node (lf 954862087049461892) (lf 98964502954036) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15369609413) (lf 792708308187611144) (lf 15369609413) (lf 15369609413)) (lf 62129856929895) (lf 116557293273172)) (node (node (lf 123156108132508) (lf 14228111444) (lf 123156108132508) (lf 123156108132508)) (node (lf 1843345) (lf 1071978764487688286) (lf 1843345) (lf 1843345)) (lf 16577650871) (lf 1026937269984591896)) (node (node (lf 92919873962120) (lf 1035940072937799756) (lf 92919873962120) (lf 92919873962120)) (lf 52233044189259) (lf 3457357) (lf 98967321215016))) (node (node (node (lf 81605370723245044590002182) (lf 1116987273641672748) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691323417) (lf 9150666049822886068324) (lf 3691323417) (lf 3691323417)) (lf 135805726941351) (lf 11543830572)) (node (node (lf 5972893719) (lf 123157516910646) (lf 5972893719) (lf 5972893719)) (node (lf 127008023044291) (lf 7969849205141493235732) (lf 127008023044291) (lf 127008023044291)) (lf 13577312605488510992432) (lf 9060728938)) (node (node (lf 99517145063587) (lf 125359358771296) (lf 99517145063587) (lf 99517145063587)) (lf 102762974726248130400632852) (lf 761917) (lf 1080989262411497496)) (node (node (lf 103915728511141) (lf 116556688998484) (lf 103915728511141) (lf 103915728511141)) (lf 15101305045) (lf 3318163) (lf 131952670539816))) (node (node (node (lf 1187981) (lf 8855256909476329340980) (lf 1187981) (lf 1187981)) (node (lf 4094074909) (lf 999887086058979360) (lf 4094074909) (lf 4094074909)) (lf 62129454227497) (lf 1035926879402246196)) (node (node (lf 18143888187405) (lf 9150548930943806783542) (lf 18143888187405) (lf 18143888187405)) (node (lf 113263389532354) (lf 1071939182069088278) (lf 113263389532354) (lf 113263389532354)) (lf 811059) (lf 1080958476085461016)) (node (node (lf 8412490009117514285188) (lf 16643981418) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 103367511432038939215151174) (lf 141303889133792) (lf 98966515908636)) (node (node (lf 16040452267) (lf 1117009264277127252) (lf 16040452267) (lf 16040452267)) (lf 1008928926440472734) (lf 3228009) (lf 1008898683964227624)))) (node (node (node (node (lf 10000375941) (lf 116559775957036) (lf 10000375941) (lf 10000375941)) (node (lf 11289650596080848748562) (lf 1026943867054456922) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 7181492323) (lf 3408249)) (node (node (lf 46732801187861) (lf 8412670159695316156468) (lf 46732801187861) (lf 46732801187861)) (node (lf 13624729795) (lf 675614717875765256) (lf 13624729795) (lf 13624729795)) (lf 7584194605) (lf 1106026)) (node (node (lf 12819095707) (lf 13691076684) (lf 12819095707) (lf 12819095707)) (node (lf 16040714443) (lf 8781650069469870669862) (lf 16040714443) (lf 16040714443)) (lf 8121147447) (lf 15033171992)) (node (node (lf 7046766631) (lf 1117004865827717196) (lf 7046766631) (lf 7046766631)) (lf 66526426865689) (lf 3522869) (lf 8412670146501176623132))) (node (node (node (lf 221195) (lf 9150503889449974857772) (lf 221195) (lf 221195)) (node (lf 4228309015) (lf 136347898544218) (lf 4228309015) (lf 4228309015)) (lf 1099004218327990436) (lf 3408255)) (node (node (lf 100615985488019) (lf 1008905281033994292) (lf 100615985488019) (lf 100615985488019)) (node (lf 125908377247941) (lf 7969660049559096819724) (lf 125908377247941) (lf 125908377247941)) (lf 62129856897071) (lf 117656804737110)) (node (node (lf 11208532131) (lf 126458199326806) (lf 11208532131) (lf 11208532131)) (lf 5839167571) (lf 13872496543863466164312) (lf 117653784674328)) (node (node (lf 11745452195) (lf 9150666036628746534988) (lf 11745452195) (lf 11745452195)) (lf 104576584816600607743361050) (lf 3424597) (lf 8412535045109425029160))) (node (node (node (lf 1695889) (lf 1026915280154820652) (lf 1695889) (lf 1695889)) (node (lf 8120606761) (lf 9150666050922397696102) (lf 8120606761) (lf 8120606761)) (lf 1108016365720846502) (lf 954857684640038923)) (node (node (lf 5972959257) (lf 131953610063926) (lf 5972959257) (lf 5972959257)) (node (lf 14564253893) (lf 7969714098252183502870) (lf 14564253893) (lf 14564253893)) (lf 16175194289) (lf 1080949679992307736)) (node (node (lf 125906229436579) (lf 136354475212896) (lf 125906229436579) (lf 125906229436579)) (lf 119311307530437) (lf 2105533) (lf 131948912394264)) (node (node (lf 8707709974640019669132) (lf 8855446078252865290324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14832803997) (lf 3490145) (lf 9150503887250951602216))) (node (node (node (lf 1319057) (lf 116560312827956) (lf 1319057) (lf 1319057)) (node (lf 1548461) (lf 1103512761730449446) (lf 1548461) (lf 1548461)) (lf 13282196222757368004648) (lf 12214255623)) (node (node (lf 85837127663781805736230924) (lf 100064014581814) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12249124504285601153092) (lf 999887085186564128) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 2023651) (lf 963869282075574296)) (node (node (lf 56628540153895) (lf 16644030584) (lf 56628540153895) (lf 56628540153895)) (lf 118211661586583) (lf 3514795) (lf 112160655638556)) (node (node (lf 1450033) (lf 1080981565830021206) (lf 1450033) (lf 1450033)) (lf 122609909481630) (lf 3457387) (lf 8855473075661373751336))))) (node (node (node (node (node (lf 1597573) (lf 1116985075021316136) (lf 1597573) (lf 1597573)) (node (lf 132503030849705) (lf 9150593984532266614870) (lf 132503030849705) (lf 132503030849705)) (lf 1585320401457315872) (lf 3375473)) (node (node (lf 10403094675) (lf 126455917625396) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 134704670769240) (lf 1564735) (lf 1564735)) (lf 109412288176133265261609002) (lf 13690830859)) (node (node (lf 8117414155484147122316) (lf 1035927976967716918) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906480269) (lf 792723701350400036) (lf 15906480269) (lf 15906480269)) (lf 958565) (lf 98964502642712)) (node (node (lf 127005875314855) (lf 8855392030659290234956) (lf 127005875314855) (lf 127005875314855)) (lf 9076798002144061472918) (lf 3391773) (lf 125354795368476))) (node (node (node (lf 13221798021) (lf 126455380754476) (lf 13221798021) (lf 13221798021)) (node (lf 4094074901) (lf 1117018059967332442) (lf 4094074901) (lf 4094074901)) (lf 15369789603) (lf 3187075)) (node (node (lf 99516339626117) (lf 963869283418030132) (lf 99516339626117) (lf 99516339626117)) (node (lf 8338874188302428700867) (lf 6125057697579801018376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 16175177933) (lf 1008918475777507404)) (node (node (lf 1318945) (lf 14227816532) (lf 1318945) (lf 1318945)) (node (lf 1843407) (lf 1071953475720249392) (lf 1843407) (lf 1843407)) (lf 7986798647) (lf 16643981336)) (node (node (lf 7046832169) (lf 1008918475173527628) (lf 7046832169) (lf 7046832169)) (lf 15101272279) (lf 3547567) (lf 9150593952646429409308))) (node (node (node (lf 112710479126669) (lf 8855392013067104190508) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252682399910) (lf 9150666047623862812768) (lf 135252682399910) (lf 135252682399910)) (lf 61029942616103) (lf 196615)) (node (node (lf 963870385950048390) (lf 98964503085108) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12027664488512300269574) (lf 8191029990041315360788) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 131957436235982) (lf 1035951068658057312)) (node (node (lf 15235113123) (lf 15033172058) (lf 15235113123) (lf 15235113123)) (lf 14295916691) (lf 1040507) (lf 123151745499160)) (node (node (lf 33538124898341) (lf 8855401042256591503444) (lf 33538124898341) (lf 33538124898341)) (lf 6241869853) (lf 3424599) (lf 116559507521576))) (node (node (node (lf 1695903) (lf 1116987273641803820) (lf 1695903) (lf 1695903)) (node (lf 12752224426) (lf 136347898544234) (lf 12752224426) (lf 12752224426)) (lf 62129454243941) (lf 1080958476085461003)) (node (node (lf 10537361555) (lf 8855355989767643299894) (lf 10537361555) (lf 10537361555)) (node (lf 14564237449) (lf 747680008495218710) (lf 14564237449) (lf 14564237449)) (lf 1007735) (lf 954855485616750616)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 9003002018649834406036) (lf 14093884496544902529118) (lf 136347898544152)) (node (node (lf 7449600047) (lf 9150621005030519259220) (lf 7449600047) (lf 7449600047)) (lf 69825498701915) (lf 3457381) (lf 8265105207707556298792)))) (node (node (node (node (lf 1335443) (lf 810742498040643628) (lf 1335443) (lf 1335443)) (node (lf 797232803100295312) (lf 9150621006130030886998) (lf 797232803100295312) (lf 797232803100295312)) (lf 15101304993) (lf 3482023)) (node (node (lf 14161240211) (lf 12080627764) (lf 14161240211) (lf 14161240211)) (node (lf 12819292319) (lf 5903624711100845686792) (lf 12819292319) (lf 12819292319)) (lf 1941613) (lf 1106010)) (node (node (lf 2080595991) (lf 1080963974583681078) (lf 2080595991) (lf 2080595991)) (node (lf 7449862223) (lf 792724800862027814) (lf 7449862223) (lf 7449862223)) (lf 2007269) (lf 1026920777309929496)) (node (node (lf 8486285992611741450374) (lf 8265105227498765598796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 66526426882133) (lf 3375405) (lf 136349911810076))) (node (node (node (lf 1237127) (lf 11543756844) (lf 1237127) (lf 1237127)) (node (lf 134153036538020) (lf 1117019159478976602) (lf 134153036538020) (lf 134153036538020)) (lf 1876069) (lf 3416479)) (node (node (lf 810733704834072708) (lf 1008905279020679220) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15369543875) (lf 8191102041038283653128) (lf 15369543875) (lf 15369543875)) (lf 15906480301) (lf 963886877550231636)) (node (node (lf 10625473221738958618640) (lf 14227947604) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 16175079629) (lf 8781650089261079969866) (lf 16175079629) (lf 16175079629)) (lf 16712130743) (lf 112158642372632)) (node (node (lf 97318121808009) (lf 9150611993433217990732) (lf 97318121808009) (lf 97318121808009)) (lf 16711885013) (lf 3195211) (lf 1116978477951549468))) (node (node (node (lf 918820095555379332) (lf 963864886713696300) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3691421737) (lf 1035953267077333092) (lf 3691421737) (lf 3691421737)) (lf 108203214782563847118798886) (lf 136348502523928)) (node (node (lf 1677910037) (lf 116560447045686) (lf 1677910037) (lf 1677910037)) (node (lf 14430101703) (lf 8191075026037589147668) (lf 14430101703) (lf 14430101703)) (lf 131407076245678) (lf 131948912394251)) (node (node (lf 55528894308389) (lf 16107044954) (lf 55528894308389) (lf 55528894308389)) (lf 1744981) (lf 1007677) (lf 1117015860944044056)) (node (node (lf 90673421238057828838834188) (lf 1026937269984641108) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 6241820749) (lf 3440987) (lf 125355600674856))) (node (node (node (lf 3288604689) (lf 1116987274044571692) (lf 3288604689) (lf 3288604689)) (node (lf 12752076954) (lf 792710508485935116) (lf 12752076954) (lf 12752076954)) (lf 62129454243881) (lf 918833289090400308)) (node (node (lf 18143888236565) (lf 9150539923744552026166) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979623499) (lf 855766399552307222) (lf 58829979623499) (lf 58829979623499)) (lf 1007715) (lf 810742494416699416)) (node (node (lf 125906229436549) (lf 136354877866086) (lf 125906229436549) (lf 125906229436549)) (lf 1761367) (lf 17249018097) (lf 94568469331996)) (node (node (lf 16040468655) (lf 116556689129556) (lf 16040468655) (lf 16040468655)) (lf 69825364451415) (lf 3424615) (lf 1080956277062582312)))) (node (node (node (node (lf 9463472261) (lf 819749697295401004) (lf 9463472261) (lf 9463472261)) (node (lf 1080961229026295952) (lf 117656200757334) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1859683) (lf 3506547)) (node (node (lf 29139004497941) (lf 8855355988668131672116) (lf 29139004497941) (lf 29139004497941)) (node (lf 13624713411) (lf 7010438362724686807048) (lf 13624713411) (lf 13624713411)) (lf 7315742765) (lf 15436144742)) (node (node (lf 12819112095) (lf 123158993305676) (lf 12819112095) (lf 12819112095)) (node (lf 1958095) (lf 855775195645329446) (lf 1958095) (lf 1958095)) (lf 8523817079) (lf 14227767320)) (node (node (lf 2751782949) (lf 1035940071327088716) (lf 2751782949) (lf 2751782949)) (lf 66526426882073) (lf 3178801) (lf 8265060165114212745244))) (node (node (node (lf 11342585993) (lf 8412634126500250615852) (lf 11342585993) (lf 11342585993)) (node (lf 1499191) (lf 8456585306) (lf 1499191) (lf 1499191)) (lf 107598678076773038304034852) (lf 3539325)) (node (node (lf 954862087519248516) (lf 1008905279691817012) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 15369674949) (lf 7969849198544423469064) (lf 15369674949) (lf 15369674949)) (lf 69826572574827) (lf 117656804606038)) (node (node (lf 123156108132496) (lf 14362034262) (lf 123156108132496) (lf 123156108132496)) (lf 1974417) (lf 2039929) (lf 1080980466318344216)) (node (node (lf 96768366002312) (lf 1080976068272013388) (lf 96768366002312) (lf 96768366002312)) (lf 104576584825608357357961290) (lf 3490125) (lf 7822230227550390878248))) (node (node (node (lf 1187975) (lf 1008900881645305900) (lf 1187975) (lf 1187975)) (node (lf 8120623145) (lf 1080989263351119972) (lf 8120623145) (lf 8120623145)) (lf 131407143297191) (lf 11543085067)) (node (node (lf 2214797333) (lf 125356540198966) (lf 2214797333) (lf 2214797333)) (node (lf 127008023109831) (lf 972858890352525332) (lf 127008023109831) (lf 127008023109831)) (lf 1657386792662171696) (lf 774704900767711256)) (node (node (lf 125905424130211) (lf 126458870415456) (lf 125905424130211) (lf 125905424130211)) (lf 102762974726246480931749908) (lf 14020074998952721350716) (lf 1117018059967332376)) (node (node (lf 97318390243469) (lf 8412724220483030745172) (lf 97318390243469) (lf 97318390243469)) (lf 15101305037) (lf 3375457) (lf 136350717116456))) (node (node (node (lf 10805715081) (lf 9150404814656219037748) (lf 10805715081) (lf 10805715081)) (node (lf 4094009373) (lf 999887086461632544) (lf 4094009373) (lf 4094009373)) (lf 66527500738601) (lf 98965107064884)) (node (node (lf 33537319477269) (lf 963870384271835190) (lf 33537319477269) (lf 33537319477269)) (node (lf 13826097355) (lf 7969714100451206758426) (lf 13826097355) (lf 13826097355)) (lf 679987) (lf 94566456066072)) (node (node (lf 8412526040113556504708) (lf 1032298) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 103367511432038939215151126) (lf 3260675) (lf 8412526031313100505116)) (node (node (lf 12819226791) (lf 1026938369496268886) (lf 12819226791) (lf 12819226791)) (lf 123160269340830) (lf 3359083) (lf 8486529186987256873000)))) (node (node (node (node (lf 11074117765) (lf 117659287601196) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 1035951066443415642) (lf 1482805) (lf 1482805)) (lf 7181459523) (lf 3424633)) (node (node (lf 46732801122309) (lf 8855392017465150701620) (lf 46732801122309) (lf 46732801122309)) (node (lf 14161600707) (lf 7969687068957837836296) (lf 14161600707) (lf 14161600707)) (lf 7315693645) (lf 868363)) (node (node (lf 14966579355) (lf 131955086458956) (lf 14966579355) (lf 14966579355)) (node (lf 14966972615) (lf 855780693203468336) (lf 14966972615) (lf 14966972615)) (lf 8523800679) (lf 15301640216)) (node (node (lf 3288670245) (lf 112158642487372) (lf 3288670245) (lf 3288670245)) (lf 66526963769369) (lf 3211577) (lf 8855392004271011168284))) (node (node (node (lf 352267) (lf 918828890439909420) (lf 352267) (lf 352267)) (node (lf 3691307031) (lf 1026943868799320160) (lf 3691307031) (lf 3691307031)) (lf 9003074083391570215076) (lf 3441023)) (node (node (lf 118209782145171) (lf 8855473082258443518004) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311429) (lf 7969687071156861091852) (lf 125907840311429) (lf 125907840311429)) (lf 69826438324327) (lf 117656804900950)) (node (node (lf 11476967587) (lf 14362165334) (lf 11476967587) (lf 11476967587)) (lf 6107603027) (lf 1153058410315284696) (lf 1008923970718318616)) (node (node (lf 95669055742114) (lf 1080976069211586636) (lf 95669055742114) (lf 95669055742114)) (lf 1810525) (lf 3473749) (lf 8486322021404397453352))) (node (node (node (lf 1302663) (lf 8855464070661142249516) (lf 1302663) (lf 1302663)) (node (lf 8120606745) (lf 1080990362862747750) (lf 8120606745) (lf 8120606745)) (lf 1071983720075411622) (lf 963864884028997643)) (node (node (lf 5972893705) (lf 136351656640566) (lf 5972893705) (lf 5972893705)) (node (lf 13356277897) (lf 8191075027137100775446) (lf 13356277897) (lf 13356277897)) (lf 16175177905) (lf 1116978477548142616)) (node (node (lf 99517413531813) (lf 15033417824) (lf 99517413531813) (lf 99517413531813)) (lf 119311307530389) (lf 1941725) (lf 136347495776280)) (node (node (lf 8707709976289488437388) (lf 9150593983432754987092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14832738461) (lf 3514795) (lf 7896161319033439420456))) (node (node (node (lf 1450129) (lf 117659824472116) (lf 1450129) (lf 1450129)) (node (lf 1548445) (lf 999895882152001584) (lf 1548445) (lf 1548445)) (lf 61030211084387) (lf 12214919222)) (node (node (lf 88521223397525) (lf 8486529194683838267446) (lf 88521223397525) (lf 88521223397525)) (node (lf 12249124504285601153036) (lf 1071944679627227168) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 2023635) (lf 98962086723608)) (node (node (lf 100616656707747) (lf 954875277229064268) (lf 100616656707747) (lf 100616656707747)) (lf 9076798002144061571270) (lf 3383707) (lf 116558702215196)) (node (node (lf 62125695672361) (lf 1117010363385856086) (lf 62125695672361) (lf 62125695672361)) (lf 1843297) (lf 3506539) (lf 9150620980841263448104))))))
set_option maxRecDepth 524288 in
private def p22867 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x109c212801497db17ac3084beb808200fc248848897d309f42b241e1878607825f3c595039d2f960b3822e976f2edc29e4be3827e06fa5f0c04100760bfa5efc041007e2f6a5eec0ab0469187e30f85fa97b7106c2434b6781560d9a0f0c33f077905c60018170809f07841454017802e013a150c50316ce00542128176853f0a8414f850297b30a0c117459b8b3608aa5ebc02f024201aa5eac12301852f4e001858c89c309fc13644df89c2137c2b24bb187b615925d7c3a306862e8a5d2c01b1749090e121850297572d9c0ba4b918142055400a4b4596ce05da5a1c31305b118ee0908baa8c6f0ad421c4635801e08c40bb46338b960eda318c01b0b190a6e14d82990a0518be2b7838680ef01dc00c858c8c5b18ac2ee84008c5316dc3154621818a186629a82468c2f151c5d846158a8e2eba307c547168512362a38b9088271434209448b8a921232244c5490911121e2a4848a890b152424344358a9212121ddc54b07750ede2a583b68593141c21a40e3807a038a015c02b05910bce02082f2858f00ac16342f180820bc2115c50b04550d66284835886af14241ab43558a120d522b3c5470acd0ef62a583bc8773152c1dc45fd8a962d121a9c50906a515a62a385688adb151c2b644378a0e10da218c507086110ce28384328a7f143429f45f58c4218522f7c6210bdd171e31085c68bcb18842f245df8c5e185a2c3c62f0b0d169e30c85f48b3b169c2ce45958b4e16522c5c5a70b1517762ef85dc8ba7177c2e945c98bbe17222e0c5df0b8116de2ef85b68b13177c2c445f78c1e17f22f8c60f0be116d630785b48bcf183c2f345778c7615da2f5c63b0bed175631d85ea843b175410e46058baa181213cc62904f1155e31b85568c5718d42ab46178c5a155a308c62b0aad168631985568b3318c42ab44f98c2e13e22bbc61109f109e62d08278843b166410e40018aee00025ddc54b177515ae2a3856a974b00b45d24b9f8a562e7a5c7c3dd171d1516286854496c314345b0443b8a1e10ea119c51304650636018818c832700c40c9418f8062063a0c8c03103210d9e2888366818700bc06140c9805e0322065c02f0195031e01780c6818b00bc06244398a1e10e2220c50f088110f6287843c887f143c21f436d8a220db21b4c51106d10d96288836486d714441b542358a2608d2117c513045d2d1e1418b468a8314342a045438a1a150a5e8c52b172d2dc62898b70967b00c459e4bab805e2eaa5e7c5750ac9164e30785928a7f0eac296853e85b300cc16c484987d221225e6c011058506be00d81ae9797004c1614bc9827a05d25e3c2d3070916be1f489f88b5716ac31485ae978b0084027401f803e014a309c31105f5180e317861309f1169630185a4978704fc0b84bc1855e2d725dfc023027a05c25dec059041d2eee1e0834107ca0ee25dcc1eb041d2ede2ab861d0c5e18b22d4c05900be16a22bec57d0b812ed631e85cd8c5e173230fc6210c3d2ece2e485df0c8516ee31785ba8ad714841f4856a8c7318ec31c8b9a807300b403d803896a713e42ab8b530c212ec65d6856a975f14145cd8bad8aae2d4c31c4ba996821782313c4f9175217822c1c153036101562c180548b5b18642d645a9803200e2037c06f0405163601680388b03189c2d4412f825e01542c0858c975702140614ba98c7618422fcc1f70495165e31e81798c5e17e20b9c173000a05e2101c20300aa165c2c0c6270b012e9e01881f7027a0632306c03103ee04f40c7457b8af618325a1c5170ad215fe5a1853c8af318e431f857f0af2181c2f784d50332113a109c07904252e9603b80389747144415983db06c92e860a28502973f14341d7853e8afb15f43124b9d879a04ac2014b9b8a2e2da2118c51304612e362ab8405171a18b25ccc52f170d2e5e286856f0a7d2e565b380149727100c284833d0bb616f41aa4b8f8a1a0d0c1d28b8e9723148c2b54b8f81560d9a5c6c62f0bb12da62a3856a8b37155c5b4859a8c2b185427c45bd8c4216f25c5c50d0a5615025c4c5b90b9718ec2e54b878a1a14fa5c2c375170716e42e1c63b0b852e06310859a96ff14a41ca8b7d81760dda5bdc1f1037d2de62a3856709a618e431d860696ef100430f86210bb52dd628784390abe0d924d7c13f04d926b6134826d027e0bd60f981be835f00b403c81af00710a7614e82f486330c6414e82fa935326a44d6846708e626ca4d6c9bd08d226c24d4c9af135a11b44d445458ae215125b9c27d04d92dc613d822e96df018c00a4b6d8a0e10dc5b5c5570bca2da6310863096cf05042814b6581120d325b1c4fd0a020e0a5b0c52b0a852d7e1f384048273021405841358272016409a4413876215121c3c50d0a890bd618c82f487030e1c27f8380881f104c207856487ef144c0b3844087e70fdc03383f2862b0c541fc44fb86920d2c27d822f16bb05bc0ae801496b70f7c142856496b30f7c2b24b57878a152c1778495076e2d562ab85cb16a718ec3154b518a9612541778488969f18742f1c62f0bc52d360e68b4b8aae164c307863287af0f5c2b24b498a960f1417783bc968f13ec0538230968b0f041dc4335864e0cd40354b438c362d0631d8638967f0d141a38014967b050c0f8819296770f042a583e506820eda59cc49b07960bf259bc7c907261f3229ec5050a79) (q (ReplayFast.packedGroup 6 0x15242858273008200ec2d085b505fd00f601e84ab0d0d00f634a848f007600fc01e84ef0b1e129c367866717be05441398be70c01163e277848f007600fc32c815104e61aa40e78c0317bd13be25484af0d5500f6277803d095e1a1a277c50b091e00ec01f815104e6073c2ca84ef091e00fc01d815104e6073c2c785eb17be16442f285590866119c239869917161b4a01ec50b0ab2123c32c86650a922f7c20d85fb0bfe17dc2f285bd0ba600f4334847319b100f601e865d0a7e197c3228661813631e201ec03d0082329419d83bd0cc133662d08225086513be277855699af14842b34cd587460d92669c27b04cd3346235814d094231120f5c1eb0321333e24c8430999b09ec1344ccb864604941fc40f3878603ca57bc2ab18b51e56422849d13d503ce1e883cf0f2903be07780f315ed2a4e2258a99019e2a4a664c3d506cd331e292851b0a422982662c5330846116a661c079042d33064f382ab136510de24c843700e3323c26a401780e2005a65fc13f02e932f6281829b0e2710ac00a457f8a2e15fc2b347078e261c1c129876696f7050c5bd4caf86360fe259ac281195d13261ec82850ae62cd20c9c13d0325131e26380690991310620c8c5f0972310262bc391072a0e5c4ef46af893e10c2327c64f0d620e4c357464f87320e3c35c464d84362d4a325c64d006600bc1c683990c96193c1c083e3080d2afe1e1833f06a503d662b840881df03d40778abe997714d41264cb9887232de280836a996b00cc018853108c10e26298838898f712e42264b59806600bc28084fd07112cd62548564965b0f0c63d4b2b8c3a16ec1ac4b1d8836124c2194b1b884610ea58cc50109fa0e12231c51316b1117e23184fd08bd2b0e28b856685e30a4c1784aaf82a2128421b4a9b894a10e254ac3c10c2d2a3e19e8352951b14b4266c033005e0d0c1c24407880e150c2038a8d0a560e1c2b784cd0d2d2a36031805f07f11aee06a8a948d6703445464683952a033c547444b81b603640698ac2880f1a0c32483af00be018c1d583fb155e0e2c0198031005a32cc65a8407089613740db865302fa19fa203c05f00c60fec017802d080d1a0e324805f00c60eac1fd83af071600bc01684cd196632d4203c6830d8e1acc35d8a9b067a049c2034aaf806200bc0168aaf01a62b92266c06300c200cc0188443099a112c58d8b19088a2c72225c44b1656111c596444b8892112c59a4c47988e175a65ac06300c200cc018852b0a82118c2b784ca996700c4017852f0495101e203810b82162dfa5acc28316b132c60e9820e97072e0c1a94caf82da08ba656c0330062181621184608217170c2eb404f8216013a2d8c27d04d11306033805d026d04be085812e85e70bcc26086050b611dde13f8b588e6b0d2415285028e0317dc2e846db8e021cd436d809b0f391cd604b809d0e691c06380877701322272655c5190a7932a61a18ca78a6a140a5a1cb4305d532961d78ba29947106c2184ca189220f9c65084f309d610d42cb856699430f9c24882191671327e28b853c986f0f2461b4c9d8ac2157c0828103003a014264dc4230871326629a837e992f126425b841b184210d259cc3c107ce0eda314c3cb0c522ce264ac4b5083a10d20edc285095e01340ed4c93855e0aec00a4bcd80062f32648c1fd09a9323e2f2860a991b16e4645c5c306ed149e293841d16a52c56576823f16292a6e05d8adf01b62a6a60acc5708050ec61d88b8687530ea460a4c89968215a2643c5c106a5321625285649907024c0834bc78a622f1a640c3d50742301207dc5570b1603ea63fc41b086531f61cd8c7b867e0d5263cc33d07220d5263bc5a10af6134a63ac5a10bce10c2639cbad0ad131c61f383b88afb15f41aa45f58bea18fa5f8cbf10b3131be60b835298db141429e861d0bc6177c277843281e703cc5604c6b83e2050c0c74c698a8e125c25f85df0c7a3182633c1470a053196281814704d9318e2ec84028817102c1fd4c618a3e15a255ac01118a62cfc05841a5834a2ad40cd8b0e834b069c0cc81a51561317e24c8c448c7318e430d4c5d859600525b3c3d907420d0c5b34c5b88360b2262cc4d5021f15ec31140e3976a0ee2040c10f0102038a62bc5dd0c553156013801498a710a4628c5330a05032e08d808b0195313e1418230989b1214625c2870376099a10cc5d30c8617442fb84b7086a13a42b342118432016c1084c498aaa310c1f485b9188f2d042b34b938aaa0e345c94ae3847a2b8a622c4190865310e19e838d06a931062278c3f8baa178261bc33d186d30f62aa838d07d215ac61dc403187317743214c37871a15ac1aa85bd0c7d30d61ea856498670f541b24c318a5e02de2b78540816702dc00180b2985f12dc2b44c2d850e15aa615c2b306d930a61b28c278a0210e20f9c1f3052130961b28c2389fe2e1a610c431183f17942fd4c1d8ade159260dc07500a130665c384fd0875305e2e0862a982b14b45c34c138b76178c21884f306a512262488488982314d41c44c0f8a6a0922606c2b706860da2605c2b706d930262b98564980f16842fb8486980b0d0c1b34c038bd6163a600c3ad06c92ffe15e843e891312dc2444bfd850e09a22c4c5890c552fee1f48bf98bb210025bac2b716e92fde213801497eb0f9c1dd4bf38b9e2fc62de835497df) (ReplayFast.packedGroup 6 0xa1c1354a0187de28026e2c25d04be1b92164cb810bca08ac6e282c89b87370c4ae4dcd884e055c21d4dcb894a326a6e4c5310a05362e2498d8a9b8f09644384dc58552024c1b54dc3879a1e3a6e0c28d04cd1e9e6e0879907961e9a6e0c3d3079a26926dfca491ada29023c2cdbd122e0f4c3c24dbd87960f343be4dbb8a6632f26dccb9b1b6f03845fe4597897e35b42cb8c609b6b27541e2898a9b671434297850296ef2ddc64f4d219a420dfa6d8c20b03bd36be6b685971b4136b625085de990f321c2f44dab867a27fa6bec151029e1ec26b3cd670ee9345613a8d7c992b0f4468a423984720dda4dac8e9192a26d2472c25311c936a6250882899ff151c2848cff10ce09cc67e4d97812608aa245c4bf0a3e122c31e8d970ad1369e13988209a6334c44be4da587860f244a34d898b4217dc6b68956891717340bc81e11b12122a460c8811106337c1f38da50ba623043218da09b4b337c1f385d30c8623c45614da38c562d4c2e0822306a9368625f851f0acd367e19f8c6e89f30aac609447f867e0f0c28b85490a12337c1f38bf319fe174c111864308fe13e26cec1871a15363e1398d8e9b37088c5a94cff8786142466f8cff16a92fde1398bf69b330f0c4a34d97850e099a4cac3c3079e0f244ca4d958b96337a6c9c85117e6215a6c4c1bb1b113646070826a9b1f05446a64d8d84be1bc26a8c26d1aa203aa6c5c49710493626070826c9b0f0cb4188c31105ed2fde2a48bf697b706ec5ed4d8589ee08aa6adcd5b0bd1360e1f4856697ef0f3c0e445a7888210ec15f8bf680ab169c02a4d818a66092a637c50918dd35de2848d770c5535fe45d88ab0ad6232a6bec2730edd34561e48784808f011c68a4d7b8ade25d26bcc25b0de135de2e086609aeb07d41334d73989615a26b0c8cb097e2302106c20d040e01aa478cd61111d1aae5bd82468603094c47841c985561254284862b0b321aac2db85e50602072433340fb8946011407d4d718b4217dc6b64d6f8a5e15022c5c4930b1535b620e84bf086935ae24b8495101535a62b78b8a9acf09dc4044d6584e620724d5c5e50ccd20de41b84a1093e20e241bc85d094626aa2c5c497092a20da07ec557008a162c07e479b9696073a3cbc929079a1dfa3c9c7971aca1e4c1e5879a9acb0f341e989808f2f0f3c1e483d10f2d358e0798d628f431e841e989889ac724441e9877e9abf357c1154d61897e221a6afc4f706ad35763578b4f193d356e2e083589ab3094c4704be798262f9a00bc1b9002e077a600c4951801305e60b83589aaf14c422d4d5587d230524fbc33f067a27da6a9c953167625126a8c28f04cd353e29086169a9b152420d84931a972dac2194d498a6211926a3c25f0e39351605180149a87163c30f8d089a83105c21c4d3f87de0eda69ec52107de185a69dcc3908012a3654687869a7312dc1f7857e96bf2d7c4444d3787d227da36ac5fb0bca328a01fc03f06d51af635e83e90da934d62e68bf89a67190c6784d3184ba1f62697c25f0e2d34b612f87289a57097c3924d2984a6234a693c25d0fc1349612f87229a4714342b885649a43140422d4d1f8692005268ec25f0e3d2f6e2498bda9a37097c38d4d19919233ec45d4d17896e134a68ac0b5020d344e0c3845e85f70c4421c82a505f53446296837e9a1f065c2274d0d8b8217a262dc14718b5342e299824699ff0cfc1cc8cdf19fe173a681cd03111934262368caa9a0f140427e837e9a0b0ad464d4b8996762e242094d0384ea1e3a680c31d099533fe2de822706a933f65338a3519eb151c67a4bf399be0cfc1cc8bf299f722cc32f88ca99f3108c67645898b1203f267bc163088133d65aa8cde980310746004cf387ce337c5da8cf18a3e12e42b34ce599ca27aa677c52d07560dfa676c52b08b533ae4b984b912d533a613a878299cf09d43c64ce58972278a3d5c7ab013a27aa671c2750f21279625b84bf13c91b8604e809b0dc11cd6286852d0e69338625b84bf117d337e19f8b3899bb005466dc34b0a05336619f81e117120d4a501c3ef140532be042824a99530d2c05f8c109943027404d86d8983b143460e4c958436149a63ec4b513d1122e20e84bf091531ee25b84730afd11fe23f856698bf327c29e851b1159316e09f843a989317043128c9e988712dc30748a7918e15ac4534c418bee19042b44b918a8e2e42450c5050a122282603c4b918c1300e13a8784980315246034bf58716150a5f6c5470bbe2f9e30e8c9e97c3307c2194bdf84ba1f4a5c8c48909222fb25afc2750f152bde30e853c951b04ac38f48ed90fa09d43bf487984a6235a398c2e108bd1b4e12988ec8d9f0e4c39846ab8a92124c20d8c0681f7142413a809d01f51aa612988da8d33145c28e8515049a21e2179c30d05e51a560b28b908c6b021431a468788ce3102336c51f18f519a62908c488ccf124c57b4665878631f232fc4b71941102e2888ca88433124410c41198232102a32ec3c117e9196624d8be08caf0f045af464587aa3002300c11f195d17fe08a80c48b6b124c62d458f89223252277c46718bd104e1e48c42875315c420942ff874a2a32020c571075100fe04380ae807719b401d869e807b05440e7403b891e00f4277803b095a195a01dc03d091e010401d803f0b1e121c2ff85b705fd163e20d869489df))) (q (ReplayFast.packedGroup 6 0xc6c4a34859875e150a425c3dd0a02109c2128d4506d50c6e15b89591a8e0c6c14b83dd131a263c2aa827310b2216c41a83a505de212a4c7c8e50a8e142c1ee827f132e12dc6ee85a10c2217dc5a085cb04d626941d2898f07de335a135c4b705de2d443d5843503760a1c279826b01c22d224cbc5471346291c17783c5074a184450285cb13c5263625588f987ba0c2413f88fd020223e247ec9ad088123e62558cb891ef151c17783c51722168430881bb0bee2d0413382870f552396248849710b1218e25b861d0c3605e45a08489076a2b0a1d2c343074a0d92300c4b908da134a18dc947052e0c6c4ac88230c020bbc48b47a392ba094c46a4601856e125c13985470a16372c6ee8d888637087c34884a507ba09fc28782bd0612012c21c84410a0213f44d680e705410a5e13f8297063618041fc8777824a09a214bc21f052d1c1e2558d048b5f143c255877685f70a1c43242ed84fe143c25583df179d0a5e14b882f052e218c17d8d8710420bb418cc65f10550a5e431831904fe0bec2a4850b1b0e0bb413984970b5e0a5c6888cfd05ee0c7467c8707133e168430885f70b9633ba383c54907121c1c1e585a10c2217dc5a08d6d145a23e44fc84b70a46360a383c98d1bda265a1c4c3c116710a5e6c382fb10c616bc24b82730a92142c176829711ca168430885f70b960e2459d87a287130c646c382ed11fa163c67e82f705f2019c00882a301860e241288706871323dc1c4890a91fb243c53482590ec923961e087a3947a094c47e4297892e09cc1ee827f0a92142c17688e50b42155c2fb859d16721e8c25b8cfd086a0be420b84f505460a5c1b580930456052c21e4b398a9218442e585a10bee0f9c32e8b3901c213cc27584870c2e06ec6e748e587960f0467e88e51bd533f67008a0d89560af421c48fb87d20e4c2bf47a391f6094c51c45af892e09cc18c85490a160bb42d78d1110ca0a1c1468d0119f21e8c2d086110bee2d042e58a0d19df320c2c78a3116762842641ca3b16762862506c5970ad61eac50647a38782254c1e0831919f2125c1768597129516be24b827307ba09fc28785490a160bb42ba856509560bdc17c806900260a8c15281bf18a6140c20582670a2a0a1c3d186110b96354c2cb861707ce16ba431c2fb1b0e218a425c84b06820fbc5f9c219076d218e411827f0a92142c1768273092e218c2d086110bee2d042e5895b128e257c25b84890f5610d40dd828709e609ac07083bc942707e426549e3868234fa431c497063209fc17687a31a22218a432c52f1bd1218e4a38ddd12be24e425582bd07de326c6d789568f5712dc21a84e90ad11e8e1ee850f0aea15942558ddc8b27142c2cc85a11702164c11581cf0086320a188c093024e040a17dcdfb05da361c17d831110ba256449783c90a1625dc2a386111b2a25323b9c52d0a850c461888297056a0be239ac54b1b3d0c466c3873505f60c4418c82ed09562564432879514ca1dcc3d1849d10a20f9c66f8c9b0ba634cc43147a38f56298c5198b891426309c67747738f2a1e8c4f1849d0ee602746c949e38f461eac5f98a3290cb12ac4ac82ed10ca326c4f1897699e725cc24e88288e6b361c17d895919fe33cc17b82f910720c7439a4cf584e62eb2432c50b10ca09cc67a47359c220c6428582ed1bf633d467e89ef146e299c19f87351c0933f66fd8e110a16151c3088b411c0e33f467c89e29c0f27b467c89d099e7256413f850f09560f7c2b28e0719e61e52705ca63093a219a679ccf314cb299424e886899e7326c1768973093a214467988629c0f384418c850b05da37ec2ba8c9b19ea278c4f78a370a960cfc3088e050b9607840708e0b19dd278e6fd8e110a16151c3088b410b96274466f894c93a3274470389e299eb38444f58a3319ea299267fcd8705f6256429b8e1105da383c1ef883919fd38461e483c113a1383e6c382fb04fe256429b850f05da15d42b2848f095637f467fc92f129a33fc4bb4e0b8a020a8c4d682f9095610fa6ebc15116d926de1f48b9c907320e44db84a310c90bee18882b307b6361c69282fb12b2382c1b58dd7194a28d2706c12b1829375e049885d05da32941e0854b0a16219c5298a6704e605442cc86111702172c6eb822a9c17361c42e82ed129a0d0c19d850b078237ec7024e098b9e171c5bf42fb85f60af414b82f885f70bec18848398936127441c4e0787ce33c2688c3431a2129462e385ce85f712ac17d485d94a2127424c885c9c0b152c31585d316762ce450b4a5194a212844324e0382ae2cfa700c2a50c2537fe28c8bb69bfb0f2c1e089988f470f341e087a29bf709cc4144df9968230b26fbc4a917d1099613282469beb12942204df386820eda6f8c273104d37be13988229a6f0f9c69b4d11874a34426f6c3e91b5d37ae6f583c5078226926f5ca23079626725dac0e1050e2da45da865c9bd309fc355c6ab04cd379e4a883c112b93796139882c9bc714cc21585029bc30fbc1f38a069bbf224c1e288ae9ba72dec1334c21883635b42348c209aa3140427f8dd2934f3544043826c85eb09b417a8268933f269c1e083cb133d2896129825f0e11269e4d383c5144937766ed8917078a251a6edc3c11bb30f2c48a4dd789ee2ce26eacb4f0a790b2627b82c89ba706242324bb78a0a2eda6e8c0e11b9f) (q (ReplayFast.packedGroup 6 0xadc10c46738ce628b234cc41d096a121233cc51d0a3621ca33ac0ab04610bfe2ac8438843308641ee83af05fe0d942ac8c268cdf19bc45a83e5115919be1f483e7114508661ee885b04310bb61fc8b58858b03441bb429785de0e2210cc29705da22c4055866f0cea19dc441827f0152028c10c82c50f7210f433c86988f73109c21288bf10951a6613f850f087a140c4d680e50f7218744458d090d311ee62e687b908da1a6623c88870a661ed40ab887504ce2dec0df806103ea1a6243ac29100c207ec0fb8699802a19c6166845e858b22c410c829705da02ac33786750cee220c13f80a9014619c462f82870c3a188c13482670b9a17c407080e516f61ee451980c50d3213cc1628427109619ee03081be858b10f409f81bf00c201a400a82f7054e0b1416688870cda113425a88c6843309fc2808219087a19e607089ac8ce319d433886778cf2220a338c6710cf6317c30d8b41114e222c621888e843322c419d82970cde02ac17682190cf619dc33cc39f07261bf233bc29705da22c4055866f0676086433d8a330c3a09fc28084ff0146317c21e8677135a32b40728679018a2efc3da8d8108f2095c43a4219915e229444988b7117a22e447c82ef07de086247cc8af11262d2445b48b187ba0db41b58347068a1404176866f052e22a4070843d116205740b78b5d117f2dbc02b8338916319d427f833b071628cc30e8c5f0cee32b444584790f6a19e60ab8169167d19de33b86791a12221a454c27f026e09a408b81028f7322a45dd88b08cf7232446288b311320bbc67d46798f7205a43dc86791c0519de23c8471117d19d646288b311320bbc68c42ed8cde0bb2338c8af114a22dc45e88bb1a7222e2337c3f3052e0f742528dcb11f210e42808427084a0dac17c80a3015202ac00a8b6f00c219c433d866f0cee19cc33a84cf07ce12fc1778b2e912b128c44a4a338b9a222443d8b49110122461e583c1112123e66c388f8945b09fc00a8a2b81ce0bd24fec855177621324fdc9fb04a2096c3dd49fb8e12093c37249b18a3a146c46843bd8a9618442e58bbb077a244c177893e93470e4c1cf8718826f040c0838073026d267e2a58549146921b62a585491299184e51288df04a21c9a184c613061121a646a82510e39214e6e9824c909f12dc561483f8a1e109c28146f786860f7466a431b85de197a17fc3af18490a5e14b82ff06361bdc39782bd11f11cbe3978495092e20fa397c869094626ea37bca65092e1244436431b85fe0c6c15b8d2d10a6267c4a9850b07ba09fc4d1838b06ca0db41a180a913621cbc139884f072a1bda397c38b06ca0d0c280833b0a9618442e5872f13fa1afc5a48b3f01c226bc21e472f87ca0e545ab872e9363285c1ca876093470f744d1827310d221bc41f83a505de20ec42749a38a96142c1ee862b0bba26c428583dd13f6268c4be49fd93820e944c949fb8a9618442e58b3b05de248a4d8ca67074a285c1f2840090b70d0c66a4853852e0f74255830910a620e41e0854b11f216bc285862b0bba216c1f283dd0aea268e1d2894490a7012c25586c5136120ee1f28d35167520e6139882e8fb720e424a8497092220ea17fc2b705fd1a7620e84bf189a318217fc31b052e1a7417f87db1336268c428c8511466125c42948518922127442849a387ba123c65c80a907ce2f7a4cdce0b092e124443547db87ba09fc4c788f906330c6424a849710790c6643384a313710bfe18c8da706321a742a3831b0a160f743ed82ff1336268c25b89fb07d214842b3863d1bb2177a4fdc3dd12a20e9449b49a38a8e28d46fe83a50c2218ac4fd8b410bba0fa4678840114560e2c2958c9b0ab22e1a4cdc5470a160f744cd8a3314720f2c1d2861113fa2d041f48da1134628b217fc2970fb60f7425585af0612012c17f857517bf101c4d842ff852e12ac1ee830900960fa421c884b0d860bfc35b49b1909610e23edc3dd04fe263c4a843198d3a0c6c14b83c107ce1f6c4d882731bf60c6413f885b0bb2175c0bc8b41105612dc5c6c5670ada13a462649b18fb60f9c1e085470a1609fc2d086110c5617dc5a085cb0bba216c5c683891b420bbc4d884b70ace15b42748bcf89d60a1c24285fd037636424d8c9bd134626c25c6c3c10a8e142c31585dd07ce0f745c68401071603741b284ff0a861d7a42dc3dd04fe12ac184840107160d941b68501020226b45ff47db87ce0f042a3850b07ba09fc28784a51b96263c47c85651bca18445a08d7b0712368417789b28d3b0c6c14b83dd04fe143c29b869d0fb6123c5e74819892e124440c47db852e0c6c34e885b0fb6346a473c3e9072634ec56147db8fb609cc473831990360bbc18c48e79bf61f6e1f383c10a8e142c13f86110c2a2d041438ac304a609745ef83891b4212dc17787db11ce36744d84bdf87ce151c1e0850b0c222d0456184b30d522f7c6758cd78a66061c211845c90b70a5c18d885b0d3b23e434e8b91940a2d4624a84971035266642884a31331281641484a312391a7647c8dcb04fe1a745028d1a96730fa449b4a0587ce2814139881b104e0bbc6d74a0587ce0f042a3850b071218441778b4113c7368448d48f9894a23e234ec4a517be1a7421c844102d2212a18dc31b12bd268e2958c9b132f15642a0498f894a30724c6c0e104d1216e29b82ec8637) (ReplayFast.packedGroup 6 0x14ac49788e501c22534188c50b0b3216f413f833f07ce16942ac855f170e0e2c1aa8311182916962d288fc8d7b00042958cad0846086413f8db3107e039c39a4481920e0864708886d0a16120435e87db0bbe18f44bb894d07ce1eaa240c90704323844436850b04fe14bc35e87db107e177c31580e10c7a174c48588c7137628dc5fa84808d7b09fc255804b165e0ad421c82ed13d61af42034907843209fc4c783df0ade3844436850b140a18ac03985d301c214fc4728a371776285a472ce11125e231e4d0894c9183262c4ea89e913e622de177858e916326fc5b78a3a83e709b40f98268912b101c1f486b6908f001400788b68f571eac2918ceb0acd1eae4868cf1120d027e4af87ab106a37bc04f850b0a8e256442385df0c56184431e85d30bd609fc41a8895122e09ac4a3483f8a5e0bd4597801310ea20fa44ac07312b521d62ac853e908f086441847ab813e1b4e255827f056a23f2331c1ff0f99027e51080e10a16000410c827f1bde027c41a88310bbe18ac308863d0ba617ac4ac86d30cc51cd64cb8c9b0e5e0abc1a6472f8846326c21d8c9305a604f423046d39bde251c285862b0ba60cfc5a489168cc727344c089e1169209ac1a089dd0912270a2bbc3ab0a8512262b7853e813f000413f84ab07be3074244809f12b2256c4af8577128e12dc6f7850b1442000413f83df09563074472862b0ba6177c31e804b01c20cfc1dc83ef11aa1a4449c821b0a4627ac29685270ad210e421d8957050e0ac445889d08aef14bc255804b04fe0f7c60e895912b637bc510850b11ca18442f585df0c1212dc4a386630da61a444ab89eb193615dc15881ff11621f32331c52f0cc627ac21c85a585522fd439a4577893a135a244cd99013d11fe304860702f22d045c6447d8c12181c0bc8b410912312c3d54421896e148c2b3441f896e0c662ef863d0acd027e10c89288003000404f8880821f18040878d088603188c2f8844e813f000444680010432220c444887d0732027a083cabf10f616e41778d94813f09fc10c8875000221f4418809f111603d6447831b10f5027e2528b2f01c2041c2e785bd157e223c43d82a905de372c460409581361992039c4a5165d000643a800100e6254202ac05508f901ce6f282191062025407a8975067e142c13f8073071a267c18c862b0ba62f0c070826d0376027c180883c813f0bbc66f8c01013e286a180c99f063218442f589c113221b4c44a89b280e70864418899f063218442f5862b0ba609fc4d2807314920bbc5ab80e11b7e22546f040f5812a0cfc10c88310a16267c18c862b0b821cd41aa809312ea142c4cf83190c56174c19f82a912422d24028c0e100a1027e44a8a60812b0864499400190ea0c046d3894708fe34a410c88311066142c13f886d0c2217ac4a6800106762994027c95300772084369894a800320cc1cc894d0a1621b431585c118de0d5404a809f12a60aa428588330c2208dc28b82230aee105c20f84210872129401d85a10af618445a0868d129e000425b85a501ea15a402784d688ff0864493430190ea0c044cc8847043220c423f448f884610f223fc39904fe11fc240848f0e5e0f9c597889b81c234d44d04481867e152c285862b0e6a17042e982a906aa024c04d805101c226845a4876088ff09fc48e889b091e1cbc1f3847f09022cbc56180e10c7a17344d0489b87320cfc2a5850b0c561cd42e085d305520d54049805101c2226a028c27f00a1226e4d08922908f37bc4234895917e0b4c298846116f609b232dc5330cb5211e10c88310a96142c41a862b0ba6256419f827f122e0bbc5a480e104da26b40dd8c011466255c421c4a516351b4e63484bf083a313232dc2d308c10c0644d88950432203c46386d305de0c04285827f0a2e0f9c1c4865f1b5e09cc42388430cb612946e58b1b05760abc51688a3135e2ed413348c79136225410c880f106209fc46382ef126a142c13f8d650711231e2a5850b108a27bc139851707ce18ac30b85d3050e09a413380e116f62eec30c89c4916b0604516489b8432244244ac219101e152c285883110822604139862b0c22174c5a085eb13c208644ed82ef0d6209fc1358d6d13ba27642528dcb16360aec1578a2d02ae349a418c99512fd203e40784a3092a2112407c985092e20c2028c8bf135a0bd421f80050abe01420f0cd6b112a203a083c9a103c2226c17788c680e7269445a8a2316922912028c103020e01cc0284bc3934207844e082ef14cd2dbe19f8b489443152c2a48a2092ff2dbc1e583c112fd2dbe4c083c513992d662758c6e965f22fc4d6843a94cb143c2118c50933320e41398def1bf6206c41082ef08fd20ce4cc8495092e20ca4d0c33f18e120d64d08495092e20d24d0c9a10946215a51cc169088128ce285895912be256c48b88f7128d27ae2138425145922c665688b108751e566f2888c857f1e542488497108d012e1ef84ab000e012c15f830893a32f0c133490b93d627444f742ed81ce0394213842516de0bb451648f985ae352245fc42705e922e61e483c3144522de05a88a8916b288c19f89de9163055c51648ad84ba1f1a453c3c319b1228e62d867a907f003c1a6883e837b002c0a481bd00d5224e1e089d28cf719ec51648758b5e21ce19685749097109421c47b98a2e147428c890a8433)))) (q (q (ReplayFast.packedGroup 6 0x15446b43ed8b72172c5dd8912863f0e0c1c2831f07f102d60818105003a02d21f5c33d19190e26294837685db0e6c1c687188433124424b882a819b0f0c19f80cd1775043e3e6810b84c21c72039c34916b9017e3e282610e2900ee12b8708801b042c200400b83fe1f1a004c2870376334a000c001065a017c000c03b04fe002429b800106220864418810f094a01cc597800b001a1ac436686a70d821b24070867b067e0bbc5b7848b0b9e1b1c3468423196a193a087c03b128e00ec4af803b12b200ec10c8929007620d410c8831001214dc000827f12b60cfc087868d04d70e7438e410f8b9e17ec31f826b122d00ee01d832d0076017e2d780090a6e15d201dc0090a6e000410c803b12ee253413f86d3125d00ee10c883104fe002429b8001062200ec2528073165e002c00680e10cf6334c143868f00be1ab435a833f07322dbc066c68d0b9d017e1f386d317361a9431e82ef0b9a197201dc2191062002429b80010fb600ec4a78953096e249c1cc827f0622143c08788e7126e1a3c4a5871b0a620b4c4f582610a0611843e583491169012e06684028077086441880090a6e000401d893512f6012c49140518b821692025c39905de20ec35f83991a8609fc28786a312e213ec4a2403b84fe1b4c425400980122564004803b00a20ad402584ab00be0004368873480a300241768a3514ce0f9c10c89ed1c221d7c1cd805117f10bb64a682ed00762222176c977043224bc31b839b0e4500260048947001200ec17682b5009612ac02f80010d861cd2176c00912a200ec44082ed0ade01cc29f88950d890bb64a9894f104212dc13f831117ca20cc17684d70c12181c23f817916820fa449b869d0a7e1a3c4a5855913d61cba176c1ff0f95002601d800905da012c1c480010d961cd21c4c4ab056a10e4213842507da19ca176c00912ba00ec4418835043220c4287827f06222f941c486b1108227844c087e113d601cc17789dd08fa12dc0ff84d508de2764295850306762fcc1f789c305da14fa1c4c95f071215bc039853f080e0fbc35c438992b6245c25b833f04fe20d410c883105de11f45f983ef104609fc5f28311106a198c26a86910f9a24e423789eb0a7e255c176c5590e5d08061e08d35076d041e1008664801300ec00482b50b5e012c255887300bf09fc47e84390882039c072842505da27ac1f5866f080d0026083897d043224d401d888f04fe0c4441f807300160024006805f071120fe13f8be5124608444bd8875107e0f9435f483f90ea0f9428782ef107e228a35fc27f062222fc17686bf13d5228e3ec882f03fe251429683ab0a062c841a482f890eb248c19f83c105de0edc2e685d9080220fe1cd8728820f041c000883f12f21a84039483f820e197c1778920820f0f9c01d8219080e20fc43e8107071a03d4445856f0a7e21fa083c3e70782041c02882a90c7a368407a88871b96222a41fc83f00e6212e488831b126101ce13f831113d612940398a9b109610ea41fc63707160e6c41f827f062227ac2b784a500e62a6c60c884b81ce2f0241fc7250cbe0bbc38a472f8a1e14ac281834b0e5d18de1f383c100a217642018127107e03844d085cf0b7a18da41fc27f165e20fc64e805903e518de19f86368f570d2428144fb8a6213ec281473584fe12ac59780e7062227ac21c843b05622d72369c3e7067e0f241cc868d0b9e18fc4d08b9b0d7b03841438ccc8d1b16f42d2448181c21202028c33f0b7617341a9835513420aa404980508c6f09fc2d2c20106a9149e13f8481935a2dc21f6c4ab114609fc669826d023a039c5b883eb82ba2d741c4ccb3002a19ec030829119a50c46053816f04690a262e083590403024c118403b843e00ea04fc3e919e101561f28b7e809f09cc6b28dfb1042206c177853f103e1bc404d8b888077027c00082190076154c13988391aca37ec41083e7009e206c1778cdf0cbe36bc2e7882b104e16f45e88dcb07160aa455f404f8caa12ac02589eb0c6d00ee04f8001043212043d5803b088614ac35e87071062013c4a984430a56013c285886d0fb618ac2e9827f00aa248c177862916760aa464d85590a7e251202ac50b10da1f6c31585d313e622c44df80e105de169443a8c82809f21b428587db0c2217ac2ef863d0c1214dc217804f129e12dc5f5882111a61a3429184210ad20fb41f584d309ae0a2410081ff00a9013e28587db0c56174c2ef863d04fe1cd41c483e701c20bbc18889870842238a01dc7ab090221b404f850b0002086436987db106218442f5804f007623044a987db067e25c428586110bd6149c10d884a8a4f18442f585271097243c45b88e88077142c43687db043220c430885eb0bbe18f413f803b07120f9c17789e2809f21b43ed8219106218442f5862b0ba6177c31e827f107e0384027852f109615dc463484b87120f9c4d082ef1b42260a369c27f0956012c47286d301ca0ad44258439114627ac13380610521239602584ab00020ad421c8cb313d51eae000856f171609fc000898f07be120404f821918622d443d548c79776264c5b789ca8f57263c1df886d0a1618ac30880730ba617ac07087ab12a6142c436862b0ba624d419f8b6f13691eae28587350a1600ea39ac38913420bbc488448190da027c0008219120e120438387db12ee142c708862b0ba6) (q (ReplayFast.packedGroup 6 0x19d413f83df0e6a00244af8947127224a438e895b07860cfc29083ef096e159c31e85bb0b9a31e41dc809301c222a2100c93904020e4438e4201928e16fc48b41cf8bbe18f45fe848c839b0f241e089d480ab086c02a412f89722c3207acc3b16d101562fa8420809f12dc23a8567175231fa004c00105f60024027894912c625a448c831b09122592027c00105f600242c5827f07e6013c4b18969123225241778d37052e2a146d782f7053a0be418e82a519da2582027c00900021b4444280010012252402789691276259438f834105da15bc6b78054809f002417d80010402258c48c831b1291002600082fb01ea0024240804f0a0e162c13f812f039a0fb414b852a839b0bec00080f50012120402781cd04e6122441541cd8912222a097c48912f5013e2c5804e80db0f0430885cb0bbe18f42b58db71775013e283886d04fe20c41f383bd00da20ac41488090ade0bbc14b8daf104e2e7c027406d87ce0f04283827f01da121c14b85df0aae1844444869f127e1a6c2e285d90c7a16542e581510a420d042b58567167614fc14381e7061a06ec43281cd039e236c0368b7f025e195a243c273111221fc20d82ef167617442e985f70c86121c625856a877b0f9c1e085071036244c1de887a890303d42408489129d120600480f500020bec2c5850710da376c4408953122a253c4a6882104e6054436585df0b4218f42f38da10cce252c27d892683930bbc0e442898126052c11a400981ea0bec13f828900122e3c240852b891225ca240c52d07da12042df838b07362e5c3924481891224c21f6c489123d002614480f505f612041f3800912e624fc391856f06820bb45bf8d6f11b50bb629083e70b8a17242e6864317761af45b4400985120bec24083e701ea00042c5827f08360fb41778daf05da0024295852f10ca0a3c11782310046028405580c5125a092c0c38bc88a57237446c88cf09f715bc5cf400987ce000417d858b1b5e09fc11b852309f60f7405588a901c219742e885d30bee190c243800916d10bb617685be89f714342d7892d01c214ac27d43ed8a1a09fc38a8913072a18dc466852f046202ac1f689108c6f244c1a083e7046e2dfc31b85c901c2190c6168ccc890309fc33a865e85130bec6ed80f504fe24544a7894d1862234c2408b8f124e0aac144867b0b690a2638d839b05560a242f4448192a61b2c38d8937072a1b0c493833d05562e0c5bf40f580020bec24080f48d7f0f9c1e0826704da0a1c07086170c5313ac2fe453f977637442b540f58b1621b413f8ddb0d7e18a429f883307ce14b4283827f01ea222413985df0bb22fd4200453f8a0e162c48a894d1102208413981510b42179c2da86670a7e0aa4493855b074918a6283886d124620bc4a98977111e0bbc41c862917ee0aa449a83dd07491afe6ed850710da20c436586bf1066141c07a8889127e0ef6139852106820ef46db86168d7f1afc4104831924625144a98977111e0d041f2883916ad03d6418827301e9120617d8577090120ce40d831b1051197e491895312ee1ca449a839b0b7d12066ed82010d9620cc240893f0e4620d41ca840101c2175c6fc8ccc890309fc32f82ef1226120441a4201924625144a989770e520d0417783e5072a0802418c3c10a0e177c308863d0b9617ac1f3841b096e15b45e785668397052c11741c5883613540e281cb17c21cba17dc00104fe0f7c39a86b505f615de29685768d6b217424884970926217a17dc27f07be1cd400082fb12ca0bec00086b501c225a469b893b106a252235fc83719ea22022d2c839111d0bee35a80e104fe0f7c39a86bf05f616922e7cc4708051696418881f105620d441042fb8d7e1ad4070886d04fe0f7c39a86cb05f616941e483c1124e20dc31e85e30d8622040a884ef129614ac42c45a584fe0f7c39a82fb0d96141c2d285df0c2218f42e58837106a17f449f84eb0b9d20de49b894d0a42173e25b85668b4b09fc1ef873505f61b2c13988330b4a20d443f42fb8d9625044a7872506822eec2e785d30b8e190c5bf856b05f623722d2c6cb04fe20cc41a85a5046202ac49248358a420d045dd85cf0ba6171c321856b0ace0a1c25b886511b62dfc39148338d9624dc4a6871b0a420e5425b8d3b0acd1afe35a850701c221b435f888f107220ca35fc50704fe1afc419c953128a0f045aa8bba8d7f15544a98729128a2eec2e785bd0d7e24d4118809318f1164e0a8859290630f9c424473d87ce0fa439e46cb87ce2ce235ac3df04fe1b2c4d68b71194a1ad23afcc410e5d1cd62538c1c8e5f106c24246cb87be22a413f82f50026003c1a6835f0d951b4613988248d9b319417a46cb89fe150a364c54916d6328a363c52f0a851b161e483c1139d1b0e13f86748d8310a451645af8b5e249a35fc3df075e02ac61546b984aa1be235ac27f108e0bd2356ca5106ed1a9e38084348b4b0cfc2fe85cf0b7a0bb419f85a48d4b0d5c6868ca285fb0bbc17e468d9356166233dc14b16e116fe17782ab157e229c2df80e10bee2f6c13646738bd6163a331c92b10fa2074327c5071b1d162e2c588368b5f233c38b8925068216ba27dc2f504da003c27d4637919a244c2d7c3e51c122eea1f6c33f079209fc04980a106aa0fb407082f504da13ee009834d18cd135e2838d4c89170cf449b40559276) (ReplayFast.packedGroup 6 0x1524004800104fe099436181810a9200240008d8b0a0a09fc11c8265910a1b444b4893b12921b2c071423984fe24ac4b4821d8da625220dec8791109060600080090c6d011e21a8701077500260c08009008e351a0c0c047077904ee2988503021710a438940e3868218ac69e85d3050e26341dc40818856060423040098012011c441403d9bc60052004c6c3008e256402388830102124c004803d008e0bdc13f822f029604ec08580e3037a31fc2f08b410bd61a74135821c837b04ec1c5851308d208741ce864b037a1d3210ec5130d6227640dec69b039904ee1f689c3072e1cca071c7e1073a1baa040c009007a124c28b804704fe08bc118814b1046107c04084690d22255c3e686330d2a072446a40cd87de038a01ec04712bd00260238009007a22ea036cbb306ed00f613f86750079011e0238265037a0024036813b043a0f9c1e0827f105237ec25080cc843b09fc2838dfb1b520f9c1e0854b0c2a18ac49f82870ba626345dd406d808e09940de8009027601b424983c107ce09fc10e80cd8c2a184c14380cc80db09fc249850700da08761398d8c80db152c12f806d0e3104ee0238d2d037903b625b85f481c7187430d85cd168236e41dc4095837605e43974081892605342444047837a011c1cf80950df1011e04a88890102011c1a1851104ca06f404a827f01c60f9c04185350d9a03840768107173503b631e85cd0cba0bbc5d7887a81c7025444740839b8e1be2023c265037a025402383e718f609fc43e888b0b7e0cb443d408184ca06f404a8239046e106c1e0850704fe19bc447851710fe0d04040828704ce09a45bd80e1053a02e4122408186820f042a5827f01da038c2b580e10c7a18fc17a86030b8e04ec0418377043a16140404239883609940de80950a0e09fc33c888f0cde21c41e0854b10fe0d0411c856b050e09a4070823d053908e631e863f0c06171c11c431d9a362202132c2651a3606f214bcc8b0c35099604a8880837b00f40de83430b920f042a585110012197c04a827f0a0e0c7429a86cd12fa0a5c6f2862b0ba61afc5bd8264852f23143ca8297175e226218ec009012a0b26309888c837b17241e0854b007a0f74004865f012a141c13f888d1bca166430885cb037a0f9c35f81bb063a03844fe85fd02a20cec27982c8863b141c2a585df0c7a09fc13482871a7a2da442684ed0b2506f6004897c812b1b0c01e8047037a0252186c493083d0b5e1d18c04839f03144a180e3050e214a0e6c15502ca00520dec27f0da625341cc8517092614fc0de846908ee09fc36987cb045e08c4347869512960726299818708520b3423041bd84fe1b4c18e88d2812b025449740cd8a6a1aaa04ac03d008e0c3404a839f0e2d025621085170a7e11a423b851305ee09fc344892d0f8e14cc0c3822f04621aac1258695051e1a340624047807a21b40e68935008e25dc28285a5092616642de888f12a6025439440519ab2223a023c935039a011c028897710da141413f84930b3216f40664107850e1aaa066c953020e1ca2028c977126a254c0e6833f0aa60e6413f8b71029626b407080cd128a014429a86a308d211dc4b887d905a6061c0aa81650d821182023c97712a609fc1cc85bf09262384491851d16e2052c20f8473065a25ea021c29103f607dc22f403d800200244b3800912ba0024416800912ea002424683c90a4e010c004848d0cbe149c3ca897d0a0e267c1e486110b9600f407089a112a100f6004848d0a4e25f417b827f0cbe267c13689ad05ea2dec01e40438f2a25440e48920807b106c28383c90f2a18442f5827f04da06ec24284b30bbe18f413482870ad6051c002869d07be011c01e828f037a073c1f386170a2a13b42c98d7f008635820e7ca2f11f227fa021c2d708c900f613f826d037609a428383c90f2a155c2ca81f312a2045c1f38105039e010c01e88768a4f0024293895c8d370d242148dc88ccf0aac6ad86668a4f1234004852712f91a361a48c528a4f00244a8872707360f9c1e4889b0a4d197e250849310cd195e46b864d84b21c7a31bc00912cd18ce12c871c8beb11cc0e245d19a5222022e4c00912a1014663f80510bd116be46d858b84b21c8a29fc67b083d071e12a8726838b128428381c50bbe18446a686090bd613540e1872e838b071430485e302f231fc0e3872e8a571b5439744fb84b21c5a246c0091265122623b841e890f141c2a4868c890303845dd8950884312842498844883f14f45a78c7e87db0e741c7873e851314f430e85e30b7631fc1448354877b00244ae431d84b21c6a186c71704b2233a17dc5c706ed0a966868666853b1ab41dc40558c661782004c009000201544aa421b9912181a02ac055001225620e4c549039101562bb8054840309543e640e38a420d041f780e316d1015624985070012080402a821b10ca0a1c6ee82a4843700242838493040201542a4841b1bba0a7202ac009040209fc1ef821b05da015217bc27f001e28aa176c52f10b10a964af89471272220c29083ef1bde185a02ac7350836141c2a4895f128e24e4441895b11aa14841a083ef00a90a764af89471272220c46a8521068237bc326421b84fe0f7c39a82010926141c004854912be251c49c88831252256c29083ef1bde0f0c20f420184fe19d410d827f00120804494421b84fe))) (q (ReplayFast.packedGroup 6 0xa0c188473d992a1e5a39acd151acd1c4e2568cf68e03124c65146eb89562ffa32cc3cb0cb1056e256815a8dab09ec11845ff810a17fa368c0131569108621080008d83141c6d646bf880230e45b446bd8a360e5c29e46b188723734649456585021592356c15f16e1088e2cc85bd06aa31bc11182a91a822d4a354c6a914c6126c4dc46a9892212544de46398c72327a02ec05b00ba132a033c06500ce132a34fc0bf16311a6e2998187017e092a34ac1ad0495184e4488dde85931e8c44140838592184c04141ab848a06ac21d868f89fa09222c9c5170b25115622a85028cf314cc230415b884e056c21d44ed9bc213b45114675802a039c13446638a6a1eaa150ccc705410e962fe83a48c5b0fa4316403b807619763dd864b84b21b9201dc2610075045e666811703e5108613f84208c6f15ac455420f80d2083a08dc11b018918ce0328bbc841f017410746278236022c0614171801e05c2310c24b048e048406240738a1e329c287848300e5185628588a08b27331c2c9458585061612307c34d011208c2301c1f7031d17f66e286f904c21ed22fac621048907160e28dab13a516162c28b5c8ba7091c5eb824a84bb21fc12e87c88b9322b443e45b58496165604685028b0b028411845718876109421382350a53028400a437b85062f721bcc37b06f2140a293c1f9031d13b61f489fe899b236c25f88d8896323c44444101820a0402245cd31111d120e29a8cda885b0f7459f801501460d9a210c3d918110fe666583f907e6048c65d441f8e5225f412f888e882b1ee429e440f8e7a1d1c1f7873e87fb1d2c1f28744874b22343eb825b0e4d071e46f81c70fad0c960608c10834b06940d481a7033a2aaa184c0890a050c1e12d872886071a8432984710d2d0be6091824485ef22041f7887e854314645084105820a0e3c082839d0e31073e1398dd6825f0e5c39b4105924a0e5c38b41019266250c1c8872681db14a41a082ef078a0fbc2108a51076d02561c28bd506fd00261fe80ed0012025435a8101012a3494004410184be1bc420f872881db002404a84731a55039628b851b1431025627688890d6a0024276827f111e025444540e3944a020a004c0010666161427680ed0a2200041ec827f0d6a0c0c3ca830705ee038c64083430a6a102c05483650d9a133414d8cbd085a039415084c718ce099c146800905f2040443388c514c6299c52d8151025d04062838483074a149c0a8885510de23dc43540e389da0c0c3ca86b50a0e09fc08080e301da0404181899f09da1e5435a85850a0e00041ec827f074a122c082836d055216d42f385a112a20f14490410584fe13b418186b5133e040418380ed0a0e1e541d2848b09620bdc2c2851100020f640548309020a0384072897d0b2a073c1b28533055216d42f08b410bd61a744b7410587b209fc60d81048613000413f840e820303b42c2800107b230ac00083d901da0c1c2c2841501ca040419283091745105617b827f04d209b41478b7b018a15c2184c34506c20c22192c559064a10522b8c24b09fe2e8a1d2c8c91166226447b88ca826304c407f81f2860f13b41648303800215c42c28b99000209fc1ec8d23096203b4183830307490c1e00080ed0ae209fc1ec8d230b0a12c42888307082a039419245bf9bf622222cac4ff039d164e28f8a0e89171e54245458581da0eb4000453f80b6016414840e3933e28d45338a1501c626e2245c5070a4e0544426885510de038e1e280e2860f00041ec827f03e604c4183441587b2122c07f841489072c1458584831619149e41e8151113110d620d843489db1b0c07641cf924225444be83c5039d122e181836c88430fbc210441f82a2145c20f43df9b1a20221d8c87b04be1c52144cd2f10f908a60f6829083871aa444440ed87fa0f7c13f86b5051203b44368507111624c4245897b12e620ac13983c3067e145c20d8da281db0f7c144827f08e621b435a85070916070c1e1833f09da11cc28380ed101220bc28b8bed193e107c114857c81db11cc28380ed1b1e223a0e1c6b5125e20740e183b089e714cc22e44ed911237ec5f6897688fb151c2a489ee876324c449784730cc50a2635a83df04fe0ec423e84ed04fe122c14489730b7e247a144c473051224744bb82ab17cd0a2619f85bf0512145c491447d90da0ec4283827f08fa15546da8911124e24c447b892e88fb11f449744ed8786122a246c1cd045d122e4a9894d129e025625b84730c1e327c143861d012a099a244c8dd04b21c92144c473051111fe19f848a876b12dc62c8c9e8387249c4988935076a11cc28b84b7193e107c26a81c310c511f640e893101da24d2210c34116f90c1e08283d9060e15921fec33300010f7e1d883df04fe24cc4a889210b7e25d21efc3a900010ef6290806d0acd0ed625b847f076a11f2192c32507f90ec61958000866314bc14ec5710761099613283c3078a2622132c9d3079e267211cc62709dd071619f83411391041e23384b503890026198832500d500060048001020e2552071c3ef01c5041e08380090002258a0c0cb7b19a5041e0048001053a06040048001020e06f668e8884820f1b0c13281810012000413f8239037a362c29a8505104a22144b4894904e6145c1f381070c2d0996004800104ca0a761e0894884cb00046c581810a0a) (q (ReplayFast.packedGroup 6 0x265e15486ae932b143c64249938a3211a42508bb69323126c269498f8a122fc214bc2970a79263619184ca93170b4c690498982c622da27cc3cf09f11de6284877886ff0b4c298834306fd23de28888f68aa3178c2dd84330aa231e24c3c98714ba12fc5314987896e12e452d405180a225f24c2ca6114d212d45334983892636a24c0c41d097e113a370c6e1126925fe13b804507a62d2c0e8407183fe01c2483c27d03bd1d164e5839d0e89086e10d84d2812b0e1404280948b630f3470641f78492092c0fb85b08b37047414844f78a160f241cd809b09ee142c1e4809b0b3513de27b8bf091fb241c47e470f84c211dc12b870e812f025c04d877e8893112464c80bf18b925362848c16800b001400780b09293029c050810a922f12dc39746a585561a922c7c0891a3d00f62c7803c921f021c07545cf87ce173a485c4ed1491241e0ce81a091fb06840cd8197155123e61cc8bb6894f003c001817480e311d424e84b900e233421ebc4a70ae60f5a47bc57318691e7e053879e91e312a40b08db08d631ac46e68bef192628e2474c4410ac208d2472c2ab0d5d238e280816f058208d42b0843e91bf08bc607816b017e0052465c2d31a25227e27584e707a22fc23cfc16b04651de61e8809917e11ce639c809901361de239cc79f012e227a399cc570e660e741cf89c28e67315c5038c5707362722367c9f907d2287a1f6c3ed0e9e1ce41c6874287db1b3c1f687328d9f0e6436748c980ca063a2c4ca6b14da16223b8c49908ce10642698c8f0861149e018877085270a4c2934899855222623cdc277094601141e9879a8acb144c2b2469989221a62463c4fd09fe2dd2066c341019922e60b580ad0469224e45c889313bd23162768566912b13f4123480d895a058c58d4771827a1bca0f4c1e9196116c65d0818e83eb07d422f445988a61164281408b81160904137445588a21152137c5b116f609ba3b6cd511bc51bce14d8c548247048c06246ef845e08c436bc02301611aee38a887b04be24820c9c4a90416225207dc6f10e2a1be438e86d90e2e36f407d419183260642293c5271546034c56e452781be1aea0c9c1930371115e06084498a6a0e0a223c44708921dc404d876c8893025c04c880c888f1bcc36b809d0ddd1116091824885b30c84293845700260b62161c0270585068e0d1844708922a0a0d1ca7d088a29ea0d0c1a1160606a455341a18342068c558481b90362c52341c6e50f9a04ac3b4444b8f6a35f43e7431588960c5434148c185b610e2459c8b3036d22fe15a88a6916f0ad442f4223867a088a3fcc33d071e0d52077c0ef0ff1216e15b885a916b0f541d68c0a8d4f0bbc24a86a7076d22ce0af8214916312bc5ad48ad830e06da455c55d0a81169e25585a6915313f441d48a7895610e2451c4a9183922861ed82bd196e1baa44dc549092a0f4c2ef48999baa1c023cec3cd07921e7244ac28102be07623a8c277079a177a182c30517891b2620c8c74881f124c3644207840e060c0db43fd881e0ff43a841f98a660932023c49505de0f1402341eb83f207ac2714891896a134a1fac12507e91e5e0fe879690f31444123824b024216d420580c490ef304c57b4875895a05b458d486f82c61dde256843a8907120c00a411f823e1dda415c82f104e301c415406d8a4201b45b44867867a14842b583e9071a01b2277c3dd09dd01561e1833f08360aac35782ef00a9009664083d5074200941b24865951e0cf45c248638646214a37dc5090a161bea42fc4ab088121761ee836a90b3119c25c851f16f12156298808105aa0052401c803034e068c0ce8b009007200c0cb819f161d200e583819916051ff60c381b08c530f9c5a085cb0c52159a3fdc50907a2177a3fccabd159203c456647f78fee21543fd880308ce1ffa3fbc8590ffa1fe423687f68ffb11a423987fc90b311c423b84791495215642a8a5508de293242ac46b08ea2972429c1fb09950a4e06880db01ba2a62015c293061600aa359c3ad19910c5606b812708961aca0f8c1230629050e0a181f1031904de04285a90185040e09b81150205046e045811a909f0fa4426c71902561e02425c95f0e5204ac3c8430f861e1002424c085018d07e60fc819088cb14c41698464908f009c5e58176908b0f3460a484181320d6241fc167084620ee117856108750b5621482d508c117c619e838f18920d522d6c50718da13a42738d4a8b47146425f85668b1f144c62945798d0e08ec14544ef967e0d92242c28702f6091a1dacc61060317c4320428b980e2ea427741e5967a06c2088c41d096e145c12b8579060230bc4278111076a1354304860b02f217bc2c78485089a07941b8828b0b4616b416343b58a2e12dc20e8199089e17bc30586008603107425b8517076a14f40cc83008f2f106c2f385f70f2e10ca179c293088a0bca41cc1f100d50b1e1858293058d1ade32482510cfd1a4665986a0880f1a4435084070a5a1adc35148378796177a41ac25f0cd520ce13f826890630f2c20046b787d20f9c35b4821856e2a6a40dc23d04762b923f0cb6b0d5d1ee6018802f0f5713f4125457d8afa14f23d1c4930bc605e462287978e5e052c0dd81d88e9b16ec547474b856e326a293c4570a4d1d1e14082308e7f338c44746878a3e1a1a21ac49308691cbe249872e8623) (ReplayFast.packedGroup 6 0x27f64fe8a0f941e097c38c4a0f9a5a351c0c3839304be22b438d49fd8c6a223a456c533141d1cce456846908e61ccc4b6498d89423552399c8ad0e6622b42398d2b0c6a222a0d9c2d30a6a061c0e489b31196020434f8d07002a263401a81ef05d6009c0d9497f894625fa4dcc0a5002922b64b289fd13711de619e8778806f00dc45649fd88f227f43e74a0f87de0d04123824b050e02e403649fd8c6a06f24eec1871366232c44a831710a5276e14381bb142d18d65b881650d5a09ec2898533030e092c31a811302160a7c33c49bb810a03ba4dcc46d12c126d62da86209367061c32d47a58f3a0f443d2498f8abe0d924a4c165135a1b5446fc087016122ce1d089da90ef0f9c54a44638aea118a42ac4b709e51626022858886bf0d7c61148358d6226b23f0c5e10bd61cba3dcc205041201aa08ac11501911e5e55d80d315e50136142804c8207046c081471182fe0052368c4af09e51ade00282348d6303ac48784a704651a8e0228ac0805b00b45074483805a120a34bc02d13711a4e01689fc811300b40444691805a2772345c02d13650836016820c8d1300b446f458f805a163a085c02d021504ee016813a8d0b00b44a44449805a112201ec02d007919fe0168bee8ceb00b466e44ef805a13ba335c02d10a9195601686b08ca700b433a4571805a15c22c2c02d0b0901ce0168072885b00b421641cd805a07322d3c02d0b4d19460168dba8c9300b46494595805a1b422c8c02d16b901ae016806a866b00b419a4015805a00522bec02d167d14a608d824884731064292823889d311cc2aa82ab03ba13a42758c87199d13e61e782ab006613a42758c870d5d077627c8af6809b12bc02681dc89e715ec24c879709a910d61778434891b021c118413384e231ba089c02d091903fe08980ff0265137601680a70a51101e0c484f286e7021406243038b2a031210bca9d01b62b820fec0d301a22a920e8c4e709e215f20d1c33d131d018e19e837680c302ac42e4057850a013425781de8067127c43b403187a228aa017c49f08321f82016c033034600bc0308057006200b445980628347068c35b866a834720d43484033805e018402b8031005a194c10b81a4805f00bc34b80310066117c01681a3145e194a0d1c02f0d2e00c4019845f005a13740d24063806200b40da88fd0ca500be0318443080e14dc0198031005a1c4433f87b9005e0c0c23481a3036a06dc349814b03fa082c196816710422a6c32a86850cd61a241548273079e07442c88b810b7a357c04d864883a319541968685094612940e8402f880e00bc32982610c9100be388867f080e00c401681b70416195441a8031005a06d40a5802f048a0a1c3dc89b5006626ec0b3868b0d261a8c2508c450bc2179c5a086231736327c1b9837115e107460e8804508421942267c23d04762b9a031c44300c601842674835906a1922517c4dd036d1c4620382590c911a863888b16880f1a842b783a9080e1502516c491112128ae1c78a8e886310642338430944b0f345db4a2389560af41ed8cb8915f0adc1d78b870ab2156c61447a189fa13fc1d78b748e030f4404c87f8886b1c0460f84348cdf19bc3d088ae9443270c2454a1f929e256c1f28940943311d43eb41ad803606b401c4a1784fa099a507cb190905261e1f789508e6714dc23989868cc70eb41ea836c8907198c24143ed8e660fb2503c8d11286095c3e44a058682249a500c3c7124d261e4b2897908ee1f522d4c0850b5203121b0c36116c9261643d82750ef923d64bc88ef8e4a097c44548eb81a6033c54848bd958a036454b412f871e04ba452c55d09c601fc5dc47a1917a0fbc4524799940228fa34cc5111761187e684861f0d311c4611f8aee8e1b1e841e883cf0f311c1639c86dd013a1c12385c70b11d61c441c7870c91d70e441ce88f48e171c2c475839711dd1bce5308a6908ce29622d5c9f507362922044c5030462022437942f1930e2612163c2f10b560b1a4fec345068e07341bd465f8cbe218424b8a528baf175c20049078416241a4fcc20b13e30b940dc440f8a0e103a483c2850ac2058c4838cf693b3276430e49eb91ae127c4664097812e1c5a483c305120d115e1f8845693d3124424a889693c70f1c38d49e191c2095c3ec49dd82a6058400a45f98a6a17e460749db868630ca4ecc5bb165927565a08c6093a71424285887c8f6f142428587b693a3291c1cd89f0939f1dd436c825f0f1d27364868499139124363ea888b04b61c923aec903092624323aac965092625ca3a9c7530eaa124c3ae4753893212443a949af935e25624e5c2e305b62c624e4c8850e3e096c3e749c5837a259a4c0c4ed147913e624f84f88d73147c4c0424f849e1ae242cc5211b050c2e24c8858801310bc00442f186160bc2471c0ad11c522e614088b885ab14c416a4839806220e23afc3a318190a8629b82a0804b0d0c012430580ea0c122b8c2830ae119d613f867487f3124c3af432386460fe2027c493009d121e24f8486938714145f641078a92041a333c3cf0ccd26fe2498c208c6b000c31a49bb8a26329a150c517054114ae249852a9373008c5ca49b589fe092a4d9c0a90146042a4d7c72302561e2a43bc3cb05560e6443b49ab879610224d0c1fd09b118660bd86188d7f0fa435f499d819e2b7a4ccc8b10001))))) (q (q (q (ReplayFast.packedGroup 6 0xac23c8075084610e4157870710ea21b42c280f30fb60aa40ae84230a66143c5328089067604ca015c01d006201742fe8b1b03f2108c21c82af0e0e0aa443a8443085e00ac0a58505034e09842c287650dea1cb436e854712fd00ae07287ef100a1f8c23d80750fd20cfc1e18abf0be60fbc2dc858110ca172c01583b683f314cc1698cc50c0a0c9c50941e18312019e21185330a1e181422e82d100cd01d603a87df072e1b9a03ac38f073a01d202ec03100ba01f40f041f7887a1104280898e83c300c402e808f811e1f520c0c43d11d205b621284270e8904264538a2301f713f4280850f03ee02140628065024210b2047c46d0fa101f623c847112d9016e02d8069067101d63a084790dd1019e299806710a60c0c0fc405d803a05b421180310a6e1c1c07d855f0ac20ce402e807d00f601d4662840705a60b3417082db087a17f42c8816f02120c8c047416d86260c5c66240fb884614cc4608cc50c0a0c5c0c584ca80630ccc01840ef83c2125469240bd86860e8422b4031803a12940b68dcd0caa000c01882b70afa02f4051885c817b00c400e84a502da19540018dcd0afa0adc07783f705820da405e82e9040e0be2077c031003a208427e824906520602074c3a3063e0e0a018c01d094a05b40188cf70416058c4f84031800205b400e84a50062024667b820b120e058c18281de806314ec00e816d0062014e0b38b708063024422c801d094a05b432a832d0a6e0ecc0018053026a00440188477139d00c639a80b30a6e0ecc09a8793083e273c35d854701de038407482a901f621f401884a3101100c628285990b7a253401880990df903ee12f80fa81d3129421c8df5168613f434a4091803a05b42528655017e02441fb8167139610ea048c01d094a05b432a80bf01660d2c04880e90bf20be222cc01d094a05b42998423030e2304302416d803a17f4252845902de0574228816d04f612344d64477823626ea22ccb710bf91146324867f0871111605f81f6863f049418f442d884e063c44a408f87da04d421185330a1e2994184808d011e2a4c07786d8858302140578023088210ec160867e87c309843b4434d8e42097c443401d8e660ccc00e421d892a0bbc6b840f9835a0baa00ec3e112aa0f844b4821d003a14641f0834d085a1c7c1cf81350f0e0f34095844512760fa45ce80f5037a176414386ad0daa161c66688250126038413b80f8888b1e1c1d18baf1232347444286ad16e220940b2804500a62b02216cd1d0d86221210ec3e1043a2552215c6ad000108761f0896912563474442827b04390fd66c58962803b0f8400e896087c30074234897108d200741f0895687e30ab421643e18a8e11a41a6801d0a0a1c841cf83e1125a0fc449e83e904be221c35686c3104e1e24250812b04ee21121f8c01d08d21c841cf834d07462ebc48d825f110e2dc435686c302ca209c09a878900a604ac35143e1803a11a4390825f110e09ec369894a86cf12843a8435b893e20da1a6c01d066f0cdc4b084710f9d004e009800702e90cde23484770fa1091608d8244864b230c12f875a849b1e6450e420d87fa097c337401d8e660ca400e8181866e115200ec73309c60074299820d09b609341928d0b0a22140c1ad8180864b08342288894849b1ccc10684c505f2138c00e85110a6609342818345064a0d343a243258a6600742718733041a131417c824d064a0d360c48878864b0074299851109c61ccc10684c505f20934281857d05720f841b6424d8a2214cc280842b085211443a2824d06d202f415c8650841b138c00e8533064a062410682e105c6116c28084290e8a0f841b5420d8e6614cc00e84e3064a0624106834d08b610a41b3874507c3158c118434d8a660c940c582f903120b3416d84530e8a0c8c1b688b90c660fc2192c45d08be140421584290e8a1cc416d8368864714442be8c5085f30ca433b42d98e9a18f2035c2cd069a116200ec7330652229417c82d9031600742998733066e0fd4222806a85f30b640c5801d0a661ccc19b806b0182049412442d9803a229416c83f505f20fea16cc73305a6117c26283230ced0076399832909c61ccc19b832d114a14dc19283b3041a14cc00e85d30c6a0b6426f83e10a26140a1f0c34d000e0f8231ac513064a1ccc106853308b6140c166863516ca1d1a31ac6350c1d0f8614c83e08ba7007439983370a66117426285d2803b138c3998337065a2294192801c89bf000c5e683e18b1a0baa00ec4290856144c299827b08aa334c3298ccd115a2dec41c80e90952042c1f0816b09be08cc00e81de88ab0a34147806a864b1ccc106832905a632a42fe851304f61a341928189002a26e422a8b470ddd0c96169845f0cf2131419249b983160b4c6ab83258a020c922cac0070b2922b6126811b1999229619987328f3f0314042823086cf1404214874506cd194e000879f0ca506062898df703011d1605689b88d170f74280868b06cd09be123852904dd18d62b088a48213137408444e3841a17f2261c4dd189d0fc62af855b09c508363998635030e00de46584c3098a1d14191806b041a00da191c3f106451d1646584c5136614040c384c305a60c9619286768e771d141c783970e7518d639983330c69130e26182d108bd19de19b806a8c6b283c4fe8635030e21fc33b88ad1101) (q (ReplayFast.packedGroup 6 0x24d449682bf0d390b26141823301262cb44a5869d12a5080e03084a505910186013851d040614f430e832706221ad4030854908ba1fec18f878c840719341938311004e124c2a4851d04b20ce422c833304050c9e326831100110c7e221879086231ab4071406189f6038c35685490a3a0b5c013831f04b21934030833908b2080c44c88b28407289438e406191320182096c12d04050b5e16b88db05ae162a170c167095a0c4216bc9b105ae009c29e861d0b76178c01380e300860b84467870911a22364380833917b21ab40a58167064e311446b42e18bc60b8412c86ad16e21bc40a58167092e31143264311862215c216bc46905ae009c29e861d0a76038c03e88db01c6178c27c88d68a7711a416b80270a7a187407182590e4614ec03e864c8a77178c27cc67b16390186349806086730ce436c44f18fb605b6375816d11411396546895489c7000439a44df873213e2088c4910221136e0f085a688631264218436185320d820f0c42503c1132e1408688898b127c352449589ca227a247c3c10b9d12361e488f8807b144c01e4471878a1a9a088c4710221121e1e7848688f716145ec44798eba1264248890088ef09cc40944698086038a22fc5731bed0dee0b3837a88bb096422cc6d904ee1bc2228c77b04ee204a216c959125e104c49f42ad903a09dc3bf4235905209dc3c542058e3a0f2438b41cd840a06c2021c6ad107e010a089c2ad0c89039e0138bb681030a0c11a4043808602042998187048e092c090827b0f3d020629981870496072405f827b0225010e21681cd0a6e010c040870b0012235a040c10500121932021c00105060b4c0408165135a010c0738b7b0cd509ae13587168887147429e86230af6345a216c1cd04f625245b841f5940a24920e6c1f504f60724118822f014a07320facb710daa05543a282cd0646010c0c281f4855b0ae415687450afa1aca1a5c3450e890b063da82730f610ac66f8888681030e9c169853101020d2a013c2b1003a10b4013846d11b200740138479085a110c16086e2888720fc00e802708e610b446b409587aa0252055c3dd015510b6013842d08e6193221dc15d0d6d09ae1cc826a885b0ac4216802708da20fc170442d804e11e4325442194ae11a452f407d856e01f2013c027003a237412c80270e490dfe1d1837e825f04bc4e3839d0e810fde44382750f110c5e18b84ca876f0adc6fa436d8e8a08c21a9c2b900460db219bc20b076d009e1a983f705620cdc013440785a619aa1a9c02705620fdc43a835287ef009c35682b087eb0a1402488f0876f12a400b4337966a0cda0dbcb3501c506460c881b68593195400182c901c50bae362895485af146417542c982ce15c2103c50f040d094e36783e7140501463248a9a804f009c2878051040f129421040ab81560b5a028c33300a103ce496839d0e4101460798051004e0adc03e82b0804f009c00e820708d2195a103c01d05c22362079c027003a0edc23882c101e5070e103876880a314dc00e81c307ea01420e1c01d03860fd439a41c3865a1e4c2a38537004e007428283f517220b2412985df0c7a070c6d083e70ba1094e46c8253110d0fd636a832304f6019448781f2876f1f4412b88d8870720d45b840958a620b4c1d18343012a0b5a1b4cbd902aa130a013c333004d0d4e00e870f0cb90d2e1418235014e163c04a402780020ccc013832d0f090c4e0c682590db20f4438b418d8ef60f44467402785620c4c4218167003a27841898dcb05760ac4252884302ba114400e802704f607cc04386d4804f0c4c158884302ce007429b8027140e372c0ae80650c660634199834b09660b9447381a50f990d2e25284231182117a19cc2590ef50c4e18982b1003a09ec5b886d5064626b404384c5030a19c40e64329865a2332193c327102a124c40b4327892e1284480432384f62dc4190859b13590c8613d8b7117c6099a18fc98307e90c4e18982b104f62dc436a89ad015a32fc669811d0d610c4e158830584f60c0e1178231094e1b5a0f2c79d0f4a275a0c9c19302be082c0f242eb8a36147447942e184b21c82048c4a901210b6e257869885a328a41f28a0a858309643dd42b1803a038a157c5170ad1009e421815d004d07e62788352804f210c6e580270846143c29881f8808709ec66989ad023a010a103c2770f6107e614d8674831f04f40c7407f80fe08520f0c2b1114d06062da81c900b905a618480b082af0e2c175413393d22222079c6e508e21c82072c0bf0ca9022601a81b480630adc018407d82ce0602029c57d06c900c61d6864503ee0d141a3805c80570f2c5d68858803b0074015805300fa00c42368089110d00c600e802b00a600c4445807d84be01f4044846d0e41023e4b98495123d02260158031003a14cc0c38cd70c0a0c844298d9d005501f60188d2a80eb2d042f5869c80cf108c4d9405d82d2055c00a402b803a0174015807500ce22d415b83ad0c8a07dc4638345168606b42d4824a80cf0074018805d005601d4211806714ca238c0f0832280cf0074018802b00ba01d403e84ad116a0adc2478bbf00cd01f63a5801c80eb0f5442d801c805700c4015807d011d00ae2fe805d00620074015856114ca07e40338075059a183a03ac18b198a0c9c265402b805611e43e38031003a01742fe8b1b03f2) (ReplayFast.packedGroup 6 0x291a0aac31f083225ba004c1f30daa02845b881550d5a0a0c004800102ce0afc146833483e72dc40aa86ad0daa09ec0f94315862a1c9a0fbc2b703ed0c86233896e85c7128c24e89bc848b091413442e1851e0be2029c0a5015a144c00a829b00a50a2e14584850d0d0afe13d8b7102aa059c19081830be90a7e21985e70c460a8429e42918832113a13bcda1097e1e8c31e41d984ee20b20a3c1d9028e07ce17a8167121d0766136811d121d06fe39381d90f1d059e03281bf023904c631381f3024209a208fc26705220476133811d04d903b625b8a1481b70afc435849910c1036606c8a9101b62b2a06cc0d901ae2a82004c27b0011037e06f80d701a22b1206fcacb019e2b6a034c3a7178d014e056805280130ce419983390656037c36a86ad16e201a40b38339075200cc39382f1098e047c361831102620b8c17089a9020200240768a52823f2dc40b380df0d860ce41d480690daa0c4409883690a260d241d382cb053e0e0428a83e3023e07cc0708033098e0bc439382e305c2159c31e85cd065609944d4895107760ee4177833f13d90b8e1718afe830b23ac45e406981be0da43568323030a19c403488531ae90ce621580de85c7034457a41918832113461f843280ff0ce44f28ce480b70b9402d807f032107f621481fd08b50856171854283df07bc10a433993e631f44f743198a8e0c62194cb2b0a7907d624c849f123d01f603e81f482cb01143d740df81be2dc436a86ad02ca0ca2197c411081a1592170c2e10de50ca646f89ac84ef09dc3c741d9825625720afc099022707440ec40eb8afa044a06fc22f02be08c4052832300ca03aa06ac3d316d9034e06a8aeb01a62ada06ac0d501be2a5a193c32701b6034454b432795b6034c550431f8a0e352a189c71b07ce1c72075c0eb03e50c46313863b04d10c3e2c988c485c310842368473149d09361268a1e81f30b3414d80f908c10b5e3ac89e707362902168c5ab0ecd09664e8876284a71ebc12c89c104ee1622126c24d04a6119c69b82d084a7094c51883e51421093616b846704990b5e1298a42857f12742508a54854f13b4485898107ca286a14fc29f070909ae5ec81590985095e28981690272095a07dc42301f503b64828a0901da289a10bc79701be035454e41fd89fe0a9a058c0b1047e08ec57540b195c62c4a008c1fd042d001e00880070161086e25b821a84b31d9c524812b0f5d04e61178231004604e212bc4530495080e48983970e29039e0738915078e1df20faca010efd078e345840a83b312545db41cb8a360e4c5db41b784d60e7c1ce8928832711dc438418d988a25aa0b6c38f03b901f61e8807c825b33a444040e787a60f143c140e399ce222a04acc03110501f61e1878280eb178c0e58b1c80c311fc0fa404383c2164426d40338b5e010c384804300660e744678033073e0e5c021806111a2064c46a406180660e7c1cb8043004e234446a88d711662ebc04a82a9119a04b421a88d28087010c03e816d00c2039c07140618086096436c807d0e2e0f440b68459004e1c7c26b867b01c5010e12c807d02da00cc01386f1092e1ca407180610506010c0798bd90296059c38f8b1d00ea178203ec18d01c601f4030418d84b21c7c0c6816d04b21bc407180610d86010c36c872113c6041c1998488831b05b412c86f10066009c38e83930e322ebc38a83cb0c9e1be436184590cf6135a0b6c0e30d5a0182086c531131500ce0868709021a00cc13087ba821b00cc03040e784f610ec5b886d505ea05bc46f40979942025a055c0a9014619fa030c2570c95015e6be844b029a2022019c0610066236a026c9a100ad00ce0308027006602ac026881901ce038c02181670a92114408688d902da14640c68bb6809b00cc02680ab065e018401380e3008604320c9c3d510b50436282877b08a2233446c889b0c3a32aa073c061015600cc2a480e30086204c46b877b08a223644c983c711a502ae01380610326038c021827d02be02ac25688d911ba342424884b50c3e188c0dd857b19220762055c0610326038c021802708f2236446e8d090c4615ec448404d80660184013804d01c6010c2a4881311aa1dec22888d9092e0f346ff404d81c62cd40c980e3008609f40308033032a009c23c81c111ba235446c88d70ef612d468483cd0c4618942bd84f30bba12bc07340338066038c0218061004e1054311857b11ba0434470403380660f6407182830ae6265403082d701c600cc5b388cf0086236428c88d7004e07741944033800206dc055806101c6010c013815f05c2237446c85190c3e00cc0dd804c81cf1c2433e868111ba235407388cc836f00040c9c0e30086064a019c8d5119e235c01988cc8157038c05582d6825b1334470410d8922345a030c0610b15039e41889911356043426c830f03c604b2030c061036e147418882030a92117410c831301cd018616b831100c2038c0b381b709e2009c28e82030a92117415f8bb6836f06dc030431180c2038c1018311063e1cf41978d62863f080c071806102ce37d4154804303261474188845d004e152429e8bb70c3a125c2dd881d0de221043b7431182ce0eda164c7050e721cda15fc3bf10b5080e013851d040614f430d8b410c3a05e42dd806101c6010c141816706f60b8415f82330592024c5968850857f))) (q (ReplayFast.packedGroup 6 0xb21fbcb3704c2103438e43f1965a1fe449b40ef84fa08bc0ac816b0e8e163c169801d0dde001c09c8ca909962f1c1f1828701dd018e067806283eb07d42d642bb885e12643aa402f8a6a002400e8537051223bc1a686bb079e0aac20c841f1aba00bc1ce86f9044a0a2a026c53705420a24477834d020a077424c853d08320a7c35d8623029615ec02641138bda18f415d4097812e09d408940a980120074477834d0a3202a41c5816d8a7a188c2bd8149945a0272054c02907ba002400e834702fe054c04e84b500921dc40b683b0809313fc27e836502920aa40dd852a805301240b08035057202a401443b1801e05fc310434787e213ba1a2c6450cc613fc2808347068a02a43888878866f249c1e0892883f313a40fc431b993e188c2bd860082db0aa437b412d83321a1a077c38b0c71039e4af893501de104c4a24055988a27542f04033802e00cc02a8009012b1f3c130871e80ab005c0de803381ce09c4019822f130900ce0738271045e00cc0738555003a0154086812d012a1cfc1c983e916ed04b639f801d02da23b4288873507aa117c0718b5f083612dc096808f87de023a0b6c51b02d9043643f82750f010156073873504e214dc02a809516be0e9419b80e30e7e0c6c096405581ce1cd4019801d16be1cfc1d3812d05de0154476851107aa22cc22f82a9192e038a02ac2ef0556015421a89bf07c612cc08683f681cf039c1d8800900bd0f6648989230be224421d8c0e707610e464ec8c9e81cf039c3c280e7093e00cc00e8391001208bc1dd85630a8e270c24f85050b3217941c5801d036e104459b826107b21c72208c34308160d9420b8996881b0e4c38c43918a6e0e4420f437186e22eda1f0cd4711050e4624f8033003a270c2a380e7070a097c38e839107b3072c38c439181ce127c019801d13860e1412f85370a0a151c2ef863d0a2e0e9418983190966232c1a685a301390e1637c839f11050dc62a5831c81cf039c29b83bb083d0d5e1f086d881cf2dc4073423985560d5a073c0e7006600742a3849f0a0a177c304809d1a2e0ccc477402f8a8e127c28285990bca00744e18105051200bc472823906990d663048600864b10642f285ef1a1e3112167c1510b5907e615581f8857733c41b8866c85630544557831f055213d46cb866284bb0e744e14239882e26ca0e8c54d03a108763d088ae82130af4084406b85a601aa104c549043903a61a180e8840f126c44841ef87221de20dac385168906ae283823882b7148435f4133879e1312092c1ff12fd023e1a08470802f005c20a8079802e00cc5b88537074a009e42187fd030e335c0da807903dd005e0138017011e02ac21e409d9a4a2222047c2b7004f2dc429b8125004e1c4c1d24027840e04945b88537074a0a2435d8df5011e1c4c5b8834d0a32009c1e784410ac214f4099809c824b00cc5b88537035612b4104838b074a0aec32a877702b6140408280bf0d3e112460782cf05be04943dc81b8841306ac1548b71004e14dc14486bb069a0f3c28c8209011e14f40fc861d0b760d6455f8227110108265b8853713f20e920d5c1ab040f081c00b803316e214dc13f810105120e7429b841f069a1aec5c885350d560a1c10485bf0b2e0bbc38d42098a6e107c2a38289079e0e741a685390a0a112c63983d91a5506ae1038b7117220aa400b802704fe0c9409981aa840f081c00b41ab8a6e0a2435d81ab079e07e20fbc457066904ce2d2861b168218740bc85bf0d3a0ac200bc01703ee2dc429b89cf0d760f4c1d28027083e145c099808f01222e420d5c5370d76103424d8d2a826714f404e861d0c3609c40bc8b41088502765db89c30a9225da00bcb710266023c00b82a11ac6027401381050a7a187430d8179168211342158bb7084211f2099cb71013a024400b80270822097200bc02716e200cc04e8537085204cc1c585fd04fa12b432a8777002e02fc34f820903560b3c22a408f811e126c248891c8267358c22781330856270c49a842183f20aa4389413382661084695444f96be0fdc071873f0c3e276c62141f98a0a07e430e853d09ce2d62214c091074907e62dd81f884bb0974214444d84e2110e2a98b5f0e7e1a741fb40ef8dc2223a04ecb71004e1cd407782890a6e273c1e886bb01661414221839d10da107c263844b1a56027407983d915b1112e4448703043a1bfa221cb71004e1cd407787db051214dc4e783d10877270c20f40ef96e21cd4013853706661e4c35d841f0a8e06dc28b80ef176d10ae29b8a208853358c214425d8b920e3c12e44298a6e172412e848b18922a3a055c50101562172210c13304be10821ecc07f097212d41ec44218922126c3954325993e32ac1924415895a2c6a206c40d1022128c44b4411855237d2206c49b093a202a0fbc38b03ed07e60fc85de87b30e743b0411184c21c8c39081110e490eee00487d904c21ca21dcc395136d0d261a487d6852f146c14b43b786f2092a1c2c0090a262eaa1c0c4d712e9071e59b86ed0fd60e543f9403b8076071a1a4c34912f10dee3f08b1c823b09ec004826d023a1ac2171c2e314a50da60a684d6869307fc4164339943225e2017c2ab005d0c8e140822f02b20db2028c15d0cfe0142171ca5b08d6200215fc2e3107a126c435428d93be0aac4d241f3810a18820b3c7ad079a) (q (ReplayFast.packedGroup 6 0x7421786c317b2313c04980231792091c14381b7193e18e430e83130b760984022c7c7165a1f2a017c0250776151c0048029003a141c1fb8c9f0c3a18942ee802f06ae01142508751021d011640f882307721bc2017c0250776007400483f7193e18742dd85170d862f64627814b01260c3421640258052007421780ef019a025c07c802507be0cac25082890a6e273c39a842f00661aec0a58847003e01141558a7116d900960128c81015e003c0bb802e81f314dc4e783d307a21aec5d78288812f14dc06689cf00521cd4077801d07be128407c81130512040404b86f910fe02640e881ee822700a41ef84a10e6a00742838129063a152c2cc8b810bca0ac4089412980520f7c2508735003a04a443f851b06e103e629b80cd139e0f1c18e40f783e63602066c029003a14dc28383df0942033414480f901ee0e7437c841f04e605442a38599063e2db45c084f506a208aa07bc0cd051203bc00e8537083e145c07b40cd819a00a41ef80ef003a14dc1d088b3083e0aa42a3831d175e1aec1e2814903c602742588434829312840e740cd80520f7c00e853701f20334144810102521be443f86bd067a18742dd8c79019e0a5c17b841e819b03e401483df094203bc29b83a5003a141c066838b068a0aa415c8347076214cc20f834d0a8e1b2413981138df20e5c43f40cd80520f7c00e853702521be443f86bd04fe107c066831c81f303e414483c3063903e60778537074a0d1415986bb078a0c72077c029003a14dc1f080ef01f21cd44e783cd07be12840898289036e025c0af86f8822700a41ef83e10a6e273c1e6801d02260e14327809c822700a41ef84a10a6e273c1e68735003a16b40a5802e81f30f8401480f9051206dc1e484e300520f7c2508537003a10ea07cc11301de00a427180f88253128413982ce822703bc1f085370796042e5d786ba81f3007437b82a9081e0272077c3e10a6e107c00e83db01de08345bb40ef87c20f0418e40a99b4a0cda03ec7c7071e1f2201ac029003a01f433d803480af10bc02b400b8efe2074488800b12fd00d618682350b5900b66708888805300a41958034805300a4004805f006a03bc1998029050208bc29a83bb0a2e02a401a814b00120074016840d022203cc14587d481df00a4004805f00520eec28b80a9050208bc0a5801d0a6e1052054c03500520226140822f02b21d1c01180ea80a714cc07c40358052002404484af00be157c1dd8281045e05640a587470046144c054836d0afa00d41c583f70a6a014a044c0290a6e022436180a9065a118a054c02907760a04117814b00120074208408980520eec28b8281045e052c004801d011202a408580ef0595042e09a853707da0ecc18689af15f502a629b828110e60b6a044c02907760a04117814b0012007402f8411005200241dd8281045e05640a587470046144c1b6857d006a07c41fb4035893e145c00e8c9f061a18742f18c53031900be5d78032805314dc1d28035005200bc037c333009b0e9c0d9402f80520cac1a6804d005214dc1d28333005e00d2026c0290a6e0e9419988ef006a0e9c29a8343083e0a2c0a581cd03ed00a601a8537074a00a40c381c913661eac05f810b00931a44044402987c2007429b834d00520a2426f83990d760cb44778537003a126418d841e80530d341f080350a6e0e941d18049015200a4105834702fe160a024c537006a2ebc35d849f07460d0c28c827d074a06540e0801d139e00cc0a5815302c2311422485e90bce178c1f185b70bba188c304853d073e012447784a90416107c13b809c80930f2c32c84d91322101425d84bd0252191c03740358a6e00d400e833311de01241448105009a12641e781f8809314dc1d280490a660ec401a83ad022600a41a34113809200d429b83a5039214cc1d88187075a0cac01981610d2215f46c080851991012615080350a6e00740248289020a03de0ee804d86561aea024c035066623bc24c834d08320074024832b009a00cc0a5829e809300d41d683d50a6e0e9400e8029068e05fc0a983b1013a107c25f8048809b00d429b833311de126420c801d139e0cac35d803307a6052c62285e3083e151c089810d063d00d600e83e107b600d429b83a5030e07d4477849902920ecc1448a8709be1aec0268575116101361f0828907920f6c29b83b3151204d44e780b3009a2bec56b80f7039507d629b83a5041606c420f809d0296145c18641498a6e0e9401a80a305a60522051c1c90a660ec40c3828507ba00a400a8d810146040a0a4c3e10a6e1aec1e583a5006a061c29983db003a273c019814b03ea091c13a8287111e056c43f404d826a213457d403587c2007429b80350512137c35d832d07c20a241e483db0a6e0ecc54482a111de013424c8135139e02cc5db8afb01ee2b5a01ac3db0a6e0e940a4820b065a0d3400e83db195618742f184190a6e0e9435d849f0d5e0a7c154814b036206e4019817f006a0ba42774149869a007465586230af6052447743db93460f820e6c18303990b4e28884af0a6e15d41ed8be8807b12a414088f6805b0e9c1698281045e0564289816b0e8e163c01680bf00791056080840c8823145c02f81b7081b0c340ee892e859714d4140822f02b21d1c00381390996183412541f187460d0c11780230a260db422482cb03e2) (ReplayFast.packedGroup 6 0x1b943da87c70942151c27b40619af2202202bc7cd1106096c38e40558db2096c3ba404988121004427884a808f052c297800300ae22ac1174005800a00de01b8603195e188201bc249048e23241b9402d87ce1fb2001c02d066600940048003005a30c4681879512fa25d4105895d008e25bc0838036808f30c40244037883612fc6d0863d02f21cbc0dd8b7303b6038435d804712a100b60018009004a00b4681897912ea01844be84b7006e061c6c08d9d050e01bc4a1811b0a4213840dd83f8806f25bc01b805480c30094016800312ea0184024c187001236043ca81c900da02fc024840680db00244be8d9d050e061c6c080b912ba1e5468189430146219c4994061804a00244b78037083e015602a8225111900b61d48009005a222c0048003005a256c4bd80e304e2089c4b9806112da061c6b78d811b3a156c090806c80c312fc1768577126219a44a04055897e154c138805518960dea016c003016a09c40048061005a061c6b78d811b3a156c090808500da1cfa042c003016a01840168d9d050e07040048195004a08dc37c82631106167c13c812b05da15dc43e8c3d10fd00b6004888f001200b4444852f1ade15dc2ac826f050e221c138846718c221543204061800609c406a81871ade36046ce855b02420214030806d180502161388ce300db15dc1b9810280c3367414381871b0202e46b7855b16c20e2c138800905da15dc04286cb00c201b408640d5844a14bc07c828701aa257c145895681ab088411382250a5e153c1768577025225c449a80d5128904a6145892d186e24f207cc52f0aee09ba076c55308ce311425c85e30c12134a05ac0030012138a04bc09701ae267204bcac701a22b3a03ac3f3054e2cc2001c0030aee000c1d480031862002421782ed0d8e0e2c05480970ea601d204bc86d0a0e0aec04b862b0b8202d407c895b128e24e449484b701d903e631585c10bbe18f407c86cb096e305442c80d7126e199449240f98bbe17144bd8941143e253c2908341058a3552077c939125235dc44140b5911224bc04d842c812f24d44478977128a15246bb40858236002408180850bfe02d203ac5070e2e1c8c39487190df2152420d852100e9013615282388007000c0128097126604a41998009083e151c0128975009a03bc07c412982520ccc001410b883e12e40854129812e0094004897512f212644a189330a0e107c25b810b92a203b629083ef07860c6204bc0030666000c04b88b30552002420f802512f203b44b780370a3e12e421885e1168217546038291050e1862076c0ed012f025c01280091286000c4ba83330926107c290850712f212dc4c38318812f000c004802512a20f1c1e289cf0d760acc1a24003804a000c04b8009112625bc4ae8507083e147c4ba8493097e0c64083c3e712a103e624985070bbe18242d0896f12f200dc08384b5040e20b435d827d0da1025e00480f902160094004800301f225bc20f851f012e257424f8535004a141c4a88877050e303c12380c103060be207cc009083e025c012800312de257407c8943021e0fa428f854700120094283849f0c22177c30b85cb0bb20a1c09489cf090220ca094c3b90e4d044e1048950821f0cb435d4097804a0024001896f0a0e25e424c80371bce025c20f40f9804a379a01bc32112f1000e0c38003006e277400140ed830e26cc465837f10c62252001c009004a141c4ba84930a92367420f828701f236741438009083e009407689750926141c00182a70c2e0cb427585210d762d5c4ff40ed8012009428389790932367420f82870a8e03b407cc8930c222d0407c810f0c6e22ea087c9331aee250a07cc74f0ad61d0a076c547000618441538b410c2e15b429080ec8007072429983b1077e000c2be8015010a0dac1598dea8007061c29980030c410216042802881e7148410d40ef8786254206ac33d035503362a3862c815f0b6442c40978a8e12e463b40338a4a12e40194075867a366c0d14071975210c201ac547097200aa019c3e9063100be4e082ab13e900a60c38d80804b00a400e802500120eec0388357006609843d881c3094200bc3e383d104b900be0148025001201c4019826103860d5c017801d006a22cc15487cb00ea1f4a01ac029004a002401982610f62128403881c306ae0eec28b8547003a1f241cb8bb7078e1f2a019c025001201c41ab802f0776151c014801d085e1bc4372845909420534019830511660aa44f18b6c806700a437884a100120d5c1dd85170a6e00cc080803480671bc400486e5029a128422c8547003a10bc1ea8097071600cc25383531792188427f864517460aa406a8202812f1bc425085170a8e00744f18bb680eb0f1c2074033865600ca038c02f004a0eec0048029003a10bc3618bd9189e052c00984a70126008c26e8bc90282025c29a8247050e01c413087c70f960e741c840718776002437887170e360e4403a863d055e12cc19986e50e4a119403880f280eb0a0c03a8722812f00a400e85370202188464f85330c3a178c04b82610f8e1f243e884190aa1025e37886e519a21c82017c0250776151c0048029003a00bc1ab80970c3a327c0578261073e1f32057c6f10e3a1b9422c8723079a0da204bc507012e09843d883670f99025e28386f106ce1c72017c02f0a6a00941dd80090052)))) (q (q (ReplayFast.packedGroup 6 0x24c217825700220b0c49081570ccd004624982810a260f5c257897908ea00443b380f30e8501d606a8053050208bc0b5803d0e8e03dc0c480eb005d014e0238025133e00bc001842f105a076432f807500a625d40a689330656121c490404d809a2482029c6ed00a61daa03ac03d01aa000c21780f1046208bc07b80ad179100f601780d5008e144c001802500ea00f43618bd90506313c0538093017a132409440bd8a6a035402385130006009421780bd0fae04744ba8933085e06d41eb833b0266248201ec00301aa00bc03a803d059610bc0128003008e0ccc05ec7f701c100f600180d5005e011c01280bd007a04a205ec02f00ea02f400180d5085e0e0c078c27b01a901d601780470006009403a8123008e009406a80930a26000c0788281025212a41eb88f7038a25d44908133126503c60128003008e0ccc070c34904220552008c217065e004203ac6d501a9014e3f581ef0fc900be06a805301c20a04117816b0a26056407887470b1e00bc050813a805f01d406a8053005e03841408139181e17e417040f181aa0384140822f0e8e014c0a58093005e011c0018025085e01d4078811d05c61bb43f987e50736199c19687dc81e30dbc4ba8b1d0bd217042f085eb09261c9c499895d12fa25bc1cd86650a3e12fc6b68667058e064203ac0d501c20a0411781590e8e07c4029c10d01aa0384140822f02b205ac3a380470a26000c01280f7035a04f41d983ed0fae01d40d481a71566075c54580f109ba1a1402940f1826a04e446f8aa305262a7c07886de827b1b0c0a4410d821a01d6023802500ea03540708281045e052c02380250d8625d458e85e90bba1c9c4ae897d12860ee43c7410d804a000c023812281c3043401780d5000610bc0b0801301c205041418c4f09ba04fc09e8535049603046e082f8828304340b0800301aa10bc18280e101aa09ec36a8147081503860128003008e035421780e100de14cc091c7d7023b11ac4b740e1800610bc2538025008e0354070846b12de14cc3108bc900461b52086c001008e00940b0814b03b2059a071c0d5000610bc5b886d5004632fc08e40e183b21a0c28387f3100e04343d981c70fd6151c4c640db92ba25f44a181bf1b860e546aa402f81aa011c2898003004a10bc2ba812301c61b0c5ec8c4f004625e406d826b005e1a343fb402f8a262f6429a826b02961b0c34684c705e222c414d8b2919820a2c01740db829610bc5e48175197e050406d865b0fed036e29a824b04220d2421780db0aea053c23284b309aa10dc270860701c22664017828d0c5225420a7c53506f22c8c12c82d705160b42071c0470006009419c81230a6a011c06a8025029e1d1c140822f02b207c4071414f8006009402382110692054a0a4c5130b2a1d12091c123008e000c0a4412381aa011c012814f02be14cc06a812305021d1c0238513004a165419180e381c61c9a0b3cdc30701057e0238003004a04a20aac4c702bd04a64be89790fae026c4b74123808e000c0128349042205840948533000610bc2538047004a04d431081ad1792008c09182410629048e2998047004a092409182a7164904a6217800302c2052c1088025008e0d2406d81d915020554086812902cd03de29980f682c32dc406a415f85e22c9a0a9c135037e2be20a7c6c300eb0fb41d980748293009419c412d8a0e0d6a094c129079a1ebc04d87a88253292404d8a40821b1fcc1e6876a81ab011c00183a4819f0f2419e852107d2033a023c52f053a011a05ac0b50e8e0a0401b8159045d013e43e825b0e2d011e02380a9009d011e02780d5008e1d1c140822f004605642be86c3194a1e1206ac0d50006015a083c1070f95035629780d50a85041e440825b0e3503e612d871481ab013c1e48003075e1f1c43e825b0409015602a87688137126404d404f808e14bc00182ed009e1d1c140822f02b202dc0838577006e043438e80d501f10436027852f008e0a0417680030e8e08bc0ac8577006e03b409c8249050e02dc0838093021a04a423a8941186e25ea094c52f050208bc0b587470a1a03b40b48417016e15dc0a58093085e03e43a984330bd217042098718821b14bc0278047050208bc3a382ed000605642bb8037016e041c498847501f21c5a083c52f0006013c0238747050208bc0ac809305da15dc01b80ed020e1f32076c52f0aee02dc3a3850d01d9041e00187c70272092414381038fb230dc3e440f98a5e15dc05b82810e8e143407180ed8d0a09ac28189b505460a64166818b062e07f2071c22f026a04e412581ad0021035623a895a809f0bb42978003085e02dc02b89cd009e21f404285070a8615dc1c5887f067a14841f486f9018a033e06780d701a2323420940cf867a100c5c985db019e0bea062c5471aaa035c0d1409b88ea147c25c83250c1613540cf812c809f026c12d814f000614bc05b890d00ae02142bb87190a420fa402787228137000c02b852f0f8e02142bb87c90dca026c61b828704dd02e611280ec810b1f64183888e80db1c8412d8886808f011c176852f016e01b40018084816b01bc00282330147129c032c6210c1a063c12480650189021629785430a5e10bc1d5806f11560c0a037cbd9189e029c0508bc90c4101b60018057085e05cc108890d00da018423a81ff160d01b616087b10fb2) (q (ReplayFast.packedGroup 6 0xfd4013816310de1c4c33f81b905ce0b7c34f40298002005c0488027802e30c401740178002009c00b8034804f009c010804111ea00040108035004e12b440680410052107c25c803d0d760e9c018865512ea24cc43780bf12a210745b1833f07c611c201ec001131200d60108027008200ba013c001004e005c01a802780020084013880d007a15dc389897912ba00a435d89750d520aa41e5895105fa0bbc33985b2807b00044c480278006259c2bb802180420004013801782c6005a013c035004300f4013800110de109c38984a90416241c0b181df0042109400a81b101161a3c14781cd05f100f60138c31008d005e45b8016804f000401383a9007a058c4068989002e21bc20b802911ea1aec4a18975096a107c0478950807b009c1d4802f80062712014c34d12dd009e000802702c62034014802f002e1c4c15b886f082e071435d894312f225744b7897512a212d41f28470805f00044c4802680530004013852f042a1c4a013c003138a000c17682eb000614dc4aa893b004e25944b483e902b600f41438d9d12c1009e1c583950d8e1d5a000c001066600bc29b83a5000606f40148027069a0f7c20f801d0a0a000447784b900ce1aec1d380310512027426383cf063a2ccc104839d04e61be2014c001066600bc00181bd000201a429b841f0a2e0e9400e88ef005205b41a640698a6e0e94018810480cf0cac000402f805e014c00040618f9221fc12d871880bb1f1407c887a80a70cc41d2404f80da1f42026c7eb100e1f743f8808f100100be017804d00a6009e027802680a7000401783310f2a00c430a893312ea25bc20f832b0d760f3c089404d809a0ccc000404d805e143c0268533030e009c2118180809b0004198894312de20b44bc849d009a24cc30a8795021501360178031000100be00080030752259a014c50f00c100060148001074900ae4cf861116820bc4187402980560f84015801d0002013401484a5005e14d40298655017e303c125828702f6107c1a6809d0d7212fc1da402f8002107c015804d005200bc252865500ba007443f84b111f500be000841f0056013401484a50caa00bc02ec50f0a66061c21185b4805f007412f834d0e3223ec25f809c8053019c0268001005e00a420f402f80560efc1e4885b051100a601585170a8e019c026801d005200bc27189c3091a0e2c034893100ba24b2034c343056e216c3af8b750dee158c0a340678002107c015804d00ce00a400e88ef069a12e447d887e80cf000420f802b009a00a4034825f1a56019c38c40698a8e00ac00e825f1a560f7c38c8273093a072a02ec50500b900a6287853303921c1c0c38423005201e2033c393003a0fa42bf83c109721d2202ec5df06b101360158035800606f2015c02b00022572015c02b0a6a00d4000804d094a014c32a80bf181e0a1c02e80e90c2901763ca841f105a25bc4ba806918d100ae000888d006a00040268795094a142c4a1841f105a151c290805d1b9625bc4ba8497097e00ac087405d9286142c15a82b70d760fb449988930946088a01ac0350002223201ac0350002011c033805c80d30efc42d889280bb000401a8047133e266c2858795083e20b44b789751bce177c2d08c690c7a17dc143869d181e15840724055856e015201ac001006a2232014c029048e01740468242806b142c02680010f2a143c4a18979105a107c24e803512de01862998187084626d201ac03500661aec1e68893056a273c02ac0ab1419014e421804f830e0b5434d805c809b0004023c00312cd00fe1f4803d880230e46784007809e1f1a000cc310002001a017c21919e5001e297850d000e00bc21185430a82156458d8c9b007a05c429383b7136900f629785410ab2326c58d84230a1a061c30285b5052a0172017c577005e256c4af85470e6a0bb439e803d01de1c7201ec49d0922215a017c02f121a00fc24e8577007900fe03087b0807b00bc02a83cd121a02140038735007e00f442689d3025600cc390403d805e14bc02a8735026a2fd401e403f8a5e22ba01ec0850a8e041c1f983e714ea2112017c577000e04d401780531ade15742ad852f0a1a011c28086cd0fb60af401f8a22805f14bc6b7855d005e0a1c363873505da1cf401e884b109a213c4e98d4e807b0fcc39e80b307161cd409a8075007a21b40348097009a18aa03ac3f30df60ff453b8c1480d3131c284807f14f1014e059805300d208644d7406987e62b3c50f849d0d9620ba029c447093a0b22026c5c10d96039a023c6c71ade15640088438807f217c011803e800f14bc00189c912aa001c6b781870aba36042bb803d8762046c17a40078d6a1cd42bb800309ca04d417680b30db629cc003402f8a5209a2003c0030db6079405980070d8e0e2c568824d182900962638ad2802703ec21f40118a5e14341ae8502800f1424285889c800700bc06a8513000610bc01e80070022004c346826a8027313c05380a117b214cc289801302ea2f246c08247018214cc34b837d0eda07ec19a4011800e00f401780d501c61d1c140822f02d605642c78089027201a2003c02f01aa011c01280070d862f64627814b012607144ba832b126609940264007807a00bc0238003004a014c03a87d712ea0094023893301aa14cc140813904920a1c3a38007045e05ac0a580f7035a) (ReplayFast.packedGroup 6 0x21fc1f483ff10fa02a419e800c800f003c128888b111e001c25b8888800f009400782510022223c2bb887f07d202ec01b8027077a001c19d8ca510f9009e00782510022009c2bb887e804f003c128888f004a003c12883ff0c260fa40068341110100762bc82250a8e0074013400d872a003201dc00113f500de1c5800f04a200443b98025072a21fc12a803580121f2200cc0191572066c58b4033875e0042014cda106021ae2012c017000221a401080171105008600b871d0012003c00b8200801f005c00088d5006a000401d800f004a151c01b8507004200a440983950a420fa42508043119e00cc361877b08a216c2019c001102612841ca850710e2064c0a886c1182a155c2e280d101ae16746c28376804300a4008850d004a003c01d8035002e00041b7839507d20084268862f0ade2fec0198271019e228c46783dd06c60fcc09a8131012d00ce2e683e90a420e541b785070a8e177c09689eb092622c409a877b02560ee446983f301ea176c1a0848f1be62bf40f385c705e60dd2010c025007600840088b61004a00d41ca85070076000446e849900860ebc46740218a0e000401088dd11b2126405c8032804301140108009000221c2022c00111ba026c46c402180021eea007c03b006a000400780250042078402a847b119e21c41cd804111a20fa42908661008e16ec0688c62804b00044704021804a003c00080210a12142c46786c310e1009600088cc8043004401d80350002008406880dd008a0094000887100220fa42908047043a233a023c3eb0cc10116000803500420374007803b166a1b0c40988cf094601044688043819e0312020c57700210086010802980220004012c57711a10086008803b006a00041ca83e90a42100c2ec85db0b76171c10e88cf00c631e2007c011043a003c00b8135002200ec01a8001119a233c3bd88e10a120264095854700422cd4059887113f6009443740218ef611440108812801f0784000804110e22cd4021800f005101060088001006a1dec095803d119e026400b8135043e02cc45f80258002238427e8423016e1334012403d843a004201dc3c10002234a01bc00111ad00d60008708802f0ea4008c017002100c60f581a4805f09ec0f4800480572e9c5b8402996e21b5413d8591010e0bd2013c50709321842010c4a301f9005e0048016803f133c350401d8972148c5a085d5180e08ec1484019833a06a45564015802a005e000803a802b049c00080dd01ae01ec2c6801901be2b541d580138192031c02c8bd280230004041400b80e233c2003c38d07d20f2419e8859077a18f432185bb0bba012c63c4005823e07b466940038f7602ec3e44001800e00140008003084601cc41d40078002000c0028011000e0024011800a80232dc4000400b82ba005403940078012144c119815d02de00542414003800a000400480030aee0042002c005001600040038dcb14ca0d8436a4007805e0004005800501ee14cc21185130312062c5328309069601ac003400b8002002c0028533001201bc00180ed0021002e00180010012004400285330016024c009892b066207942a1838b13ee0d542dd85d900922552009c005000203dc0c481488017000c0008009002200142998020800f0c5c6624005800200145ec8c4f004602840058051000d002e0058001001200145ec8c4f0142019429786c302022f640048c4f0142019400e85150d8614f430e85bb0776024c00481110089002e000800517b2313c0508023000e01440008009000a2f6462780a100ca14bc003847b166a05740f083490422038426382f100122f6462780a100ca14bc1418029006a067458840058002002400b8b35005e024c002816f0026007c00e82a10016014405280fb15360aa4013833307ed009e6b183290061002e00b8001000a00bc59a814b0026007c01380091ac60a8400e8505012600ac39d854700fa0f64097800b071e207c09287808057358c018853d0c3a16ec1f840278002007c00b8b35000a004c017822d02de05740a5800901d6017c00e800907ee0eec64f861b1682151c1ab85050052269c12281bb050e1e6c415401f8026000400b800502de00bc0138b3503b2007c02880a5105a267c49989210a121c9c251833301b5007e0008017166a009c0098005003e00bc116816f02ba052c015870d00122cd41a48211057e076446f882d12662484136850903762d342a3816514dd00ae004834904220afc0ec809301d620b409a87a704a600ac1f982a714fd00d63ff8801083a0132018cd63055a203c4e189348027005c0178001056a12ac00480fb087100160178001002e004c00488a90009004e117856100120adc009402f8daa0002013c0170002009c004852f043a0012013c52f000200864558230802f0004003c0090006001c008c09512cd001e00485130a5e02d40038037014a0194310822f028a15741af8502800f0024119874701450006000801700a5000600b83a50aee000401084ad002e0e9402b80610a5e00bc2118c9b0a860aa41c580850022001c16e83c9004d00be00b8057074a30c4486852f00c200840278543010a0e2c1f4809f0c861774418805d0212001c1e4803e805331ac3018266804f33e425980ae802b143c28084250a6a111400a4021802e000c4e440178002005c10580210052))) (q (ReplayFast.packedGroup 5 0x341b282a907fa001c017871f0e42002c394401f803e006402380230072006c27e8559087221bc45f805a80231dcc00840238c5e004200fc6c70021006e2a280108033150c00840138002002401f88d8801300241f485d68013170c5a083e90035000e00080110aee000c00886d50126005c002801900120ebc01381030019000e00186d516e214fc002800900761b9401886310525000e00180050032002437288490026010a001c0050012000c3724015800a1f62001c0050012000c00c80170012007c00a8adb00ee2e940408134803f006400b800501a60c9c260811915da00b4010401980020044143800919a609ec0a1801902620eac010800f002e0fcc022401980222dc436a8023050e334c09f8ccd010e0064324867f05fe0e1a00cc011050e2dc466980090c5e052c0a18ccd0ee6150c0658515006e007c002827b001200d43e087cf00321f0a01bc011050e33343b980cb16c2334c004862f0286005c01b80b1000a00d43e78467001224f44ab83950dc9011e1c38010808b206c002802c806303fc0184013808a004c08a80d8808b06145d280de80872124119402d8012010c01687e6808700241f283ef0fe900ee36a827b062100e65b080108037006c2b5402b855200aa01bc0370f7e242423a88fe806f00dc237846b120500de3ea84670f7900ae1c6802a806b00243ea403184f6045a017c0070e4900ae1e480ae80531c640028035000d009e00287cc80430084003871a8043002400287ca803312dc58e85e50031006e11e8388803317ec31f8d73122d003600680070e2d003600487c7000b009c0ca8001000a050c0158cd2800b00840078195000a06740cc823b001a00641088b1e80330084002819d032e003c11d800d003208fc0cc81950002006c0d28ae9026e00a436a8170805300140ce8199001e08fc00d8ae902420004061401b804200340ca82108033065440188fd161207b4109400d801e001411d8197033a00840ca800d100623f458481ed198500360078255001a1be40078005047e06640ce819500020a0400c802f0462069409b8ae88033003c002823b0332067400c81af163d0016002800f04aa003437c8b710036065401c400583420694010800f04aa00340ca82110df2074c0ea800100090086008800f04aa00c438f8d690e4211ac0be80270e5215bc01085410a5a1c641f480290e4500be29f802e8063129400b800f04aa06540008011049e1c746b4856f0a8207ac59a84fd0a5a1ca454d871905ca0fa4018820f0c66032411483fb1035009e00680070df100360ca803a800f0044003862f075e009400782510022001c05b888f0a5a) (q (ReplayFast.packedGroup 3 0xcc020872900020e2c0078029001a0cf400440018036008c01c80010022004c0058003000a00a43d8802700ae0b043ea849d07d20c2c00a803d003e02a43db80cc800300040118003001600e4013800500261f5425c8019002a006c02b801d0782008200ec02708ce001400e4019800600440058029002600f425680190036003427e8057005610e2013c0050fa1007e0018011001600a401e801b001a0e3402b401d8f6a00143dd801d0fa1005600287ce80270054005c01700160d3c05480230072000c00f833d000e00bc0128729071a004a00fc0410051002e0018007003213fc023855b002e010400f80390046) (ReplayFast.packedGroup 0 0xc00380010066005c05480250002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22867 : (runProg 6 (evenMask 217) (s22867,get4 s22867 0) p22867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h89 h93 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u29 := (R u93 Z1447 93)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s22867 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5188 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1198,Z5796,Z1198,Z1198⟩,(R (R Z2475 u40 40) u64 64),Z3809⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1544 126),(R Z6527 u116 116),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2722,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z683,(R Z5495 u117 117),Z683,Z683⟩,⟨Z1949,Z7490,Z1949,Z1949⟩,(R u121 Z2961 121),(R Z4793 u76 76)⟩,⟨⟨Z947,Z5710,Z947,Z947⟩,Z2237,Z3382,(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z1289 28),(R (R Z5819 u109 109) u117 117),(R u28 Z1289 28),(R u28 Z1289 28)⟩,(R u57 Z2525 57),Z3861⟩,⟨⟨Z472,Z5380,Z472,Z472⟩,⟨(R u65 Z1701 65),Z6784,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2790 62),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),(R (R Z5606 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u71 Z2022 71),Z7719,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3030 57),(R (R (R Z4833 u32 32) u76 76) u96 96)⟩,⟨⟨(R u28 Z984 28),(R Z5734 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,Z2269,Z3599,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5270,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1384,Z5845,Z1384,Z1384⟩,(R Z2612 u116 116),Z3884⟩,⟨⟨Z538,Z5410,Z538,Z538⟩,⟨Z1758,Z6942,Z1758,Z1758⟩,Z2848,(R Z4622 u109 109)⟩,⟨⟨(R u65 Z847 65),(R (R Z5622 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u57 Z2095 57),(R (R Z3119 u92 92) u116 116),(R Z4873 u76 76)⟩,⟨⟨Z1076,(R Z5752 u127 127),Z1076,Z1076⟩,(R u62 Z2351 62),Z3713,(R Z5098 u117 117)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5301,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z1414 28),(R Z5868 u127 127),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R Z2663 u116 116),(R Z4223 u109 109)⟩,⟨⟨Z599,(R (R (R Z5442 u32 32) u96 96) u127 127),Z599,Z599⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z7200 u116 116),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u104 Z2924 104),(R (R Z4750 u76 76) u127 127)⟩,⟨⟨Z902,(R (R Z5638 u32 32) u96 96),Z902,Z902⟩,Z2171,(R u126 Z3208 126),(R (R (R Z4900 u76 76) u117 117) u127 127)⟩,⟨⟨(R u7 Z1137 7),(R Z5773 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2396 u109 109),Z3775,Z5150⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5195 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1220,Z5805,Z1220,Z1220⟩,(R (R Z2480 u40 40) u64 64),Z3827⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1571,(R Z6695 u116 116),Z1571,Z1571⟩,Z2743,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨Z704,Z5500,Z704,Z704⟩,⟨Z1975,(R Z7537 u116 116),Z1975,Z1975⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4800 u32 32) u76 76) u96 96)⟩,⟨⟨Z958,Z5715,Z958,Z958⟩,Z2241,Z3456,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5243 u32 32) u96 96) u117 117),Z87,Z87⟩,⟨Z1305,(R (R Z5827 u109 109) u127 127),Z1305,Z1305⟩,(R u121 Z2547 121),Z3868⟩,⟨⟨Z484,Z5387,Z484,Z484⟩,⟨Z1712,(R Z6804 u116 116),Z1712,Z1712⟩,(R u126 Z2813 126),(R Z4539 u117 117)⟩,⟨⟨Z762,(R (R Z5610 u32 32) u96 96),Z762,Z762⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z7817 u116 116),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u57 Z3034 57),(R (R (R (R Z4837 u32 32) u76 76) u96 96) u127 127)⟩,⟨⟨(R u28 Z990 28),Z5738,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2274,Z3642,Z5049⟩⟩,⟨⟨⟨Z290,(R Z5277 u109 109),Z290,Z290⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z5852 u127 127),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,Z2623,(R (R (R Z3998 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z544 u76 76),Z5415,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1788 u36 36),Z7064,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z2873 u117 117) u127 127),(R Z4658 u117 117)⟩,⟨⟨(R Z859 u89 89),(R (R (R Z5626 u32 32) u96 96) u109 109),(R Z859 u89 89),(R Z859 u89 89)⟩,(R u121 Z2123 121),(R u62 (R u57 Z3129 57) 62),(R (R Z4878 u76 76) u109 109)⟩,⟨⟨Z1082,Z5759,Z1082,Z1082⟩,(R u62 Z2360 62),Z3722,(R (R Z5118 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5309 u117 117) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z5872 u127 127),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,Z2668,Z4247⟩,⟨⟨(R u93 Z637 93),(R Z5463 u127 127),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z7246 u116 116),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u57 Z2939 57),(R Z4759 u76 76)⟩,⟨⟨Z906,(R (R (R Z5642 u32 32) u96 96) u127 127),Z906,Z906⟩,Z2186,(R Z3233 u64 64),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u71 Z1158 71),(R Z5782 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2407,Z3782,Z5162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5205,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1230 u96 96),(R Z5810 u127 127),(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2499,Z3833⟩,⟨⟨(R Z436 u89 89),(R Z5365 u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6739,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u62 Z2774 62),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R u7 Z725 7),(R (R Z5598 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7587,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4811 u76 76)⟩,⟨⟨Z968,Z5723,Z968,Z968⟩,Z2246,Z3530,(R (R (R Z4990 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5258,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1337 u89 89) u92 92),(R (R Z5831 u109 109) u127 127),(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,Z2581,Z3876⟩,⟨⟨(R Z488 u76 76),(R Z5394 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1744,(R Z6816 u116 116),Z1744,Z1744⟩,(R Z2821 u117 117),Z4562⟩,⟨⟨Z788,(R (R Z5614 u32 32) u96 96),Z788,Z788⟩,⟨(R u104 Z2071 104),(R Z7849 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R u121 Z3058 121),(R Z4859 u76 76)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5744,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u100 Z2285 100),Z3668,(R (R Z5060 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5288 u109 109) u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z1397 28),(R Z5857 u117 117),(R u28 Z1397 28),(R u28 Z1397 28)⟩,Z2652,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u28 Z552 28),(R (R Z5434 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1797 100),(R Z7080 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2878,(R Z4714 u117 117)⟩,⟨⟨Z882,(R (R (R Z5630 u32 32) u96 96) u109 109),Z882,Z882⟩,Z2151,(R u62 Z3191 62),(R (R Z4888 u76 76) u127 127)⟩,⟨⟨Z1102,(R (R Z5764 u109 109) u117 117),Z1102,Z1102⟩,(R u62 Z2367 62),Z3738,(R (R Z5122 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R (R Z5314 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1500,Z6071,Z1500,Z1500⟩,Z2675,(R Z4282 u109 109)⟩,⟨⟨Z654,(R Z5472 u127 127),Z654,Z654⟩,⟨Z1893,(R Z7276 u116 116),Z1893,Z1893⟩,(R u57 Z2943 57),(R (R (R Z4771 u32 32) u76 76) u96 96)⟩,⟨⟨Z911,(R (R (R Z5646 u32 32) u96 96) u127 127),Z911,Z911⟩,Z2194,(R u126 Z3302 126),Z4927⟩,⟨⟨(R u71 Z1167 71),Z5786,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2434,Z3789,(R Z5170 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z5219,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1234 u96 96),(R Z5815 u127 127),(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u57 Z2509 57),Z3854⟩,⟨⟨Z453,Z5371,Z453,Z453⟩,⟨(R u65 Z1694 65),Z6760,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u62 Z2783 62),(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R u71 Z740 71),(R (R Z5602 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2016 71),Z7615,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3020 57),(R (R (R Z4829 u32 32) u76 76) u96 96)⟩,⟨⟨(R u28 Z975 28),(R (R Z5728 u109 109) u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,Z2254,Z3560,Z5010⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5264 u117 117),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 Z1344 28),(R Z5835 u109 109),(R u28 Z1344 28),(R u28 Z1344 28)⟩,(R Z2607 u116 116),Z3880⟩,⟨⟨Z493,Z5400,Z493,Z493⟩,⟨(R u100 Z1753 100),(R Z6854 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2830,Z4594⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5618 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R u104 Z2080 104),(R u28 Z3081 28),(R Z4866 u76 76)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),(R Z5748 u117 117),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2318,Z3707,Z5085⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5295,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1404 28),(R Z5862 u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2659,Z4211⟩,⟨⟨(R u28 Z560 28),(R (R Z5438 u32 32) u96 96),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1817,(R Z7172 u116 116),Z1817,Z1817⟩,(R (R Z2904 u40 40) u64 64),(R (R (R Z4738 u32 32) u76 76) u96 96)⟩,⟨⟨Z895,(R (R (R Z5634 u32 32) u96 96) u117 117),Z895,Z895⟩,Z2162,(R u126 Z3201 126),(R Z4896 u76 76)⟩,⟨⟨Z1124,Z5769,Z1124,Z1124⟩,(R u126 Z2390 126),Z3759,(R (R (R Z5126 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 Z366 71),(R Z5326 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1521 u29 29) u32 32),Z6345,(R (R Z1521 u29 29) u32 32),(R (R Z1521 u29 29) u32 32)⟩,Z2684,Z4302⟩,⟨⟨Z675,(R Z5483 u109 109),Z675,Z675⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),(R Z7442 u116 116),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u57 Z2948 57),(R (R (R Z4786 u32 32) u76 76) u96 96)⟩,⟨⟨Z916,(R (R Z5650 u32 32) u96 96),Z916,Z916⟩,Z2219,Z3333,Z4949⟩,⟨⟨(R u71 Z1174 71),(R Z5791 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2451 u109 109) u127 127),Z3803,Z5180⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5190,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1203 u32 32),Z5797,(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2477 u64 64),Z3823⟩,⟨⟨(R u1 Z404 1),(R (R Z5345 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1545 126),Z6650,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2735,Z4350⟩,⟨⟨Z701,Z5496,Z701,Z701⟩,⟨(R u104 Z1962 104),(R Z7499 u116 116),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z4794 u76 76)⟩,⟨⟨Z948,Z5712,Z948,Z948⟩,Z2238,Z3385,(R (R (R Z4983 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5240 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1291 28),(R Z5821 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u121 Z2535 121),Z3862⟩,⟨⟨Z473,(R Z5382 u109 109),Z473,Z473⟩,⟨(R u65 Z1703 65),Z6789,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u62 Z2792 62),(R (R (R Z4466 u32 32) u96 96) u127 127)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2023 71),(R Z7728 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3031 57),(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117)⟩,⟨⟨(R u28 Z985 28),Z5735,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u100 Z2270 100),Z3609,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨Z247,Z5272,Z247,Z247⟩,⟨Z1386,(R Z5846 u127 127),Z1386,Z1386⟩,Z2613,Z3885⟩,⟨⟨(R Z540 u76 76),(R Z5411 u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1763,Z7038,Z1763,Z1763⟩,Z2857,(R Z4642 u109 109)⟩,⟨⟨(R u65 Z849 65),(R (R Z5623 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u121 Z2112 121),(R (R Z3121 u92 92) u116 116),(R Z4874 u76 76)⟩,⟨⟨Z1077,Z5754,Z1077,Z1077⟩,(R u62 Z2354 62),Z3716,(R Z5101 u127 127)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5303 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z5869 u117 117),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,(R Z2664 u116 116),Z4226⟩,⟨⟨(R Z620 u29 29),Z5454,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z7223,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,(R Z2926 u116 116),(R Z4753 u76 76)⟩,⟨⟨Z903,(R (R (R Z5639 u32 32) u96 96) u117 117),Z903,Z903⟩,Z2175,(R u126 Z3209 126),(R Z4901 u76 76)⟩,⟨⟨(R u7 Z1139 7),(R Z5779 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2401,Z3776,Z5154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5197,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1221,(R Z5806 u127 127),Z1221,Z1221⟩,Z2487,Z3828⟩,⟨⟨(R u65 Z424 65),(R (R Z5349 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1574 u29 29) u32 32),Z6727,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,Z2744,(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u7 Z713 7),(R Z5502 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1990 7),Z7553,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4803 u76 76)⟩,⟨⟨Z961,(R Z5716 u127 127),Z961,Z961⟩,Z2242,Z3458,(R (R (R Z4987 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5244 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1313,(R (R Z5828 u109 109) u117 117),Z1313,Z1313⟩,(R u121 Z2548 121),Z3873⟩,⟨⟨Z485,Z5388,Z485,Z485⟩,⟨Z1729,Z6807,Z1729,Z1729⟩,(R u126 Z2815 126),Z4543⟩,⟨⟨Z771,(R (R Z5611 u32 32) u96 96),Z771,Z771⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z7830 u116 116),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u121 Z3046 121),(R (R Z4855 u76 76) u117 117)⟩,⟨⟨Z997,(R Z5739 u117 117),Z997,Z997⟩,(R u100 Z2276 100),Z3644,(R Z5051 u117 117)⟩⟩,⟨⟨⟨Z291,Z5278,Z291,Z291⟩,⟨(R (R Z1391 u89 89) u92 92),Z5854,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,Z2632,(R Z4014 u76 76)⟩,⟨⟨Z545,(R Z5417 u127 127),Z545,Z545⟩,⟨(R u100 Z1793 100),Z7073,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R Z2875 u117 117) u127 127),Z4666⟩,⟨⟨Z864,(R (R (R Z5627 u32 32) u96 96) u109 109),Z864,Z864⟩,(R u121 Z2125 121),(R u62 (R u57 Z3130 57) 62),(R (R (R Z4882 u76 76) u109 109) u127 127)⟩,⟨⟨Z1087,(R Z5760 u127 127),Z1087,Z1087⟩,(R u62 Z2362 62),Z3733,(R (R (R Z5119 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z5310,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6041,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2670,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5464,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R (R u100 Z1868 100) u116 116),Z7261,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u57 Z2940 57),(R Z4761 u76 76)⟩,⟨⟨Z907,(R (R (R Z5643 u32 32) u96 96) u117 117),Z907,Z907⟩,Z2187,(R Z3234 u64 64),Z4919⟩,⟨⟨(R u71 Z1161 71),(R Z5783 u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2409,Z3784,Z5163⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5209 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1231,(R Z5811 u117 117),Z1231,Z1231⟩,(R u104 Z2500 104),Z3835⟩,⟨⟨Z440,Z5366,Z440,Z440⟩,⟨(R u1 Z1672 1),Z6744,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 Z2777 62),(R (R Z4446 u32 32) u96 96)⟩,⟨⟨(R u71 Z733 71),(R (R Z5599 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7601,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4812 u76 76) u127 127)⟩,⟨⟨Z969,(R Z5724 u127 127),Z969,Z969⟩,Z2248,Z3531,Z5002⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5260 u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1338 u89 89) u92 92),(R (R Z5832 u109 109) u117 117),(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,Z2582,Z3877⟩,⟨⟨(R Z489 u76 76),(R Z5395 u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u100 Z1749 100),Z6835,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2825,Z4570⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5615 u32 32) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z7851 u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u121 Z3059 121),(R Z4861 u76 76)⟩,⟨⟨(R Z1019 u116 116),Z5745,(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R Z2291 u76 76),Z3671,Z5071⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z5289 u109 109),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1398 28),(R Z5858 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,Z2655,(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1799 100),Z7081,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R (R Z2899 u40 40) u64 64),(R Z4715 u117 117)⟩,⟨⟨Z891,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z891,Z891⟩,Z2157,(R u62 Z3192 62),(R (R Z4890 u76 76) u117 117)⟩,⟨⟨Z1103,(R Z5766 u109 109),Z1103,Z1103⟩,(R u62 Z2368 62),Z3739,(R (R (R Z5123 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5318,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u62 Z1518 62),Z6111,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2677,Z4286⟩,⟨⟨Z657,Z5476,Z657,Z657⟩,⟨Z1894,(R Z7288 u116 116),Z1894,Z1894⟩,(R u57 Z2945 57),(R Z4774 u76 76)⟩,⟨⟨Z912,(R (R (R Z5647 u32 32) u96 96) u117 117),Z912,Z912⟩,Z2196,(R u126 Z3304 126),(R Z4933 u117 117)⟩,⟨⟨(R u71 Z1169 71),(R Z5787 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2448 u109 109) u127 127),Z3793,Z5176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z5236 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u57 Z1239 57),(R Z5816 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2512 57),Z3858⟩,⟨⟨Z456,(R Z5372 u127 127),Z456,Z456⟩,⟨(R u65 Z1695 65),Z6761,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u62 Z2786 62),(R (R (R Z4453 u32 32) u96 96) u117 117)⟩,⟨⟨(R u71 Z742 71),(R (R Z5603 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2018 71),(R Z7630 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3021 57),(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109)⟩,⟨⟨(R u28 Z978 28),(R Z5729 u109 109),(R u28 Z978 28),(R u28 Z978 28)⟩,Z2255,Z3566,Z5014⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5265,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1346 28),(R (R Z5836 u109 109) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2608 u116 116),Z3881⟩,⟨⟨Z503,Z5401,Z503,Z503⟩,⟨(R u100 Z1754 100),(R Z6879 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2831,Z4602⟩,⟨⟨Z811,(R (R Z5619 u32 32) u96 96),Z811,Z811⟩,Z2083,(R u28 Z3091 28),(R (R Z4867 u76 76) u127 127)⟩,⟨⟨Z1023,(R (R Z5749 u117 117) u127 127),Z1023,Z1023⟩,Z2319,Z3708,(R (R Z5089 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5296,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 Z1408 28),(R Z5864 u117 117),(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R Z2660 u116 116),Z4214⟩,⟨⟨(R u28 Z563 28),(R (R (R Z5439 u32 32) u96 96) u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z7193,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u104 Z2912 104),(R Z4745 u76 76)⟩,⟨⟨Z897,(R (R Z5635 u32 32) u96 96),Z897,Z897⟩,Z2163,(R u126 Z3202 126),(R (R Z4897 u76 76) u127 127)⟩,⟨⟨Z1126,(R Z5770 u117 117),Z1126,Z1126⟩,(R u126 Z2391 126),Z3760,Z5145⟩⟩,⟨⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5341 u32 32) u96 96),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6422,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,(R Z2689 u36 36),(R Z4310 u127 127)⟩,⟨⟨Z677,(R Z5485 u109 109),Z677,Z677⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z7484 u116 116),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u121 Z2952 121),(R Z4789 u76 76)⟩,⟨⟨Z917,(R (R (R Z5651 u32 32) u96 96) u127 127),Z917,Z917⟩,Z2225,Z3335,(R (R Z4953 u32 32) u96 96)⟩,⟨⟨(R u71 Z1175 71),(R (R Z5792 u109 109) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2452 u127 127),Z3805,Z5181⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5191 u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1209,Z5799,Z1209,Z1209⟩,(R (R Z2478 u40 40) u64 64),Z3824⟩,⟨⟨(R u65 Z415 65),(R (R Z5346 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1546 126),Z6661,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2740,(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z702,Z5497,Z702,Z702⟩,⟨(R u104 Z1963 104),Z7508,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4796 u76 76)⟩,⟨⟨Z950,(R Z5713 u117 117),Z950,Z950⟩,Z2239,Z3447,(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5241 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1299 28),(R (R Z5822 u109 109) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u121 Z2541 121),Z3863⟩,⟨⟨Z476,Z5383,Z476,Z476⟩,⟨(R u65 Z1704 65),(R Z6791 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2809 126),Z4514⟩,⟨⟨(R u71 Z751 71),(R (R Z5608 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z2058 104),(R Z7730 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u57 Z3032 57),(R (R (R Z4835 u32 32) u76 76) u96 96)⟩,⟨⟨(R u28 Z987 28),Z5736,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2271,Z3610,Z5036⟩⟩,⟨⟨⟨Z267,(R Z5273 u117 117),Z267,Z267⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5848 u117 117),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2619,(R Z3983 u76 76)⟩,⟨⟨(R Z541 u76 76),(R Z5413 u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1765,Z7044,Z1765,Z1765⟩,Z2858,(R (R Z4646 u109 109) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2117 121),(R (R Z3123 u92 92) u116 116),(R (R Z4875 u76 76) u127 127)⟩,⟨⟨Z1078,(R Z5757 u117 117),Z1078,Z1078⟩,(R u62 Z2356 62),Z3718,(R (R Z5116 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z5307 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1487 93),(R (R Z5870 u117 117) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2665,(R Z4239 u117 117)⟩,⟨⟨(R u93 Z628 93),(R Z5456 u109 109),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z7224,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,(R u57 Z2933 57),(R (R (R Z4755 u32 32) u76 76) u96 96)⟩,⟨⟨Z904,(R (R Z5640 u32 32) u96 96),Z904,Z904⟩,Z2183,(R u126 (R Z3210 u125 125) 126),(R (R Z4902 u76 76) u127 127)⟩,⟨⟨(R u7 Z1143 7),Z5780,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2402,Z3778,Z5155⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5198,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1227,Z5808,Z1227,Z1227⟩,Z2493,Z3829⟩,⟨⟨(R u65 Z428 65),(R (R Z5350 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1590 93),Z6731,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2745,(R (R (R Z4437 u32 32) u96 96) u109 109)⟩,⟨⟨(R u7 Z714 7),(R Z5503 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u7 Z1993 7),Z7563,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4804 u76 76)⟩,⟨⟨Z964,(R Z5717 u109 109),Z964,Z964⟩,Z2243,Z3469,(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5245 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1331,(R Z5829 u109 109),Z1331,Z1331⟩,(R Z2556 u117 117),Z3874⟩,⟨⟨Z486,(R Z5389 u127 127),Z486,Z486⟩,⟨(R u100 Z1740 100),Z6809,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u126 Z2816 126),(R Z4550 u127 127)⟩,⟨⟨Z776,(R (R Z5612 u32 32) u96 96),Z776,Z776⟩,⟨(R u104 (R u100 Z2068 100) 104),Z7831,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u121 Z3047 121),(R Z4856 u76 76)⟩,⟨⟨Z999,Z5740,Z999,Z999⟩,(R u100 Z2279 100),Z3645,Z5054⟩⟩,⟨⟨⟨Z293,Z5283,Z293,Z293⟩,⟨(R Z1393 u89 89),Z5855,(R Z1393 u89 89),(R Z1393 u89 89)⟩,Z2634,(R Z4022 u76 76)⟩,⟨⟨Z547,(R (R Z5432 u32 32) u96 96),Z547,Z547⟩,⟨(R u100 Z1794 100),Z7078,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2876 u127 127),(R Z4670 u127 127)⟩,⟨⟨Z877,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),Z877,Z877⟩,(R Z2131 u109 109),(R u62 Z3182 62),(R Z4884 u76 76)⟩,⟨⟨Z1098,(R Z5761 u109 109),Z1098,Z1098⟩,(R u62 Z2364 62),Z3735,(R (R Z5120 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5311 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z6043,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,Z2671,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z652,(R Z5469 u117 117),Z652,Z652⟩,⟨Z1871,Z7262,Z1871,Z1871⟩,(R u57 Z2941 57),(R Z4766 u76 76)⟩,⟨⟨Z908,(R (R Z5644 u32 32) u96 96),Z908,Z908⟩,Z2188,(R Z3235 u64 64),Z4921⟩,⟨⟨(R u71 Z1163 71),(R Z5784 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2411,Z3786,(R Z5164 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5216,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1232 u96 96),(R Z5812 u117 117),(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2503,Z3837⟩,⟨⟨Z450,(R Z5369 u117 117),Z450,Z450⟩,⟨(R u65 Z1689 65),Z6749,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 Z2780 62),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7602,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3018,(R (R (R Z4827 u32 32) u76 76) u96 96)⟩,⟨⟨Z970,(R Z5725 u109 109),Z970,Z970⟩,Z2249,Z3534,(R Z5004 u109 109)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5261,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R Z1340 u92 92),(R (R Z5833 u109 109) u117 117),(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2585,Z3878⟩,⟨⟨(R Z490 u76 76),(R (R Z5396 u109 109) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u100 Z1750 100),(R Z6837 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2826,(R Z4586 u127 127)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R (R Z5616 u32 32) u96 96) u127 127),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z7852 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u121 Z3060 121),(R Z4862 u76 76)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),(R Z5746 u127 127),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2297,Z3675,(R (R Z5075 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5290 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1402 28),Z5860,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2657,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u28 Z556 28),(R (R Z5436 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1805,Z7141,Z1805,Z1805⟩,(R Z2900 u64 64),(R (R Z4718 u117 117) u127 127)⟩,⟨⟨Z892,(R (R Z5632 u32 32) u96 96),Z892,Z892⟩,Z2159,(R u62 Z3193 62),(R Z4891 u76 76)⟩,⟨⟨Z1113,(R (R Z5767 u109 109) u127 127),Z1113,Z1113⟩,(R u126 Z2386 126),Z3756,(R (R Z5124 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u104 (R u71 Z364 71) 104),Z5324,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u62 Z1519 62),Z6337,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2679,Z4294⟩,⟨⟨Z663,Z5479,Z663,Z663⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z7292 u116 116),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u57 Z2946 57),(R Z4781 u76 76)⟩,⟨⟨Z913,(R (R (R Z5648 u32 32) u96 96) u117 117),Z913,Z913⟩,Z2210,(R (R Z3315 u96 96) u127 127),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R u71 Z1171 71),(R Z5788 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2449 u109 109),Z3795,(R Z5177 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R (R Z5237 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1256 u29 29),(R Z5817 u109 109),(R Z1256 u29 29),(R Z1256 u29 29)⟩,(R u57 Z2518 57),Z3859⟩,⟨⟨Z459,Z5376,Z459,Z459⟩,⟨(R u65 Z1698 65),(R Z6762 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2787 62),(R (R (R Z4454 u32 32) u96 96) u117 117)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2019 71),Z7631,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3022 57),(R (R (R Z4831 u32 32) u76 76) u96 96)⟩,⟨⟨(R u28 Z979 28),(R Z5730 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,Z2258,Z3570,Z5015⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5266,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1347 28),(R (R Z5837 u109 109) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2610 u116 116),Z3882⟩,⟨⟨Z531,(R Z5402 u127 127),Z531,Z531⟩,⟨Z1755,Z6897,Z1755,Z1755⟩,Z2832,(R Z4606 u117 117)⟩,⟨⟨(R u65 Z840 65),(R (R Z5620 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2086 57),(R Z3092 u64 64),(R (R Z4868 u76 76) u109 109)⟩,⟨⟨(R u93 Z1060 93),Z5750,(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2320,Z3710,Z5096⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5299 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1409 28),Z5866,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R Z2661 u116 116),Z4215⟩,⟨⟨(R u28 Z565 28),(R (R Z5440 u32 32) u96 96),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1846 100),Z7198,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u104 Z2914 104),(R Z4748 u76 76)⟩,⟨⟨Z899,(R (R Z5636 u32 32) u96 96),Z899,Z899⟩,Z2164,(R u126 Z3203 126),(R (R Z4898 u76 76) u117 117)⟩,⟨⟨Z1127,Z5771,Z1127,Z1127⟩,(R u126 Z2393 126),Z3762,Z5146⟩⟩,⟨⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5342 u32 32) u96 96),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z6446,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R Z2690 u36 36),(R (R Z4317 u32 32) u96 96)⟩,⟨⟨Z678,(R (R Z5487 u109 109) u127 127),Z678,Z678⟩,⟨(R Z1945 u40 40),(R Z7486 u116 116),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R u121 Z2955 121),(R Z4790 u76 76)⟩,⟨⟨Z926,(R (R (R Z5652 u32 32) u96 96) u127 127),Z926,Z926⟩,Z2230,Z3337,(R (R Z4980 u32 32) u96 96)⟩,⟨⟨Z1182,(R Z5793 u109 109),Z1182,Z1182⟩,(R (R Z2453 u109 109) u127 127),Z3806,Z5184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z5192 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1215,Z5800,Z1215,Z1215⟩,(R (R Z2479 u40 40) u64 64),Z3826⟩,⟨⟨(R u65 Z418 65),(R (R Z5347 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R Z6694 u116 116),Z1553,Z1553⟩,Z2741,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z703,(R Z5499 u117 117),Z703,Z703⟩,⟨(R u104 Z1966 104),(R Z7520 u116 116),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4798 u76 76) u127 127)⟩,⟨⟨Z952,Z5714,Z952,Z952⟩,Z2240,Z3452,(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5242 u32 32) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1300 28),(R Z5826 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,(R u121 Z2542 121),Z3866⟩,⟨⟨Z483,(R Z5386 u117 117),Z483,Z483⟩,⟨Z1706,Z6793,Z1706,Z1706⟩,(R u126 Z2812 126),Z4526⟩,⟨⟨Z758,(R (R (R Z5609 u32 32) u96 96) u109 109),Z758,Z758⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z7732 u116 116),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u57 Z3033 57),(R (R (R Z4836 u32 32) u76 76) u96 96)⟩,⟨⟨(R u28 Z988 28),(R Z5737 u127 127),(R u28 Z988 28),(R u28 Z988 28)⟩,(R u100 Z2273 100),Z3620,Z5040⟩⟩,⟨⟨⟨Z288,Z5274,Z288,Z288⟩,⟨(R (R Z1389 u89 89) u92 92),Z5850,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,Z2620,(R (R (R Z3997 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z543 u76 76),(R (R Z5414 u117 117) u127 127),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1787 u36 36),Z7050,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z2872 u117 117) u127 127),Z4654⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2119 121),(R u62 (R u57 Z3125 57) 62),(R (R Z4876 u76 76) u109 109)⟩,⟨⟨Z1081,Z5758,Z1081,Z1081⟩,(R u62 Z2358 62),Z3719,(R (R Z5117 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z5308 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R Z5871 u117 117) u127 127),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,Z2667,Z4243⟩,⟨⟨(R u93 Z631 93),Z5461,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u100 Z1859 100),(R Z7225 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 Z2938 57),(R Z4758 u76 76)⟩,⟨⟨Z905,(R (R Z5641 u32 32) u96 96),Z905,Z905⟩,Z2185,(R Z3232 u64 64),(R (R Z4903 u76 76) u127 127)⟩,⟨⟨(R u7 Z1149 7),Z5781,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2404,Z3780,Z5158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5204 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1229 u96 96),Z5809,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u104 Z2495 104),Z3830⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1591 93),Z6733,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2772,(R (R (R Z4438 u32 32) u96 96) u109 109)⟩,⟨⟨(R u7 Z716 7),(R Z5507 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1997 7),(R Z7586 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4807 u76 76)⟩,⟨⟨Z966,Z5718,Z966,Z966⟩,Z2245,Z3527,(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1336 u89 89) u92 92),(R Z5830 u109 109),(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,Z2560,Z3875⟩,⟨⟨(R Z487 u76 76),(R Z5390 u109 109),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u100 Z1741 100),Z6815,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u126 Z2818 126),Z4554⟩,⟨⟨(R Z779 u32 32),(R (R (R Z5613 u32 32) u96 96) u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u104 Z2070 104),Z7841,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u121 Z3048 121),(R (R Z4858 u76 76) u127 127)⟩,⟨⟨Z1008,Z5741,Z1008,Z1008⟩,(R u100 Z2282 100),Z3663,(R Z5056 u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z5284 u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z1396 28),(R Z5856 u127 127),(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2635,(R Z4042 u76 76)⟩,⟨⟨(R u28 Z549 28),(R (R Z5433 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u100 Z1796 100),Z7079,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2877 u117 117) u127 127),(R Z4711 u117 117)⟩,⟨⟨Z879,(R (R (R Z5629 u32 32) u96 96) u109 109),Z879,Z879⟩,Z2136,(R u62 Z3183 62),(R Z4887 u76 76)⟩,⟨⟨Z1101,(R Z5762 u109 109),Z1101,Z1101⟩,(R u62 Z2365 62),Z3737,(R (R Z5121 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5312 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z6059,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,Z2673,Z4270⟩,⟨⟨Z653,Z5471,Z653,Z653⟩,⟨Z1879,(R Z7263 u116 116),Z1879,Z1879⟩,(R u57 Z2942 57),(R Z4768 u76 76)⟩,⟨⟨Z910,(R (R Z5645 u32 32) u96 96),Z910,Z910⟩,Z2189,(R u126 Z3301 126),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u71 Z1165 71),(R (R Z5785 u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2413,Z3787,(R Z5169 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5218 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1233 u96 96),(R (R Z5813 u117 117) u127 127),(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2507,Z3840⟩,⟨⟨Z452,Z5370,Z452,Z452⟩,⟨(R u65 Z1692 65),Z6755,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z2781 62),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R u71 Z739 71),(R (R Z5601 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z7603 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u57 Z3019 57),(R (R (R Z4828 u32 32) u76 76) u96 96)⟩,⟨⟨(R u28 Z972 28),(R Z5727 u109 109),(R u28 Z972 28),(R u28 Z972 28)⟩,Z2252,Z3545,Z5005⟩⟩,⟨⟨⟨(R u100 Z186 100),Z5262,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1341,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1341,Z1341⟩,Z2586,Z3879⟩,⟨⟨(R Z492 u76 76),(R Z5399 u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u100 Z1752 100),Z6852,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2827,(R Z4590 u109 109)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R (R Z5617 u32 32) u96 96) u109 109),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R u104 (R u100 Z2075 100) 104),Z3071,(R Z4865 u76 76)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),(R Z5747 u117 117),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2316,Z3677,Z5078⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5294 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u28 Z1403 28),(R Z5861 u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2658,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u28 Z558 28),(R (R Z5437 u32 32) u96 96),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1808,(R Z7168 u116 116),Z1808,Z1808⟩,(R (R Z2902 u40 40) u64 64),(R Z4734 u76 76)⟩,⟨⟨Z894,(R (R Z5633 u32 32) u96 96),Z894,Z894⟩,Z2161,(R (R u62 Z3194 62) u64 64),(R Z4892 u76 76)⟩,⟨⟨Z1114,Z5768,Z1114,Z1114⟩,(R u126 Z2388 126),Z3758,(R (R Z5125 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z5325,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1520 62),Z6339,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2681,(R Z4298 u117 117)⟩,⟨⟨Z664,(R Z5480 u127 127),Z664,Z664⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z7303,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u57 Z2947 57),(R (R Z4783 u76 76) u127 127)⟩,⟨⟨Z915,(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),Z915,Z915⟩,Z2212,Z3323,Z4946⟩,⟨⟨(R u71 Z1172 71),(R Z5790 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2450 u109 109) u127 127),Z3801,Z5178⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z5238 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1288,(R Z5818 u109 109),Z1288,Z1288⟩,(R u57 Z2524 57),Z3860⟩,⟨⟨Z460,Z5379,Z460,Z460⟩,⟨(R u65 Z1700 65),Z6775,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u62 Z2789 62),(R (R (R Z4455 u32 32) u96 96) u117 117)⟩,⟨⟨(R u71 Z746 71),(R (R Z5605 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2021 71),(R Z7703 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3029 57),(R (R (R Z4832 u32 32) u76 76) u96 96)⟩,⟨⟨(R u28 Z981 28),(R (R Z5731 u109 109) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,Z2261,Z3582,Z5018⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5267 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1349 28),(R Z5842 u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,Z2611,Z3883⟩,⟨⟨Z535,Z5409,Z535,Z535⟩,⟨Z1757,Z6928,Z1757,Z1757⟩,Z2836,(R Z4618 u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2089 57),(R Z3118 u116 116),(R Z4869 u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z5751 u127 127),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2348,Z3712,Z5097⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5300,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z1410 28),(R Z5867 u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R Z2662 u116 116),Z4219⟩,⟨⟨(R u28 Z566 28),(R (R Z5441 u32 32) u96 96),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1848 100),Z7199,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u104 Z2920 104),(R Z4749 u76 76)⟩,⟨⟨Z901,(R (R (R Z5637 u32 32) u96 96) u127 127),Z901,Z901⟩,Z2166,(R u126 Z3207 126),(R (R Z4899 u76 76) u117 117)⟩,⟨⟨Z1128,Z5772,Z1128,Z1128⟩,(R u126 Z2394 126),Z3763,Z5148⟩⟩,⟨⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z5343 u32 32) u96 96),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6521,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2720,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z679,Z5494,Z679,Z679⟩,⟨(R Z1948 u40 40),(R Z7488 u116 116),(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u121 Z2956 121),(R (R Z4791 u76 76) u109 109)⟩,⟨⟨Z945,(R Z5709 u109 109),Z945,Z945⟩,Z2236,Z3341,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨Z1195,(R Z5794 u109 109),Z1195,Z1195⟩,Z2454,Z3808,Z5185⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22867 ok22867)
