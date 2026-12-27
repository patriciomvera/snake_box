import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s42929 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 141303889133792) (lf 8191102048734865047574) (lf 155653)) (node (lf 18143888236557) (lf 1117009264881107028) (lf 18143888236557) (lf 18143888236557)) (node (lf 8120606761) (lf 1026943867054456872) (lf 8120606761) (lf 8120606761)) (node (lf 53332287332377) (lf 1130485978969063432) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 106507) (lf 3178801) (lf 7969930273233320935450) (lf 106507)) (node (lf 11476967587) (lf 8264952076524132401176) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 9150620983040286703660) (lf 15235375299) (lf 15235375299)) (node (lf 12986944727638820388896) (lf 1130512368456482842) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 10805715085) (lf 3285391) (lf 8781532981377116962864) (lf 10805715085)) (node (lf 96218878664867) (lf 8633850931400998748188) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175328513094859710474) (lf 123157516910646) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1630361895557480490) (lf 1130514570298343492) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 100615985504407) (lf 100064618266664) (lf 100615985504407) (lf 100615985504407)) (node (lf 91882494582086001678942224) (lf 11543085096) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16174948557) (lf 8486511196778003169364) (lf 16174948557) (lf 16174948557)) (node (lf 2007251) (lf 6272586616372495335436) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1335431) (lf 3227913) (lf 7969849206241004863510) (lf 1335431)) (node (lf 990879889489084556) (lf 15704342535) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 499771) (lf 6862999537914772619308) (lf 499771) (lf 499771)) (node (lf 123709622493337) (lf 1130488178260787212) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 95118293049477) (lf 3211591) (lf 8191210140623480274976) (lf 95118293049477)) (node (lf 125905692565667) (lf 7896161310237346398232) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369609413) (lf 8486421107193269551156) (lf 15369609413) (lf 15369609413)) (node (lf 15772459235) (lf 1130534359092019232) (lf 15772459235) (lf 15772459235))) (node (node (lf 10134659219) (lf 3187075) (lf 8781587032269226901566) (lf 10134659219)) (node (lf 26941055131685) (lf 7822239228152575868956) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052438445024641036) (lf 8486457139288823463994) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906676909) (lf 1130534362850115672) (lf 15906676909) (lf 15906676909))) (node (node (lf 2214797335) (lf 128652189450280) (lf 2214797335) (lf 2214797335)) (node (lf 12550856883) (lf 1116991671687872552) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 131955757547606) (lf 14430134419) (lf 14430134419)) (node (lf 958517) (lf 7969759128750899150860) (lf 958517) (lf 958517)))) (node (node (node (lf 4630618117) (lf 3227925) (lf 8781587010278994346006) (lf 4630618117)) (node (lf 12819112095) (lf 6346382606463792283672) (lf 12819112095) (lf 12819112095)) (node (lf 4228341791) (lf 102266124582956) (lf 4228341791) (lf 4228341791)) (node (lf 15101305045) (lf 1130491477332590612) (lf 15101305045) (lf 15101305045))) (node (node (lf 253959) (lf 3342673) (lf 8191327234213792120864) (lf 253959)) (node (lf 88859811084653856798556166) (lf 131951596797976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 9150548929844295155764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369543845) (lf 1130514568285077542) (lf 15369543845) (lf 15369543845))) (node (node (lf 83417800140907063963435012) (lf 102263909990407) (lf 8781560015069509140550) (lf 83417800140907063963435012)) (node (lf 1062946280693907620) (lf 8633995046589074866204) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 8634031101774372962380) (lf 5436465223) (lf 5436465223)) (node (lf 131407411994831) (lf 8191029983444245594120) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 88520954929289) (lf 1026919680147488820) (lf 88520954929289) (lf 88520954929289)) (node (lf 134152566636692) (lf 1080966172666970152) (lf 134152566636692) (lf 134152566636692)) (node (lf 1761367) (lf 128657893703776) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 6125012668180596998164) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 188423) (lf 3244321) (lf 8191120065332397817882) (lf 188423)) (node (lf 123705863954585) (lf 1116976278524985368) (lf 123705863954585) (lf 123705863954585)) (node (lf 1441185969645944864) (lf 8855401020266358947884) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1008928926440472734) (lf 1130496975025029142) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1433759) (lf 3375461) (lf 8191327237512327004198) (lf 1433759)) (node (lf 26940786663433) (lf 918820090991149084) (lf 26940786663433) (lf 26940786663433)) (node (lf 1777863) (lf 9150666023434607001652) (lf 1777863) (lf 1777863)) (node (lf 16711999717) (lf 1130512369932877872) (lf 16711999717) (lf 16711999717))) (node (node (lf 117108525670533) (lf 85771235426332) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702695) (lf 136349911810076) (lf 11879702695) (lf 11879702695)) (node (lf 14966972615) (lf 9150621000632472748108) (lf 14966972615) (lf 14966972615)) (node (lf 16175194289) (lf 7453367386077380771848) (lf 16175194289) (lf 16175194289))) (node (node (lf 85231410240267290920763402) (lf 1053944574500093959) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974220161190) (lf 1053958868151468072) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068487) (lf 8855473106447699329120) (lf 135804653068487) (lf 135804653068487)) (node (lf 2056413) (lf 5903651740395191353366) (lf 2056413) (lf 2056413))))) (node (node (node (node (lf 155659) (lf 3219847) (lf 8781415873493153955862) (lf 155659)) (node (lf 18143888187405) (lf 1008923970718318603) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120508441) (lf 1117015860944044072) (lf 8120508441) (lf 8120508441)) (node (lf 123709622509781) (lf 1130494775062216712) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 1155211) (lf 3359035) (lf 8781623041275036631066) (lf 1155211)) (node (lf 12013854883) (lf 7822239225953552613400) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 7822239241346715402292) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490593) (lf 1130525562596212762) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 11879456905) (lf 3457393) (lf 8781541988576371720240) (lf 11879456905)) (node (lf 129204227498147) (lf 6862999529118679597084) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206509461699) (lf 131953610063926) (lf 129206509461699) (lf 129206509461699)) (node (lf 9224444023324234498218) (lf 1130514570432561222) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 118209782145171) (lf 112159514787880) (lf 118209782145171) (lf 118209782145171)) (node (lf 131953275027628) (lf 1053936877918584872) (lf 131953275027628) (lf 131953275027628)) (node (lf 132505178579089) (lf 8486529211176512684116) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023635) (lf 8781343810401557757964) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597579) (lf 3195149) (lf 7453367393773962166294) (lf 1597579)) (node (lf 2214846491) (lf 16644137080) (lf 2214846491) (lf 2214846491)) (node (lf 499765) (lf 8264952087519248678956) (lf 499765) (lf 499765)) (node (lf 16711950553) (lf 1130496974353940492) (lf 16711950553) (lf 16711950553))) (node (node (lf 6346382602072256233604) (lf 3342663) (lf 7969876233336327274528) (lf 6346382602072256233604)) (node (lf 125905692565637) (lf 8486457120597125791768) (lf 125905692565637) (lf 125905692565637)) (node (lf 15369543813) (lf 116560312827956) (lf 15369543813) (lf 15369543813)) (node (lf 15504007363) (lf 1130507971080994852) (lf 15504007363) (lf 15504007363))) (node (node (lf 10403111059) (lf 3416479) (lf 7674737355146901635140) (lf 10403111059)) (node (lf 26941055082509) (lf 9150404801462079504412) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 123157785346106) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856929895) (lf 5903588682303826657288) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5972893719) (lf 810742500255236140) (lf 5972893719) (lf 5972893719)) (node (lf 12550824083) (lf 963870381587218472) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076869) (lf 8855446079352376918102) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007221) (lf 8781541968785162420236) (lf 2007221) (lf 2007221)))) (node (node (node (lf 10000343173) (lf 3277079) (lf 6125039693076896153626) (lf 10000343173)) (node (lf 14966579355) (lf 8633778871607937433624) (lf 14966579355) (lf 14966579355)) (node (lf 105015844192430) (lf 8265060173910305767468) (lf 105015844192430) (lf 105015844192430)) (node (lf 14832803997) (lf 1130500273425743892) (lf 14832803997) (lf 14832803997))) (node (node (lf 81605370723245044590002182) (lf 3490133) (lf 7969759141945038684196) (lf 81605370723245044590002182)) (node (lf 100617059360931) (lf 8855446045267516456984) (lf 100617059360931) (lf 100617059360931)) (node (lf 14430101703) (lf 131953475846196) (lf 14430101703) (lf 14430101703)) (node (lf 56631493189671) (lf 1130534359494672422) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 99516071190675) (lf 810731505138958360) (lf 8191327255104513048646) (lf 99516071190675)) (node (lf 1433647) (lf 8265096193911231774748) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8634040108973627719756) (lf 6375989323) (lf 6375989323)) (node (lf 1080995317913600174) (lf 6272640657369000624136) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 119307817394325) (lf 1116991672963498036) (lf 119307817394325) (lf 119307817394325)) (node (lf 3691307031) (lf 13690830888) (lf 3691307031) (lf 3691307031)) (node (lf 47834326425623) (lf 131956697071716) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577650871) (lf 6493974571253223391252) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1237127) (lf 3260711) (lf 7969786158045244817434) (lf 1237127)) (node (lf 123705863905425) (lf 7895981166252251250712) (lf 123705863905425) (lf 123705863905425)) (node (lf 5033746499) (lf 126455380754476) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051153) (lf 1130514567211335702) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 1187857) (lf 3506533) (lf 7969786166841337839658) (lf 1187857)) (node (lf 2751766537) (lf 1026906483658653724) (lf 2751766537) (lf 2751766537)) (node (lf 1777861) (lf 8633913996089433210934) (lf 1777861) (lf 1777861)) (node (lf 2040039) (lf 999895882152001584) (lf 2040039) (lf 2040039))) (node (node (lf 7822122132367603810436) (lf 954848891969896476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 8855446047466539712540) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (node (lf 17248952529) (lf 8191291192222633558024) (lf 17248952529) (lf 17248952529))) (node (node (lf 10404224882845061103626) (lf 13691347020) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653868811560468630) (lf 1008923970718318632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 9150666047623862812768) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1941725) (lf 7969687076654419230742) (lf 1941725) (lf 1941725))))) (node (node (node (node (lf 548899) (lf 3285391) (lf 7453277321781414592534) (lf 548899)) (node (lf 88521223397525) (lf 1053959969877868630) (lf 88521223397525) (lf 88521223397525)) (node (lf 32439015923739) (lf 1117018059967332392) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272279) (lf 1130512367248523272) (lf 15101272279) (lf 15101272279))) (node (node (lf 1155085) (lf 3440961) (lf 7305703374689027883040) (lf 1155085)) (node (lf 8338730055520019054755) (lf 102264782405656) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940565911115702276) (lf 8855256909476329340980) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9445746397716005191840) (lf 1130496975696117792) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7674638256168252833928) (lf 3391859) (lf 8191327243009885143088) (lf 7674638256168252833928)) (node (lf 129205167055019) (lf 8264952078723155656732) (lf 129205167055019) (lf 129205167055019)) (node (lf 1053954476615417994) (lf 9150611981338590085174) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175177963) (lf 1130534361642156102) (lf 16175177963) (lf 16175177963))) (node (node (lf 7896026205551489900678) (lf 117657073008680) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 131953275011216) (lf 918833285130780712) (lf 131953275011216) (lf 131953275011216)) (node (lf 8855446076609906966672) (lf 9150621005030519259220) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056371) (lf 7231844329804901122060) (lf 2056371) (lf 2056371)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 7453376400973216923670) (lf 7158066364012550996100)) (node (lf 2080595991) (lf 1117018061242564708) (lf 2080595991) (lf 2080595991)) (node (lf 4094009373) (lf 8855247897879028072492) (lf 4094009373) (lf 4094009373)) (node (lf 9150593986187843240088) (lf 1130507969470382092) (lf 9150593986187843240088) (lf 9150593986187843240088))) (node (node (lf 7527046286980775231620) (lf 3260747) (lf 7969885240535582031904) (lf 7527046286980775231620)) (node (lf 1026915284114751620) (lf 117657945423896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125908377182341) (lf 8634031088580233429044) (lf 125908377182341) (lf 125908377182341)) (node (lf 8634112179769926238370) (lf 1130517866685792292) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14161240211) (lf 3539325) (lf 7969930296323065118788) (lf 14161240211)) (node (lf 97318390292645) (lf 102265050841116) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707854109071898132676) (lf 136351925076026) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076833871) (lf 5534689829625983565832) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 48929945329673) (lf 11543863340) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557187605) (lf 1035927976698888232) (lf 3557187605) (lf 3557187605)) (node (lf 102762974726246480931749908) (lf 8634112172065223917654) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 8781587004781436207116) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 11074117765) (lf 3195163) (lf 7305631313796454940698) (lf 11074117765)) (node (lf 8191210140627843104918) (lf 837753097467265048) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 860289795624386718) (lf 8412670155297269645356) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510338135) (lf 1130514567077117972) (lf 6510338135) (lf 6510338135))) (node (node (lf 1433745) (lf 3277145) (lf 8191291207615796346916) (lf 1433745)) (node (lf 1035923583015338118) (lf 9150611964845915668504) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466157489704943750) (lf 8634085131775761973300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007335) (lf 1130512369530224682) (lf 15504007335) (lf 15504007335))) (node (node (lf 117110136283283) (lf 954846693215076376) (lf 8191291228506517274698) (lf 117110136283283)) (node (lf 7449485359) (lf 8855392004271011168284) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 126457528238156) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 8191102041038283653128) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7969714099905612644488) (lf 1008906381149601846) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 65425170161703) (lf 1053954470104891432) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748119) (lf 136354877866086) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249018073) (lf 8781505944386189901844) (lf 17249018073) (lf 17249018073)))) (node (node (node (lf 22541666230281) (lf 3195179) (lf 8781532969282489057306) (lf 22541666230281)) (node (lf 1008894837821505680) (lf 8486276976612030644248) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 13356277955) (lf 8412724198492798189612) (lf 13356277955) (lf 13356277955)) (node (lf 53332689952801) (lf 1130534358420930582) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 5435957261) (lf 3424615) (lf 7969885246033140170794) (lf 5435957261)) (node (lf 32438747504683) (lf 6862963500321660567580) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564335753) (lf 112162400469046) (lf 14564335753) (lf 14564335753)) (node (lf 2040049) (lf 1130511271360757822) (lf 2040049) (lf 2040049))) (node (node (lf 47832447000599) (lf 1008892087766876188) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040583343) (lf 8855491083462813499420) (lf 16040583343) (lf 16040583343)) (node (lf 12396716465226540220432) (lf 9150548947436481200212) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974947) (lf 5903633720499123699724) (lf 974947) (lf 974947))) (node (node (lf 102815008776339) (lf 1117004867103031372) (lf 102815008776339) (lf 102815008776339)) (node (lf 450601) (lf 1080981565829988392) (lf 450601) (lf 450601)) (node (lf 1777753) (lf 137998776573974) (lf 1777753) (lf 1777753)) (node (lf 7449862207) (lf 6493974572352735019030) (lf 7449862207) (lf 7449862207))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 8781442895090918227990) (lf 1204357)) (node (lf 88521223348365) (lf 15033524320) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126004372998078634) (lf 1080992560946429992) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 14564384921) (lf 1130525561388253192) (lf 14564384921) (lf 14564384921))) (node (node (lf 81000834017446539126980612) (lf 3195205) (lf 8781442900588476366880) (lf 81000834017446539126980612)) (node (lf 55528357437477) (lf 112160387203096) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289283) (lf 7822338320538517733428) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859683) (lf 1130514567882424352) (lf 1859683) (lf 1859683))) (node (node (lf 1812127763) (lf 3424633) (lf 7674737351848366751806) (lf 1812127763)) (node (lf 8633913991695816810634) (lf 8855247889082935050268) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 51132727140427) (lf 9150666024534118629430) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175177957) (lf 1130534361910591562) (lf 16175177957) (lf 16175177957))) (node (node (lf 13745439023113) (lf 125353386082344) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282405043) (lf 1008905279020367912) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 123159664394326) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 8781370831999322030092) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 7674755344256643710998) (lf 2483101701)) (node (lf 6375596055) (lf 1117021359777448042) (lf 6375596055) (lf 6375596055)) (node (lf 4228309039) (lf 100067101294636) (lf 4228309039) (lf 4228309039)) (node (lf 6510321693) (lf 1130525561656688652) (lf 6510321693) (lf 6510321693))) (node (node (lf 647185) (lf 3211601) (lf 8781559994178788212768) (lf 647185)) (node (lf 1368103) (lf 9150548914451132366872) (lf 1368103) (lf 1368103)) (node (lf 12027664488512300269574) (lf 8265105214304626065460) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13134604253569890156580) (lf 1130500274633703462) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 46731190542357) (lf 3441023) (lf 8781623064364780814404) (lf 46731190542357)) (node (lf 97318390243469) (lf 7822338307344378200092) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 8855491099955487916090) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110620845065368920025317422) (lf 5903633718300100444168) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5972893705) (lf 918833289090400308) (lf 5972893705) (lf 5972893705)) (node (lf 99517816152213) (lf 954865381221548072) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406036) (lf 9150639020528540401750) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974903) (lf 6493929535256949604372) (lf 974903) (lf 974903)))) (node (node (node (lf 13221798021) (lf 3490077) (lf 8781370839695903424538) (lf 13221798021)) (node (lf 6509830173) (lf 1008889885857480728) (lf 6509830173) (lf 6509830173)) (node (lf 4228259873) (lf 117659287601196) (lf 4228259873) (lf 4228259873)) (node (lf 123160269340878) (lf 1130488178931875862) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 1695883) (lf 3408225) (lf 8191147093527231856678) (lf 1695883)) (node (lf 26940786663461) (lf 9150666008041444212760) (lf 26940786663461) (lf 26940786663461)) (node (lf 13356277897) (lf 8855464075059188760628) (lf 13356277897) (lf 13356277897)) (node (lf 15503777959) (lf 1130525563669954602) (lf 15503777959) (lf 15503777959))) (node (node (lf 99516071190661) (lf 1026904287253135384) (lf 8191327260602071187536) (lf 99516071190661)) (node (lf 4228243495) (lf 123155772080156) (lf 4228243495) (lf 4228243495)) (node (lf 16040730831) (lf 8634085144969901506636) (lf 16040730831) (lf 16040730831)) (node (lf 202317723467824) (lf 7453277314084833198088) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 972865490711117960) (lf 1116992772475125814) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 105015642742935) (lf 14227767336) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 8486529217773582450784) (lf 135804250415255) (lf 135804250415255)) (node (lf 761917) (lf 8191291198819703324692) (lf 761917) (lf 761917)))) (node (node (node (lf 9740061028098951421958) (lf 3391789) (lf 8191246166121964421146) (lf 9740061028098951421958)) (node (lf 2617548835) (lf 7527082313574408159256) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 9150593961442522431532) (lf 13624729795) (lf 13624729795)) (node (lf 53332287299617) (lf 1130496975293464602) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 3288604689) (lf 3441003) (lf 7674701315354766327856) (lf 3288604689)) (node (lf 58827831861283) (lf 94568469331996) (lf 58827831861283) (lf 58827831861283)) (node (lf 1663051) (lf 8855392018564662329398) (lf 1663051) (lf 1663051)) (node (lf 58830516477995) (lf 1130522266477199422) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 84023517546408279848181766) (lf 1116978478823964700) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 62125695672361) (lf 837764092583575592) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573325) (lf 128657088397396) (lf 123709085573325) (lf 123709085573325)) (node (lf 13651122103079349665842) (lf 7453160222693544607756) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 837755303000948874) (lf 1008922873824018516) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 8120623129) (lf 15435874344) (lf 8120623129) (lf 8120623129)) (node (lf 66526963769431) (lf 138001997799494) (lf 66526963769431) (lf 66526963769431)) (node (lf 210014103650366) (lf 7969714098252183502870) (lf 210014103650366) (lf 210014103650366)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 6494019608349008805910) (lf 286725)) (node (lf 51129505521691) (lf 1117009265149542484) (lf 51129505521691) (lf 51129505521691)) (node (lf 335897) (lf 1035951066443415592) (lf 335897) (lf 335897)) (node (lf 66526426865689) (lf 1130488177992351752) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 221195) (lf 3309873) (lf 8191291202118238208026) (lf 221195)) (node (lf 12013838499) (lf 8486313005409049673752) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 8855491092258906521644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179345) (lf 1130514567479771162) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 11879456909) (lf 3375473) (lf 7674737344151785357360) (lf 11879456909)) (node (lf 102816082665643) (lf 8855211860285916020764) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175328513094792527882) (lf 125356540198966) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407546245347) (lf 1130517868833275972) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 118208171548823) (lf 100064886702120) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849709) (lf 1008900880973791272) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027432081) (lf 8634085149367948017748) (lf 14027432081) (lf 14027432081)) (node (lf 2007219) (lf 7305604284502109274124) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1597575) (lf 3260681) (lf 8191210135125922136086) (lf 1597575)) (node (lf 990878240020267148) (lf 15704612970) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094124085) (lf 7822230229749414133804) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 1130491476795719692) (lf 16711885013) (lf 16711885013))) (node (node (lf 112710479093893) (lf 3227975) (lf 8781505950983259668512) (lf 112710479093893)) (node (lf 125906229436579) (lf 116558433779736) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758931077) (lf 8855355988668131672116) (lf 13758931077) (lf 13758931077)) (node (lf 15369789635) (lf 1130494776941264932) (lf 15369789635) (lf 15369789635))) (node (node (lf 10403094675) (lf 3219847) (lf 8191327250706466537534) (lf 10403094675)) (node (lf 33538393350187) (lf 100066027552796) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082885) (lf 9150539925943575281722) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906480301) (lf 1130534363252768862) (lf 15906480301) (lf 15906480301))) (node (node (lf 48930482233367) (lf 131950455947304) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388643) (lf 837769590141796392) (lf 12282388643) (lf 12282388643)) (node (lf 963886882651390098) (lf 136353804124246) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2040053) (lf 7305703363693911605260) (lf 2040053) (lf 2040053)))) (node (node (node (lf 4630683653) (lf 3162391) (lf 8191327228716233981974) (lf 4630683653)) (node (lf 14966595743) (lf 6641530511643681980440) (lf 14966595743) (lf 14966595743)) (node (lf 105015911309487) (lf 8412553061706957799468) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101305037) (lf 1130493676355878932) (lf 15101305037) (lf 15101305037))) (node (node (lf 385055) (lf 3375445) (lf 8781623044573571514400) (lf 385055)) (node (lf 88859811120682653817520134) (lf 136349643374616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893165251) (lf 123157382692916) (lf 13893165251) (lf 13893165251)) (node (lf 9003074083391570215076) (lf 1130517866820010022) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 83418980732527781374738436) (lf 136348502523915) (lf 7969930297422576746566) (lf 83418980732527781374738436)) (node (lf 1062946280693907596) (lf 8855355975473992138780) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 8855392030659290234956) (lf 6376005711) (lf 6376005711)) (node (lf 131407411994799) (lf 5903651732698609958920) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 119307817394327) (lf 1026919680415924276) (lf 119307817394327) (lf 119307817394327)) (node (lf 1499191) (lf 1116994970222805032) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 131956428636256) (lf 52232775721031) (lf 52232775721031)) (node (lf 16712130743) (lf 6272586620770541846548) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 319495) (lf 3277089) (lf 8781415875692177211418) (lf 319495)) (node (lf 88521223381137) (lf 6641602569237720039448) (lf 88521223381137) (lf 88521223381137)) (node (lf 1597507) (lf 9150548925446248644652) (lf 1597507) (lf 1597507)) (node (lf 122609909481630) (lf 1130500273559961622) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 1695903) (lf 3391845) (lf 8781650069469870669862) (lf 1695903)) (node (lf 2751782921) (lf 954848888546983964) (lf 2751782921) (lf 2751782921)) (node (lf 1630345) (lf 7822257256844736544822) (lf 1630345) (lf 1630345)) (node (lf 1892581) (lf 1130514568956166192) (lf 1892581) (lf 1892581))) (node (node (lf 117110136348821) (lf 810733703893778460) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 8412724189696705167388) (lf 12819243183) (lf 12819243183)) (node (lf 16040714439) (lf 9150639015030982262860) (lf 16040714439) (lf 16040714439)) (node (lf 132507191877809) (lf 7674728314962298044424) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404098780955983101962) (lf 1116994971229945914) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1107989974220161174) (lf 1080980466318344232) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122609976533143) (lf 9150621011627589025888) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105589) (lf 6493947550754970746902) (lf 2105589) (lf 2105589))))) (node (node (node (node (lf 548875) (lf 3227907) (lf 7010555464011580047382) (lf 548875)) (node (lf 85837127663781805736280084) (lf 1008923973604081750) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1531963) (lf 1035953265466703912) (lf 1531963) (lf 1531963)) (node (lf 14564384981) (lf 1130496974085505032) (lf 14564384981) (lf 14564384981))) (node (node (lf 1269899) (lf 3522875) (lf 6493992592248802672672) (lf 1269899)) (node (lf 15235080355) (lf 100065759117336) (lf 15235080355) (lf 15235080355)) (node (lf 11953868503918561476612) (lf 100067638165556) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709622460577) (lf 1130534358689366042) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 14026940553) (lf 3482023) (lf 7969903263730184568880) (lf 14026940553)) (node (lf 129205167038635) (lf 7527082315773431414812) (lf 129205167038635) (lf 129205167038635)) (node (lf 927853687049044106) (lf 136351656640566) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224444023324234301610) (lf 1130517868967493702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 118209782210711) (lf 116557292929064) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026328720) (lf 1080958476085461032) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16175079633) (lf 8855464092651374805076) (lf 16175079633) (lf 16175079633)) (node (lf 2023603) (lf 6125039685380314759180) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335443) (lf 3244301) (lf 7674728322658879438870) (lf 1335443)) (node (lf 2214846487) (lf 1117015861950873696) (lf 2214846487) (lf 2214846487)) (node (lf 499757) (lf 8412526040109193527340) (lf 499757) (lf 499757)) (node (lf 15101272217) (lf 792710508083281932) (lf 15101272217) (lf 15101272217))) (node (node (lf 7526974222789667537028) (lf 3162443) (lf 8191237162221244547104) (lf 7526974222789667537028)) (node (lf 125906229436549) (lf 8634031073187070640152) (lf 125906229436549) (lf 125906229436549)) (node (lf 125908377247941) (lf 8265096207105371308084) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007331) (lf 1130511269615927332) (lf 15504007331) (lf 15504007331))) (node (node (lf 12013723795) (lf 3441021) (lf 7969885260326791331908) (lf 12013723795)) (node (lf 11068316686594672508964) (lf 7527109337371195686940) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912724033677) (lf 126456320278586) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211051) (lf 7231754255613330292744) (lf 7584211051) (lf 7584211051))) (node (node (lf 18143619751945) (lf 837764098019508268) (lf 18143619751945) (lf 18143619751945)) (node (lf 6863008549520194945170) (lf 12214255656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972254741) (lf 9150593984532266614870) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023543) (lf 8191264172823892541452) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074084997) (lf 3293463) (lf 6272613645666841002010) (lf 11074084997)) (node (lf 12819095703) (lf 9150287705672744402968) (lf 12819095703) (lf 12819095703)) (node (lf 105015844192414) (lf 7896161321232462676012) (lf 105015844192414) (lf 105015844192414)) (node (lf 14832738461) (lf 1130507970007253012) (lf 14832738461) (lf 14832738461))) (node (node (lf 1187979) (lf 3359063) (lf 7674638258362913259556) (lf 1187979)) (node (lf 127005875298467) (lf 9150593950447406153752) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503843527) (lf 136351522422836) (lf 15503843527) (lf 15503843527)) (node (lf 61029808136231) (lf 1130500274902138922) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117108257235091) (lf 819738704125280280) (lf 8781623065464292442182) (lf 117108257235091)) (node (lf 3288719403) (lf 8412670146501176623132) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 8855401037858544992332) (lf 7449731147) (lf 7449731147)) (node (lf 1080995317645164718) (lf 7453232278088559411208) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 119307280490633) (lf 954863185621057590) (lf 119307280490633) (lf 119307280490633)) (node (lf 7986405399) (lf 1008918473160097832) (lf 7986405399) (lf 7986405399)) (node (lf 52232641372183) (lf 136354743648356) (lf 52232641372183) (lf 52232641372183)) (node (lf 2039929) (lf 7674566191972782178324) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1368199) (lf 3309863) (lf 8191210137324945391642) (lf 1368199)) (node (lf 725166411895472272) (lf 94568200896536) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 5570617411) (lf 128654404042796) (lf 5570617411) (lf 5570617411)) (node (lf 53332690051105) (lf 1130517865746268182) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 1140957193) (lf 3539301) (lf 7305793452179133595690) (lf 1140957193)) (node (lf 3288670217) (lf 1116978477548240924) (lf 3288670217) (lf 3288670217)) (node (lf 14564237449) (lf 9150422830154240180278) (lf 14564237449) (lf 14564237449)) (node (lf 16712081637) (lf 1130525564072607792) (lf 16712081637) (lf 16712081637))) (node (node (lf 7822230218758660702340) (lf 954848892238331932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 9150593952646429409308) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 8486466160781729382484) (lf 62128917192781) (lf 62128917192781)) (node (lf 16174948529) (lf 8191327221019652587528) (lf 16174948529) (lf 16174948529))) (node (node (lf 87421711769747) (lf 1026932874555457612) (lf 87421711769747) (lf 87421711769747)) (node (lf 450613) (lf 1026938369496236072) (lf 450613) (lf 450613)) (node (lf 9076770979996205891734) (lf 9150639029324633423974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153058959936815324) (lf 8191048005539336503318) (lf 1153058959936815324) (lf 1153058959936815324))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7674638250666331865110) (lf 77978150488493595035746308)) (node (lf 88521223397517) (lf 1080981567373705302) (lf 88521223397517) (lf 88521223397517)) (node (lf 11584834534455804051498) (lf 1053968763756265512) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 136904298930391) (lf 1130514566271811592) (lf 136904298930391) (lf 136904298930391))) (node (node (lf 42334217805837) (lf 3522881) (lf 7674638256163890004000) (lf 42334217805837)) (node (lf 1351717) (lf 8633913979596758794264) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 9150404814656219037748) (lf 13758931139) (lf 13758931139)) (node (lf 9445746397716005126304) (lf 1130500274231050272) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1204243) (lf 3252619) (lf 8781623053369664536624) (lf 1204243)) (node (lf 129205167022243) (lf 8412526031313100505116) (lf 129205167022243) (lf 129205167022243)) (node (lf 1053955576127045770) (lf 8634112154473037873206) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906726117) (lf 1130517869235929162) (lf 15906726117) (lf 15906726117))) (node (node (lf 7896026205551422750854) (lf 1138728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466419) (lf 954862082686615592) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 8855491114249139077204) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7453205258689818394636) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1089541) (lf 3211535) (lf 7674737329858134196246) (lf 1089541)) (node (lf 4228112411) (lf 1117019160485757030) (lf 4228112411) (lf 4228112411)) (node (lf 1564735) (lf 9150395803058917769260) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1130512367516958732) (lf 1810525) (lf 1810525))) (node (node (lf 139275) (lf 3342667) (lf 8781541979780278698016) (lf 139275)) (node (lf 1026919682161262724) (lf 8265105198911463276568) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670172895966150788) (lf 8855392017465150701620) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1130525563267301412) (lf 1876069) (lf 1876069))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 8191291225207982391364) (lf 7748434236364146507923)) (node (lf 97318390292621) (lf 8412553052910864777244) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 8634085135074296856634) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449960527) (lf 5682263782215928414216) (lf 7449960527) (lf 7449960527))) (node (node (lf 5972893717) (lf 1116987274916986924) (lf 5972893717) (lf 5972893717)) (node (lf 4094074901) (lf 1053942375476805672) (lf 4094074901) (lf 4094074901)) (node (lf 102762974726248130400518164) (lf 8855473100950141190230) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147447) (lf 8191327223218675843084) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 13221601413) (lf 3244315) (lf 7674566195271317061658) (lf 13221601413)) (node (lf 1318945) (lf 954846689523728408) (lf 1318945) (lf 1318945)) (node (lf 516157) (lf 8486457131592242069548) (lf 516157) (lf 516157)) (node (lf 12913153249393488019486) (lf 1130517865612050452) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1695889) (lf 3277151) (lf 6494019617145101828134) (lf 1695889)) (node (lf 1035927981061849222) (lf 9150620972045170425880) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027382981) (lf 8855446060660679245876) (lf 14027382981) (lf 14027382981)) (node (lf 16040911047) (lf 1130514568553513002) (lf 16040911047) (lf 16040911047))) (node (node (lf 86321931657349) (lf 963853892201398296) (lf 8781587038866296668234) (lf 86321931657349)) (node (lf 3154468903) (lf 9150539909450900865052) (lf 3154468903) (lf 3154468903)) (node (lf 14027448523) (lf 128656551526476) (lf 14027448523) (lf 14027448523)) (node (lf 202317723713616) (lf 8781397851398063046664) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 972865490711134356) (lf 1035927978913873974) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642841255) (lf 1080976068271767592) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610110881991) (lf 131957099724906) (lf 122610110881991) (lf 122610110881991)) (node (lf 1153058410315284696) (lf 8191246162823429537812) (lf 1153058410315284696) (lf 1153058410315284696)))) (node (node (node (lf 79790579942186610048679940) (lf 3244331) (lf 7453376403172240179226) (lf 79790579942186610048679940)) (node (lf 1008894837821472912) (lf 8855211858086892765208) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624713411) (lf 8486511174787770613804) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800657) (lf 1130491477735243802) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 2214731785) (lf 3457383) (lf 8781541985277836836906) (lf 2214731785)) (node (lf 58827026571307) (lf 7527046286976412385308) (lf 58827026571307) (lf 58827026571307)) (node (lf 1712265) (lf 8633995060882726027318) (lf 1712265) (lf 1712265)) (node (lf 136355549855972) (lf 1130512370872401982) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 84022336846697872777953286) (lf 1035913685262712860) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 9150666010240467468316) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 123159530176596) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974931) (lf 6493929530858903093260) (lf 974931) (lf 974931))) (node (node (lf 6862900449933387776138) (lf 963886877550231636) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 450585) (lf 1117010363385823272) (lf 450585) (lf 450585)) (node (lf 53332287348821) (lf 137999045009434) (lf 53332287348821) (lf 53332287348821)) (node (lf 210014640652382) (lf 7010483406417541988374) (lf 210014640652382) (lf 210014640652382))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 7231979443291280621590) (lf 1335429)) (node (lf 121506840682637) (lf 15436144742) (lf 121506840682637) (lf 121506840682637)) (node (lf 1126004372998078618) (lf 1117021358502264872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 136903762043033) (lf 1130534357481406472) (lf 136903762043033) (lf 136903762043033))) (node (node (lf 81000834017453136398098442) (lf 3227973) (lf 7305766425083811184672) (lf 81000834017453136398098442)) (node (lf 55528894308389) (lf 8265060162915189489688) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 112162266251316) (lf 125907840311491) (lf 125907840311491)) (node (lf 6913040483) (lf 1130517866417356832) (lf 6913040483) (lf 6913040483))) (node (node (lf 5570224147) (lf 3449251) (lf 8781541996272953114686) (lf 5570224147)) (node (lf 8633913990596238000266) (lf 9150395794262824747036) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388921869) (lf 8486421110491804434490) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177933) (lf 1130522267685158992) (lf 16175177933) (lf 16175177933))) (node (node (lf 1677910037) (lf 125353654517800) (lf 1677910037) (lf 1677910037)) (node (lf 12550840499) (lf 1026919677798285352) (lf 12550840499) (lf 12550840499)) (node (lf 14295916739) (lf 125358687682646) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 7969732107153134878732) (lf 991349) (lf 991349)))) (node (node (node (lf 4630585349) (lf 3326223) (lf 7969903249436533407766) (lf 4630585349)) (node (lf 6375858207) (lf 1117024658043895920) (lf 6375858207) (lf 6375858207)) (node (lf 516151) (lf 8412535047308448284716) (lf 516151) (lf 516151)) (node (lf 6241820749) (lf 1130534357749841932) (lf 6241820749) (lf 6241820749))) (node (node (lf 253963) (lf 3244369) (lf 7969930276531855818784) (lf 253963)) (node (lf 30239321546787) (lf 123155503644696) (lf 30239321546787) (lf 30239321546787)) (node (lf 12027736546106338197510) (lf 8412679166894570913844) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1603345245796859940) (lf 1130507971215212582) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 46732801155093) (lf 3473791) (lf 7674755370644922777670) (lf 46732801155093)) (node (lf 130304007577765) (lf 112160655638556) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 9150639005135377612858) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090855) (lf 6124994647185017716744) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 88520954929301) (lf 963869285364187188) (lf 88520954929301) (lf 88520954929301)) (node (lf 134152566751396) (lf 12482723880) (lf 134152566751396) (lf 134152566751396)) (node (lf 9002984002601856041108) (lf 9150666042126304673878) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986798679) (lf 7010438369321756573716) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 7305676349792728727578) (lf 7231862348606289805445)) (node (lf 6509830169) (lf 1035911484024356888) (lf 6509830169) (lf 6509830169)) (node (lf 499761) (lf 8265105209906579554348) (lf 499761) (lf 499761)) (node (lf 1008928926440472734) (lf 1130491477466808342) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1302663) (lf 3440993) (lf 8781442903887011250214) (lf 1302663)) (node (lf 2751782949) (lf 774704900767809564) (lf 2751782949) (lf 2751782949)) (node (lf 14564335815) (lf 9150611980239078457396) (lf 14564335815) (lf 14564335815)) (node (lf 131407143297191) (lf 1130534359763107882) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 117108257235077) (lf 1053925885017407512) (lf 8781623070961850581072) (lf 117108257235077)) (node (lf 7449468967) (lf 125354795368476) (lf 7449468967) (lf 7449468967)) (node (lf 13893198023) (lf 8855446073854818779212) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 7969786148149640167432) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 1008922871206674472) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631495) (lf 8634103170363527299168) (lf 122609976631495) (lf 122609976631495)) (node (lf 208914994659388) (lf 8781587009179482718228) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 10268778629) (lf 3440941) (lf 8781541976481743814682) (lf 10268778629)) (node (lf 2885984291) (lf 7822230218754297856024) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 8634103141776224976940) (lf 14161600707) (lf 14161600707)) (node (lf 12986944728738600517712) (lf 1130500273828397082) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 5436088337) (lf 3457387) (lf 7969849220534656024624) (lf 5436088337)) (node (lf 90067113590792198824411146) (lf 8264916049926136627228) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829040083011) (lf 9150539923744552026166) (lf 58829040083011) (lf 58829040083011)) (node (lf 1630363545429098570) (lf 1130525565012131902) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 84023517546408279781031942) (lf 94567328481320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7583703085) (lf 918828887084204072) (lf 7583703085) (lf 7583703085)) (node (lf 15101206735) (lf 131955623329876) (lf 15101206735) (lf 15101206735)) (node (lf 2023669) (lf 7674521151578461880332) (lf 2023669) (lf 2023669))) (node (node (lf 837756402512576650) (lf 1008922874092453972) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 434217) (lf 15704342568) (lf 434217) (lf 434217)) (node (lf 53332287348761) (lf 138002668888144) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249018097) (lf 8191075027137100775446) (lf 17249018097) (lf 17249018097)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 7674611229068567592982) (lf 548869)) (node (lf 15944730714125) (lf 14362402902) (lf 15944730714125) (lf 15944730714125)) (node (lf 991273) (lf 1053965465221333032) (lf 991273) (lf 991273)) (node (lf 66526963769369) (lf 1130491476527284232) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 352267) (lf 3424565) (lf 8781587012478017601562) (lf 352267)) (node (lf 15235063971) (lf 8855247886883911794712) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 9150638997438796218412) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 1130517866014703642) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 14026940557) (lf 3408241) (lf 7969885249331675054128) (lf 14026940557)) (node (lf 129204361732267) (lf 9150359765465805717532) (lf 129204361732267) (lf 129204361732267)) (node (lf 113813212455107) (lf 126456051843126) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407411962027) (lf 1130525565414785092) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 118209782161559) (lf 102263909990440) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833297) (lf 1026915279751708712) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353741) (lf 8855446078252865290324) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056439) (lf 7453178237092054122508) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1204363) (lf 3293449) (lf 8781505945485701529622) (lf 1204363)) (node (lf 990879889489035404) (lf 16107233392) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4094124077) (lf 7896017206044386557996) (lf 4094124077) (lf 4094124077)) (node (lf 14564368537) (lf 1130493675819008012) (lf 14564368537) (lf 14564368537))) (node (node (lf 112711552835717) (lf 3260743) (lf 7453367399271520305184) (lf 112711552835717)) (node (lf 99517413499013) (lf 8265096191712208519192) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369674949) (lf 9150503893848021368884) (lf 15369674949) (lf 15369674949)) (node (lf 15369789603) (lf 1130496975964553252) (lf 15369789603) (lf 15369789603))) (node (node (lf 12013707411) (lf 3375485) (lf 8781623061066245931070) (lf 12013707411)) (node (lf 26941055131661) (lf 8264961085922410414108) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 117660227125306) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855504637150434525356) (lf 5460866824533992112136) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677910025) (lf 136348502523944) (lf 1677910025) (lf 1677910025)) (node (lf 12282388627) (lf 918834384642424872) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 8412724221582542372950) (lf 1744981) (lf 1744981)) (node (lf 2007269) (lf 7969786150348663422988) (lf 2007269) (lf 2007269)))) (node (node (node (lf 4630814725) (lf 3211543) (lf 8781623039076013375510) (lf 4630814725)) (node (lf 10671579287) (lf 7895909108658213191704) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309471) (lf 9150422824656682041388) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101304989) (lf 1130494775867523092) (lf 15101304989) (lf 15101304989))) (node (node (lf 647199) (lf 3391829) (lf 7674593222366639472676) (lf 647199)) (node (lf 88859811120685952419553286) (lf 8486511163792654336024) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14430036163) (lf 125356405981236) (lf 14430036163) (lf 14430036163)) (node (lf 1892455) (lf 1130522264866586662) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371454885892) (lf 83571943735320) (lf 8191291226307494019142) (lf 83418980840616371454885892)) (node (lf 1062944631225090188) (lf 9150503880653881835548) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 9150539935839179931724) (lf 7449747535) (lf 7449747535)) (node (lf 1080995317913796814) (lf 7674584199774221926408) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 119307280507017) (lf 1035926879402246196) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309031) (lf 954875276826345512) (lf 4228309031) (lf 4228309031)) (node (lf 52232775720983) (lf 136354475212896) (lf 52232775720983) (lf 52232775720983)) (node (lf 16577781975) (lf 6125039689778361270292) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 581639) (lf 3162407) (lf 7305703371390492999706) (lf 581639)) (node (lf 123705863938201) (lf 6715389545532692463640) (lf 123705863938201) (lf 123705863938201)) (node (lf 4765294659) (lf 123156845821996) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1130507970141470742) (lf 1843297) (lf 1843297))) (node (node (lf 1695919) (lf 3424613) (lf 7010555475006696325162) (lf 1695919)) (node (lf 3288670245) (lf 10469310492) (lf 3288670245) (lf 3288670245)) (node (lf 1712325) (lf 102266795671606) (lf 1712325) (lf 1712325)) (node (lf 16712081639) (lf 1130517867491098672) (lf 16712081639) (lf 16712081639))) (node (node (lf 117110136283269) (lf 918820094950866972) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040468655) (lf 8486511165991677591580) (lf 16040468655) (lf 16040468655)) (node (lf 16040845519) (lf 9150666036628746534988) (lf 16040845519) (lf 16040845519)) (node (lf 16175177937) (lf 8191246156226359771144) (lf 16175177937) (lf 16175177937))) (node (node (lf 10404224882845128286218) (lf 1116994971498381370) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1107986125593821334) (lf 1117009263874179112) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571270) (lf 8855491120846208843872) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105581) (lf 7010456384819777716246) (lf 2105581) (lf 2105581))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 7231916392896497319958) (lf 286739)) (node (lf 85837127663781805736280076) (lf 1035945571099918422) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064422427) (lf 1053967664244621352) (lf 33539064422427) (lf 33539064422427)) (node (lf 136903762043093) (lf 1130500272620437512) (lf 136903762043093) (lf 136903762043093))) (node (node (lf 1400971) (lf 3350935) (lf 8191102054232423186464) (lf 1400971)) (node (lf 12013887651) (lf 8264961083723387158552) (lf 12013887651) (lf 12013887651)) (node (lf 11953940561512599404548) (lf 8264961099116549947444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9445746397716005191888) (lf 1130493677161185312) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 11879587985) (lf 3539313) (lf 7969930285327948841008) (lf 11879587985)) (node (lf 102816082649251) (lf 7822230220953321111580) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634004080183119200394) (lf 8486511180285328752694) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224435015574619766954) (lf 1130522267014070342) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 6715326495144419672198) (lf 116557561364520) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961229026328720) (lf 1116987273641295912) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101206673) (lf 8634112170965712289876) (lf 15101206673) (lf 15101206673)) (node (lf 2056419) (lf 6272613637970259607564) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597587) (lf 3293453) (lf 7969876227838769135638) (lf 1597587)) (node (lf 4228128799) (lf 1117015862219309152) (lf 4228128799) (lf 4228128799)) (node (lf 499741) (lf 8486313016404165951532) (lf 499741) (lf 499741)) (node (lf 136904298930329) (lf 1130500272888872972) (lf 136904298930329) (lf 136904298930329))) (node (node (lf 7527046280383705464964) (lf 3195211) (lf 8781532972581023940640) (lf 7527046280383705464964)) (node (lf 810742502000967812) (lf 8855392002071987912728) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 8412670159695316156468) (lf 117111747289221) (lf 117111747289221)) (node (lf 15772442819) (lf 1130512369127571492) (lf 15772442819) (lf 15772442819))) (node (node (lf 14161207443) (lf 3473789) (lf 8781541999571487998020) (lf 14161207443)) (node (lf 11068316684945203691532) (lf 7822257242551085383708) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306155323533) (lf 128655343566906) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211047) (lf 7453115184498247565320) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214797333) (lf 11543085063) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 1008906378532012072) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 8486529212276024311894) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 991351) (lf 7969930265536739541004) (lf 991351) (lf 991351)))) (node (node (node (lf 13221568645) (lf 3326231) (lf 6493974574551758274586) (lf 13221568645)) (node (lf 14966579351) (lf 774702701744554008) (lf 14966579351) (lf 14966579351)) (node (lf 105015844126878) (lf 116559775957036) (lf 105015844126878) (lf 105015844126878)) (node (lf 1008927826794610844) (lf 1130511268542185492) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 1187975) (lf 3408215) (lf 7969786163542802956324) (lf 1187975)) (node (lf 127005875364007) (lf 8486529178191163850776) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 8412724202890844700724) (lf 15503909063) (lf 15503909063)) (node (lf 13208400242012121219142) (lf 1130507971483648042) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 99516339626131) (lf 918817896196046872) (lf 8781650087062056714310) (lf 99516339626131)) (node (lf 3288719399) (lf 8486457122796149047324) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 123158993305676) (lf 6375989319) (lf 6375989319)) (node (lf 1076488969238724782) (lf 7674593206973476683784) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 119307817394313) (lf 963870384875814966) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638307680295) (lf 1026932871938015272) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151174) (lf 128658296356966) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147481) (lf 8191075026037589147668) (lf 8121147481) (lf 8121147481)))) (node (node (node (lf 1630343) (lf 3375401) (lf 7305793443383040573466) (lf 1630343)) (node (lf 8264866511433774596240) (lf 8264916047727113371672) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5570650179) (lf 131952938975276) (lf 5570650179) (lf 5570650179)) (node (lf 53332690018385) (lf 1130522263792844822) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 2214731789) (lf 3359079) (lf 8781532978078582079530) (lf 2214731789)) (node (lf 10920688686960707141640) (lf 6641602571436743295004) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1613961) (lf 7822338321638029361206) (lf 1613961) (lf 1613961)) (node (lf 1974501) (lf 1071953476190060592) (lf 1974501) (lf 1974501))) (node (node (lf 7822230220957683957892) (lf 963856091224653852) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 8855464061865049227292) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418129) (lf 8634040113371674230868) (lf 62127843418129) (lf 62127843418129)) (node (lf 9445818464107209818288) (lf 6124985642184786214924) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102815008792731) (lf 1053954472319729740) (lf 102815008792731) (lf 102815008792731)) (node (lf 3691421721) (lf 1035945568885194792) (lf 3691421721) (lf 3691421721)) (node (lf 9076798002144061472918) (lf 9150666050922397696102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986864223) (lf 8781343815899115896854) (lf 7986864223) (lf 7986864223))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 7969786155846221561878) (lf 1106053)) (node (lf 86322065875085) (lf 1117010364392734806) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276715) (lf 1080990361923141672) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622509721) (lf 1130517864806744072) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 80999653353768227677749252) (lf 3547567) (lf 7969786161343779700768) (lf 80999653353768227677749252)) (node (lf 55528088969251) (lf 9150422813661565763608) (lf 55528088969251) (lf 55528088969251)) (node (lf 14295802051) (lf 8486340042399976734772) (lf 14295802051) (lf 14295802051)) (node (lf 9445746397715736690848) (lf 1130507970812559392) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1543675923) (lf 3375481) (lf 8781650074967428808752) (lf 1543675923)) (node (lf 6862972516324592599178) (lf 8486313007608072929308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 9150620988537844842550) (lf 1679437) (lf 1679437)) (node (lf 15906726093) (lf 1130522267282505802) (lf 15906726093) (lf 15906726093))) (node (node (lf 1253401) (lf 123154362794024) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 963869282075574312) (lf 3557187619) (lf 3557187619)) (node (lf 5839167571) (lf 9150639019429028773972) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 7674566187574735667212) (lf 1859763) (lf 1859763)))) (node (node (node (lf 872488965) (lf 3244303) (lf 7969885235038023893014) (lf 872488965)) (node (lf 6375596059) (lf 1117019160754192486) (lf 6375596059) (lf 6375596059)) (node (lf 4228341815) (lf 6863008545114027376684) (lf 4228341815) (lf 4228341815)) (node (lf 6510321749) (lf 1130514566540247052) (lf 6510321749) (lf 6510321749))) (node (node (lf 253969) (lf 3490125) (lf 7674755349754201849888) (lf 253969)) (node (lf 8412526040113556504708) (lf 8486466127796380549144) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 9150539922645040398388) (lf 1630279) (lf 1630279)) (node (lf 1603345245797105732) (lf 1130534359360454692) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1220629) (lf 3383707) (lf 8781587035567761784900) (lf 1220629)) (node (lf 95119232770189) (lf 8633913981795782049820) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 8634112156672061128762) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449960495) (lf 5903624711100845686792) (lf 7449960495) (lf 7449960495))) (node (node (lf 2214797321) (lf 819754097288069172) (lf 2214797321) (lf 2214797321)) (node (lf 3557072917) (lf 1080963973643681832) (lf 3557072917) (lf 3557072917)) (node (lf 121510330671253) (lf 9150621006130030886998) (lf 121510330671253) (lf 121510330671253)) (node (lf 974951) (lf 8781623033578455236620) (lf 974951) (lf 974951)))) (node (node (node (lf 11074183301) (lf 3277083) (lf 7969714100451206758426) (lf 11074183301)) (node (lf 2214830105) (lf 963853888912687128) (lf 2214830105) (lf 2214830105)) (node (lf 516145) (lf 8855392013067104190508) (lf 516145) (lf 516145)) (node (lf 123710025162959) (lf 1130525562193559572) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 1302667) (lf 3318163) (lf 7453277330577507614758) (lf 1302667)) (node (lf 1035927981531652230) (lf 8855491081263790243864) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14564253893) (lf 9150593965840568942644) (lf 14564253893) (lf 14564253893)) (node (lf 16040911015) (lf 1130517867088445482) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339658901) (lf 1008889888475185176) (lf 8191327257303536304202) (lf 99516339658901)) (node (lf 4228243499) (lf 8486466129995403804700) (lf 4228243499) (lf 4228243499)) (node (lf 14027448519) (lf 131955086458956) (lf 14027448519) (lf 14027448519)) (node (lf 202317723713584) (lf 6494019600652427411464) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 972861642219094152) (lf 1080963975187660854) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642841239) (lf 1117004865827602472) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110881943) (lf 136355146301546) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056427) (lf 8781541973183208931348) (lf 2056427) (lf 2056427)))) (node (node (node (lf 9739988966106397196292) (lf 3260715) (lf 7674737332057157451802) (lf 9739988966106397196292)) (node (lf 1008894837687255184) (lf 9150359763266782461976) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14161584323) (lf 8634085127377715462188) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800609) (lf 1130493676758532122) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 3288473609) (lf 3359083) (lf 7969930282029413957674) (lf 3288473609)) (node (lf 58827831877675) (lf 7822194192156302082076) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777801) (lf 116560447045686) (lf 1777801) (lf 1777801)) (node (lf 61030076801067) (lf 1130514569895690302) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 84023517438318590189256710) (lf 1080949681536499740) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3288719401) (lf 810742494416699432) (lf 3288719401) (lf 3288719401)) (node (lf 12396716473473078771728) (lf 125358553464916) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 811091) (lf 7231799293808627335180) (lf 811091) (lf 811091))) (node (node (lf 711654513434574986) (lf 963886877818667092) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 991287) (lf 15033172008) (lf 991287) (lf 991287)) (node (lf 66526426882133) (lf 138000521404464) (lf 66526426882133) (lf 66526426882133)) (node (lf 210014640652350) (lf 7305631311597431685142) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 7305766419586253045782) (lf 1597573)) (node (lf 720662262378037388) (lf 15435874315) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1126004372998013082) (lf 1117024657037197352) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272277) (lf 1130484879725854732) (lf 15101272277) (lf 15101272277))) (node (node (lf 95118293082253) (lf 3260741) (lf 7674701306558673305632) (lf 95118293082253)) (node (lf 55528894341157) (lf 8486421091800106762264) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 8265060178308352278580) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181475939) (lf 1130522264463933472) (lf 7181475939) (lf 7181475939))) (node (node (lf 3422773267) (lf 3473785) (lf 7969930293024530235454) (lf 3422773267)) (node (lf 8633913991695749628042) (lf 6863008536317934354460) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 8633995063081749282874) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177901) (lf 1130525566220091472) (lf 16175177901) (lf 16175177901))) (node (node (lf 48929945346069) (lf 126452897726504) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148170915) (lf 1035926877187244072) (lf 12148170915) (lf 12148170915)) (node (lf 14295916691) (lf 126458199326806) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 7305676342096147333132) (lf 958565) (lf 958565)))) (node (node (node (lf 1409392645) (lf 3178773) (lf 7969930271034297679894) (lf 1409392645)) (node (lf 10805829787) (lf 1117024658312331376) (lf 10805829787) (lf 10805829787)) (node (lf 4228341815) (lf 8486322023603420708908) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 1130485979774369812) (lf 6241820701) (lf 6241820701))) (node (node (lf 385035) (lf 3260753) (lf 8191291205416773091360) (lf 385035)) (node (lf 56628540153895) (lf 125354526933016) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736550504384708614) (lf 8486466143189543338036) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15369789637) (lf 1130511269750145062) (lf 15369789637) (lf 15369789637))) (node (node (lf 46732801187861) (lf 3506559) (lf 7969903275824812474438) (lf 46732801187861)) (node (lf 130303739076749) (lf 8265060165114212745244) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 116561923440716) (lf 1695823) (lf 1695823)) (node (lf 132507192090831) (lf 7305586267904576503816) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84122774184073) (lf 12080734260) (lf 84122774184073) (lf 84122774184073)) (node (lf 134152566751380) (lf 1008908577555300392) (lf 134152566751380) (lf 134152566751380)) (node (lf 9003002017000365523092) (lf 125359358771296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 7969669061156398088212) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1105927) (lf 3178785) (lf 7674611231267590848538) (lf 1105927)) (node (lf 87046200935750735069642768) (lf 1053925882802274328) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 499745) (lf 8412679162496524402732) (lf 499745) (lf 499745)) (node (lf 123160269340830) (lf 1130493676490096662) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 1433735) (lf 3490145) (lf 8191210143922015158310) (lf 1433735)) (node (lf 22542605918217) (lf 810733698323644444) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712327) (lf 8855473082258443518004) (lf 1712327) (lf 1712327)) (node (lf 9076870067985174806694) (lf 1130507971886301232) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136316053) (lf 1116976279532273688) (lf 8781650096957661364312) (lf 117110136316053)) (node (lf 7449600047) (lf 126454307012636) (lf 7449600047) (lf 7449600047)) (node (lf 14966972619) (lf 9150593979034708475980) (lf 14966972619) (lf 14966972619)) (node (lf 17248952559) (lf 8191147077034557440008) (lf 17248952559) (lf 17248952559))) (node (node (lf 32437673631771) (lf 12483387450) (lf 32437673631771) (lf 32437673631771)) (node (lf 135802505322647) (lf 1026937269984591912) (lf 135802505322647) (lf 135802505322647)) (node (lf 122609976631447) (lf 8855464099248444571744) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105595) (lf 8191327227616722354196) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10268844169) (lf 3457325) (lf 7674755346455666966554) (lf 10268844169)) (node (lf 2886000675) (lf 7896017195049270280216) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 8855464070661142249516) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517664) (lf 1130507970409906202) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 5436219409) (lf 3539307) (lf 8191210149419573297200) (lf 5436219409)) (node (lf 90068884478223274941366282) (lf 8412490002516081475612) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12175202411205714526218) (lf 117659958689846) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1630363545429098538) (lf 1130534361105285182) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 100615582834835) (lf 98965106622504) (lf 100615582834835) (lf 100615582834835)) (node (lf 7583703081) (lf 954857684640038952) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353743) (lf 136353669906516) (lf 132506252353743) (lf 132506252353743)) (node (lf 2056437) (lf 7969669056758351577100) (lf 2056437) (lf 2056437))) (node (node (lf 1286173) (lf 1053958870366240852) (lf 1286173) (lf 1286173)) (node (lf 434201) (lf 16107044904) (lf 434201) (lf 434201)) (node (lf 66526426882073) (lf 138004682154094) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018081) (lf 8781370837496880168982) (lf 17249018081) (lf 17249018081)))))) (node (node (node (node (node (lf 548871) (lf 3195139) (lf 7969759134248457289750) (lf 548871)) (node (lf 51129237069837) (lf 1008923973335646294) (lf 51129237069837) (lf 51129237069837)) (node (lf 991257) (lf 1080987063388209192) (lf 991257) (lf 991257)) (node (lf 12691900407449987481624) (lf 1130493675550572552) (lf 12691900407449987481624) (lf 12691900407449987481624))) (node (node (lf 614411) (lf 3522869) (lf 8191327230915257237530) (lf 614411)) (node (lf 11476983971) (lf 9150395792063801491480) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 9150666019036560490540) (lf 55531042021443) (lf 55531042021443)) (node (lf 123710025113761) (lf 1130522264061280282) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10805715081) (lf 3441009) (lf 8191246178216592326704) (lf 10805715081)) (node (lf 102815948431523) (lf 6715425576528734748700) (lf 102815948431523) (lf 102815948431523)) (node (lf 129206375243971) (lf 128655075131446) (lf 129206375243971) (lf 129206375243971)) (node (lf 9224444023324234498250) (lf 1130534361507938372) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 118208171532435) (lf 112159246352424) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318457409680) (lf 1035922479140667432) (lf 97318457409680) (lf 97318457409680)) (node (lf 123709085556881) (lf 9150593983432754987092) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023651) (lf 7674539165976971395084) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335435) (lf 3178765) (lf 7305793441184017317910) (lf 1335435)) (node (lf 1302559) (lf 16107266160) (lf 1302559) (lf 1302559)) (node (lf 4094124061) (lf 98967589650476) (lf 4094124061) (lf 4094124061)) (node (lf 136903762026649) (lf 1130494775330652172) (lf 136903762026649) (lf 136903762026649))) (node (node (lf 112711552966797) (lf 3293511) (lf 7674728328156437577760) (lf 112711552966797)) (node (lf 125906229502117) (lf 8412670144302153367576) (lf 125906229502117) (lf 125906229502117)) (node (lf 14295801989) (lf 7896161325630509187124) (lf 14295801989) (lf 14295801989)) (node (lf 15772475619) (lf 1130500274499485732) (lf 15772475619) (lf 15772475619))) (node (node (lf 14161191059) (lf 3391869) (lf 8781650082664010203198) (lf 14161191059)) (node (lf 24741897609229) (lf 8412535038512355262492) (lf 24741897609229) (lf 24741897609229)) (node (lf 112713566560397) (lf 8265105217603160948794) (lf 112713566560397) (lf 112713566560397)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999))) (node (node (lf 48929945346057) (lf 136348770959400) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550824099) (lf 954863182198259752) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369477) (lf 8634085150467459645526) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007253) (lf 7674737324360576057356) (lf 2007253) (lf 2007253)))) (node (node (node (lf 9463472261) (lf 3227927) (lf 8781650060673777647638) (lf 9463472261)) (node (lf 12819095707) (lf 85772107743256) (lf 12819095707) (lf 12819095707)) (node (lf 860289795624386718) (lf 112161729380396) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832804045) (lf 1130496974890811412) (lf 14832804045) (lf 14832804045))) (node (node (lf 647215) (lf 3424597) (lf 7969741127546529169444) (lf 647215)) (node (lf 88859811120685952352403462) (lf 8634085116382599184408) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15503777987) (lf 128654940913716) (lf 15503777987) (lf 15503777987)) (node (lf 61029808365639) (lf 1130525563401519142) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 86321931657363) (lf 810731504870522904) (lf 8781587036667273412678) (lf 86321931657363)) (node (lf 1062946280693858444) (lf 116558702215196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 117661435084876) (lf 5302214727) (lf 5302214727)) (node (lf 1080995317913796782) (lf 7969732104954111623176) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 88520954912905) (lf 1116991672695062580) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228309015) (lf 963882476215304232) (lf 4228309015) (lf 4228309015)) (node (lf 48934106488855) (lf 128658162139236) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577781943) (lf 6272613642368306118676) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1122439) (lf 3227943) (lf 7674638252865355120666) (lf 1122439)) (node (lf 123705863938193) (lf 7822194189957278826520) (lf 123705863938193) (lf 123705863938193)) (node (lf 5033730115) (lf 125355869110316) (lf 5033730115) (lf 5033730115)) (node (lf 53332690051161) (lf 1130512368188047382) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 7600842271574581133446) (lf 3457381) (lf 7305703380186586021930) (lf 7600842271574581133446)) (node (lf 26940786647049) (lf 1008892084880736284) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027366537) (lf 8412553067204515938358) (lf 14027366537) (lf 14027366537)) (node (lf 1974503) (lf 1130522265537675312) (lf 1974503) (lf 1974503))) (node (node (lf 6641530511650192507012) (lf 918820095219302428) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 8634085118581622439964) (lf 11745452199) (lf 11745452199)) (node (lf 8781650092566125297862) (lf 117661971955796) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177905) (lf 7674755336560062316552) (lf 16175177905) (lf 16175177905))) (node (node (lf 10404224881745549475850) (lf 954875280517398604) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1107989974220062870) (lf 14362001448) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8191327264458147414166) (lf 9150639026026098540640) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105565) (lf 7674539171474529533974) (lf 2105565) (lf 2105565))))) (node (node (node (node (lf 548883) (lf 3260675) (lf 7305703369191469744150) (lf 548883)) (node (lf 85837127663781805736230924) (lf 1035945568885194763) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 34638576050203) (lf 1080989262411497512) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441764505) (lf 1130507969201946632) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 1663115) (lf 3408193) (lf 7231916398394055458848) (lf 1663115)) (node (lf 15235113123) (lf 9150404799263056248856) (lf 15235113123) (lf 15235113123)) (node (lf 11953940565910645915652) (lf 8633895980591412068404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8302034753247350751392) (lf 1130494776672829472) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 14027202705) (lf 3359091) (lf 8781587024572645507120) (lf 14027202705)) (node (lf 129204361715875) (lf 98966515908636) (lf 129204361715875) (lf 129204361715875)) (node (lf 1053955576194228362) (lf 9150593966940080570422) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 9224444022773874507946) (lf 1130525565549002822) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 7895918115861830975622) (lf 117656804573224) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 131953275027600) (lf 837768490630152232) (lf 131953275027600) (lf 131953275027600)) (node (lf 132506252353681) (lf 8855473099850629562452) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056403) (lf 6493974566855176880140) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597603) (lf 3326221) (lf 8781532967083465801750) (lf 1597603)) (node (lf 6375612447) (lf 1117018060974129252) (lf 6375612447) (lf 6375612447)) (node (lf 4094074925) (lf 8633886968994110799916) (lf 4094074925) (lf 4094074925)) (node (lf 16711884953) (lf 855760902866583564) (lf 16711884953) (lf 16711884953))) (node (node (lf 7527046286980976582794) (lf 3244363) (lf 7674737335355692335136) (lf 7527046286980976582794)) (node (lf 1026919682631049378) (lf 9150539907251877609496) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907840311429) (lf 8486457135990288580660) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442787) (lf 1130514568150859812) (lf 15772442787) (lf 15772442787))) (node (node (lf 12013756563) (lf 3506557) (lf 7969903274725300846660) (lf 12013756563)) (node (lf 11068316686594672459788) (lf 7896044218846057807900) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 121509793800333) (lf 131953878499386) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449960551) (lf 7674476113383164837896) (lf 7449960551) (lf 7449960551))) (node (node (lf 1677893641) (lf 11543830572) (lf 1677893641) (lf 1677893641)) (node (lf 3557187621) (lf 1026920777309929512) (lf 3557187621) (lf 3557187621)) (node (lf 102762974726248130400632852) (lf 8855464093750886432854) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147495) (lf 8191291194421656813580) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 10000375941) (lf 3162395) (lf 7010483408616565243930) (lf 10000375941)) (node (lf 14966841503) (lf 810731499300388888) (lf 14966841503) (lf 14966841503)) (node (lf 105015575691422) (lf 8265096202707324796972) (lf 105015575691422) (lf 105015575691422)) (node (lf 1826911) (lf 1130512368053829652) (lf 1826911) (lf 1826911))) (node (node (lf 1302673) (lf 3490135) (lf 8191147092427720228900) (lf 1302673)) (node (lf 819750800901554310) (lf 8855464059666025971736) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 127008023044291) (lf 8486511179185817124916) (lf 127008023044291) (lf 127008023044291)) (node (lf 13208400242012121219110) (lf 1130511270018580522) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 117108525670547) (lf 954846692946640920) (lf 7969930299621600002122) (lf 117108525670547)) (node (lf 4228259887) (lf 8634031075386093895708) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 125358016593996) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 7969741112153366380552) (lf 1974385) (lf 1974385))) (node (node (lf 720660063086346376) (lf 12214951990) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307581975) (lf 1035940071326973992) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511432038939215151126) (lf 131956831289446) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1693419988264583256) (lf 7969786154746709934100) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 1122313) (lf 3408169) (lf 7674728324857902694426) (lf 1122313)) (node (lf 1008894837821505688) (lf 8412490000317058220056) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 6644392003) (lf 136350985551916) (lf 6644392003) (lf 6644392003)) (node (lf 53332690018337) (lf 1130525562327777302) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 3288473613) (lf 3408231) (lf 7674737340853250474026) (lf 3288473613)) (node (lf 1400875) (lf 6715389547731715719196) (lf 1400875) (lf 1400875)) (node (lf 1777873) (lf 7896125297933001785398) (lf 1777873) (lf 1777873)) (node (lf 2040037) (lf 1130534360165761072) (lf 2040037) (lf 2040037))) (node (node (lf 1237015) (lf 10470121500) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 9150620974244193681436) (lf 16040452263) (lf 16040452263)) (node (lf 12396644407632502292496) (lf 8855401042256591503444) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974965) (lf 6272559594774731063308) (lf 974965) (lf 974965))) (node (node (lf 102814874558611) (lf 1080976070084001868) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120623157) (lf 1053959967663112232) (lf 8120623157) (lf 8120623157)) (node (lf 9076798001593970114710) (lf 9150666053121420951658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986733119) (lf 6272613643467817746454) (lf 7986733119) (lf 7986733119))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 8191147084731138834454) (lf 1138821)) (node (lf 121506572230805) (lf 1117010364661170262) (lf 121506572230805) (lf 121506572230805)) (node (lf 105015911211163) (lf 1117019159478976552) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885015) (lf 1130522262853320712) (lf 16711885015) (lf 16711885015))) (node (node (lf 81000833945388945089052676) (lf 3178821) (lf 8191147090228696973344) (lf 81000833945388945089052676)) (node (lf 29140078370853) (lf 7822338305145354944536) (lf 29140078370853) (lf 29140078370853)) (node (lf 15369543875) (lf 8855274923874838855732) (lf 15369543875) (lf 15369543875)) (node (lf 9445746396616225063072) (lf 1130512368859136032) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1812111379) (lf 3408249) (lf 8781532989073698357310) (lf 1812111379)) (node (lf 8633859947400709554314) (lf 8633886960198017777692) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921925) (lf 9150639002936354357302) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726061) (lf 1130525565817438282) (lf 15906726061) (lf 15906726061))) (node (node (lf 18143619768341) (lf 123154631229480) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 12080021544) (lf 3959873587) (lf 3959873587)) (node (lf 5704933395) (lf 9150666041026793046100) (lf 5704933395) (lf 5704933395)) (node (lf 1728691) (lf 7969714092754625363980) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1409359877) (lf 3260687) (lf 8781541974282720559126) (lf 1409359877)) (node (lf 4228112407) (lf 1080992562758418538) (lf 4228112407) (lf 4228112407)) (node (lf 516155) (lf 7896026213243641315372) (lf 516155) (lf 516155)) (node (lf 6510321741) (lf 1130517865075179532) (lf 6510321741) (lf 6510321741))) (node (node (lf 385041) (lf 3178833) (lf 7969903254934091546656) (lf 385041)) (node (lf 1026919682631049348) (lf 8855401009271242670104) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 56630687883331) (lf 117659824472116) (lf 56630687883331) (lf 56630687883331)) (node (lf 1603345245797105700) (lf 1130496976098770982) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 29139004497941) (lf 3408255) (lf 8191327254005001420868) (lf 29139004497941)) (node (lf 130303739125925) (lf 9150422815860589019164) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 8855473085556978401338) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449927759) (lf 7969660047360073564168) (lf 7449927759) (lf 7449927759))) (node (node (lf 48930482233353) (lf 837768496066019380) (lf 48930482233353) (lf 48930482233353)) (node (lf 93091568025196665124454420) (lf 1116992771199516712) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002018649834406084) (lf 8855491115348650704982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974935) (lf 5903633724897170210836) (lf 974935) (lf 974935)))) (node (node (node (lf 13221666949) (lf 3391773) (lf 8191075029336124031002) (lf 13221666949)) (node (lf 53328528777241) (lf 10200875032) (lf 53328528777241) (lf 53328528777241)) (node (lf 516129) (lf 9150539918246993887276) (lf 516129) (lf 516129)) (node (lf 123710025162911) (lf 1130534358286712852) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1433739) (lf 3375457) (lf 7969786164642314584102) (lf 1433739)) (node (lf 8486322024707295297670) (lf 9150638986443679940632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630405) (lf 8486529193584326639668) (lf 1630405) (lf 1630405)) (node (lf 16577781927) (lf 1130522265135022122) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108525703317) (lf 1008889888743620632) (lf 8781623067663315697738) (lf 117108525703317)) (node (lf 7449468971) (lf 8855401011470265925660) (lf 7449468971) (lf 7449468971)) (node (lf 14966989007) (lf 136353133035596) (lf 14966989007) (lf 14966989007)) (node (lf 1657386792661942320) (lf 7305703361494888349704) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 972865490711134344) (lf 1116992772206690358) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 100617327796375) (lf 963886874261880872) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441649815) (lf 136355548954736) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 7969930269934786052116) (lf 2056379) (lf 2056379)))) (node (node (node (lf 9740061023700435124228) (lf 3326251) (lf 7969885237237047148570) (lf 9740061023700435124228)) (node (lf 1335331) (lf 6715425574329711493144) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 8855446056262632734764) (lf 15235326147) (lf 15235326147)) (node (lf 53332555735073) (lf 1130494776270176282) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5435957257) (lf 3391851) (lf 8781623050071129653290) (lf 5435957257)) (node (lf 58827831894059) (lf 7895981168451274506268) (lf 58827831894059) (lf 58827831894059)) (node (lf 972891882010476680) (lf 8634031089679745056822) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 61030076604459) (lf 1130517868430622782) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 84023517546404981246148614) (lf 1116978478555529244) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3288703017) (lf 819749693805658152) (lf 3288703017) (lf 3288703017)) (node (lf 14027448525) (lf 126458065109076) (lf 14027448525) (lf 14027448525)) (node (lf 811059) (lf 7305586270103599759372) (lf 811059) (lf 811059))) (node (node (lf 837756402579759242) (lf 14228217940) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8120623145) (lf 15301640232) (lf 8120623145) (lf 8120623145)) (node (lf 48934106603545) (lf 138001460928574) (lf 48934106603545) (lf 48934106603545)) (node (lf 210014640521278) (lf 7674566193072293806102) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 7674701301061115166742) (lf 1204359)) (node (lf 990879889489084564) (lf 15436177510) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1126002723126591642) (lf 6715425585324827770924) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 136904298930389) (lf 1130485979237498892) (lf 136904298930389) (lf 136904298930389))) (node (node (lf 112711552868493) (lf 3162439) (lf 7969849211738563002400) (lf 112711552868493)) (node (lf 99517413499043) (lf 9150503878454858579992) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295867589) (lf 8412634130898297126964) (lf 14295867589) (lf 14295867589)) (node (lf 7181492323) (lf 1130525562998865952) (lf 7181492323) (lf 7181492323))) (node (node (lf 5570256915) (lf 3506553) (lf 8191291221909447508030) (lf 5570256915)) (node (lf 1417261) (lf 7527091322972686172188) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 9150503897146556252218) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676941) (lf 1130534362313244752) (lf 15906676941) (lf 15906676941))) (node (node (lf 18143619768329) (lf 126450682626059) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170899) (lf 1080962874132037672) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 128657222615126) (lf 14430134467) (lf 14430134467)) (node (lf 958549) (lf 7453250294686092181516) (lf 958549) (lf 958549)))) (node (node (node (lf 2483134469) (lf 3195157) (lf 8191291199919214952470) (lf 2483134469)) (node (lf 10805829783) (lf 702645107438092312) (lf 10805829783) (lf 10805829783)) (node (lf 4228341807) (lf 9150404810258172526636) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 1130488178797658132) (lf 6241755165) (lf 6241755165))) (node (node (lf 647179) (lf 3293521) (lf 8781587015776552484896) (lf 647179)) (node (lf 88858040197222780681601030) (lf 128653061865496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12027736550504854511622) (lf 8855401024664405458996) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906676901) (lf 1130512369261789222) (lf 15906676901) (lf 15906676901))) (node (node (lf 46732801122309) (lf 3539327) (lf 8191264204709729747014) (lf 46732801122309)) (node (lf 792728653582860428) (lf 8486421093999130017820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 8265096220299510841420) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090799) (lf 7969669054559328321544) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 119307280507029) (lf 1008905281637974068) (lf 119307280507029) (lf 119307280507029)) (node (lf 1098977826827436180) (lf 1035930175722176552) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834291348) (lf 126458870415456) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16712130791) (lf 8191029990041315360788) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 73735) (lf 3211553) (lf 7969759136447480545306) (lf 73735)) (node (lf 123705863954589) (lf 1080947480969150488) (lf 123705863954589) (lf 123705863954589)) (node (lf 401441) (lf 8486466138791496826924) (lf 401441) (lf 401441)) (node (lf 123160269275294) (lf 1130494776001740822) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 1695879) (lf 3514795) (lf 8191246172719034187814) (lf 1695879)) (node (lf 3288670247) (lf 837755296490520604) (lf 3288670247) (lf 3288670247)) (node (lf 14027382921) (lf 9150620987438333214772) (lf 14027382921) (lf 14027382921)) (node (lf 16175128805) (lf 1130511270421233712) (lf 16175128805) (lf 16175128805))) (node (node (lf 99516339626117) (lf 1116976279800709144) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702699) (lf 128653330300956) (lf 11879702699) (lf 11879702699)) (node (lf 16040714443) (lf 8634112166567665778764) (lf 16040714443) (lf 16040714443)) (node (lf 16175194321) (lf 8781442887394336833544) (lf 16175194321) (lf 16175194321))) (node (node (lf 32437539397651) (lf 1035930177937129530) (lf 32437539397651) (lf 32437539397651)) (node (lf 855784546461073558) (lf 1035944469373550632) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 118211661586583) (lf 8634112177562782056544) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056429) (lf 8781623037976501747732) (lf 2056429) (lf 2056429)))) (node (node (node (lf 684626317392527492) (lf 3522861) (lf 7969903251635556663322) (lf 684626317392527492)) (node (lf 11208532131) (lf 98966247473176) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 8855473077860397006892) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738332016672) (lf 1130511268944838682) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 9731940489) (lf 3162479) (lf 7969876242132420296752) (lf 9731940489)) (node (lf 90068884532267569981440010) (lf 8486276978811053899804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 9150548930943806783542) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1630363545428901930) (lf 1130512371275055172) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 118207768879251) (lf 98965375057960) (lf 118207768879251) (lf 118207768879251)) (node (lf 7583703057) (lf 963864884028997672) (lf 7583703057) (lf 7583703057)) (node (lf 15101206733) (lf 8412724220483030745172) (lf 15101206733) (lf 15101206733)) (node (lf 2007267) (lf 6125012663782550487052) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 1080980468130512980) (lf 18143888236565) (lf 18143888236565)) (node (lf 991285) (lf 16643981352) (lf 991285) (lf 991285)) (node (lf 66526963769429) (lf 1130480481410842632) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248952545) (lf 7010510428015306260502) (lf 17248952545) (lf 17248952545)))))))
set_option maxRecDepth 524288 in
private def p42929 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x497e08c925d8192496e4199259901221440f15257848e487292ac121031948460b982bf10922be64808868936305cc03989ad90860be6490881c817726c43eb844d01760db41b18ec905be3bba05dc0bb01823b6c04287dd0fae1f543c2877d135a31ac62082f905ee26c4224844d07860344072836d06c63b2477782bf10ce203441a8af908be3a8492a8c59030a29ac1398407242231ba92ac9ad0b82198c79192390ca20324632837f01fa31b42c58f1e95f326c43eb9254936326c44d680bb01823b6c3ea878f0f0a033c127824b048e09047918e711d16046457c8f19238e3c442f785cb18b14956226836d2427484c2245253926a243a060c7d70faa0234060525181f63c7a927c5250a1d48660898119243146ae04791aaa48f204c435524383f600b428988f781ca1132420c44d102f0db41f24487926e0ade49488f6855f21ac064881310710a5622f8eee828b1f5c92140c186d20c6205dd247249a3a8405d8e8b046239c40348227102e319c0a280c1037606341ec8ec905b60b8c75a8e1b00aa4882060c7910efa03041de819d855e006c15b40c18f221df40604145846239c43c8877d003200ac09082b101833ad41df829b184d02ee9268ea1044e030405d80b5102e319c3eb808b03ee07ec10881fd0426006401581130252395c71d8e71007a0254413882b100a20344018841248e0ac475a829b052a05040a28013033a06642438f211c3613ac7835247844e1f5c923844ca49b089c3eb822904563a2c738924b8116490a924c27d057d491e11380c301821f5c06b80e506da0da49228ec91db63c8c13e86630cbe170422483c3057e21a44088849248e3a2c0fd81130252048c7388e57045605dc750819d0d0a3c82923c7dd0f0a1df41188e710baa06143e98a6b080e31ba40bc7d7102e1122922c7d7047208d47388e8b248704a40fd52418192220491fc92110612be67458ea1247a48e404187e10fae1f546358c4105ee2be40f18221043e214442a804f015a20244088515106622c427e80c908ce03ec783852b1e3d48f60fe81ff0402395c71d923b809e02a291cc7d50a9a152491bcf11238e3c6291ac7d701b6037422852338fae48c606780d108a148be035836d245b09fc16748178dde205a40dc06b06da09fc16848178faa10cc40d8817190948ae49d89098eaa206640c89089037206c2f88433242948a6068844ca42b1eb43fa9171a2e21f3a40dd2151035489e00e802f0559486690e8e8a90371bbc63748178dda1b8c6438c81171a1ed434f87f5126624e440d8817120623c43aa82df0d9d485679092152432487c91285f5080a2dfa912c40516f9487e3f0878f0efa487a90cc1852431488e2bf918b09ee4886083807ea4333c843f0878f0efa486490fc4a50b6d48763eb921b811607ea90ccc4d0c0629aa90ad2152425485e2b08662a42b0f641b68e7100d63c843ef878f0f1a1e143be86e305a209fc3618eb509ae13b42f58f111c36171c1748b7ea4271e443c283e4a423184c3e9444b8fae112622580e10891483e3eb87d506e21d34906c0e30899482e3d3849f0c8e16da145c7a70c1a1f4a144c28905161e62904c63904ae19f2903c18507c948163d687f6a4070554900c7a92401236e46d88172405232e465881b122a1f3a901c9190f9d48061cc83bca3ff1f0c8f34c2b87f630aa8fec9331036249649287da918f231c40b892b92561f6a8fdc37d0ea947e68d78030a3ef096c2fd867ca3eb014415851f18f46166430691f0a3e71ee43fb51ef82aa47ba8f8c1630b7147be3d1839b077947b61318157043d47ae3d385990c1e19240ab85b8a3d31e9c1cd815d0779479e3d187d2a3cb246c46351e3821a0e1a8f0c9351195477e3eb841b083a0e9c18b4885923622128eec4330ff1476e015802d0d6147661b48314a3af0d9c18b51d58c8e1c7c2558530a3a71fcc3a991d1926624d448151cf8cf6246448d88daa39b0a0c140841ea397106c20f808d05020da418b51c980ce042403f45ed88f217b28e3c08f0ab611e428951c5837604840b351c3870221944908880883f1f5c20f51c1819e034c32f51bf8ac209342f1865aa37b22948ddc901109146e61cd83baa36f090c32f51b581b2037c01851b38f3a1aec8d8c7db11ca246c49551af85060a143cc51ad811e1f5470c91ab8aba144a8d4c107047e070413551a7824e168a8d2c6430a6d468e3c387930bd13f4e2ab91a29f7f3f747df85c71fa5468e121865aa34300b423a847702da0ee43cc519f837646760908168a337190c29d4275819a036c138426f84ea033c1375199871e465e0708270a32b227c8c9c921116d46460a4829f006117b6047855b0a15179e2f687890bcd462e3ee87e10d2d197604784732315196632e80e30cb1463e1218687231b155c32f518b8a46154c28551898b3e16843cb87810776461e15582a30061461632587eaa30724d44925181922e238e49488e2a2ff0cac8bec7db10fa242c496517b8f1e1e0439191798c861faa8bbc7970f12091412383e2a2eb049c098821ea2e715ec2c680e6a2e324548b7c935126545b609881f4a2d745ac6c285f51b5145ae2fc85ff1add45a62158c54960710ac58151678b361674018516586f61d628b1c421082545861fa8405175a17e45d44bb587ea10145da515f86f60caa3e7c79b0f9d) (q (ReplayFast.packedGroup 6 0xd44041811900c2154407c80c9106a203442388410891001e3ef836d01120a541a080bb0faa006c015802f24ae112c92c80cf01c6089c1278241015a02a4289851503fa001c125884e800f00ac92b808506ae483400382e51cf63bac77181190aa21bdc28082f303c536963ea8da4800f3a9c73a8e8d1d663abc08c80f9000d493617282e91c1948363ef836d052a0d043eb920d08a20f6473182e51cb9483601787d501c6092c2898e631cba39a41908da58dee31aa427c84f1cc1112e00d87df06da022414a834101761f5c22583d905962ef49268da51cc249c40568515241a4992938c7d7019e1132932c089005e1f54289802b24ae0db414a8e790462006c03580a901ce07f41278241109d493600d80890fbe1f743ea8c130e5a30643b6810524c936963eb82f50e5e2efa5dec7d517121cbc5c3484f9d223b2c73c8ed91da603e41a880830232001e2a88006852b1f5c3ea8da481771f7c3eb87d50176213c044829524220db45de83411b4b0a1c18e4bbd8fae112405d884f052a3ad41998edb04f648441e183d91ce2018493b8ea1249a06849388173108a2024403808501122ef478f8da524fa011401c8f0709ce386a93ec7d50026118c2888f1908ce11a478384d31e21369613d80850a5614947838f19008a119c0094bbd878648441ec8e7100c249dc750924d034249c40b98847101a20d46d280bb109e0ccc76d808506da1f843ee87d70faa15a407d844d049e3c8c34992390ce2032460282f7177949ee36284c0a4f3091c22652718226046492b8e8a9b4b1e443be829524220eec93b8ea11d6a1f7c3c7878d0f0a0ba470d84f309da138c27a8f1f23161b0c7888f210cf2112c1ec8e710bd6171c65c829b1b49484614a8eb51d920b6c14a80bb0fbe1f5c9088227249a3a8493b834124df0da42265211a4223bbc3eb92750496484a908c2951d6a3b2413c884f011222c405d87df0fae1f543c8878f0f0a0dcc1a6834106d20c74010802b24ae3a2c041926f24d603e407e80f51d423c7c70d8241231e13c422880e707ca155490885e5031d49be3eb83690faa213c044831d004222c429e923901ce093c791526b869a018c3eb80c9106a2034224886707860afa90cc3c3089121061e181a102e50a56420824105290be617c8864a423018c0ca81c11ce248641e4823124210a5614a8ea0a4b31f5c9334841909e02ec19c8eef24b2386c175926b032a213c14a8ea124da3a2c22583c324b2386c02f80bb06723bbc19a8edb06962104402884310ca492476483d91ce2486492ec23102e52106935844b109e02ec19c8eef24b2386c07a82951d421f5c3c88785103a4974420526b88960f0c42780bb06723bbc92c8e1b00be0a5475083351db60d2c45887d7089a0db476482e124922194402926aa4db084c931526b85d603d402f881d04d6086472b8037035e01ca92ec05f032a06ec03980371cad49663eb8449109e014414a8ea124b2019c45887910f0a0f9492dc1c100fd4966427805100ce22c43c8877d06da09fc03f82d1038e0ef437182b2852b213c05d833905294916033807e909f213c06a925c909f38ec05d922324ee3a84076836301021f7c4278edb068a491492e80db049e092c1238f231ce23a2c100925b032a067c0cb9258a4b704640309239249a496c06483531d920b3c1e18854a4bb02ec93a9222a4b3395c70d80552391491605d922306c649a471d80bb244649dc750802b24ae3a2c100884f1db61f7c1a2827f1d920d4c03180ed249a0204127824b1e4639c491c925ea453248c428484f9c7602ec91192771d4203b4926836301020c7c3eb87d506620c7475a802b007e495c7458201012a209c402884f089a092c738811903c5488e3ef87d70faa0d0c1a3808d06d206ca458c7d703cf033c91441b385020c7205dc0c11db602ec93592771dde0c9471d810101823b6c93592771dde02ec1928e3b01120c8475a80510152086472b82131d1606cc0fe81e6836706cc0d78f2109ea386a0f3c0bb01823b6c93592771dde0c9471d808906423ad402880a90432395c042811703ce39c4030823124de21560b992591089079e93880bb01823b6c93592771dde0c9471d808906423ad402880a9015a090491a81e69023248444f41e79dde0c9471d82191cae045c1a583211d6a014404287d503ce3c648e385270a4a3c4478f80650a822044791823524b920463ea91c70aba197c13286852445079e77783251c76086472b81170a2a0d2c04480850fbe1f743ea926d1e3e1db429f8007248a3c8c93c88b1102221540f382f506f6374a93cc0850fae140427e82f508d22a447888265237d001e0f1885110aa202440888331162032400384fca4db14548c7852b1e463c1c91c823524d949c6935927124ef090493ac7d724e70d8c22652719dde03f407a8f1f09e6386a937d26b04821f5c1e183c908a20db4764526b8176030476d80851d42493493580cf01aa093c12582471e4639c47459239247a046417880ed01e603ec71d8e1b1e3e011c05685150a4a14ac78c8f0724db119c0f184fd05e7215448088b085e3018404287d70faa496c06482f105e634b292dc11924b549ae750845f24d20d8c77752698fae1132933c36d089949962c080aca4c71f5c930c08b03ed48f691e8201011238ea91ac7910f0a01a403583e52469) (ReplayFast.packedGroup 6 0xd3475b532d800601da995c5650cbd4c8e0249322a60715342a49302a65303fc96553278246495a91dc0cf01aa48ea992d325264e38740ff8e20a64f08241008e3ea64b390473982051c454c8e03387d500fe034c990c74d0dce1d2298fce99045639a2979d2f31cb208a472d530b844e3a44114822b1cf205147305281a5021cde031883710d2032439b82c6a5df4c2c9778e28a63b03fc03f531b8faa3b4c8e38ed0a4d709f49355319811a0da43eb87d5063a09dc93553178faa143c2928515006a025a98ac27d0d960b1a989c06324920b143658ed0a623244c433530f9cc2391c705930d833205ca985c329064a3a92984c91310414bb603182e125d94c1e37b8ec0a60b1f542a5854f26073b048e38ebea6030184064928d02f54bfe2e085cb0cc63b1a97ec0fd0191222649a8888a5f71a2c13952f988e614ea97bc0e308a1344e1e48d128a4b1f5404791c70a1e38cc2928f0aa5eb03e407a8e04a5e708ac1188e72a5e317146cf52ef86423892976c03700e54bae3eb87910f0a09041f28450a5d33b043658f08a5cf248c4145241a4820e02972c3c324914b8e3ea8e771d061b2c8e38e80a3071de43ed9183121d4b868fe87f6a5bf1e6c8fe9204a5bb45bc47052db9e164b4c78e52538d6e1de492988e0a5b30414919c05101512036043923300c6092c9698ed90fae08d40648835101a112443383c3058948ce07e80f51daa137c7054809863e021c03187d7106620d4404880d10a222b443382c505820f0c0068011246611440f184fd01ae07f428a8093015e38a296bcdd525ab0ffc6635287a50e219a969c561252d470e7608e13255e03d48e152d1845208040648097259f20c44908826a59b014c05652cb8112011c05452c98fae1f543958d34a58f1f8402380490445201601a881300ee0b0440e8011100a227c25d524f8aa6493a962c54b0a9e3c2263ec8a9102b032440a883a902721944358805102620744538c7ca58720d406452b7a56e3b52960c0c9106220d4402880d103a228c63ecc7d00ed4afe06484bb106a4af648988a2a5770cd418c52b980c6019475f52b586a24ad495bc7511b9d4ad67618f0b255e153c4358813114e12ec25f84690b823c4c959c55d0cc54ac613b831ca55f09f416052ad88d212ea955c46909814aa626e8ee0a49f02243ea924ea4271f5c90952a788d2172c26052a58d9612ea951c02b06394a8603187d70faa0afc92482771d964a7e1b4831ca53749b474952978bc6198a948c7d50a96153c944cee3238e3b826d2c6f708d2140a0a2c08b0289320e3ea8c7f0e5e320a14ad1c71e1d001e003922301820db405d87d71b4a38a49498294a50b211c0b9525f8226046492b8e78852b3b2c077808106a20db43eb8e91089211341ec8227049e091c7308ed9052a39e26d2c0bb000e488c1b6806b0fae02141ab925f252e112422683c307b2033c113824f048e4a6c948855101de0c94944806106ae02140648835101a211c94281731b4a04647445285832a066c0d08e4124e24a126d2c0610faa05cc0bc81190b96369494ece81238e3a0a94dce231c3e38e471080f900c206842a8929982324a0a94bc36d0fae4a4a94ac073000205ca92fc0bb000e0db43eb8e2d24be4a4e120844ca4e3012403f525f86ae02141b687d71d26112422680ed07b2089c12782471cc63bac73d82958aa2080492f4007800e0db405d87d724e24964113824f0496091c120844907860a52947d28d01914a160308e731c0a046407a81a525074a0c064527f9226211a14ad28501120a5413f806b05a249fc36c86e70f1e1e142f7928f25224a4c2e59288a527117c74b529188be3a7a947c7d517de1cac5f8528d908e4a1e4898834a50b022414a827f00a201ac168927f250a01fc27981950dc613d415981d302aa02ac28a92872517117c7395287a50e4a2622f8e5aa50f018408c81731086201445b845f1d3e3a7474d85510cda03f42b7528585d6117c7025283906e4a068dd8172a4ff31ec7498e7b1d96398c775835700c204640d0855102e6211c4068835019203cc07d8e0d09e63b9293ec5cb1b3d220e4098882a4cb0bac701524d846208d47374c7d800a12ea63dc083010a39e2003c36d0fae001c226444b9cf608c473142f39cf208c473042f18112086491d4007800e1f7c1b68089052a0d0403580bb0fc21e443c7878d0efa033c113824f0496091c12082f3010a0d5c932844b05a20eec926804700fe02b405481fd043e051c0188493098e1b0c24185250dce49f463d832105e23a4c07d8ee498f71f5463d829b185e1cac61842f18642398c775855105e131ee3ea8c7b0e5631f293ec2e51cf549967538e5d1cea3a3475980f90aa2497c04481fd03fe02a40278e42889702ec1b68089052a0bcc1ab80850482091c125824f044e033c3ef83410faa112c7498e7b1cc63bac2a8923f1c1a011c05680a903fa497c07d8ee50a4a3b8c37b8bfaa4bf018492f523f80c200e4079819f241b01cc427c0c9108348fc40e444b81760db4044829505e60904123824b049e089c07187df06820c8442087d708920f0c225484181121f5407c80fd1b4a3a6c9278e9888970d5c04287d508be39cc72d8e9f023201842a88da501923a6441a91c7101a3a5c42385cb02f50bce12082470496093c11387d71d9639e47308ed91d22))) (q (ReplayFast.packedGroup 6 0x91c15d83cf274e0b8416e8edd25f33aa49b58ecd01c6033c07080d50fc21f7c3ea838f270e1d843b58efd0dee3bd427dc50f25f2144a15dc23d048e051472d8e65057611649d142bb828a092473793a9048e39941ac823d1cb603cc0ed8739044e038c07080d500be1f543eb93ad019220c4490882726c6387c01a82bb15aa38f409181f903fa025c04a8515063e143c9a28e691cc2146c37b8e6b26ce39c215dc14526c6387c01a82491cde4ea41238e6506b208f472d80f3044e017c07093ad019220cc49188071062248440e882703b61ce406780d50fae01cc15d84fb03f207f404a93af863e0e1a27dc145047a396c07180d50faa00b408981230a26004c71e8e6909f6082404b5363828a092473793a9048e39941ac823d1cb603cc113805f01c24eb406488311242207499c8e3d006e06ac03982dd1cba4d8c91953ad810a020473093ab8666387a9d4c7d50a92153473491c71ccd4e9e11e824701c2035402f87d50fae0f3c99d8e9501e6067c039881d103e24844918831108620a49d280bd069a0d4c76e8ecd268a0ccc18e831f1c6200ac04a81fd03f14e96123823d1d2a067c07982491df6089c02f87d5274a392c08a81750b963bcc8e38ef5010e152406453a5848e08f474a80f304923bec11380e301aa017c3eb9339024638c40fc808103fa03242a485430a9a4c5c77a53a39dba0f3c7315363828a4d8c72e53a186a609f404287d5106e21a406482c70d8a1cc43a692391e454e7e3eb8363268d4e7608c8231010a103c1e781e1264649fc4294ea78ec21d1a0d9c7d50fae3a9c765808d03654e6e9cd8e8aa6d70a049b5539b881e3b6a44dc91311354e6644688a8a72f1d841c7433381121f543eb833306314e563ea853d260a3b249c9c36527231d843a4538fa59e032241fc0c90aea464c4184141907e050299ec0f301d63a3c99e8e26a71b3b2c2078edca71702346d3536b8faa1f5c046833106352b560cc8ad49d3b4dac74e537f80aa09fc156537b881e07829adc05f01d6025403a9309a61220aa991c11902e54c7620782faa51701ac91641f781161f843eb8361070e033c08181f724cb48740918224a4430d841c34e1d86be0c726d3c7d50fae4dea416c839105a03242a185490a9a4c5c74c4b7181161f5c0fb87e1243a048c1128091028a387471e8ad58356396a39cc1b9028a4d843c887850fae0f8c1f2824724cd06e69ad81b91cf6499439c8e731b4e06e473d937f1c7e1f843ee87df0faa019c024807f263a0344085822126463a14745876d0ea22b5412a8b708e73369c9bf8e3f0e72380c03380492441369e0dc8e7b26fe38fc9ad8da7038e49926d3c1b9251639ea39cd35b03720bac73d41b9a6fe38fc9b087910f0a06e40338049021201fc0e581bd0e720f8a0dcc1b91c0523fe4248901114a12fa455c913114612ea0dcc1b91156369c47f53858f221e141f04da788064d6a699c8c11527223441748ab80be4d841e187d50fae49dc1b18e73089a4e2c07982270496093c72c8e89033e01d440e8921108622ac0bc81730b9600240078e81238e3a0c2a4850291ff4dfc71f93610f221e1473e88ff037e0f8a47fc7d50fae2a4a0dcc1b90e733a1c3f087850fba1f543eb878f24ee0d8c739844d0496093c72c8e890bd21a446d341b99d0e4d843c887851cfa23fc1f0805f06c24e2c9c28739037201d247fce870fc21f743ea87d7021e04347428e730d2e19e421b8d328e73208448988bb103a248447f836100d64dfc71f87df071e0e1c3a7876b0ec23a14745835d0a8a15d439c87f10cca19e43628e891ce60b44121827f050e09c410c8344a70b03a407b9385071d4e2e01a80391c424e2673a938782060ce41c353858ed63a129bfd35b07f64dfa919c08902060ce49195383a4ee39ea9bfc1350f221df41de937ea70318ac30c8658a6ff1f546634815902a2302549c43715254df603387e104464b1c98e537b850e0d9c18e53799cde4dde3f88e70a6eb0d8416753738fb6245c4948926a6e31e143c785ef038617929b7c0c91083210403a536d8032011c11281f8a6d74dac72d81b71c014dae0d381a31c093a767368e9d033e385a6d3c5c50cde369a938c0cf01b649c29b4c46909714d9e3b18748a6cb1c9c36e522d86c248b29b1c7e101c2033c11e8387067208929b0d35b0faa0fc46834919923624629afce7d028a39929aec8cf11be24f2462c92911894d6e3ea8bfaa6af4d5c74a53598a263bd29abc45f1db94d5618e8ecc99d31f543eb843719d14d4e03187d50fae492415f92b11cf133a621d8ce8a6a34cfc73e534f8fba1f7c2c2876ca69b10ec924534b8f6e19443fb53499dea152c77e534581161f543eb9344a68f091c228534586360c6401580e124394d0e13b831aa68300ec03b533f88aa39ea99ec23d24d905161228144a673022c3eb9338a677022c3eb8035006e38c47259339824608540fc533786e21132909c10105e138760cf81991c8249b470e4c838ebe1d22499c9351266481241fc83f1246207a5dec7d5242602ec6418b89177a1cac3738b8aa66b39e437b8e8299070dcc909800701761e343c287dd0fbe0b7c1758e0909e61db476184e30ea21b74641525b820e496a909c7d706e211341b887d501c6092c3a686d524254cce3c887850fae0f94125844ca6631564073532f8696) (q (ReplayFast.packedGroup 6 0x9e44d8882506b62354745886b05851cc611387370db6067c079805f01064c8c42188491242240440e883710d21cc47168d27006a0b740394737833e03cc170834d13611cc602f819f044e4c8c424890110d2210c490881d104e1b6c07980e301c21f543988737136201cc1ad800300722154161c2c31c831b143a6473781e6033c070805f05ba0e1c1c7831f1c821cdc1ad876110a9390604180e101aa1f543eb827700060c7471488758402025239bc083044e21a407180e10faa0b1c362874d0e6e215676d936b1d691cc602f819f044e4c8c424890110ea21a441b808301e6038c06780e10faa09f41a980c9058e1b141c3874d063e0bf417d93a10e62103c1278efc8db7067c0798227019e038402f86db01064c8c42188491242240440e883710d221d442a82e105ba349c1998387071e4e1c18f8ea504fa0d4c3b082fd01920b1c3988eb49a4f089c07180e10faa06cc13e835301920b1c94886c50e9a3bba0fbc253017e1f8411081f70db6020c3f08253017e088402f819f044e1b6c99188471226214c08c81fd03c52b560708333270e3acc752824f273a3aa242ac19f01e6089c07180e100be1f544d88073069a0d4c1ad8003007206cc16183330d8a1d3476d46db833e03cc05f822701c21b6c4d8834d06a639ec1998e788db702fc07082e105ba4e2473d42bb80be01d20fbc0bf03fa067c113805f1cee020c08c8854817f1e443c28145048e0aec05f81f707d24ecc75d41f7a77a08f4124814501c6038406a87d527164f3c50481f70a9215442a1854d24721d343a486db1e164f147844a098fc21e143ee87d50f1e021404080871d2238a4769931b238e493c2e585ef0d263b543388a0883ef4f3c9c580bf277a08f41248247028a089c02f81f71d9a3a44079819f1a4e032441a8ad5122600049424d27a7163a4407180e10fc21e143ee87d50fae1e3c1ae834f1db63b2c3a687490ec61b6c3498ed50bde3b4433885cb087e349a56ad3bd047a4e2c748819f01e6091c76693cf017e089c06780e101aa017c3eb8831106a24844898827108e05cc089845903f23b2c0fe83871c820c7c04a41f7a77a069456a80bf277a091c113805f03ee000499d817306aa4a3a0fbcad5279e02fc9de8247044e038c07080db01aa017c3ea87d703ee07e4015802d0226144c0b98849120220dc45280c906aa0d5c1688ef51dfa1b1436d92a71de52b5611e806f01e64bd407593c91d2507de11e806f03ee2b5412381f727a207f49e780bf277a08f4113805f019220c441a8e411242244c9ad885d108e0c940bc93391d254f461aa834b1db907de0fe93cf277a076c39c823d0492091c0a2822701c6038402f87e10f0a1f743ea87d70f1e07dc9e48e4101920d541ab82f71d2a3bf43a687490ec61b6c3498ef70bde3bcc33885cb1a4d390605f93bd047a089c02f8831106a2484489885d108e05cc0bc81151c824ce6328825c9c83388c99c8e40a793076c39c823d01c603843ea80f301ee3a6c711924f27923a620fbc1fd047a4d6c18f81f6a79f08f412482471df64efe22b8e9e817f4ef41248247017e0f1c77d53a581c603843ea85470a963c3c791933d8db61d3221cc6f71e2d02fe15d823d048e089c07180e101aa017c3ea87d7017e4cf475d8e8f26064e949df8eb7268a0c7418f802b005e07e428981fd1d82021c21c89231052025471383332797116475c4439906610e406453bf85764e9498193bd047a3a3c0cf82471d764cf4113805f010a0d549b753a5806a00dc71393391c894c0e3ea9302817f4ef411e80e301c203543ea87d727164e9405f85490aa2150c2a6923926361d343a486db1e123a5c78585130a4a067c3b1802d006a3b840fc832503fa4d6a9d2d38b277a091c9df889f1146229449089131202209c41a884927963b349d2835725f23bf29e6c35d1db54f2e1e393bca7931bdc9b38ea0a78f0f1c77a53c58b02143a9dfc3c3277a091c02f93bf078e49ee07180e101b603543ea8ef5238e144c779802f08c6172c93d82d6a77f4e2c9de81db0e72091c9df86f727870f1c76653bf87864efc9de53c1878e3bf29dfc0e101b6017c16a86c5254e4be436c8f10a77b05141238e65047a4eee22b8e5aa75b1b1416853a78ce215d29bbc74f071d4be607180e10faa20b636a874c857708f41248247028a089c07180e100be1f5415d882d1cb6399473780f306b24ea497c93ad019220d44898867274e0b7472e936b1cc209f416386c50e9a4dda9d3c0e101aa1f543eb9249057e4ac473052f9828a091c4168e65047a396c22c8e62905b08f403792f9105a2b5607992f51d2520b697c82bb028a091c3c8878505720fa441682e127663b72416c2bb047a09240a2822701c6035402f87d7274e0d644d88ad5033e390474f93390246388c0fc808103fa4a5443588d510594a5607080d50faa1f5c92482bf25623a424d8c05f104a235443582bf001a000c4d8482580be20944259294a773154491c5287a50e0b1297cd2f927724e9e15d8247047a092411380d500be1f5c99d8e951df603cc0cf8073103a20844908913108621840b98179022619449d352f983b61ce412382dd25f24ee615d8145048e1e443c282b9276f0fa49d953b58ec23a829d9c7d7086e33929d8ce99238e3a5a9d3c1f903fa09729b1ce9126d63a3215dc1db0e72) (ReplayFast.packedGroup 6 0x3543ea87d71d9a3b7418c831f0e5a0e02455c839049608fc05f88aa840720e4125823f0db602fc10188ab9cfa39cc22c8e7a8db715449ce80bf044e038c06a805f0faa1b6c39c8e77275231ec73c933501921bdc8e38513106a4b8c4558e80a75302fc11380e100be0ccc9b58e211cea020401a82dd2743032498bc8311242207403b46db907208fc12586db0fe23a5236dc551273a089c02f80830192080c4188921104e20e412587f10106038406a87d50fae3b3418c8333063e1b6c7184ebd8fe23b32101c551273a089c02f8083019220d448988a31066248c4568851106224844138839047e092c07180d50faa080c8e3850f0a26145423193a108e615a492793a91d7a4eac7198201262d3af60418ebd1c4e00ec1008096a757017c95253a980be4ea29d0c0d501c61f5441c824b047e1544113805f01060324419892310a222b4101851308c6471c41a891311464e849d4ce8f254a3a5a9d0c839047e1f5406a80e304961544113805f01060324419892310a222b4101850f0a2a20c449088b70fe23bdc338856e8407020c2a882270faa1f5c9ca87f11bee3bd437b8d2d0a06103420887ed04054e563ea87d7272a3a529cec839047e092c05f80e10faa1f5c07980f501d603dc7398e951d423a4c7118e9b0666493c74893959d324cbe2078df18dee34b241cd35503ee02fc11380e101aa017c3ea87d71cb2397c7378083265e4ea441c8e61063a00bc1408e5d05ba37c4738835b272a0abc07a80eb2756398a9cac0e301b61e143c786c50d96399c26884e189c217a26f8c1f7017e39649aa8e6f01aa038c3ea87d701c220e4730831d1cbe0a0472e82dd27524cbc041822700be1f843ee874d0e921b149ce82af06b20d347328e6325d61d8c72d8e6b0d2619c45fa42af855e0b0241cc1f726aa39bc9d48e5f265e02fc72c8083044e038c070805f0faa0d4c6f88e710e9a1d243629395058221ac46a883901924e7607a80f71cc61d8c735539585c24e247314df183ee397c1a993551cde4ea405f8e59010637c411380e100be1f543eb93951cd21bdc69687ed0fe210342088e6525d6396c07980c91066248c42888ad0a06080e007846d08de460c10181e2a72b4cbc07180d500be1f548e385131cce118c36584bb114e235443582e3058122ae23188aaa713038c070935b8faa4e429aac1f7049a093c732824327754cbe07080d50faa1f5c13b827d063a398294ac7d50a96153c9d8528f8dee3b32401c31d1d2107de0fb816f017e03849478af9100639f49758e7295f3090c1278e949007200c17180e102de07dc947932f10061e443c28af907d23a541e49294a67324a4488c9110ef14a5643481190106089c02f87d5252a0afc43588d51072212c991817b034e172c77c8ef3238e3bd42a480c901ee194477b868b1a014a5607180e101aa1f843ef87d50fae0d341a9835b1dba3b3477e831d06661d240178e310ec6144c77b85371dea146c5d24af98232200c0fb816f01c6038402f87e10fbe1f543eb92eb08920f0c57c8e99252a0d341a9835b1d263a4475083330e92388c3b18e9b0a6e146c5e4529580be046457c8e990a92020c0b7822700de4a5443588d51072212c064932302f603dc74e85cb1d36136c74b4af9844e038c07080d50faa1f5c8e385131d2e00bc2e5831d02f63a44424835315f24922997cefb25d63a7a947c80302de1e443c28433079e4eda693c1a526452b5621b8ba290eb09f4207885f863e0bea427c76b071d209674482431ce5200e0fb816f01c21e443c28e8f25d60fa475d873788764eca26ac05f05ba00e403942c38232020c27d81e083ef067c079816f017e089c06780d500be1f5c0fb83c308920b0c1e78e7d01061cdc43488251dee13540198035007200ec7188ea91de202ac919852727463bd4170834d0a7e213c03c44d5817e39f408c808304a605bc128819f01e6089c07180d500be1f843ee87d500ea207449088031086004c0ba84630b82144c32c8ef50d2e119c2348ef109aa3bca412c0bf1cfa0464041825302de09440cf80f3044e038c06a805f0faa209403a881d1242200c421801302ea118c2e085130cb23bd4332885e904b033c06a8033006a00ec71888251de1217e05f8e7d010603cc113805f00ea207441089211226200c430801304ba119c42f8ef090d3038406a87d50fae09dc13e935490bf033c06a81ff0402392c718804f104b14ac0554737833e03cc11381fd104a0974430891310421cda412c253017e1f5c1e18449079e39f408c816f04a2067c113805f0cca19642e081751086248440e87378fc2094c05f822103fa1f5c1e18449079e39f40b782510c9e067c079805f00ea01e401c82e115aa4e8a27dc85310a2244c491884710be05d412e83758b82199432c42c38fae07dc1e18449078e3aea0fbc19f01e602fc113805f03ee0b0c73b80832646210c42489211202209c40e883709f603241ba8ea30e6300e4174807286eb03cc06780d500be0dd40398033006a389c91980a91d720cd49974375817e39dc04180f3019e03841ba8eb924660e1c713831f0db700d443a44fba6063b1c1278ebb08b24e5475c42c3817e089c07180cf01c203543f087df0faa1b6c39b87311cf61ce41618e7526d60e3c3b587611d1613ec99a42c3833e03cc05f822701c6038402f87d505ba)))) (q (q (ReplayFast.packedGroup 6 0x4b14129823f0482090c57c8e650bde3b3477e85cb06ae367c37b927aa58b4b1412792f9258a02ec12584b503ee4e2c3c287d50f1e17bc9aa873586ae398476c85cb0e6a367a9aad2c5049623fc0fb81fd109e4f3c05f938b18f6089c02f80c9106220d44908913103a211c9aa82010e624fac2e58e3924663acc91fc2e9247d1cc602f8e1f036a48cc3988e5ca6ab089c02f8af91cb6172c9aa52c583fa213c9e792f911fe02fc0fb938b18f6089c02f8ecd1dfa3a541ab81ff040203247258e31106648cc91d89231d520c7c40388712589213e9e792f9017e07dc9c58c7b044e017c9e680c91066248c42893d5109e08fc121937998f64fd40f4811926f14fd69cd840f27a54fce1a28386a7cf4f4c76d53d5a79e4be40fb80e301c2036c06a87d527be4eb69d68512909f02fc0fb938b18f64f3c113805f25f24f3406488351226211c42793e71db64f5474853e7909e02fc0fb938b18f64f3c113805f25f24f340648833124621c4428840f27ce0782726c5150a1d213e05f81f7271631ec9e7822700be4be49e680c91066248c438885111fe033c07080db01aa07f4427932527e2103c9f281e9001a045c17d8e4d063e014c05453f19d2207fc723484f817e07dc9c58c7b279e089c02f92f9279a0324419892310e22144427840f03d24f9e00693e6909f07f442780bf03ee4e2c63d93cf044e017c97c93cd019220c449088b7103a23fc06780d51daa3a441008e292466013c0558ea50a2a00e42b7825700e94fbe0cc8074a7db06640ba485f84f6217a9f5c05f033e05d29f4c6e7071d4f9e17d831f27cd213e47f80cf01c2213a9f3c8ff019e03841c353e580be032441a8913114620cc491887108ca12ec36282d104ee4f8e9d782faa7c3006c16853df83ee4e2c05f93dd8e724cd474553db9c6a38ec9ecc6f70a054f5e3f88f18a7ab4f4c161c0bf03ee4e2c73c822700be0934730819f264610d416153d38fe23b629e6c35527994eb641a89131146118c017805f275a12ea9e7d2f9096a07dc9c580bf044e017c2a7854d0a8222ac7458edb01763c8c78f924f1dfa090c1268e3b081e3a8473882012753067c16152f9a5f207da41fc671107d4d560d2817495f32be477d82411d3d23fe0fb80bf044e038c070805f0faa4d5473d93a91dba0904125824f000e3a4c7318eeb0e9a4cf40cf81190d8a3b842a685cb11fe05d29e5c43123054cf63ea933ca793103c00781e8a7534d540fb92f91dde4ea49e2c4571d254ec608c83c702e54ea612193898fe23baa9aac1f725f24d52960c05f25814d5602f80bf03ee117c003938b040611549aa5359a38e3c5a9aad38b18f6089c57c8e951cfa37dc77e8ecd1df608fc9ce8e6501920464419892310a222b493d86f70a0611b40f1850103d211bc216863f0fda10448c1527b844e4e7406488351226228c3ea8ef524f6471c1e18ef32607172c98052c583ee4e2c76680bf18f6038c06a805f0faa00e413d801305fa118c37b9358a50b244c94248aba58a3c442a38f1890730c84766480390620322101d3d1069e3b320fbc839049608fc0fb8e8f1d764f2c41c823f03ee3a3c07980bf1cee020c455822700be4d547639303019220c449088b701c61f5407082030e921d3c3b193a71d8507de1018839047e4d540fb88031d3e4e2422c8eea900722ac07180e10faa080c3a686c5107208fc05f822701aa017c3eb93a9100639cc0798815253a0c7401782770a260abc0438e82a53b31ec73c827d055d20563ea85490a9a4a72401d3a91156038c07087d504061d343628749107208fc113805f0106205440193bd055e15242a693b0a77b03d407b8e930ec63a6a401c0e101aa1f543eb827704fa200a9ddc4591dc5205607981f704064e249dd845910294eee07180e10faa1d342a68459276b1b4c77053a981c61f5407082030e921c9c41c823f05c24ed49c480f30ebe20542a18ee4902b02fc10193b7010620e411f872701c61f540708749276a22ac113805f102a4ea29dbd3891cf54ed69da8e92a753038c3ea80e104061d243a793890ebe4e9c7725239881e34a20fbc8ab01c603843ea82030e9a1b1441c823f04964d540fb822700be4d7c74a88691df6020c079939d055e0b8491c539d8faa15242a68ef5254b471c77948ab840620e412588ab06b20d3491cd3891db922ae101883904963aec1a793891d71080e41c824b04061b6e36d835b06ba3aea36dcec906b23bf2101d39d107208fc1259355017e089c07080d500be1f543eb82031d923a2c7508efd1e4648e404180c91062248440e86db1db60c741408eb5036a135236dc0bf1d16020c113805f24720324419892310e22144067840f04fa0bec18f923d03c9080e9ce883904964d5405f87d504063b1c77d8e890db63b6420788ab0a96153c14ac2951e2d22ae36d8ed904fa02fc7448083044e038c06a805f0faa032441988351246244c43888a305fe1bdc78b91c70a263c3c23192a48db702fc7448083044e038c07080d500be1f543eb831d005e0a042898eb31e2e0b7401c854b2741080e9ce8839047e092c36d820311564ea474793cb1d754ea607093b727520b8416e81b2a76f092c11f80e101aa1f543eb827704f221a418e81b32757116474853a98aa2089c02f8083019220d4489886710622484440824b055e0afc1e1873701c2) (q (ReplayFast.packedGroup 6 0x9043ea87d709b634b434587f127f51a2e3eb84db01c2038c0fb819f01ea03dc398876303be08fc7388f1f243234942e286511e421a2c694521983ee077c11f80e101c6067c07a80f70e621d8c78f8f110486486226dd25f01c2038c0fb819f01ea03dc398876301d614940ef8243048208fc3c287d50f1e103c7328efd1dea1bdc26d85e925e23be226dc1df0482067c07b873124be103c77b84db1de5497e07080e303ee067c07a80f70e621d8c0ef8243048248de9c593f6a4331e143c784db0bd11d8e3ea8749267a3b843b18f0a8e63077c1218241047e067c07b80eb03ee4e2c3c287d50fae1e3c25a85ef25f24fdc39a840f1a5a349447f86f70e6213ea47fcf230b9639c239ac78f0f0a12d42f787d51df6399477e8ef71c62172c92787348e631cc43f8885f9c72493c78e47319c76493c78f44fba7ea3c62161cecb0ec63b520efc19f01ee03ac07981f7271601bc3ea8e911c463a6c9278e9903be3a8437b84fb1d2e0b0c1258e5b034a2afc26d81d689f7067c07980eb1c4603dc74d924f1d3207dc9c58e9103be3a8437b87850faa1e3c25a82c30866092c1278af91cb617bc93e42c3833e03cc0758e2301ee3a6c92781f727163a440ef93951d41077e0cf80f301c603843ea93bd0e91067e0fb80bf01c603843ea81df033e3a048e3933d27bd067e0ef88ff017e07dc9c58c7b044e038c070805f033e08fc1208243274a48dc06488331246214445684fb267a0b0c0f1885f27f10b0e3ea84fb238e4fdc161923f023207a4213840f082237dc77d8ef50dee4f64280846d08de18fc3f69182858739c41618efc89f7399c7688ef30587046420781e8833f077c05f81f7271631ec11380e301c2017c3ea87d70e62093c12693a525f2067c27d91c70586217c4288923106603249d49349081e34b49bd87331d41217e0f181e50232103c73242c381c2038c0fb81df049e4e9405f938b18f6089c02f9355058603220cfd2f90e62093412781df017e07dc9c58c7b044e038c02f87d50fae486442f925f238e4ea49a48119081e34b40f4873310a63a84489819f108e4f04991525f9e223a5c45585450402149242fd21925f2038407181f703be1cc412793a5049a23fc05f938b18f6089c067805f0faa032441888331242248c40e885110e222b491e885f238e48fc08c81e9081e3a5477a819f28064f6291fce651cd24f249ec485f9de6103c42f5219a5f2038407181f703be1cc412793a5049a4e2c9aa927a8e63077c05f81f7271631ec11380e301c2017c3eb92f90e624e9412580bb06ae3a44730925f033e48fc0f188531226211c90c523f83ee4e2c39892f901c2038c0ef93a501760d5c748824b1cc2067c47f822700be1f5c0fe82011c5248cc752803905d201cc40e892110864862398d2f903ee23fc0ef9237017e4e2c63d822700be1f5406488331246214445693fd049602ec39881e3001e04647338e61238e4f6473447318faa50048e388ff27fe02fc0fb938b18f6089c02f80c91066248c4568831124220743988e5b1d320694a0293d88e631f548e381fd017e07dc9c58c7b044e017c0648833124622b44188921103a23fc1008731033e50149ec8e35246648fc757540580be500e0028074a80307f40ef88ff017e07dc9c58c7b044e3a5c73382011c6648cc91f8eaca7ff07f405f81f7271631ec1138e911cc208047149233247e3a929fec833124622b4438885118f6089c3ea93fd03ca078c00793f7081e3bcc77e91c727b23bd29fec227019e03543ea81fd27ee48f49fe8ef31d2a471c0ff82011dea392c71886f7009e140428a80aaa7fb1f543eb840f10be34b48e384398fe210e291ecea11dfa48f4207831f03d2003417d53f7a7ce3b3241dc83b01914fd63f88f16a7ab3c443f88f0ea75339c42a58e68a6f7017c9d444fb849a093c0ef80bf03ee4e2c63d822700be3a5c733937b0232067c27d53cfa7163b4499e9354a74b4e941aa83571de64cf477e53a5a7163b34768933d27990b0e41a8913108e093c0fb938b1d9a0b0c748537b9cce3b44779811926f5202e489880aa6ab4c6c2a58edaa4774f349fa485f83fa3a5c0ff82011c9e38cc919923b10be3ab293dc0bf03ee4e2c63d822700be032441a8913108e3a44730819f27864c8a91bc0e301c21f5491b93b91e1e4e949ac52378faa1d2499e87631e1e150c785484f8faa48da0efc0bf03ee4e2c63d822700be4be49e781df1d1639e49ea83570191077e42792f903ee4e2c3ea87d727ee077c6969355049e3b3477e927b27f71bdc77a5355a7ee077c3ea87d71a5a4d5497c80bf04a202ec397872b1a561b9c69753f9823239829fbd355109e4be425a81f727161e143ea878f04a609041218af91d9a3bf493d8e650bde172c39acef50dee367a0efc1df26aa213c9e792f9017e07dc9c58c7b044e017c9fc80c927ee12d43c287d50f1e17bc128873501754fe69aa80bf03ee4e2c63d822700be20c441989211246207442881e30002046472d81b500e94fde12793f59d9a0d5c77e5219a4324c8a9aac84f279e4be405f81f7271631ec113805f04963b3477e8357019220cc49188ad24f64b166d28ef4a4f702fc0fb938b18f64f3c113805f109e4be477e8ecd06ae032407180e101b603543ea93ac83bf213c97c84b5017e07dc9c58c7b00be1e143ea878f03be) (ReplayFast.packedGroup 6 0x513e8c792771ded50662a784b5017e198c2e0805f2832118c234944d25d212faa26c7d52897023c2895449a46a039aa0cc54f2831465625f91950ae9306660a872f18314ad605f805f1dc63b0497482e12569511e41a8913114620c449088b700be11a495684b90d96170475c86590ea2509aa22c7d7259234daa0ad2b70106017ca0a8ee31d820b843a89240a56f0d441ad8eb89a3b3b2c75b86cb256d346e3f087df0122146c29b87d50fae34743978d1aa88700d4234851b012e20ac41489131246228c45c9422a883155c2b08f0aa87f01ac1b080e69a6b3c4c78f86f71a6950f6749918f1dc950eea1c918f1d220ccc71154399c6e0ccc76a542b9db60ccc71d4d35896a1e343c287d50fae34d4761534d8faa1514a15884e9e07023c3ea855d0a2611cc05f865f0a1e277c2bf835500be3b0c7728f0305c200ec03b881d124221949a65437811e1f5428984730046143c3ef83610e62039c081919aa67b0dbc99e53bb896a151c2a088ab1e26463c6418e9906ca4eeaa1ac7d5285550be05f942d0cc6170402f8f11285e174c08c8175034e3c82a19c36106e61f543b187490e9e15d2a18d2db1cd54ed602f86c5055e0b849da542f9e224b4c738485f8466020c42f542d8ac21594788542b86de20b2a14c2e12699509e3328574a84b155c2b28f1ea847017c25c83750add50869848098a83f023c3ea855d017e197c28784f9263615042bf8ed4a6ef4e2c02f84692832155c9bb8ed51d961d44a0ec57506ea12e2a0cc0bf00be50629bbc36108d24e2c02f80d30aae3b5425c85c10cb219949bb8574a83702fc02f8ebf25a6158472f8663023217042e98175034e3b12773c05f27463b9c73181a702f15056041805f019220d448988a3017e11a4a0a8eb9282e0394a0cc6630b8212e2a0bc08d1062248440e805f0faa1f5c18e82811d4600e41738076a82b11a4046805f019220d448988a3017e1f543eb86cb255a13042e0866301ca155c18e8ee504ee4bc2a09c7e10fba1584331865f01ce174c087810d0d2d504602f86cb05ba0abaa07c35d010608cc02f80c9106a244c45180bf1da63adca088ed125a61584a078e60a82302fc02f84690d96130495685c11daa155c331540f8cc604641e785c126014aee234808d017e017c3ea87d7097201dc2e080350072198c71d8eb501ca4aea9c9c8351226219c4188921103a3b6c0468da71d9210cc36d80bf00be1f543eb885506be0b7413c84d5063a0afc0ca802100560f0c1e7818d1ce13ace1198083017e017c3ea85650cbe19949c9938b06de4cf43a48ed1281a1d3c759889f1146248448988b7106a15d4064834f05854e4e05f85650cc608cc69c94092726503496985d326d23adc76b8ecb1cc2069c17083cf13615036a058f091da214fc0fb8f0aa817151c2a08ed303ee3c4aa04c34f06b23ae29c9c0bf1a721594119808300be1f5406488351226228c4338eb327263b44782836b1c814e4e2b286630b8208cc04192d326d23adc42f8e60a6d31f541b586d30e993c1602f87d50fae3afc7688ee1011a0dac18e82e104ee0b02759c0bf0aca198c2e0805f26d2077e76981f703bd34e62b289df8faa4e4a42fc119079e4c0217fc85f010608cc20782fe90bf03ac07b885e85ff3c8c1ab87d5238e3c3c2a7808f00be032441888351242244c413881d1146219c4ef82ff1dd63acc69c8f1d249e154ca008e389a731f743ef87d50fae15a43a8876d0e5e34e2759c05f019220d448988a31066248c43892c109760b9c00884651d660bec782827f0d82016418f82b085ff1f548e38f231e1e153c1ab805f019220c4490881d106a244c451886713be01ac419892310e222dc05f83610e623c74a0493a90d8a0b4413b872f05fd50261b0808f0faa118c28980d327f1277e79183571e1e153c05f805f0f1a1e143eb8ec70dba09f436582c713be12ec25f83c3079e00142e08e6f00ea06540c854079d8e3c8c3c687850faa1f5c7878d358dba1b2c69a433386be0ccaa02c0bf0fae49baa00c3252801500e2c180e6a80339349fa53ff8e6249dc74d4731811e1f5439853fd88e6040c29d47318aa6043c39885129dfb02ec77e53fb80be3b247778f0705c24d029fcc38f0dce01ac04787d505a200bc2888515071e1d3c2b853f5806a02629efc6cb05ba4b0293ec0f301ea49f474c53c188aa3b8a935c2e124d54ef61e28ec08b13023c2af87d50a26008c2c48748a55b14fc02f92aca753017c25d52cd863e4b320cfc05f0faa1f5c6d3831d1d8e0a041ac819f1d654e56362937b8ebe1d1298bc0f501d638b2191c32323054be60648831124222dc2b852f185c20aba93ed2771dc5320e2ac87d519051a2e3ea87d7011a0c74010868aa4f7116474c45898faa023c2c4850e8d171f7c3ea87d7011a0c6418e80e705021a2a92fc4b900ea48662e08195031d1cc601180e68b131624073468b820a0d1a26dc7d7011a1f541b5831d005e157c28941df80be1f543eb8ed31e2602346d3836b01ee077a0fbc5590faa0dac64141df863a3b0414083591d5e067e06482dd00724c5a05fc7d501c2038c05f819f01ea03ac07b81df1cf63884742924f26ce4f7a0efc19f01ee03ac07a81f701c603843ea87d703be090412187310a4a1d8c92f84db1df63c5c9978f2289b7497c0cf80eb01ee038c398852503be))) (q (ReplayFast.packedGroup 6 0x95c28d93d91c660ccc768487580be2a4a281c23303be020c02f85610aca157436d80c9106220cc41a89211246244c45b88ad1146140c75f8ec11d9211a49f894228a07020c119805f019220cc49188ad10e221444188921103a1e142b2878d0ac21b742ae80df10ea3c24281825709f921d6041823300be032441a8913114620cc49188511062248440e80bf0fae21d420781e91a56044c007800102321b2c25c8075243239c243ac0830466017c06488351226228c9c9940f0d964dac96092ad05ba3aba0efc08300be1f540ef887528fa3bfc77d8ebb1de608d403691c71dea522436d8efd019220cc49188ad26f25202a44c0bf0faa0d943a4874d29061b147668353291151f63ea85430a7e0a5277fc87503be277c36d93d51dfe51ea91cc10d01cd3bfe041823300be0324419892310a220c4490881d0466020c02f923928fa103c0f480011dfd51f63ea91c71066248c456808327261fc4a3e548b86be520aa44c2e3290f017c06488311242207403b8003055d520e3ea87d7011a0c641c2c38501cd21d60ef808300be1f5406c80e50a7a21d477d8df71de608d48e385631dea1b6c77e80c9106220cc4908923104e21444569481000a003c236846f03d2078c21394831d9a104437b8501290b1fb428c9182a9071f543eb8333063238c418f851b013152069ec84fd1d9a146c1998e30a6f31f548e38ef508ce135c77848758a7a077c041805f046621d436d80c927aa4de4a3d547d9e2e3b6427e83330a3638e29fac83312462144119808327264f249fa547b9d8e51d63f88ec8a6f31f548e38833124622b491c93f50fe208cc29e80e501b2020c9bc53f59066248c4568851046614f406980d90106213c9c984fd081e145428b851b03ca3c1c71d81fd00a602aa9bcc19f1e2e4f6476c52399062248440e805f000a3bfe171807690eb08cc29e80e501b2020c3ea87d70abe158c7848ebf06b2032441888331242248c413885110e222b428184fd000a4f247688333063238cc18f80988a070d6406980d90106145428b851b1dfe38cc19980531da221d405642578466020c02f8005279201dc76882dd26d63ab20efc08300be1e343c287d5096a15040ef89df0db61b7412b8efb1d763bf411a86cb0192373441888350e56248448988b7114615d43288a9284af077c4ef86db0a82020c0ed80bf00be1e443c287d50466032441988351246244c42888a31526170412b810d0a06023c2898023005a039c1af947526f1140e41a8913114620cc49188ad096a15040418503275248e497486cb09fa4fc69ec851b274f3adc1998e26a47315042818833124622b40418f231e32170c27e8f210a2e13a4783450388d213ea12bc05f0a8212d44ef88351226228c5498833124622b44288831124222dc40e82330f0a1e3436e87d51cba095c047850f0a26145423185710e5a4ea212bc5690fba1f843498541096a020c12b93a925d21b2c2818ec71d1e1ca49d34e5d8ad21f743f086930fae3c8c75093930ce248e212bc08300be00140078469096e01d40f18e9904ae36fa549c4b5097212fc2318469289a4ba478c41df8a8212d4041805f0f1a1e143ea81df1df63aec11a8a931dfa1b6c36e86cb0192373441888350e56248448988b7114615d432884be952703942a0808300be1f542af8ef508d22a4ca3c92ac952722844518923122622b441a84fd0192146c1a9826d9c620ccc76641df8a8212d42b48083017e017c11981df0db6159c0648831106620d449089231226207442888a304da170472e93f1152606540dd8075000a00dc9d48e570d9639129f8c0df017e4fc272ec0830466017c06488331246214407280d903b61f543eb937911fe067c9b5831d0b96397413b94111cbd09b641a8913114620cc49188511062248445b881d0466034c06c8541010602fc02f87d5097212fc2318005001e144403a81e903c614540ca840f03fa15bc9c9866504ae1b2c1368e8e83bf08cc07280df01b2150404180bf00be1f543eb947d03be1704a3d80c906aa0d647638eb70b96170c18e8e5f1d8a00ac0e1818e9527037c454c7910f0a0f840c841df8abe08cc07280d90a82020c02f87d50fae51fc064835506b2077c75b846906660c6425c8e27063e22a428d8a9327e951fe02f8833106a248c4898851114651cc25c547d8abe08cc2a085690106017c3f087dd0fbe1a4ca3d80c906aa0d640ef8ec71d6e3a3c19986710a6e389c28d8d4ca8f7157c07285410faa20cc41a8923122621444519473275251e63628ea6a8ef037c9f8c7910f0a4fc4a3ac3e103254fc611980e501b2020c3ea87d70056044c090831d03d2078c20793f0a8e708cc041800f08d207a420781dea8e304649f5546fa8c63bf2a36c6110bd551ae45b8574a8d315a43ee87df0eda1e343c287d51d7e3b8436e82e10ea23062a33cef325a6174c7328ef9023208c40d3946581924a340ba5463817e1f5c99b54618afe143aa2fc7d506921d243af8ec3069a3b92a2ec46308d25134789545b9dee463c74a54598faa4c82a28c54100be51441a4837106d63b3475d8edd04fa0b84a2b84b908c611a4a268ef4a8af1f5444f88a71242235445b886b0aea0b043a786c50e894bce0ed87d704524bcc74a945587b21142a29c6110d2d51462a087d50e921d343a791958d8a46529ffc36327fd) (q (ReplayFast.packedGroup 6 0x22b442881df2716020c05f805f05fe198c32f85c1286e12e49e4937685ff020c7918ed905fe369478b535b83be0d849ad535988de077c1b0938b00d6020c02f87d526b248ec0648833124622b472e8ecd1dfa369477a808f2759397623781df06c24e2c03581db017e1f5c72e810d01ce27743f8939a9cbb193c3f88e5ca7ab146c4f4535983be0d849ad846f83be0d8405f87d7089a11ba934c1df017e0d8493452c18faa506a410c7d71a521944692446f904211bc11993630ac23bca237c82103be4e2c9ac923b0106017c3ea87d7019220cc49188ad258237dc7668ef31dfa471c2b08ef51df611b637b94811a5a1404236846f08221034a4252c183be4e2c9ac923b0106017c06488210faa1f5c9fa87f12582103c69686f70e5e34ac36c8f0f0aba3c22960ced90ac23b42410d35903be0d849c58083017e017c3ea87d7258208cc97993631d9a3bf42ae8ef508d21bdca408d2d115e0774489944316be208471882191c9600dc0d78074a583077c9c593592476020c02f80c9258220cc49188ad27aa3bec77e855d1dea11a4a4053d583be4e2c9ac923b0106017c0648833124621c442892c101a60d849c9840f03d200349f15393a7163b642ae9377906a244c4518831124222dc9c5939326ee3b4a960d35901b2077c1b0806b0106017c0648831106a2484489881d11464f5477e942325821b14168827f1d5200e41748076a583017c06488351226228c4188921103a01ac96093a905d2118c00284651d5201d4778827f00b206bc01881211c95508e32784b50f0a1f543c785ef1cca172ca0dcd9f0e5e12fa9eac08300be0324419892310a220c4490881d0ad212d4327856701a603640ef836100d61f549e5840f27ca07940f487f11e0e07f40898001022e11cc03a8e570a22065402b849f02d14f2e3f89392a6cf13f431f800d023e04749e582faa6c708cc11a8efaa6b3077c753c3610faa1b5475342f78ad21f843ee82530ce21a4c17b52a58ca251fa17bc7d50fae34a46e082f7087e3b32943c8351226228c419892310a24ab49d494731de949d605f83630fae11441e1927700be0b8c15f924904f24d8a42ec7d706c61fb605f844c83bf02fc93a81de840f4a1c06441df817e1f540ef82071dee043c3f6853d1d5a4d2450d92a48fdb077c1038ef7021e020c05f805f0fda3beca2d855704523ab433186db143617040648ef3106a4b4c4898e65108e51c23f6c1df040e3bdc0878df7010602fc02f87d50fae08d442e8ead0db63bf40648833124621444568a1b1de601b48e38ef5143e039c1af8ecd0dee4f646968501001e11b42378411081a1fb40f1928f8c7e460a50fc7d5011a4a3c5114a1b9dfa3aec3c687850faa1f5c25a86cb0dba286c50f8dcd1a56039c395835f1b9e3b341c182f518d13ab63ea836526cd21760ef82071dee3aec041805f0aa615542ac8ef51de61b6c12bcefd08d21b2c95f420783be02fc3c88785040e14f412b89df10ba4de4549c53d017e197c3ea88ab0d063c2a42ec53d017e197c3ea84b50a9e22ac78f8683811e518212bc7d504ae4ee4791854f0a964d649ea42578a7a277a103c23303be020c02f820704ae277c36d80c9106a244c451884715265064a0d820703be095c119808300be02fc4ef86db019220d448988a3108e2a4ca0c88311242217440e865f0cca198c2e0864f0f221e1442f9431231e1a0c7569379a5a64ac61f487369d5b3a5c78681b704ba13540fe82011d5a48cc7194a93817e198c2e0805f152650ba12bc78d0f0a1f5c2ab85610aca5094a208ec30dba1b2c21b8d2a840f095c4ef947b0466020c02f81df04ae277c36d80c90faa1f5c10384b5238e4ac49bc840f087234b29bcc06d017e1fc478e8ed9021e4de2958c2330106017c0648833124622b443888510fae3c7c9c9884f021e103c13e93c909fa27740f282fb0a2a024c0fe831f015e38ea103c6db03be02fc3c687850faa1f5c36e93d5040e1b2c50d8dcd1a56103c3f8872b1db2522c6e742079066248c43888510466020c3eb8f231bfa3c7c9c9810f081e09f40f281e905f634ac3f7923d022e047c08e831f08621b248c18e57040e484c71d425783be095c36d92b127aa1554a07cf1d0fe23c7a958c78d0f0a12d436e947b0466020c02f80c9106a244c43380e501b21f543eb940f0d9634ac207843d0fe23b6495882c6a81f08cc041805f019220cc49188ad10e221443ea87d71e4637f478f93930aa64f5c207850384fa4f2469681e503d20bec27e86f90fde18fc08f811d2795095e072823303be020c02f855f0ab2158c7898ec31e1611a41ac80c9106a244c45184bb0faa51e20efc50304ae3aec0ef8083017e017ca0786630cbe277c2e086650db63bf4a33878d0f0a1f5425a88750d961b7444f8dcd12421caca35540f810615842b2855d1de63bf477a86cb08d24ab4a4088a127e3248c456425784ae140e29e85410a8a14fc4ef884e84af08cc0ef8569010602fc02f87e10fba1f5428186630cbe17044ef86db019220cc41a89231226214445688a3108e21d412b942f283601b48e392d30ba6217c91f8697281e04349bcc08d06be039a12bc0bf0cc617044ef80830466017c06488351226228c43a8833124622b44288831124222dc40e865f0cca1f5475f8f110ade145412b8f091dff023c28742578106) (ReplayFast.packedGroup 6 0x1f540cf938b03be001c3b692b5081a08cc9b18efd1d9a15743a884119dea1bdc6e9440d83ba067c9c581df000e15a43ee87df0eda4ad491d808300be1f540648831106620d449089231226207445b885110e2228c92692bb081e10442068efd1bee1d446e985750ae21bd43978637275212fc3db846b23054aee041805f0fae07a46978001001a01dc1bc82faa56b1f543eb938d1dde34b4952c72b1a5d49362b487dd0fbe1db43ea8ecd1d963b6c3a88dd30fe21cbc76c92ad0aba3b4a0efc19f01ca02fc3eb856503be4d8ca2a924c83bf039405f87d7089a077a68eceeb0b96398a0efc55f0aca067c06980e501be03640ee808300be1f540ef93d1019220c441992871242248c36288b710a21d1c9f0874f0aea15c428a8d1d1e2e3bec28d840f1c7207940fe80aa9a3b19b49528ef91dea145c2748ef083bf157c2b2819f27160774041805f1d9a3b647658ed3069e11a4064883328fe248c2e188ad1dae13f428b84e91d9d067e25a856903ba1e343c287dd0fbe1f540cf876d0dba3af468e8233046a3bf495087511dba3ae477581df0d9615746e686f725694a863ea8dd30e5e373a0efc0e500be3ae40d981df0d960b744094d1d83ba067c75e85690fba1f7c3b680e5010602fc02f87d70192347441a891310ce4a84228921107864c5475c92b78ea20bac5fe52a183ba067c75e8d1d05de020c02f80c9096a1e143c686dd0ad21f743ef876d25424aec95b8ec71d763b242ae840f288e4ba4a2252bb896a1e143c686dd0fae3ae49c68eef0d9634aa950c2ef03ba3af495092b728ea3aea95bc08300be0324419892310a220c4490881d03b60b84a4380770d96000477e939b03d14a8676e87f11ddd3af636d92b7242134763ef81dd0faa039406c87d70ad2067c68e8319063a0a041a3831f005e12d4041805f019220c441a89211226207445b88a31d7a4a842b394151d923c6417092baa5431f5428885150a4e15c43a893fa9a3b12d43c2878d0dba1f743ef876d1a3a3b6a75eceb903664f7c777419f81ca02fc3eb8565033e11349b1419f8fae039405f844d033d077e05f80e50fae11441e180d91d7206cc16e92a0833f159407280d903ba020c3eb81df1d8e3bac77d82e1033e3b64161c40f1775077e2af80e501b20774041805f0faa1f5c16181df063a0a041788ebb1dba3aa41a682e100724e82178c1dd0106017c3ea9409019220c4943947f12421b1445b87470e9e19442ba42c38abe034c07280d903ba020c02f87d527a20324418928712421b1445b87470e9e15d42b892a50a2a3aec77a8edd0a36145c17092411c624b3477841df8abe034c07281dd010602fc02f87d51d963b3475b834f05c20324a438831106651fc3628921124617042e58747103a22044288e610e9e01dc1c09477006a00dc18f8e2905e2391a0eec0bf0faa0dcc0ef806b27160d840ee853d05863af49e7876327724b1477e854b1bf6043c073873314454b169dc80bf0fae39742078a9313ba504a75ec2c30a7a0d8425a85470a9a37ec3988ead115537ee78e8f13286e197a161c53d0a82151429f947d109e197c99e94371e1107760ef8361017e0774161823325e649dca2793628587077c1b080bf0fae113416181dd03be0d849c5806b06e6020c05f805f08da1d8c9d280c9106a244c423928f26b637ec75e528f9dee3bf40878731275a039a6fdc7d71bf53af675e8eda88db510423687ed1bfa1fc472e4dfd9dee155477947ed88da3c7c2aa8f108cbb3b542aa8ed088db15642b18f0a8587077c1b082c30fae1fb2161c1dd03be0d849c58083017e017c23682c3247603244198923115a19749bb808300be077c9c5836103ba11b4161923b019201ac05f87d7279637ee20789dd0fe2039c0878f1e85870dcc02f87d50e921d3475682c30d8a3bdca2e8355257d11b60ee81df2716020c02f846d08de48ec0648dfb1dee155c77d4dfb9066248c45681dd08de077c9c5808327260bfc2ab855d284a3694789446f8aca156478e446d83ba077c1b0938b010602fc02f846d247603244198923115a11bc32ececd1dee3bf439892c488df020c02f80c91066248c456887110a2034c0ee81df06c201ac3ea87d72796103c69693e503d207943f887ef1e0e003c006811f023a37f478f865d05f64f5c21886f9251e13f2236c0830faa1f5c2af85591e263bdc6fd8ed508d20d5420780c91a5a20cc37c87ef1246214443888ad03d24d9c0f241dd83be0d840358083017e1f5c237846d046608c49799277021a4d8c73280e70cc6178c044808f13ba3bcc7188ef503ba510a934c66328da197a236d26908de077c1b0806b010602fc02f87d526b24e9406488351226211c236943526b63bf477d8ef3238e504c9d6ca1f1de94d6e1b0938b00d602fc3ea87d71cba198c32f942f286e48e42078d2d13ba1bdca098f08a473170402f8ed10bc6174c7308ed70232069c0ba4e5d8faa1f5c7878ed91e46471c2078df11e2d11b6041805f08de077c1b09359274a03244198923115a20c449088b727161f543eb92391cba37dc7668efd1de6471c2368ef4a47311bc0ef8361271601ac05f87d7267a50cc7798ed10ce2103c74b89dd24714d6623781df2716020c05f805f26b24d6c91d80c91066248c45693771d9a3bf477d8da50cbe50dc77a5377906a244c45188331246))))) (q (q (q (ReplayFast.packedGroup 6 0x3b942ac819f27160dbc08f8762833f00040ee8ee50ab23b741198df50106017c3ea87d728123ae40648833106a248c489885110e222b442382c31dc200149b4819f1d964e342818eea8587077476e823300023b940fb811f881a3b2a000c1dd017e1e443c287d50fae000429e85410a8a14fca3e884f269a518c00282c3238e4b4c77a8ec1023e3aca161c5450a8214fc427947d0fae3afc7798f0905c2136c161941e823f0fa4734811d881e0f3c67240058faa4a22000c56903ba1f743ef811d0eda00040039211256e00140ee811d0002001c90894691d7a020c0ed80bf00be3ae408f80c9046a112c9698eea823f02fc02f87d50fae20cc41a8923122622b4433811f1d9602341b4831d08a206cc13b83c305ba0afa08fc7d5238e3b8c04193d908ce135c76f40018ad207743ee87df023a1db40028083017e017c3eb811f000214649c5923b082208cc06488351226211c37a87510fe234bc72e840f2472198a37ac11d0a324e2c91d808300be00142b481dd0fba1f7c3b6811f082208cc0648833124621c44288831124220740ed88748a33000408f856903ba1f743ef811d0eda001405f85190dea08cc118891126c51bd608e86db023e15a40ee87dd0fbe1db4002808300be1f543eb87ef1dfa3aec20887510dea0b8404686c524820abc18f93428fdf047408f856903ba1f743ef876d0fae1fbc3a884371a5d1fbe08e86db0106017c06488311242207408f8ec905c2000e03b80030d99000608f856903ba1f743ef811d0eda0014000938b2476104411987ee88231f5477e8ef31d9a1d448e384108fdf020c02f80c91066248c43888511062248440e938b0ad207743ee87df023a1db400281db0fde158472e87f110eb3b6c9cd92ba8fdf1f5c7888ed10ea2103c6974001823e15a40ee87dd0fbe04743b680050a3215849b187d5000a04742b481dd0fba1f7c3b6811f0a32471c36d80e501b2020c02f87d700023bf475d8ef50ea20b846e992410dee0c7c18c8ecc8003001408e856903ba1f743ef876d0a32158407280d90faa1f5c000831d04ee1b34a3d46f98fe23b1a366c08300be032441a891310ce0b8415f83c30e6d0006041805f019220cc491887110a220c4490881d023a00140ed8e5d0fe23b6c9cd80008a331e343c28f1106471b7437a411f8ad207743ee87df023a1db4002808300be3b747708eef256a08cc1ae808d1b4e032475c88351226211c08f9389033f02fc33185e30b82174c773411f83ba15849c4411da8c600140ee808300be1f543eb819f0d9a4e2ca1a82030aca157c2b193631bf23c247878ef31da2032420788331a5a248c37c87ef10a221c445693c903d213f4006811f023a146419182fa8d9b00140cf80bf0d9a21d4119823126c63bcc488d2971cc921d6002819f0d9a0774041805f0faa21d47798ebb238e4da4170834d1dea3b34064827d10664ed4491874d0e8a214445680d701a21d3c920831f064a0c847188ea900a202b4054851503fa140417a81e490eb00140cf808300be0d3c064883110662484491881d10a221c443a840f000121d60ee808300be00140cf834f019220d448988670d9a0bc43ea836b26d21d343628f048d9b0774041805f0faa1f5c06c80e50aca158c9b18ebf1de60d6417080c9106a244c43386cd0d8a1d1c3a79241063e1cdc18c83c324923b42366cebf00be4abc782419f8e4e0774041805f0faa1f5c76e8ee11bea08cc8e3856326d23b8c99e8ecb271a3ae4a04827d1a5a4ed406486f91a5620cc3da89230d9a214447781e91252047c08e8910800b15a40ee878d0f0a1f743ef87d5096a00143b6819f000e484436e86f525423ae4365846b8e5637320cfc56903ba1f743ef80050eda067c05f805f08d64e2c95a887504664d8c77e86630cbe1d4437a85c10cca465243ac00508d64e2c91d81dd0ad21f743ef876d256a067c041805f0faa032441888331242248c45b88ad10ea3bf476687511b4a289c2b88e4d1de921d6002846b271648ec041805f019220cc491887110a220c449088b7103a07742b487dd0fbe1db495a819f017e21d420792ba90eb3b6c3a885750fe2199432f8ed888d715a40ee87dd0fbe00143b6819f096a020c02f878d0f0a1b6c36e846b019208cc77e86f51db911ae25a87850f1a1b7436d85690fba1f7c3b680bf106220d44908913103a228c43388750b82198c0ef86f511fe01a423546f58ea24a82235c5c1017e017c76488ff05c201dc03c8003032a0afc1e1819083bf3b740b8d3891ddd00160cf87d5000a0dc4990400583ba067ca1a80bf000a08cc9b186630cbe17043329450800b067c0ee8083017e017c3ea81df27a203244188833106a24844918913103a214443888a310ce1034000840f1d760b84a43924900ee01e436283c3000a06543a684b901ba17040b881911cc90006041805f0fae07a495d800100ee01d437884091a611036041805f03ba4f4406488351226228c419892310a220c4490881d05de02fc3eb938d13b607a4089800f0002046425c80752432398a0efc1dd03be1034a04834d1d7510360ef819f0106017c3ea80c905e2136c1b58e41250d0bc6041805f019220d448988671066248c42888311242207475b8ecd05c201dc000800303d210d415f41df83ba3b7476584db06d63acc1788eea833f15a40ee87dd0fbe) (q (ReplayFast.packedGroup 6 0xc2ac8ead000203dc07a81171dba103c3eb80e9262e02244ed80e706de4e12001c00101ee03ac07a80e9017e1f5c7728ef71c6e50e41b2840f0112276c07385650ac611bc5dd800101ee03cc74d87e10fba1f5c0388a9126e22084315868c800302fc0ee80030a7a031c00080050176001c17882fb0a9e4c14161935505c20bca002d4630003000c0ee87d50fae047c00293b905e20bec000840f1a5a1ccc17f4001800600149dc80010faa4d2477e8efb238e153c549400588d600141b78c82800b11ac0028003018a14f400080bf00be01bc2698501273a3aec77d8ef305c2198ca2d918f0bc6174c2e08e651d3a04649f5884312422074039803b089514069c2873689a711ac002811f000614f405f87d50a8e15342698efb1dea1a0c32f44d3800615342a3800103ba103c2698f032775134e17787df0fae3c5c92783431c720c94620446b823e000c29e8001017e1e443c287d50fae3bdca1a840f1d8611ac78591c71e261524a1892db079e0fa4672446b800614f4a1a80010a8e15347898f031e390016001853d0002077405f8ee5000a0dbc3b185890a8e3b8a002c1dd1dba047c00180bf0f221e142358ee1000a15249bc8eea88d7000c00081dd0a8e15347718f031dd5047e001800103ba1f5408f93b905e20bec235854f0a960a548c78a93252a471c22c8ef4852b1f5414a446b9dfa0bfe79182fda31e116475042fb80064ee400087d51e3e3c742a7854b1526471c78942f1a5223bba08fc003023e3b34178931b09f215247598ed885e31534a05941f1db1047e29e84db26d2503208bcee51d960dac345400383ba047c00181170176001c75e82f105d60bce02f806f0f1a1e143ea87d717762fec39782f50dee1cac5fc91c3238e1b72178c1dd0006045c0038ebd0176047c000808303b602fc02f878d0f0a1f5417882fb05863adc1708bfb0e5e1cac5fc86dd096a4c6c40682f30192202492042fb817e000c3eb88f685e3501476a4117a8c6000e08f800103ba020c05f805f0faa0bc4001938b04060324419892310a221c4456846b09a60bfc08b8ef71dfa3bcc8e38ef5143e1bdc9ec8501001e004428a81e305fa07f418f83251c620414057411788da080c17880830faa1f5c2078d2d13ba07a40f28503001a045c08c81fd05f60c7c19283210a4a1b3491f87f10dee39749698f0885ff134c235800105e2020c02f811f03ba000c9c58203019220cc49188ad1062248441387d505fe3bdc77e8da51dea023c9278553280238c217fc4d308d60004178808300be047c0ee80032716080c06488351226228c4198923115a21c442880bf0faa1f5c2078d2d13ba07a40f2800f001a045c0fe82fb063e0c9419085030dea1b343f8872f05fe13042e086628d9b395c71d8eb500aa1b3237ac7d7081e277404180d30aae154c17f93db0fe202a472b80551d69140e3eb87d51a5a1f743ef876d254a3c7a269c11f00064e2c22a8ecc88d70004178808300be047c0ee80032716080c0648833124621c442887d506de134c281846b1ded140e1b7800101061f5c20789dd03d20794006811703fa0bec18f83250642320c7298e371d6250d402a80d30151134e1b7938b0faa3b54235c5591059112e2698ef0833f4c1c764400388d60004178808300be067c36d80c91062248440e811f0006112c77b400388d600040018ebf09ba3b0a001c00105e2067c36d811f05c2020c02f80c91062248440e800288d70004178808300be067c36d80c9106a244c4338833124621c442888311242207408f81dd096a140c23586f5081e3aec77e82e10d964aba37ac7850f1a1b740ee80830faa1f5c69689dd03d20794695800d022e07f439782fb1cae4fec18f832500ae38ec366c105015111ae3c2819f0f1a12d436e86db00020bc408f808300be1f543eb846b1d763b3477e82e1011a1b2c6e682af04ee1cac28cc31b063e4902235c001033e0bc4041805f0db6032441a89131146047c2358ec91d6e1464a0c86f88a330394a0b446b8002067c3c2878d096a1b74178808300be1b6c06488351226219c08f87d50fae0b8428c808d08d61d3c920831f0e6e0c6c1e18277057d11ae3c2878d096a1b743ea86cd0d9611ac95046cd83ba0004281808300be03244188921103a13949fd4519896a1f5c76d93130d9610f469545038f0a1e3425a86dd0fba1f7c3ea8ec30eda3c7c365846b1b9d112e7798ebb05c2134c9a08ef08823017c06488351226219ca14419f8002067c178c2330452516c9b1419f833e0bc40ee93d1023e020c02f87d7019220cc491885110e2104475d840f13ba07a40f2800d03fa0bec18f83250642389c96c8ea2882320d448988670ab2017c3ea82e1272a4aba178c0010f221e1477b83e10e6d067e08f800103ba067c2ac81f728be3b3411982f0833f047c00087d50fae3b0c76a8ef706b202341b5831d046609dc366411f8002077405f87d51dca047c0cf8eef000e3ae40d98ee1000a10362aa82c31d961bdc1718bfa85870da434541b3800e3ae4777878d0f0a1f7c3ea87d7096a1b2c36e8dcd1a562fe416e81b305de1bdc17a8ee318d2493c1a141b39d960da40d9419fa8c6047e00081dd1dca4aa40ee8edd0466020c02f819f1dde0d7406488351226228c00082c32716047a161ceef1dca077c2ab9418833f077476e82330002) (ReplayFast.packedGroup 6 0x1d436d80e501b21ce405f87d50fae0d740a281fb0056044c091831d017203cc07593e70b121bdc74c926d1c690d7629e80e501b2000439c87d50fae3a2c73b8e83266a021c9b58333063a39d4710827701d6504208bc53d01ca037c06c8075000202fc02f87d50fae03dc1ae8117000a140c9c593cd0dea05140fd802b0226048c20687ef09f2471c98d8e671c9e02140cc80c926ea20d41e192848fdf15a426585668a0700041ae8117000a01d436d8502822f039406f80d900021ce405f942d2826157408b86f71e11140e07b853d01ca036405f805f0faa1f5c37a814503f600ac0898123063a02e427c91c726363afc7338e4f010a0f3c0cc9282817314f4000873900be02e404280c9106a244c42386f90dee3b0473485031ca11be602f8e711cae140c76440b98a7a039406c805f00de02e475b8e61010e0f3c064928d261d1bd607b853d01ca0364000873900be1f543eb8e811d16471c99a8e8326d60ccc18c80871cea388418f80c90072146c96780988d9b39a4728868b810a00dc0cc936e86bb1e443c2807506ba051400180df0fae036405f81fb005614961f1937480071f5c07287d501b202fc0fd802b063a048c089814500021ce4292855d00061a0e11b8e711cd2067e37b8e6080074f3407b853d00021ce402f800309a6021406488351226211c0cf805f0d9639c472b8503879e4c32001c0f70a7a039406c805f00063c6476080b91cd2140c7284525828a1e1425a878d0dba1f5c07287d501b202fc0fd802b063a4f340918113005a498c0fe80f70ad214f4000873900be1e3c00285670bde144428a852527ee021406488311242209c45b85710ade1994338882105ea026c2bd87290b133a849368e3a8af719446ce4525800200149e6805f1e463b647638e6f1caa140e042827d079e066494044d39db61b2c75b435d81ee14f406980e500021ce402f8e8b06ba134c9c58c7b266a157400280c91062248445b93f889a70004745835d01ee14f439c8e770d9610fc99a846f8aba06ca21fc00100be4dac1998e751c420b7440242ff8002077e74581b38fe23a2203ac001017e1f843eb8365023e0bcc0ef8e7d0116498c0fd801f024606cc000935f1cfa1f5c04580bf03f6048c72581992676017c29e855f0aca158c77a8efb1de611a403a41df8faa0d940ef939085871f843ef808b0112023c710853727aa3a0a0efc11f05e6000405f87850fae1e3c06c853d0abe15942b180050586077c742846f1e2605140fd80871cd617bc08985cb1a4a10fc17f42c38002159400285630a7a037c06c811f05e60d9405f805f0fae045c740808506aa05140fd80c91cce044c09188351c9e244c0cc884702e60b0c1e78ebe83bf00042b280050ac6157c29e80d9023e0bcc1b280bf0f0a1f5c3c781df01723a0c78b808506aa05140fd8e690bde044c2e58d2505ff10f498041df83be4e2c0008565000a14f406f80d9023e0bcc1b280bf00be1f5c17f814503f600ac0898123081a1b149568003114a0d544808ed91cc2391c424844b8b964fb2206c7910f0a0f8c16b42ff83be4e2c0008565000a14f408f82f306ca1f5473c835505fd077e0008565000a157c29e80d9023e0bcc1b280bf0fae103476080b91d063c5c1ac808503bd10360008565000a14f406c8365017e1f543eb840d03f600ac18e844b06aa11ae1ac8eb68897047c17983650faa0bfa206c0010aca001429e811f05e60d943ea8e7706b20bfea3c800285f7022c93181fb003e048c0d9c1b301cd0bce00080bf01e603ac07b8e9b1c6e49b474242f18b964fb472942c3800202fc02f87d71d0205140fd8e670056044c0918e4f033205cc1e1937483bf05140fd8e6902260f3c98141b38206043411240758b9601d425c88111039047e2ac8eac80e3000405f87d50fae39f4766808b00e1045e00080bf0faa1f5c74080711da102e600080bf0faa1f5c7418ed300e34a8c0fd4005846e08ec73781451d11000e02f808718fa4ab2000c0bf0faa000407480f501ee000c00293171dca0224927927d00e202ec00381b31d721034770407186e21564a2440058006000407b80eb01e602e405a80b701d2020c05f805f0fae0d8c93b93ff08a23a6c74c8e2307860224199923501ce3a442aa85591d2e02ec6d288af1226211c43392751d1e0f646938e5a8007000407b80f501e6000c08f8117017e000407a80eb01ee000c00287d503be0d8439882c31dfa3bd437b8bfb0106000405c811700060b0c77e80f7017e077c1b0806b251e37f407a80eb000a1cc477a8da5115e244c45180f328b61cd423486f71df63a5402f87d500e22afc25c81c30b863be2161c0bf000203d407580f7000600140ef83610e62045c07487d50fae103c69689dd287e155c21c80bf000203d407580f70006001407481df0fae2774a1f855701e63a847918bbb0aaa155c00087d700e22a449b8857b1041077e08b80bf000203d407580f7000600142808e311dfa493c77a86f703ba000c05f800101ea03ac07b84dd0009077675d8efd0f1a1e143ea86dd1de61b2c6e64117800203d408b800301ee03cc08fd43d03bd045e00080eb01ee000c079943b04da48dc28040058f1a1e143ea87d71dca3bdc78f9439081e1fc46968f1d0dee1cbc7898d2b238e15746fd86dc8007000c2ac8ead000203d476e8737017e))) (q (ReplayFast.packedGroup 6 0x3a1c97d8e84806701b4046800100be069c26a80731cea00cc01d8281006211c473f41a7817e01b402f8195031a0f0c99682be8007045c03a80010e72000c9c5835d028a10e405c868306ba1f5c04580bf03f6048c0a293cd096a22ac02f81a705e61b3476942f38fae022c05f81fb022605149e684b500021ce402f87850f1e021c0cf80c9106a244c42382f30cc6197c2e085eb0d0a2dc40ba42f3a79a017c04380c91062248440e80010e7205143eb808b017e07ec091926303fa155c28182f328861bdc22c8588834f0d743eb808b017e07ec0918113028a12d445580010e72017c0d38087019220d44898847033e0bfc37b88ff27da395a17fc05f1c8e112c76c419f833e39c20d3c05f1da639a47288f17010a06642e5946481733b8c76586f71ddd000e25a811700ea000436d81a7028a02e400284c10006140a05cc075022e1b6c0d387d7011602fc0fd8123022600ac3c28145087212d43c780b924d2045c36d8075034e022c0a284390fae02fc0fd802b0226048c05c84b51156017c21a80c9106a244c423840d022e01d436d81a7028a10d43eb808b017e07ec0898439096a22ac17f834f268a0c7c20844358f1e1e1425a85ef0f1a1b740438f191cd23c5c97485cb141d104617084b50f0a1e3436e805f0dea490436592c9086a081a1a7cee32746398c68e808726010bfe0d3808b028a10e43eb80bf03f600ac0898123017212d4455805f069e4f9c17f8ee3010a09f497492f081731f543eb80e5063a02e20d3c4b50f0a1e3436e88ab00021f743ef8e8b1d0639dc36581a7045a0014739918f0eda1104a2241a78d96021c0008e7b05c203d402f83c5040d045e08b9435034d06de21b8b78834f045c03a81b70366502400080bf1cf63a0c7408e7701ea0b8420886630bc6174c72c8e87046e0f3c0d389b08823000474093691cf2021c73d80f5000a3a2440a8410836f045ca1a8117096a06dc0a284c100ea10e43eb808b017e07ec091940928b20dac1a78ee31d8239a472882e1079e06644d844c1800202fc3c2878f046e08b40028e5b0cc6197c34285ea887302fc07980f525364c5a1a7c4690a8e021ca0487d7011602fc0fd81230226051402f80c9106220cc41a89211246244c40e8807108e219c17d834f081b397c72292ff27d90d3e3eb808b017e07ec0918113028a017c13e8013006e392471e82e1079e492217dc7d7011602fc0fd8123028a3b2c7238e6105f63ada0dbc11700023a0ca1a84690a8e01d40008e7b069e03d405f8e7705c251641b58e7904fa1034331865f036e184474341b7817e197c33286630b82000402f84b9113e515c4908e85103a463c03c81b71ce510360008e7705c251641b58e7904fa151c043834f01ea017c00280c9106a244c433843b057d0f461e182ce822f01d43eb80e501b202fc08b81fb0056051406f81df0daa1032101d3d104063b2a179c2f300be391c73083cd806e4fba17dc19925d9077e03a8117036705140a1c7910f0a4ac208bc001267d01d60008739017e017c3ea87d700ea045c73e935f1dfa022c0fd933b005a048c7258199028602141ab86f71dea144c29e85530aba0bcc77d823926dd050e08b807106be3b3208bc075017e1f843ef87d5022e050c9c5836105f619741ae8569011e143c28993fd287d050e08b8001017e1f543eb81df0286023c8e385131d0200b40fd414383be01d436d811700021ce405f805f0fae06cc045814524c607ec17d81fd0226048c1af83d10cc6170421c83cd0dee3b047848e691ca2174c1e7803703323c540bb8843124220f40a185ab09ae3c021e6c1451da6398411b83cc887302fc3318e711cae3c4411b80370332174c37c8f211086248441e81430b56135c78343d186be000400282ff079a0a563f88294879b1f5c04580bf03f6048c089814500021ce402f80870a961bdc75b8e471cc206641e781731092240441b80c901e603ac748926d1c510bfe00080050fae022c05f81fb0246044c0a2805f1db63c8c37c80852772212448088370a4a03220d9c001017e3a04745835d00da02341af94130365077e03a86db022e000405f805f0faa1f5c0ef86630b820bfc27c808f0a1e144c28a802f005a118c239921d1cfe3a2c73b92e30076153c260889f1142229c490892311aa225c403886b091a122c70e80010e721a746f9805f18f639e413e92af262a004c16e83d1079a165c92942ff822e02fc0ef86630b82197c25a80750db61e143c782ff028a51b217fc4b51156000402f8e8b1cee3a0c1ae86cb08d24dac2608e75114e09e416e88d510d60b020efc075022e000405f87d505fe023c289802d243a077a17fc075096a1b6c08b80010e7202fc45582ff05f60d7c9f3808508721bd63eb808b017e07ec08981450002001473888ff1d920f3c980852581e603ac2c442fb8fc21f5c17d435d80024f7208bc11706ba039406f8075271619740a287d701b202fc0fd802b0f221e14292465d80021ce405f8e851d161cc499a435d8002045c281800501ca036403a8739017e1f543eb86db06ba1fb437a814503f600ac0898123063a197437b87ef238e1cc478547ef81720bcc2aa8f088deb3a142aa8e808a07039406c80010e7202fc3ea87d70aae50942ae8e851e2607ec37b802b063a3b521aec075022e039405f835d0e62503a1aec001000a) (q (ReplayFast.packedGroup 6 0x70406980f50caa09ca0a0c03b006603cc29e803918f605049698557257205c477a8ec11e1202f478c80c9106a244c43393bd262905c60198c7b007603cc0a092d32572155c327853d007205c475d8ef300f2095a0b8d2b90a7a034c0b787d50fae103c0b88d2d0dee3a8407d80c91066248c4288871247a07920b8cd352861050607a84b50aaa050427d8ef482831f743f086930282397477d41418faa11b407b8e951dfa19c437b8dc081ef1f5c20787f11a5219c475040f589e6159a079c0010faa1f5c7078e13265e386a062c1c10c2209ca05fc1c100d222a2019c03313bd02f678980fb1d3101e677b80fb1d2901de0008e0501f6385203ac0fb09e63b52038c1bd00fd00ee2808ecc807300e41aa83531d7500e62358ecc8067034c001c365272d00063eb80bf0006499c00180bf0faa1f5c01d808f2486000c00080bf0fae00cc9378e78806700e40008e7b1cee0b843ea803b238e3a0427c8033018a02d4061800300be01c405d92e310264aba01dc003017e1f543eb803b011607ec015929f0fae00ec04580bf03f6006401581450072000c000873900e202ec05c807524da488c5de92ef055a0eb403b86f7064a38d203bc7d7011602fc0fd811324c607f40019327028a00e401980b51c8e0bec73080370332050203ac03300021ce498586f7263d00ee00180bf0fae49bc00180bf0fae4cdc1ae40398066031405a80c30006000405f87910f0a1f5c1b1927700ee11441f281451cee39cc1178e8925a63a0469c80bb06ba1b2c21f4033800600e401d8033017e496201dc003017e03cc07b803b27fe10e2019c039011e02fc3ea87d7006607ec016851301ca01d2019c03900ee1f548e380030002017c3c687851cee3a0473d82e1069a00cc05d86dd0a9e1b2c94e899f263101de0478003000202fc02f87910f0a1f5c1b1927708a20f0c1f281451cee39cc17181b500f22074490886526a60d4c1ad8e7909b63a2a01cc003017e1f5c93380030f221e1401c803b028a10e41f2939e807703d4079800300024e0c7394039800602fc3c887850fae00ec1a48451007205141f24039800602f40008e831cee0d341a9835b1cf639e4745927726d60ccc060811f1ce639d4710831f1d0a06d401c84d50a36508201dc03b0006000439c80710e6602ea038c7d7017e4cdc001403b800601d41b4803b010a021c769403b80021ce401d800300e201d41b48371017202ec02f80c91062248440e82fb0dee49ac76040758fae02fc226800280e300ec0018433000239ec7418e7700e2152ca37407185c200047418087000602fc02f87d701924c6441a835d1cf2244c1b8886725ca114201dc85d0007000405f805f0faa1f5c03a80031cfa3b749af808b028a07ec21c802b005a044c091803b1dea471c28985111de6039429e855f0aa6157428a8071063a48ec77e8efb010a08e40d580c880770004001935f1cfa1f5c04580bf03f6048c72581990226007c015807508721ce4043803b1d764e2c76682030dee3bf41b7811700ee08e477d8565286901de02f80770191045e29e8547267a3bca03bc05f106a244c42383d102e500ee043800100064d7c73e87d7011602fc0fd81231c96066493181fd00ea10e499d8edd25da207c4918829007608e41158efb1d2a516c9368e310a36025a01dc07500063b74000935f1cfa1f5c04580bf03f6048c725819908724bb440e8921108620c41a680870226017c06481750a7a15242e086631df5000e03a8001017e017c3ea8003011e471c0ef806b2716080c03b803b016a031411680050aba198c32f944d0a1e13042e084630a2a051473d8e811d1639cc34384b91d0a227c8c981a680771f548e3808f09f2000405f87d70076213c74081fb005a144c2ae829480771f5404780bf00be1f5c01d811703f610e401681130246144c288853d0aa6157428a8171033e06ac06480850102398476c8e2924da28220d5c05f106220d44908913116e211c0d38e6b05e23c720d3c7510ae1067e02f8edb1ce21a2c72b4117800202fc02f8e7b1cb231ec74580f50a9e032441a89131146045ca268463097217042e586631d1100ee00080bf00be051473d8c7b1d1603d42a780c9106220d44908913103a228c08b944d005a118c2398e7f0076497a08bc00108de3a2a03bc55f286900ce3ea91c7000202fc02f855f09b651340168473243a39fc73d8e811cee31ec73c803b01ea0b8403b881d124220c443280c9255e1504362937b1d09000e0008739022e00cc9c5835d028a1a0c08b803327160d743eb808b017e07ec091807508720514000873901724f34001805f033e213c7348e511da600dc0cc8085034e032429e934d27723c4c78b918f08b24a520d3c05f1081067e08b803327160d743eb808b017e07ec091807508720514000873901724f3402f8087033e03242a4854b0a7e3c8c17e8f1e833f000439c938b033e017c4188921103a069c37b83cd1c8d069e4188921103a017c1e68e568067045c36d8075000606cc00080bf1d160d7473d8e831d0239dc043854b006608dc00292d31cb100ce17080f5011a000439c805f0faa1f5c0648831106a2484489881d1102219c0198e59079e081c15f872904ee1462019c2e101ea023400080bf0faa1f5c019802b02420c6c18e8e3f063e03449768381032a06ac0d887511ce6) (ReplayFast.packedGroup 6 0x7761a080ac83571f843ef8343044200fc20781dd0355081e22c8e9e83bb1f5c6208459064a388a0d5c7d71d2638b41008b30806700040198e0c828714fc97e41418cbe514c331403fa7563b2a019c4591c0900163ea87d7000a03540708227006639f47418e77010e018c1ac814127ba3a2c9b583330632152c73a8e21063e00fc0a1803b01da1fc441241438002380c28e851b1cfe139c742414186e64eda019c5010002383c2718032823b1bdc67440f78fe203da07ac62b0d2d03ce680843d1a5102fe3ee87e10d2600043eb8e191c2a38143388d288067020c002822701c64ae44ef88ab0db6140477a8ebb1dfa3bcc43484690d9600cc7328119017e1bdc766826d26d63aa401f8013100e248c41988a101924a9c0768af8817f00cc73287910f0a0fa475d80e313be3bf477986cb0f1a1b743ea8d1280673aec07189df1dfa3bcc36587850f1a1b743f0823f1d2a077437b8ecd04da0ccc100822116b9001600080bf1c06138c05f80051d1639dc73e87910f1a1e1436e8e810d9600cc1f481431cb100ce3c280050f1a1b7405f8e8b1cee3a0c73e87d700661f54046835f063a008419987e10f221f7c103822f07c214dc1e281aa817f000405f8e0f09c600cc17780bf04da4dac754803f1d76018c00293491dfa3bd404186db0fae1f54046835f063a09dc77984690d9603cc73281190462004c40389231066228406492a701e203b4a2d8efa81e73aec0028efd1de61b2c3c2878d0dba0004707803305de09b477a87d70faa02341af831d0056008419987e10f221f7c08e83e1045e063429b8ef7037a070428d8223264a2cfa05fc083000a1f5c01987d5011a0d7c18e802106320c7c199936b046603cc07a84e3000202fc70940f5821e155407340bf8002386c2a58e0900c602fa079c233010600143eb80330faa02341af831d00421e443c687850dba05041f480f5045e03cc7608e691e324ba40a1c3cf1a0903ce3ef87e1066614dc046835f0faa1f5c18c831f063a1e143c686dd257209dc1778143035603cc1e78e6b1c3e10f468d41ab86660bbc3ea8d0504ae4e9c0d58ec284af1f543658f0b1c6606ae28d872f19e5050e0418e711e3e50ac42a8f11023206aa07ac7d700661f54046835f063a00849b5833306320c7c00280830466050c08480f501cd050e45592b90002384c05f822f028505063c2800511564ae43eb80330faa02341af831d0056008418c831f06664dac17787e10f221f7c103822f0a6e050408480e707c206340c981bd038a070432a8223264a095c1e293a71d8a3b0c7478679167a146c9de42578fae10dc58e422f821e155c0734207800a1f5c01987d5011a0d7c18e811d0287000470d87f11c3100163eb80330faa02341af831d066600043f087910f0a1f7c3c7811f0a6e050c2b28563000a3a247408e7d1d06380c73b8e851c42047428d83e91cb217bc1e785cb19dd001601981430ac615943ef87e10666047c29b87d70faa02341af831d05de00043c2878f000a383c77a8ef704da3bec779811d0a3639942f781e58b96351a0a1c7d70faa02341af831d0042520c3a440058106001408f87d5006602341af87d706320c7c18e833326d60bbc95c8d39281a050408e8142835711a401f851b01e20264009880b1055050600080bf1c25047601580210f221e143c783e1031a064c0e285e4817f00047048e151c0e37fc1ac803f0a3603c401dd38f013100ce019800527ba08cc11893631dea3b3477e8e6525a61bdc0ee4005807639f469c8004807734e49b14033806600ec9ee80bf023a05040d541df8002077c70741ab8002138c70741418f221e141f4814102e30f140794141881e1f5c672411d817e00ec3c8878500660fa43c687d50dba047477a8ebb1de63bf473286cb0dee344a08ec033028503ce1e38e5e817f00ec9ee87910f0a00cc1f480390002382c7668ed31d6e398476d83cf0a9602fc9e985610cc6170442f84df0ac2198c2e9865f0002382c3f087dd0fbe3b5434b80f11c5203cc26c853081e7011c04481090156099410c937c817f1e343c28ed10dba134c682403b8f221e1401983e900020d9408f80bf1cfa380c7428067021200ec2b182c301cd00ee73b8e59079e1e143c78d391d0217bc01d8e88817f00cc05f811d00da158c08f83650fc21f7c079810901ce022429b81411dea3bdc9ea8e3082831f5c20789dc823b1e443c283e90f1e34e42f787371d763bcc77d8e650b960f2467e40f38f221e141f480010fae3824700811d1c1d02fe1b287910f0a0fa40008e0b1d9a3adc730806702120f3c05f8563139e039a05fce610f0a1e3c69c8ed10bde3b6401dc5cb19f900ce3f087dd007600cc9ee80f3028204240b892d30356070405f85d704e6137c34641ab807600cc9ee814102e24b4c07981ab1dea3bf437b81df89be06c677d8e950fc21f743ea86931dee19c46e041aba5a612d49ee81ab052a103c3ea87d71be106ae96984df01ef3c8c3f087dd01ed05c6079806902e2067e8d492c724b505c6079810902e2286c77941718f0a1e3436e87e10fba103c0b88ec11e123c6436587f1288a3c5c32f86630baa06662c5869682e31f843ee81710cbe198c2ea84f30d2d05c620781710dee1fc4a0341718fc21f7479184f301ef1a4c07b8f1e828300cc01d80f3028202fc26480f3017e)))) (q (q (ReplayFast.packedGroup 6 0x1ac3c88785017e067c1f1807706de01ac3c8878507c603de36a82d4817f02f400084551c1902f61198033000a4e2c63d806b0f221e143ef810d017a48ec05f80f700ea050418f8345008e496c03f819507c64dd413b931d10e6244c4238143023a39a49e380612645050e1198e7100c24ec20a0c10d244103de20780010faa1f5c7098df11c3502fe019810d000a4e2c03580010efa1e443c28e0b00ea3a9405f804724b601fc73081c727860eec1f18e47076a322a05fc005006600049c58e0b00ea04341b087df27e502f6753800480eb01ac3c88785009648b492d83e2807f00042798e0e806700cc03a9356806701d41178075006613cc01f40b984fe0ac203bc455017100fe00280750fba00cc9c58077007e103c0c180bd00d61f843c8878501ee01fc05f93810ac21a5c32c865f237e133407083e305a903de3f087dd019e034c0a040bfa7161f7401f80bd00d61f843c2878f00fe4e0434b86590bd6061405c811d08be3a8205ec03f01ee081c7754077800a01d401982332716080c63d806b0faa0dbc06280770ab21d243a686c5017a02fc207814303071f5c0248047258e4c94598414382161e143c7807f09e2162c32c865f030617aa05fcecb1d22503476880f9032102f61b7855902164e2c03581ab0112011c07382510e6e01ac0c0807e80ef00141b7807500664e2c03587e10fbe50d406c80d30356011c36a82d109da09fc29881dc80eb001400080751c1e089c03a8ef5000a4e2c76680771dfa1bdc0008e0f1d2a1f843ee87df0faa3bdc27a84ed1df21a5c2988ef10cf2145c6ac4075800a000403a8e13044e02fc03a81430002384c00280771e324e2c769823324760d8463d81c11e2602f42a280c90362077a0a1c06100ca39a40a18f0883bf04241b08833124621c412b41b180d607da03ac077000a06c40ef8075044e103c3ea87d71be249447504075a71601d474841df800a01dc0d8822703bd095e9d7931c844f1dac0e041df800a4e2c63d80bf00ee06c4119923b03be103c0e0822709c61f543eb88ab019201944f086f71e21089e084836100d620cc4918871070e0c7c98e81f784ee1b9c16841e9899a17aa0efd38b24763b6c76a854b03be138c76841df80ca11a40648831106a248448988b7114607043a7941c838304241b0838e83634e2c00087d50fae386c9978e0a80ef02fc002836100021f5408f8565018a1d243a6874f0d8a01dc7078ef51d2a045c77b80791de6019423484bb113e248445b85750ae219e428b8ef909d63bc203bc00506c21f5405f85650e9a1b143a4874f018a047c9c58c7b046601dc7698f13017a3c241aa80650a82032441888351242244c45b88a30aea0dd425f4077846600141b087d5017e15943a686c50e921d3c062811f271631ec03b810903620e1c18f81c106aa103c0ef81e903ee3a6c74b80f108d2388c25d938711423a34491827b10e24c720fbc355063e047c06281b106c21f543a686c506e603ec076876303ee11a413d931d10ee4e6425d41e9881e0d5418f81b104660324419892310a221c40f4931c83ef3ac419c8e3683bf03142b287d700c201944a08e67049a50fa0e0c1b127163a4476a8ed101f6019423484bb113e248445b85750ae219e428b8ed709d63b3a0d8c5470a7e3c2a03bc0011c1601dc70a8e1106aa14fc0c8c06508d24afa05fc005271631ec03580010f0a1f543c79363017e383c77a8ecd1d2a3bec084854903223bf491d86f7144206c40ef85691de6369445788ad1226248c4518833019203b47188735008e01fc0e28ef90bca170c96041919df615240008e0f02123a549c5806b023e031477b80791de60bdc338806508d2032441988371246240445688d309fa194c28b85cb0b863bc47328ef9009a071403f40bf817e4efc3f884571d4102fe00283612716047c05f8109272d03162b1933c817f0004705840f017d0016062800526a1050e12692d2818b001400087dd0fbe020c2808e0f1dea3aec76e8063069a0b0c12981911dfa4d240628243231e516c3b680fd0ea207dc0a18831106a248448988b7108e095c0ca81c11cca0f2499141f79dfa1e343c282311cca4b4c19140c58002383c76e8ebb0f221e141f084f3018906461298ebb1dba0d3403180011c1e019c04181910486516c0fb8ea900960b7c113823124b63992113c5650486197c332825328b603f429f80011c1e041c0a18831106a248448988b7114609b412b92410ae6099418f851b052907de2b286630b82197c33280fd0a7e0d34031808304f20b640fb82311cca4b4c779846928ae12e20fbc2d904f203f429f834d00c61f540a182af10621b1449087450e9a22043a7836b10720e020c8cedd1d761e443c293631df60f84062819103ee3b320c8c7910f0a0f842a48ebb0002383c041877d0fba09f40c884f10fa61d7c0f1cd0907ea375a0c8c5591d760b7c1a680630faa1d3c3a286c506fe0aba062c2df1df64d8c0008e0f020e0d3403180831dee089c41988351246244c428884710ce031473281190792078c15f817303fa21a40ca826a818b041c03387e10fba08fc0e0819104e6031434642c38a0200149ab4295a59638c2136c53f0aca1f543a787490e8a038436286d30cc63bcc2e092aa84af041ca138272817302e467441e9801a07a2117d27b1dc5089e07e85430191) (q (ReplayFast.packedGroup 6 0x4d1a39bc0890202039a39ac01905591cce02980aa8e633bfca258473233508ee11d82310e6108ee11d8fe5047241aa11dc237046608ec7f54731846a08cc811470fa5ce2282386c6a7040d1c2e077851d0082026201dc0ef0a3a010401d47098c8a0892383cf930a3e429237cc04701551bd639185388d2b18ac347c6950fce1a3a36dc0f10082147c04c45bf8e2616fa064c6af01911b3636685430a9a44ea366d1510a8244fa361c6b10f3111ee23e847b0f311aee32185308d7305ac32482208d6f0e640fc46b58ac201fa15dc0690496039a04bc0350a3e0aec98480968d1709340c646878e2a09ea342c44d089e1a0e1d0841e8cbb080c15946538e961d242f1c6a704f5175e30585992415175623284b88ba71cf40734113849601a408943dd8aca16ba1eac3dd07aa1e622dfc6a104f516f6388827a8b77155c33045b98a3e025a2dbc67904b9004e8dd80128b671da43b287ea867b0cf43f545b1a35e0ac22d7c3710e9516b61e193008b2f119425d4589824206322b9c46d06e914ae082852b0159155638b834288ef06bc039447588ee11d43cc452580e626b419141c7820e071c024924487cf063c3e483e087bf0f7c3c583e68077020401d451981da4b42289c057234114460ac91908a1f1f5c8e5450d821a466201cc22b007106e699a81b880e7017c03944ff8f3a1ae20f0c08303c102660408098897b019425e44bb80ca12ea25fc08709fd12e603284b8858f019425f406380c60b1a160c06305810b1603182c482f701840bd417580c205d20bbc06102ed05e6030817882e701840b944fd810e13f204bc081012d026e040809a876f1e841db450b8f3e16ca281c79f0b6114063cf85ae89f71e7c2d644f1885a2c0a273c42b22bd137e3ce86ba89ab1e7435a44d38f3a1ada006c0690019134648d88f08983246c472435992520d6225ac92910f111c6494885688df2484401446d912a224a235c8951115112e44a88868883225443f443f912a216a21cc8df11b910d646f88ce883b237c464441b91be22d220cc8df10b1104648588fa881b242c47943d19216239a199c93506650f3649a88f4878b24d447643c1911a23021dfc90111a10ef648088628777248c44c437592621f6a1aec92f0fb50d6649387da869f24b43ed4333921e1de2009c80f00250c8e08c806124b90c7632491ec863703fc02392448633019c92d43178c9247c2145c7c105150c5604691d685ff02348ec42fd811e142a058c089016102b604480ac85f71ea41df42cf80d60b3a17bc08f0a190bce047851085e31f5438442d380d60b4a168c06b05a10b5e046831c85ab023418a42c3811a0c5a15fc08d06350abe3eb841a852b1e9c2dc427b8faa1c320c6c0690319064e03481928157022405540a9811202a2057c089015d063e034818e84f31e9436142778f4e16fa136c7a70b75095e3d385b684a31e9c2de422f8faa1c2a113c7d50e1d081e3ea870684071ea41de41fb8f520f020fcc7a9077507de3eb841c83eb1f5c20c41f3811645b20efc08b03e9077604581f2839b022c0fc407589f201d2019c08d0065072e3d491b88367000470d41b1800238620d5c0011c2d067e0008e14832f00047094191800238420c1c0011c1905c60008e0a828b00047044143800238120a0c0011c01047e0008dfe823b000470141178002383a089c371266103de11f806903764952064c6ad0061031640087ea817b242c43e40958e4614c203fc06d09a101e616f82e31eb101d600187d700ea112203bc65118b101d60018363266501c644688b2807b012c8e4400d809201c2002c5810a61000e001800527823bd2002c00503b61e443c2814507c64d84001808b00021f5c0438075047a49b493181fb03fa0844015801f001a4d7c7078edd1c62392c030810701de00f403b938b1d9a1bdc1928efd012a0dbc06281171056039c16b8ef31226159436288a3254e3bea03bc00d1d7600340018edd05be00140ed935f07921e443c2814507c62eaa03ac00326ae000c22a93c4807304540cb81728007000c1b0806b000a051400087910f0a003470781090179003600281450f221e141f187368007001404587d7001a08f40fd802b000600ce3ea87d71c39000e002800d021a05143c8878507d24d840198ef51d9a1bdc0018efc806705140b893b2801b001403b8ef50002383c03a810900ce3a5475d81db26be05143c8878507d2022c3f0877d0fba1f543eb878f00fe0034199835f063a00ac90e81f90492089477d81cb1df21f4c34885e9079245843378d0e801b0004707807500ce042403f8195010e3a540ed935f04563aec0a280330f221e141f4936100723b3437b8efd06ca047c77b80790a7e032441a8913108e219c1e4800d02e501de0d9800480eb012404587e10fae4db2019c06100c6397a006c0630faa044c006921d058e038c720400580664d44019800527163a9c9ee403f984e0ffc637403380ee001401980751dba4e2c7668ef50002383c03587910f0a1f7c3ea819f07c602fc77e86f7007e3aa41a0832105ca2e2201fcefd0fba3b740008e0f020e01ac3be87850faa012c13f807f05a61b9c01f81cd1dee1f4c3a88bb51bdd02fe035836f01ed01d60008e0f020e4e2c03587910f0a1f7c1b0807502820d14023925b017b0f8c9f482d480ef02f401980052716) (ReplayFast.packedGroup 6 0x284e03680690b3217aa506c06d00d2019c7b58f410b8e3d924aac43b21b91efe4aa80dd01b601b4035806900ce385c2f387bf1ed63d047a88f650792171c70989cc8f7f01a44aa806d1c2e179c06f80dd019a01ac3df91e70ff61ba41c7874b141a284c701899d05c60bac86c4e0380da01ac70c90df1c061cb44d14e1980d601a436590e10b8e4002509c06d00d245748a685c7208d28365068a130f6a228a3dfc9551c2e1efc034806d0bce037c06e806b0de238643a582e321c2437c80090e30b8e28343968a129c331efc3d586f11346228c4ce4e1781be036c32f4e0d836a38340d68e1583423cc2706c069036a019c596cf3903363cd20dac1b5035e06947db495592aa036c06f86170cc201a403384ef207e06947b449558c5e255246bc8ab11ad255670a894b12aa17c406f80dd01b601ac034844f08762cb48f98661127a183421c8e0d129d385606e80db00d601a4709c3df0f8638461f283a10899383e236893e9c1b18d433d4e0b8e420a9c42c81f89c1301ac034839907c9381e703840307fa25f2703c94707f62512702c2e31ebd380e036806705be0b8c7ab435b85ae0e8415742c186b60b02700c01d004600a4017916704d9122e29f851709fa122c44d88ae9bff292c1ff8a428a4f149c6fec47305f937ee14482ce82f708c408c817a9bf3167c6fbc4810f3137d606680cb08e6015c01843538376063a031c35300c537ce20183fd174137c6308868d11da45ca6d3c2210e12048c90d4da5869e104437d4d5985960f8269cc18f07d134d603582d1004e039a697c7af0f9d34b62cc8d2b8f921e62694c6232415349e34e84d49a4b191434948818c6a220268ec6a1060a0bc268dc7c90bc9344e1cf815105f533ce394869f0df533be39180a7068533a624b84a90061178e047808d0bc5320e2608906988302240468721054e0d125c4c62723cd2dc637b90da96bb1a6c3ce9182967f18bc8f34b3196623dec28b8f749663146c28e902a965b408c1e490dc9607239433e48578c2e215a57cc62923cd184e30988568027004c01c49418c862502549c57f0d2d2a468b787f4944f1dd40fd81350a05288e20e84fa9443192c29b4a1f84f6089c388874a9437189414a4a0f8e4e1fd24a0c71b1281276631f89e8939f1f140f4496f8c8218244164941811e02242c285368d731a74269465385ea02344ec8653040208147e3465393b202240468f6f03fe3e32223c089004a005c04586b9043903de4e7894101ee009406a818d0326035c2238a2901b2035c06a80cb011e023430d88570fca1ff43fd82710ca608bc4b78a19144e288c3958259214528261a788190ea5278638e834293bf24241a749dd8c36215a4cfc37b0ad6267a4edc34f07a213524ecc089011a022c7c0904b04123f0a4e7c43713b926c640186fc935b47f43fa499f869e20643ab40f781ee25061fa89ce926b0224045864504ca088207bc02501aa063449a81930112022c4a080f704461f9c42b89d907e2269a4a0c02501aa063449a81930112022c10e822102aa1f9c42b89d907d6272249ac089011606fc0e1821c926320641a74809901224aa497c8c709f51de63cd8778925b0d9c14382d092530d84488492780a602b2491c1850b32095c490c4d70bd50a3e3978359126e2402146c28d051e1e6248dc7e30fba0e9c489c799051e107a488c27f05a1243e487866d0cf242aa487d1370ce242a2485c247082e0772480c7b50fe923fe086824301cd23f601688cf22ce05a2083c107009649122f0c933122911f62cf85e108fa1e6247dc4c5006123b603488ec8ec7191430485990ec523de34e84fe91eb237c073808b083d23ce3aa88f190322472476c06d0bcd239e37b84be83c308c408c81e091cb10e41ae48df811a0da407348dda38e17b446ac71505e1234e030946491a3016401848cf8d521f1c3cc48c981a603443a448c3848a04a40c948c18dfa22d6219839185de07d21c4c39101a20e22459c64b014e0892446c36308a1117622e888c915b1f6444a8651118622ae8b787f2915348ac3fa48a38e5a474a44fc42d1659226634d84d2912b16542f9850091271cb43fa43c58d9e0f1447048818b2a2202446c7d90be619449a5888b8cfa221e21c893c910317cc9a5850123ca24e243fc43b23e521f60aa820290f319043f548778f16080a43ac64104ad21ce39587f490e30da4227486b8e221faa434c78923cd219e3fd87ea90cb0d3c431c8190eb1217e25a890490bb23f422084e690b7041405648598f2a09e242bc7c123cd21563fe91e690a319449a584570cf9213e1cd841e9093231447184d50eea13ea423c2a705f5210e1cd82028dff24941e686fe9083061441ec7c90bdd20e61cc881c906f1f241f14835894a20ce2cc826c9063129413b41998ffe0662416c599052920a648b8806904f245c3e748258c9e4812410c61d04ad207e2558278903b1f240c283e2902b0a9c0e548138616107a407c72b0dfd20363ff87ea90171f240c286190bd120268f28500900f1eb43e748058d4a1a8c0184803879a24921c2c5ff0a0213ec09a8485044a14ec12985690d010e0e1c183848fdf1dec3f547ed84ce097c07347db82ae0a523e9c61d0d191df618582f08ef34dcc3e7476b861607d23b4c28105851d9648c88f8841b0964106476382c60a5239cc369082e))) (q (ReplayFast.packedGroup 6 0x342a7b5c3ff1b893da61fa8cfc9ecf2c8c1fa8b609ecb0e8422281f49ebb32a41ff8d7c9eb30fec5754f5783ea091c0ef4f5185263d0e34e8f41a362134a79cc3710ed9369634e8da48a47191c291855304ae166ca254f378fae1faa79ac25921813cce27785ac9e63053c0184f2f910e19ea794d44b0aa614ea524c25914913c9e2038abe91b7236c33e4b1788522c5a792c6511b353c8e3cd879d19b53c863cd87a1138d3c761af82d69e233c446634f198056486a78bc7a30ffa1faa78acf090cf93c4e2cf80309e230fec5fd4f0f830a11da784c253026a22ca783c7b908761fd2782ccb51e070fd46444f0187ea322a1c2c64b122e247c46284390709203e214880e9dfb1f042f24efb85b61b3a77cc5031def10744744b15885a2c52773c4291dcd3bd62d080309de70fec60e4ef18e5a4852777c2450252077a646c3f5191932461fa8c909dcf10b458d4ee58abe1d226fccdf928953b8e34d89da9dc30adc76fc9050ea53b663da872d0fe50b6644c875505b21b3a6c9ced91b253b763e086170bc9043e087838e9db711141f14ed98e5a363276bc72b0e5e363a769c6511acd3b46395872f19b93b3e01883a91d9b16843cc4ecba2de4d2a764c12107c93b1e5cc840519a93b162d0818910793b0e1f583fb175d33de1f58cf69d8303f497c48678f46219a75fc01d05651a4e3ff86929d7b10b45874c0f87f6303a6f9cdf307fe3aee1f589d68ae715cc2304eb98e56396237fc7290dfd3ade32885f3086e096470bd34b110e385a75ac41d123e201a759c4d70a751a062f9813d04b21a041a64eb18afe18a43464ead8e564852754c42d16313a2e208893b0fe912be25782a904f13a0e3cd879f196939e639689009cef1ca48ad4e4f87f62f720e7c1d309d6073a58bc42d162d38fe214842d12c538e6143836705ad323e1fa8c8e954317e45504e07894614ea696ca8707ea29da487c5f11a5a19b433c890f0b563f32696cd2d226619bc8534df3938e369e1fa89b496130d64414480f885a108458448039006203a696c5ab1fb219bc7e54d1d8c8a369a503c54d140d122e233848a915b1edc45649238c1e248a63dc4071be528763d38d2c8b7303c42dc409781e2025a410c641104123b61248e4e912b25bc47645ad8c96381a26dc7171a390d4e11f8352869b18d444a403980c200e2000c0012359065e04187d5010e3a0c8e38e81010a39e49c58e7709b63a2c3c68785143904763eb81cd005a1f5493080e32896091c00140238fae00843ea80dd05ae007c06d921d18f601a40338141023a046403681910046037ca2581970a8e38e40358145069a38fc0d886630b8208c400192eb25ea16b42284ea7873607d2728c2491ca11dfe368877e9427183450946138ffa184a751c24903e53a863f487e50fa53a762ae8efe943b1b2c36e8a1c9d3315ac33d432da2fa0cb274ac3a107c13a4e14d84d28c3f187c8f34e918c16095a425c90510471cac3aa44778c32179a17cc29911310b16471886e816b00ac00c82b280e709fc1694037879206941718115006e11dc0b980c3016a0b1417c807288ef00dc171884b2376491c41182c5016e11da747c5eb1d1b1e5c1f24e7f87360aba13ec4650979018e13e80629cfb01540b6489f8842227a73dc48911ed39ce31e863b167539c632082949cdf043c086868e821304241c74e6b883e0cc42874e699b2212246b045db8bb6485a733cc830ea9399633c85748df303fc37c4e63809204840de81689cc331c42448c4e9cbf0a041584e5d8f3211d472dc6ab006139663d691710fe5395e31a8e558bfe1de2729c2650fda19540c74315850e0c52728c1312435393e2ae865e9c771c543568507040d1d1e32287ff1c751d163a280e50e8d0f1634d88990e5a0f123bfc7870efe1e343c982891c9b0d841684e4b9e6e06947de4c7d8bee17ec2fe8d86940f020c03285c3046a31f42ea49f9940e27e42fc89f2940f17fc2fa8a069c93164427b42c18d960b02723c64704a1391610980aa8d03231446c868091cb23943404e418f26094271fc64f00da01a4033878f0f0a05042f785cb140938f6396843b1201248e3e489229c771c743f54e3980ce060c06f806b00ce008ca26807580ea065a71acf670a3a3cba004c8a5257a46ec961800902e938c63c987870bd538b63d491849c530d4428cc0830a31389e34d84d49c47191c4164e21806a483270ec7ad0fe5381e39180a70a7526664cc8f351e4a0804799499993323ca41028f42933308240ff8f26930f036c066819504e6261a2e4c5c91c3a381c4cc8e1f8c5e0fc44a24e078b9238643178e069c3b172406d80cd003e00540ca8273130e387470c862302d538761f984031301386e46288d91c2f18d433e4e13826a383612981ce933318bc4a5498780d2019c70645c98b9223b670b88ec8b93385c2e447bf8b2a13ea2e4ce130f7e01b4035806900ce3dac82190e122920b8c2b4806d00ce26544c785c909ee1bc437786e9090a268c4cc899d0ad61a6c4c384d5093e23a44c5841d0c6a13ea709c7bf0ad201b403480671c26265470b85e7131e17cc4c584f70de2127c4d1856b130d38663e18e089c270374066806b00ce385c70c8f5105d6384a70cc0dd019a019c17182df1eba1bc41c74e138de20e3c86c4a138f82284a701c37d13a90b7616c82dd1eb5) (q (ReplayFast.packedGroup 6 0x192429c857b075a28943958a09056a1c7c32485391b3a112c333866b018a343c90987d121852896051808908961c7c3248a251bae1c667728d0f103e08548e682ac8af719246e98dd518ea1b846cf8dcd0ca21edc45143918c921f5c36f87190af6374492f8dd50d3e1cbc147834f0866495420883909e5f19442fc8f2f1c3936666a391eb153122a632481570c4a09da38cc71910cd22466e084a51122370c395864907fe371463a91c318ca0dec6cc87b7252210cc4544ee58c921e4c35286a31e6209426cec6e30e89343e3e8827698eb1664306825691db1cb43a948918c921f5c38c88671ed50e4637e83a10721200e1ff8f588af719243d287d70b66475215ac08f056a1574476865f0903038412791de856b0eb415a444b8f4a1c7c8c243b788664a42062c7a50fae1c7c32580c4856b0ad427c91c711220edc22592850dc231649318c68889700fc1dbc891238e0ad43d091b909f210bc24083b7250a112c370857b0c6e0d3c492841122de40046e78d051b3a1cac3dc913e8af7351c9318d50889719243d287d70e3e12ac3f587d10a46095c13b853b042a43421dbd1b9056a2244240842f0c921e8427c8d0f069e0dd42088819089615ec395880318ea1bec179877708fe11cc1288135076e0c843aa4d0f8c6e15ec63a91c924bd31d62eb872b09f231d41f78da30ca247cc686c6e31ba131d66858cfd0ca217e472c457b9a120fbc6eb448189024a4421984431dca471c370928509f248446ce8dcf0ca21cac1bd8389222912061d0842f0c921e943d087d709f220043f5871f1dfe0bcc072802f08fe12041618f8d0f3248dc0fa87ab086631d4908857b25c1224615a91b918ca34346e1842f0c920fac6878d01085e1e841a7892522de104427c929108662242687c7a1069e10443d287d709f220043f5871f05e611fc1ff92191f1a343a686c7d709f231d493a91d924220fac686527589f24a4421986e1242236fa74ac3a11d292a361f583fd1519476621d8d00a3870fac6804d0d8dc2343272bc62724e9376e1fe8ac491231cac37d87710fe921ee1bd887b1122139c19782ef012207d4112843323b131d632487a510021fac38f83ff24bd0ad621482b5251e31d46bc8c6b0c6a1e846e3892b053a130444c8dcd0dd2395a63ad28f056a360c6ed83ff1bce31d414e842f0f42470c49584c111324a2270dc5f31c354a5e3968754a52b15ac432528fa3720ad46e083ff1ba63754370928ea5230e843e18e94a51f10a490487a106b224146358dcd0e5a4a361bd8754a41318d46bc50d18f261e5c23f850f05e61c7c13c4efd8ca2482215ad1b9238e0ffc93e928d1dfe0bcc2a9802f003a11fc15a8dc11baa3bf46e98c6b1b8e354c6cf829d0ad61944868528d87fe49f46e0928d1a523752946d1b90b361664a2580e501a6374c6358dc71b3e0a74328838d06f6067486752898dd2377a943c47305e522ae49287b50e5a194445552858b323bf2940c45725c149f63778dd4a4f7013c05452778c6e354a5afc63916bd49d60ab8276a4db1c7479b52378fae48da935c6371a9d49a614e829b17053bf63068efca4c719448f9525f9b8a18dc6ab525d8eee0eda92dc15724b30ff456152558876342a74ace9503e9494e14e8c6ea4a31f1c3558798a49f371431c8b60a49b101c54c4a7787ea101c53b52358f261e2491a5171874245c4091841ea49310ac6165243885630a2871c42b21c5490620f82af06d20b0a584c79b161148fe6618639161d48f614d8b86a47746043e75239853a2e0291bc3a1143948d616586dca45b1e540fa52218f8a1e6290ec3a1088607d26aecd5d168a18dc5b54d5d8c7e18e46ae5219a002378a72ec7c71cb9327690c8c9d0c7e2c4290cc6370c722c2a90bc3ff196148463979001090e2402906c7a30fae0e843e18798968f35cc31c8b46a39f473c40351f3a002121c8d451f187d6341a511ca2311d147b62ca8da2a3b3094c23051d7885a10ac57651bf8c7a46fa8e9c63b1935472e217829d236547261f78cf09caf31ac6638dd51b8210bc3d68e56a38718d46e051bf8c6a2d628c2c7d7230946e637891a0a35b130444851a98e5e1ed43f95183891221221d8c3b1230546868ca83ff23330fec5ff5195a322332a8c9c635198546462028b96a31f18ec31a8d4ca2e30e8420f8f6503bd436632190d8a2db162c34a515f869e24ac1e88885076e1ddc26951518b2a0cca7e5cfcb11d144fe32887f296530ffc59450e384b6239286fc7c707c9385e3288e16925f1e7c49750dd8f9206142f450d98b0a1a32855c8b50fe942963e284cd0bc93a5618a8e94a0d710bc83550a380a202c26fbc47f1bed41ae14e8f42a0970fd460f50018d3e1cbc37d4d3f8d3a276a5a4c48909a92cf62608e7a8a430a7473d441b81260d7420d852096732cf469f8b390c6e2d2269fc6390c7e34fa59ec63b0c6a18f459e4feb80a202aa781cb530c7e351267dcf0319f632d2781c3ff1e053d661f58d0e9d8f3dac763443f9eb22c6a106c43f08da0964216841f03ea076c219820d08c202441b983429fb304140554fcd89aa46044034fcb883a142a414c84910513f1e1ff8c8e9f870fec5ea4b91880a2e427dec5530abe1db27dbcdd90be636b270dc6511c360d327c9c58b0d193e363eb83a1119d3dd63288b0299f70fac67d4f6f87d6) (ReplayFast.packedGroup 6 0x10ac3ce864b06b224dc6d2887f23bb4bd46cf8cfd0e56477494852f58f6e4d2c3f984330e564a446834da58f3a10ac1a780bd07a20dec32891d91b3e0a74395832f11ee36949678e0f8122121427c92f48cff224449b829d090a238c47b40458fae192c4338e0f18da01dc46b863514d63164635825b0bf61edc34e872b0fe624dc49e88e3056e10e437d867f1a4e134c022848a91af01dc5358c5918d6096c2fd87b70e56235c33e4e0f8f3a1f5c3258867262e383c9808ac123e60ff46644e0f88560dec334930b1b3e2ac4395867704b61ee467e929108661fe47078460a61719a41bd842b0f6e4c6c97586778e561fcc49b893b127e0adc40c846d260e1d5c177867708c210cc21d929103ea4c2c3cb8d28a6370e6c98c91df24114c661cd837b08561cac46087f30eae24dc49f8677262b12d4236828e8cd30dec32886691b3e1cac3ab8905121a12d42369314a62f10ac96c93131582368412d85fb16054c4e3288da0a5b310ac1ac888f069e02f498a842b06b224dc447834f017a4c4c12d8b03051e17ec96c531395624c4c55f531588564c2412d828f07fa4762989c7b70e561fca147c37b08c20a3c97484e6a61f33141fd8bf6a61b1cac983530b8c6a33d2984c65115613a2e745930690cf1c6c43353078d3a1bf28f8d1f1198d244e3eb891324814c163ab846d0cee1182981c44111d54c0631a8d7aa5ff18d46ba52fd91c61e84217829d06b21ae490452fb8c6a32a297cc299149d320e6418758a5eb15a429942bd857a1b3a979c49f11514bc62ae865aa5df10ac63345778aee500a976c5031dee349a975ccc707fa2afa59ecb3d12554ba614981caa5cb10ac5814aa797ba100c55352e3998a32dc64d91d52513122494452db95624b661fe8cb6a5771f5c920841f00564aea968c47b00fd4aee01785a305194ad63ce8f42a55f17a42f585610cbd49f60698660a3131e7c31a835d083a1de43b992aea23f167c8c350e39a020fcc55d444b90fa2b5a147c43305de3a9a062c6ed08961bb414780c5231e49f46e08c651b861cac3cd8f2f86f610ac4ef4d3d90fa2b1a147c6ed051e112e225927d0f962002634c9070ea926be2cf84c509050a3e93e87cb051e03148c789af0dda35e46358d531ba617fc2b5879b07ea438c95d49af8dda03148c7927d0f960a3c96c879b0e5626bc62692d11a7926be2ff839b256a48643d287d725b6311c4d7856b223e23b47978c692312316296dc39b10fa49343cd92d0a5b30fd4684840724062b0295bc39b10f949f693e86e30dde0a3c6378dd107361cbc3768bff256e375a969c72b25a315ac967c37b0eae24142158358a59b2ff42018ac0a56f0de43aa8905256e240a965c3790ea94b262cf87988aa7154c77f52c5842a0bea8c4c7c523121e62960c40517b54aee55f92031a0d4ae627c84850a614abe9578500a56f0adc8b78390a56b057c15582faa56310ac62c52af826a080a956c6511db14aae3958f0690e3107c43882aea5530fec5fa48c1920a240c15b916f0fe61fe43b888c0a54f1284298529b8e561ee43f952998e5646561ac89370fe523c62ae82f6851f0a3c8ca48ed91da23c469746df8ad64592147d29907fe03148c78d571b8a1b8c6ea8c6f0f4210bc147925525350a3e1a78819124a0f341d0828f1ba21b7c6eb856b25510a3e147872f0d3e23028c7d18f254d4aa63958752a54f35cc31b8d3ca54b1dcc497511f8d4a1a8c88f52a3893609e2950c429085630ca94fd1c70bc94a761bc832aa5371e846ea8c6f1ba210bc1475299889646e4400528f8c6a3712696ce911a59120606a8480a5131654497527580ce01a40eb52639e6207d291bc06900ce075290cc08b004e4902908c18f07bd031625280c4863b19240ab831d124e088a649c69f0e521bf2543ca8707e6324a8f9c39b23bf058c10140c58dde03128ecc651196d03163248719018930be2158c2e94fb10ac5ba42b5885630c2062d1df056a058c0ab8cc31996031430285f914f9031615a80c523be058c8ec51df8c9209dc12887970be2031437682b50f4a1f5c40091df0fd5395e72b82af0482087a8efc6bf05f647666618ccb23924762062c6ed018947663cd8807122e0d648eac42b184d472631b8c9aa3870abc0fb808d1e61448e045808d03ed111e06580d504e6111a88fcf31006243460f79240a003400488f867921414006337866d21393dae84f911d0ce2448a798c3a7075200c2794c08b0112088a131c263044a03fc0e84ee584e60882748c3ff07d60ff45474e57843e088c08082729b3b055c324822324820c7400d80ac9a1f18dc6784a259e5214e2499c4331265267e3958e1c856b129415a86590b32192474848918c92395a38cc5991d2119ae0309298856b129415a457b958647ac6d143ad958247ac6d043918d3e1cbc4608900856b10a41ff8891056a1e843248391075a15ec335872b0e3219443db87f3126e24ec1ac881924be267c3ab86730c461ba43a2915c933f18dc1bd8c468e3319243d0866b0e561c6463a8d4718b218dc4cf47198f42497c637899f1aad19ae6ea927718ea24946cf916f0ca23b643708dcc8af71e843248d551ba6375c31b8c75124a36848b7865123521b846e743ad8f420ad41c883ad0c921c7c22585390112028c2bd88010b921c622bdc7a1056a0e4438f91d50ad2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47ac53b4b3d8bf217fc625457b967a0ffc2bd4b3d8af62cf48c84a879d222a1a6ccc48504ed15ee37e8045167a36642e08ccb07fa15ea6cccd9f0dfa011459e879d1996371c6d186510f6e0ff45618d99126e0d64979925e9b3337543fb91a9086636646e84d9f967a011462c4b3da3be1bf459e8d9e9b93182c4164dc7885631ba635c48511512cf62ff8b3d18d610ac8c44b3d8bfe2cf26cfcd790dfa367c5594da5880e2a8a6cfd203167a18145514b3d8f5a2cf26cdc40714cd14861fa85209aeb0fd45d346fd818a011437e8dca99fb454447046fd808a35d463c86fd19aa0a742178de719fa1e749478f429b331f1c74a4d75808a31bc0228dd5008a33f437e879d0c6a41ac6654d4f8f92481a37ec0450dfa37126a3c4891f9639ea37ec6fd008a480c561840317fd2c0e2cf88ce8dfb0114637804519fa2c0c68544878e564a6c24386fc99fb01146be46698f3a19a263bcf5919a9319e1ff904a98cb0ffc7804c599ede332a624c3f51871311e2448a91188e142a59ed2e912052c0e1cd86350f3a112c2158b0288970fcc2254ab387ea101c43e8a8895231e7459e4a8d87fe308a509c2ef0655240e3e791810d71235e30185f51565183638d91848a43101c544448b9dee39ea0b0cccd07f63002022c161008a03146de43179522240a0b0c161008a37020b0c31718ce122c02280c50a423194324860d0b320a540b0814f18ea12148f5844714261e8c3eb8cc3053a23dc54683fd11c20e8472e916f079a0e44562452191ae1e748c785211892398469f45218f3a235c8c7834f07a235cc66185211a990c5e633848b008a0c5c8c7839b0f3a19a43788c5898cf011463280450c96319c3eb88671b85319e63b804519860a743958c6698ef01141cd87d70c96219c6e1872b03f20a4c633c90d17e931662158c770e562e0c974890c96074ba47a1490d86fa399c35c448b808a122c9548cc291cb00ac86848d78852490a3abc69d126e24ec47184b5056e206447b832f0df6383c3ab488b926e238c35c46699ea207e2245c39b23be122c1cd91ef0f4603143e19291088a4aec0fc820303de0154472448b808a47bc871446d8de21c921dbc29b24710eb668483ed15810a3e44587f6808b0314022828f075a49ac6338dc71a9e11b466287a125a60eda236d1ef062e11b41dbc6f11b910eb60628045051e49ac1d68d9b1e4a1edc1db8cc50f424b84219843b2522340a1dbc39b23de2af412d85fb16061e7c8ef8d74875b0314977828f851e0edc37883ac876f24343ce80c5008a33f431b83b700ee316461387b708524b84219843b252230e21dbccfd0c6e1e742158359069e24dc1e8848b0cd221fc46b8d9f076e341a46bc6370f3a0d3c1e88359126e351c46b8891090a34fa6a3c6371cf60a7465b85f325c5235e6b383b719e919a632891d91b3e0a7473d88f71ace1214448448b86b224dc245866911ae4a44219934b25b533f664d83fb1791243614786f11219311e09a829305f523960c780b907c9235e5458cfd1872096c2fd92e48cd310ec3dc887f25c224f421592b1087247dc535448b8ca24c242018be6876f0edc9a5428f808a0a3c24585c10cd218dc8e4918f07fa3662334c79d0cd2311c6138c6b0ad610a43958a088cd31e741bd842b10464a546a9448b808a0a3c33487d90c6e18d493b91c91a8e311c34e872b053a1edc328837b0fe624dc49d88e3096a0adc40c88f7065e1bec24587568cd31e74334807718b2309c63587b708524a62334c79d08560d6449b86690e56331c6cf865107d64772334c42b06b224dc9678f070ad647743288d46851f1d3c3ce91ef051e47bc0228669188e18dc46b4669a5b218dc93b86691a8e1edc98c48c18ad62392022c0c50fae192c43388c11b92230406280451b4a3b0c8f592ff18ce371c662872b06f610ac3d089de9d87369446080c50cef19dc55e4da59182031402291ef062e11b697f8c67157a35d4215825b0f3e11b2460c7d70c96219c02288c107593686556840317c50eb63ce85c118da374c4868cc907fa0eb4980906a921b47bc96648c191821e74022890d184e31ac214869d07fa29ac8f58c4d0c6a0d3c1e88e9317012436460804506f624348f58da10c6a208c7884da1995235e4395875525fa2412486c8c1008a243431a92eb104710ac3ce8359120a0dec411490d8bae2a8c1fe8ca88917010424548c18fae192c433804523de0a3e18b828e8cff0a4c0fc428f851e29ac6268c6b0c021cac30b838917020df488986e90e890a3e3ce842b06f619fc31a835906ea223c4828441051e096c4118abe8cff0dec5518d7904b61cac3aa842b120a4c54486446d86b20dd44478441051d01163eb864b10ce03140228dc9008a031423691ef018a3c946338dc71b363314215837b0e561edc3d08ec30fe60e849488937127e2304219930506b111b67928c67157a371c6cd842b04b61cac3db87f3126e24fc25a846d051e19de1fe8cc4808b1f5c3258867008a19dc33f42b588520ad233fd31323de1e746368cc91ba63684215829d0d3a1edc1f58d09252210cc970934b260224dc44888e3090a13fa33bd1ef0cee01dc3ce8c5918d6309c3db872b08521fcc49b83590c6a4bcc626467786f610ac8f78da50c6a4bd490486770f6e1ee465b8d670cfe4772904d2f324114bd69798ed29b4b) (q (ReplayFast.packedGroup 6 0x1cc429b458f889e14a63b48ea684cf315c63185f714e9098e13380450c8a14a4131879707423b7c14a8157150d15f62f5868b0bc9098e29483ff04ce0114647852911e619147618263118e15f44038917122a238c8b7858f042209dc2428d27198d163e022857d04be1ffc32282af248210cc22180210b1e209434648c78f4e0114322896f0b32244a131ca770f4e01143ff860d118e21a4022826504c5231e4638044991f323c1ff8528992347ac0ab82651ba6230c10f4c8f9dbe14a44798267191e331c02286450d3a324469c827699231a74022864502ae32442cc82571a7312147e64c91808a19146648807122e238c693848504ae1e247888d38988f191424f857f241609dc2cd8c470fca14ec29882191b39323e29488f3191e14a44798e0f192136768d5868e988f191434b868d043246ac2994a8791e621a2463c62110d31f2c2038d2c8e030bbc380452991e6099c02286451dbe14a43ff88690f2e1e2c1d08c47052921a613387a7008a14a476f864510d225bc2cc88c712271f246cf8912918f23cc133852910d21bc45434869808a14a476f88f30afa0994434887ba4b2332a434c0451dbe14a413387ff10d201143ff857d23fe2aca2bec0450ffe1914348869710ba15f433145298a52375413388c7074214a44798edf008a191466592531b3a09dc24288f7098221ea6cec8f30a52099c92d8cca9567097c1088870918f099c4798edf0a52231a131c0450c8a055c6ce8277044a230c1318926918f231c543d1eb150d231e0228645118e2acc4618a871ba7055c0e94ab39ba6087a463c04504ca2a1a294cedf008a1ff455980450ffa3b7c8ff85288e4b01143fe91fe8af3071c27b4529808a19143eb8f170e4a1ff476f82670f4e12042bc896f18ea084429486968af3011413387fd0c8a1f5c78b8edf0e4a1e9c24088c703da198c2bc8697042221a64348e70985f10a46174f018f6a36d276fc2671d871874022470189f21c02296c0d1019e113a240c0450c8a1f5c438848104be14b26e9c157150d367e10881989893099434b4c4782ae479c54348c78c8a231c108869095671e2c8f3458f8afa163c47a4a998d3a1bea479d1f304cd21ee6e38c6f10f6375a463c2770a521a323f1c63b19e1099e3f183a10736319413347e384ce1f8c76f92d4807f1f2c01f47e384ce23cc55988c7008a2a641ff864523a63c042038a7f04ca1f8a54cc8c7008a0ffc3ff8645080e3b0c53f48c7808a1ffc3d4860d1532480c6e9842b118e493254cc7ff0f521834624842b1532231e3ce863b118e311a54cc40710fa2a62559c26715662a3413383ff04ce1eb46cf8b92a097111447a4ab3956636969018da49f970d8c2274df987fe32a2479c2671bf223cc793c3ff199123ce1338df925aa3ab422a88f29e2310cc7564df99bf2099a414c489105137e6788887d1bf13c467078edf87ea341c9018f269c1f1cac90a88070866245c70781f49bf3101c5604dd3880e29aa6e6d2031aaf101c55548f38e5623cc403452d8a5a0882314c62b0331099e133862907420e6c62c452d8c8a1fac2968d2499ef005c0b58f28996333dc6584629808a1e2c57c426784ce219c3148dd48fc718440cc462984ce18a44338f430fc61e746e38c6f1aae24ac54891e5053a311c66547e384ce219c6be462984ce219c314467f91c63b7a314cdd50cfe011438d87ff0fae18a22b0d2a1008a332c6eb83eb1a161f242bf837b19960a7402286110fc602442b047e39996011432287d70fc6099492c47e38d1e1a5c32a87e50fc637e48d2467f98de375c395867f17fd0e3621592551a16375c3dc838c90cf184c022467f85322432236cebb138d099e133846d1afa3d0c6e38f1084cf099c33f485d83da12023abc7b71cba1fca33fcdd5008a1f5c27e87ff0e3618a671691b88ac31ae4981832e89fb01143228dc718de368c6eb837b0f6e1cac27e8ccb053a1d5c3fa843303ea0bbc42e930689fb368c3db8c6f1b8e23940228645071a10cc92a82af03ea480c0f6831524210e36395837b0fea19fc3ab4267808a19143eb8867071a374c133872d0dd237321c6c0450c8a1f5c43382670e5e1cac3748dce84cf1ff43228eb11526090c33185610aca157429e857f0c521454332826722ae456c8a580fd08d215bc27e93f11171099e3fe86450c523ac4549824304ce198c0728565071a444a549c7fd0c522a4a7b7c0d30cc518b63fe862d23cd3d663e18af98ffa2be27a8c43b23fa39e27a1cd7d0c76355a236c0450c8a1f5c2368f169e23368c9448d569e034b8c6544ec384ca03d62bf80f48cd310ac3344e918b0e15e4073457b8c920a52062c28123e90116022857b018a39ec50d9203157b101c55e4e7b87fe331250dc3f51a0501162bd8045018a372a37ec157143515ee37e857b07420e6c63246fd808a1bf42bd83a11edd1bf62bd839b008a332a2bdc6fd0af539863e287991cb71aa472d40058e36127c002457b808a15ec6e24d3991ca07d4157831503da34e269ec72b06f61d5c3f946fd87fe1bf42bd8cc299a3494401846fda3be15ec7308cd10dfa101c69e4e618af6330c73086fd0af621f42028bdb0c062962730c6fd0f5a07e4149890299ab126412846fd8af6011437e8cd49cbb4d742e746fda3be1bf26ccc1351b31383e17782b7260d367e14c890294ef) (ReplayFast.packedGroup 6 0x191c0024b47a37e2d1a78cc42923ad12be39184ae903f1c7c40f4f178f423c8a1a9c12106a518b63e1862c91fb00bc47e453580c24a0a004c061001114ce29a87e90a653c462d5848e9e0b1e741ac4f018a2e42ea47fc6211ce10d961b288fe9dcb096431c867c8bc317844034329811602241944edf8112023c29c4ed3831238c2766c18907c929a64758a689d8705f41f24e83830a43743cb883690a71e243c5813282f707842e5885324fe05ea72bc95f07fa27224a4c40707fe252207fc0ff015937ce2958df2991b472466146698cd243ec22f909e93d318ec4f4480390063232729c43725c1392e3e485ea9c1f1e543c383e29ba70f840c0844c955b1eb45564dcd8c9e1a426d2c24f0899053e798814e888f19247948157088d053e3249167029e00c26cfc23d243536761d2921a91cb23946e24d9b8b3e120a6b9c17f0265359e1d08d4e90f71f24964453790f60ffc29b4a6b855629aa69ecfc3194934e68cc8cca9a5b0ab4695c27f1a9d233e1cc88ce99631cfc658876c9a3b0bd4195411f88423082060c1830182047a406c7d7101933e624e859b04a11cee39d82f099ef1f147664abb85de2aea671c08b011a107a366cf1905a90ca606580d51dc90c9e04786cc864b093c1574321864243a47d2832721990c86192832106523e82192cf9b064a432266fc43b086e30d265bc0cb01ae0e1a65ac7eb24ca0882658c35f06ca0bc2648c25b21812ef6122818e8b73079c1b18386818303045de832502e106be02085b88337392c0d7819b1e7d323e123921a8e6b00ac39a46cd88e600c22a4c5490d9932261b482d698f751340014c6d88fe0bf2633c797040531661f283e10496063a625c7a5151a1e94534911e95ab033c7b74abb8e4e0bc2559cc1707f6337a558c7a11d052ab63db8f00952706146a78837047f0db416841eb83d6087c11f8132951f480c1cc83e6951b0e646954a8b8e5e29721f3c3e707bd070e8f68d7c829f21a40a781ef0266087c0e18e5694d7461c47b8a6a951310ec56a4a8799820fec5f94a77886e348a096c3e5025a1e62535c14d040529a63e48ecc9227053401848f7873a0e7c01848f3849e499a475c3a311d514ae03580dd0619014e029852a8bb317642e8879891d70e94018436f86de0b42472c6511b45231e7698d7290fb344c17d839d006121c63e485a1074a1e62434c64922ce00c40a78294901b19144064867814e288242ec18507bd21560aa81fa90971e5c1f048238bfe338a3b4c2650d1d19a622a84572129183621b91628b534c2455d45618ac2115422f90a08ac343f422b90968a6f31ec2028a4e8a4314841f883f314c114865478403176d1416203885489fb2f941fd8cb4890f10ec21b8cea89030494093879887df192c37a43ada2ee088218ac4371cf10c3603480db089a0f7a131c7ed01ce027468e42138cae062c2f741e3884221920c6c5370bea180c558402184c617c40228645031a0e8490c88e503c61ffc38d85850c1a1a5c346877b04be0eb4109841f24820c5418680211ca60f920f1c2630be201146238263031a078c1f792d50902180c901840514b912066e6921687df063427e87c903c63754243826283c70634131848103c60fbc301803f240629aa1f7ca8d2406366a0f1c0450a0a1484793860307fe0fbc53f864f04ca078a290c6030742480c560866906f616a469388e3109514166d28df88903063427e8263008a141463787c909011416131818d0a0a13f43e483a1008a12042b044fd84c6063428284fd0a424b5a27ec263031a141427e87319bf217d4392c3ff196d1a2e96e87f289fb098c0c683a109fa17c4392458f8bfa2ab229bcaa30bfa359a290c2630be21c940c64505874217c402286450afe07e4101850f0422085434b868f0fca0e361c691a487f3365c56c85f71b75063613185f1008a19140c687ff0e36161430686970d1a1e0c12f887104260eb629b838d8e6214148d5418d84c60e340c691f3008a17c43228c9110d106361c6852118ce14841c68263031a3f1a0f1c57f0d290636022818d04ca15fc34a864f075a1f2c0f183ef9046267c2d4893711c6349a1d6c0450c8a219c3e583ef1e0906360c687cb0b1e32c20c6c0450c8a17c41d6857f07f21da40c643f98f2e1e2c1d4857d19ee01b48e384c51e62028c345418d91ca01140c68a8907d629ea0c6c645031a0fe4347418d8c8a097c438818d042621741fcc64f07f2219e67c8c8908560a743d68d3c90bb1a342f387e5238e4692290c263071a0e6c43e85210c0621561fa8a8a904b20942fa860314d1209662585fd14cd0eb63b483ad07fe329a3b4c7cb0b1f180c69643ad8bfa0ffc53d438d871a0eb462c4487808a12062f88854875b0eb41c691f1008a184c02287fd0c8a2be45498eb10f16097c327866301ca113c0fa82ef0d3a31b42438c38875b0114309838d23e201143fe86450f4615fc57c8a931d621e2c132825f0c9e1204109866301ca1574227853303ea1214177858f085e0a7447b88eb08820cac1bd83ac8b1f1a7466484871915112e46181d0871b0e6c13185f1008a15fc2c78867071a112c68b438d873619141c68c6e8d17128c299458f87360114322868b0d2e1a3c3f2885d10e2198c072855d0b1e4b148d2468b87360114322825f156621c417d82130b1e0394331868d0fca))) (q (ReplayFast.packedGroup 6 0x30026f8c6551be13f066c0860515513efe2ff86031589336e1fd8cda9f7b182c2f4488b911621ca7d9c7170d4e0bc27d2c30b06260ac215ec7bd057914961b985249bf71b746fd83d30f3137ee1b68dfa9f3711fca254f81890200c27bfc7a707c20f94125812d143a063a68ec4251a39212642488268163013c0584f6f8c8e12ac12b4a6994d200c21b2c56506c9320e64184de864b09241924f6d846208a411a8ffa98ab2df41be8c549ed71fa41104f3f8b323cd63e481850bd539763db8e5d0fed3c8632281de9dc31fa41a148958c92225207fc04701fd212e63d847300051d0e4b786410c12104e02b8256872f10f41cb84128e7715943a146bb8d4e1cea104c5850d7507fe10481ff1efd103e6da8ad30bee36420fbc7891095076e17781db081e07dc6914e158c8e09da709c79f0c7a0d623a4cf6d1f8208047e2474386e21d22187c743061e0bc2116c22d1fc911a623485470975382630e8e70835b06b412981b51c2937ce04280831f01369e2a2854f1f4d34ae2e39124992309348c645b781f616da5ded0011ed50d9e1438367059d29b61e4804b01a24912094c129177929162ad847900fd283612d8259148928163bf892904f123c623988f0940315442a2867a827f1c4c09f49f98f8a133436e49cb830a075a4ddc15d03f526d629f8570930f23dc018814904051f4e320858b0ffe1f4a4aac5950bea3ad42804953873234ac549494f8f3a1de43b88f4092970574312826c928f058c9004825904a29b42ff8a669287315c63c860114e920963028603189d099e4128266919f1ea4467467f8e5619fc35c48dd8e5a399c44c48cd8c8e14ea44ad16704ad1d5e7de873d040d1bee21982b907c11b262d085ea8b9b39e496e88988b9318ac3b445258d3a0f442088e0909a512de77086fa88db46ac94f421b84361faa0d3c0fd034d0fb610a81de879f0234044833f12f50f2613f82ce872b15342ea430d8a82171c2ea419b88f2471c46e86a700fd05ae046836701cd04fe35082f0806b00d4009806b00d20ffc09f83f507ca26d209fc0dd00d60fd44da83a1061900de353877c806b00d401b8a15027e007c00a86230c5e05aa09fc037142a00d44c3862f12a500de01b8013027e265432885c8827f271c09f83ed13ad04fe06e80db00d601a470883de806f00dc009813f00d601a42368df307420f9209fc62f006900de1ca8994806b037c06d8661132a01a4033803503aa00dc09f819b072b25747d285c8833717ec0cd413f80d2019c0ea898712a500de034806703aa00dc4a98605033500de034806703aa01b403585f903363e94506914921c2410c7df8fc7006d046e45291bb02e900d606f80db0cc2265400f8015027e05b40b5811b0ca228342e48f3f00d2410c03590e1032a019c0eb82e30792084410c90871f6603ac01a8524823726ec50285c9023504fe50285c9027e28142e480df01b619844ca80cd00d2019c50683cf096e25740ab8394896f17ec0d29042879f0ffc50685c9132a01a44e385f920860f3c4b18157128d0f3e4ca81fd04ea3cd21cac27103ad04fe1ca8a1482370ffc50a401380261f042e489950f863dbc328909e80272654009811b0bf204fc1cac3ff137504fe09f8275132a004c08d86050bfe17c400f801524ea059c44a894e827f004c08d8789027e265430285f90be227e43ed8952827f2654009811b0c0a17fc3e483f5139647ac4a5411b938e265400985f100d2019c08d82751ffe28542fd81d712b9046e009878920d617c44ca8f3f0bf61f6c4ae4013a142369c7ee85c9138e10a479089950f56004c6488a010c6a16542e683591199004e6d38fdd21420f3c06f85c101b619842e48995019a01ac009811b0c4a2574139825b2119046e8508fdd0b92369c06f85c101b61984009811b00d601a44e3899500ce28047cd813f08660f7a09fce171c26220208dc0dd01b601ac4eb844f12a9004e8508fdd0b92369c4e38f21132a32445008ebb0b2a18d44a187ab00ba0f0c3e38a33096e1b2c36487f30eae24dc49e88c5267210e41a6811b072a19f409f80129923369c7ee90a1079e18946d38fdd0b92271c1fe895c879f037c2e080db0cc217244ca8789019a01b403580691f864524870904314020f3c49e84391dca25dc3ed895d04e63242850cda71fba17248354fdd9b4e26547ee906b0f861f047b7909f87d626ea835c9c7142a3ffe3e48eba9fbb19444ca4da787fe3f744ca8da70f9219444dd4fdd80d601a41ff83f5136a0f7c21985e08fb719243ed4e998c6e3a6237ec6490df9046e08d81150a013f362ca85cc928f06944a34fc78d9639627e1c5950c6a01b4035806900ce43848219149079e24dc49e88c5087213ec33d84850ad213da7cdc9951f36037c06d8661142a3cfc500801f002a25740b5863102763f721e7c7ab0fee1fcc1e786cb13ae1f1c5194a05932a19445024fa58ca2254a7d0c06d00d601a48128fff0d9640727cdc65114293dbe32889cc9c3305b40ea49bf80d601a43ca878707c926564df89949c134c1c14982ef068128ae3e38e0885b31a6c49b89391276238c268881905b127463be830b24591df638b877c937f10141fd83f1145626fc70c89d09e7f17044fc8a010be628aa791d20105653ac63218eb0878b1ed41e245498c9e152239dc7110e750fbe05383ee800b) (q (ReplayFast.packedGroup 6 0xb647838e791db2307c219864f1d0530fe5bf8c25110b10a444245738ae617fc91248258c722bd22b9ce931866199462b85f318c618d43cf882518aa489c2b98c3ea44f0fc45c645739072480c2198b0504b210b42b94e9387f62e32442c29b0f3e0d3c49591b307a222142d5925d1d25464638991909a5b0614913919b11d634b2504c72d0c6a1e7c5044c5598aa17fc93b837d1719384e2168e12a4ef1ba493b837d170d49de300927706fa2dd2504c359141224dc9444b758dde2e1431a879f0e5a4a0c5bb8b75120a24dc3a992898cda3b625bac8e306b2226421482930d6e2dd2941c72d1e0e10ec49b85cd06b20a4c216842915b621545ba527786fa293262ac74f18a949d67df926ba4021adc0ac80b89c2f17cc70b4a0f8d321dc450782f0a4d317e4481522b886e4d2a68dc0c90b791fe691587f891f7163434b413b8276346c0c488fa95e310ac2108af09ec710c42138c4491cf152c4734f619ec6146c7b05029966240a2933c01b005605a2932c15f029a396a057c101015d497ea258532a4b70bd464952598d661bca92ac48925d93c4e0938f1299a30e644678cd0a4a7201415391fca16b048c0ef4fd9809e3f627cad0b50a3a3e52928c123047a077a921c101240f013c0554c7b854e21663f4920710b20bea435c7ff10d531de3d488f718f61e620f4c61903d1200e4018c768a4f09ec1a2855f0a4d48ee01782d5057e0dac71d5239805600641584e678e5a399c17c52358ad61d4a8bcc71b0ffe45e243cc7ff10f13b6e5fd869d17ed35c60af8d7090d71f54435473f83020e8476d45d38e7e174a916c8f705f548861cc81f9106e0a940c48030a4331dcc31e8808858b0b1435c4fc1830a18547df82cb0d6e3f042cf84cf0bd53f067e0919b80aa012c0ea4fc1806205247914fbf8732353a6b8c2a523b935a61348694827318f409c880898fb31f46b886030c0a35a26d5cfbf1f8135c663e8d711b55370e2bf919a9ae331f43008d709b3b4c4c6e148d791ae2b2c55785f315712a8612492f095370e846ce48d79536235c5524a9b8bfe2a8254bca97153617fc54f52178f121e5c1f1521181c20b42904c7d50e7602ea8ebc06b23ad3f1e2428fc6905b183c4165207893a12c42da887c873f0e7c0a68846883710c420d432d8862024c31f832ca3ff1ea43f54e15893e38528fec72104f147de393813e89f71654244863b09f547d638b830b04f5361e152816505f52dae5b5863d0c72361a8f9d28f1af9041608280a890cf1c8c43347f391ca1fca8f8c7950f0e0f821f6c12307d946fe07c91be91cf119c47351df8e8a1d2c2af827aa3bb0e6c17d51d784fe23428e9c35f071d4726988806287170d7c1c551c78e2e1faa144c28905a146fe1a892c2a373150411581a30b8e46e400588d2a373068c11591a58b8e00222cbc5410b2d46463508278a31b0f0c29a44b9874648d49284009801212e28c4c5c711a5461614682d6a3031b64168517d909a4e641635163a37a05e28a8c5cb058d0e2e198838a8ac7158c03f4f9b878221320d4c5c7035205e2760c7511d8120fe2a1883e91a311d446846cb849a063a160c55d1f350046365854f257a4c4425d80110581027604e8224a23f07e490090fd80aa05a2652c407159929e653c83fd080e32927dec5991f79339e5ed8bbd177310dc5dc4aed887610dc67348239fee19b47fd40f3890e10dc079843b1045250e12381cc904b20944a14a6791d620da520c18b02771f242f44137948204dc57a813b15d904de09b8139184529065338a41027a298a53cca9f07fe29e2871c7a50f5209fc15948cb9196173a870c5f309f9437611585c702f139962a08e6486ab02141aa48b980b212ca25fc517136a1bdc45c93f1097d434602b816c936b145c4da50c9811242341a250a182fa0752596c92d12520d12469c8d30012003c25c4247883e091c0fa4a1984c21a3a4fdc24924c106d64fd81b48a33010428c4a0b8c6a18e457149fb84b6095457341b594b2096451f412f825e07720d6c1b5035a2cb24fac599244126de32282650c5126a60b189f48847108c4db8425135127d63248f28928318cc4a081551e51279e047808d0b79230631b88c092f725ec2fa85ff141525ee4fa85f913f525c61ff897e92c3035406582708ca716542fa8500843b0224045821d12c225ec32990c892d71c7c850494192d618f431f863913ce25044fd496b92d618ec31a8967128225c24ecc63913b2250450c50c9934216fc4cd50c18c3a0662850c64709563b7a84fc4a50e3126ae320861d1061108e211842f1355423600b8027056527de3e5853693d327a44fb506b831e0f8a800c089011a15527ffc7e706513f96044808d0fca0d121aac3550a693f2638b85e293c3022404689e09f1f3f247c7820520993e2e06b80d51fc91a0e046808b0d053d4e1028f8a9393269c1fd89c8943f036406b808f011a287a7a4cf490dee3d4a7f2cce308990976100825c909f0234045884e9fbb052c0bf860f03a9390632384ab1c82207a7e3d23b1a4d2dae5a9863516d52d2e31c863516953f162af82fc8b7f023404785be9f870d1408180aa9b831a94150881e96bf2d7c6e049df8f36277a7d2c1cb108601547d2477f925a1dfc1784ccda2fa0cba638c4c90bd505de08a817698532e646668299185130069348c71052e) (ReplayFast.packedGroup 6 0x4ac47b8fb301c203944a581931b362a5c5248efe952f0a4c7b388cf085a2a5c31e8bd907e233d254bd2b51a0e2fec1fb8dd4919f233c6888405175d233e1fa83f11821026e02590e304fe00f453692450636032c06889110f8e026c1eb86e30da202e432e813125062c0c781409b8096491406889110dd2026a417c47f119d04c63ef938b0685041e016813118ed02765989029152e3de204dca6d0096491406889110f8e1b1408580e901a6033c065831b007a041c27690e304fe019c7b984f509c61b8c36886d501720acc18f83991eda0f8c09193271bf600c48b38f1308c623f423f81fd042e292404e83430fca20bc3318d2501353dce025924501a2244436a84e314da012c92280d112221f1c362810b01d20c6c01e810709da438c13f80670dc602e4159831f073248041f180072166118c58188cf11fa166c23f81fd0b5a088427a8645105e026e04d8b3120522a5e28f90388137026c54b903d25760f0254bcc7d152d20be7b8845f1ee50f06415882f257a0f0425d856f206a19e47fa50b394da012c92280d112221f1c06590e304fe1b447814f6d8dc61972786c7231b853a5e0328ec09d1305bc1158f6d0472415a740c45f2165170e73585c29c674a240b9425da20a42448328fa30cf209722dbc5f50bfe2fa2100c84d24fe4e6443084bb1d2e3c347198e81040216da743c32302f23a1c2e28e88a58b012c0e3865ca57715042a2853f22814ac686e9108a553198c34a465d84fe1972953d01308aa407a94fc405147d4a6e60e837b17194a663a8904ea52315143a88574a51f153c8be4355846e0d52944c5c722f94a0e0de812124e2063a93bc69704861a32904d209000506660cc858b0af139f673e90d104f114be2978732a44f47d42af877c822309a4088504fa2d637a46dd85f31b2d36be6ee86511b5d3f8638b86af06120bc2119d0dd20d108b61168231045608dc827422d845a08a41198ff2845b08b47f04f819f023ff41148fec9f0308c411590588b1f17d42c74d2fa44e1c3e38786da99271ab4357913e8ecb34bc3b28c929e07019c0248f80968b3c0c31e863b16893b062a28ec0a4bb2eb45db85ff174d31263f487e5189149461848290a4973dbc3c9881e9c2b189470a51a98be2074a69fc79d1a7d049630c818503a646a401585a1024a07a4549524389424642520c657148146e6044833e9e7311341b18f38a30b133479f4e19889a3a0a00fc7c92309005600a801f00ce38628d4c18503a6272c024816ca30b17ac8a8d21706da3a3240bc0d711d6205a779d0690ea24222594cb29160d205e3e4881714cd37fe2cc887499c3101c53d4b118c6a2c42480d16f1201336e7798ce0963737fc66d84071635336e1fe8dfe9723336c6084a85950a297c1fe8b9e950b0fec2018a8496cf0ffc5c845ef9bc646a46f3425b8e660cfa12ac25b16ce095456344e189c217ba3c1c78b0f061e443cb9184a27f052c0ad803084bb08a412e46cf8f6a1b3a0f4c7c503d115362a69150a1bb03ec8dc41a383464372732c0fb1cc927d63db913e8eaf1e9c4fa41a78a8a069a2adc7110ead066e2ad819a888f26a422340218d660082623c61d188d399e3128e669ad316346b452278a821752062c335018933563238cd48183488c06042098e360822187c6ab061d3cfe3078f3e8b870d8c94943958b860e520b5c06b02d520d630588349d631ff475842198432490a72bc21124a137ce0408df28e8716643a14245848a492a47ec02911f904b61d2812c8d0318f43404d478c76351a546c7a9151932c63888cb09293252472b42138f92084a290c5050a4103d632180f4a44b04043994e45820239128fcc05523f10976076825c85a70b4c16883c3069214d28f7c6430d2e1f9429846cd80d2022c1229172813b105c06780d1191e1b34091809c9d1b1e2474651838c861c7c2bf92a6a1b31ffc86c4a4989e613b42d647bf8d3617d43df425b84b62922424c637091217fc4244ef782ba20b272ac635254a3952418c64902ae18944184eb586e615a43ac443d8ca210f49704c4b8e5a2dd23dfcc4b0f7d399e0ad84a704d921fe165829090c721fc1be886312750b6639682d91db120263cf88089c7b063c31681929c4318f45844def892a095a66fc15703b1333631087da921311544844c5d8c76460a09cc79f0271315626687c50b321792626c6150bcd312e77b84d490f31e9c43c4c3f9d6a1efa61ecc05080a379a075c0eb1bda1cbc6f740eb8e561cb46f5405f8102017c0758e208b13092c1ec85889877261c0ac92008d9f1a7c39786ce985710c4049863f1999307e1bc8e6686d709ec103836b0e952dd618b875294cb191c12b457d8bd604842be4a0986260a42144c3e307ca0db414448858e5a1fe22b9c39918950af662a8573189a17cc30082bd141222143778a6e94131bbc62e488596ea0af444286ef1855221644286b724ea1b844a948858dde0fc461d42bd8c02307c15e88850dd218045048a7114ca30de4a986b694cb0fc461e4a09986e18045328a090f6a1cb421682d91cf238f466f91ef15dd299653287b50e5a0b6471e4c378d6e0a4c46e42bd910a17cc5bf86e918be1a6c3968755120a241c47184d111320af414986b7186d22162f986010c6a30fc4428c1f949a2dd65ba86e9170d22162f8888514c61ba461687b50e5a)))) (q (q (ReplayFast.packedGroup 6 0x10841be86b9235a118211dc79d07960fd41f88c1b17ca1a7467e86b884370f1c0c9845503b62edc68b82c505d9076e3d8812f080a17d44818bb283272ea42028cfe825f10145d3412b8b8e34ba032c0650a9e4afa079c7c70631026e13f84f309ea03cc03982d101c203940958665025e086c3c587c90cc2026c37692c503263fec81f86792085026e13f80f305a2039409580e100e6086c3e487c30f0e1e2c3c4812f0692035c1b7823f125a393404d84f509c613cc27686f3027e1994330848f005a120c0fa921b1dfe08ec28a8f6f152e076c1eb833b010a121c33690451d2e40d2247c66500ce0efc0ed83d708aa2a5a1ebd0130cda40521dfd13f04d9086e097812b04fe03cc168807309ea138c10d866501ca038400f8660867740148049299200d086e13f804b013603cc039823f025e0c6415986ed055a1c84114812b0cca0b44070892d1c9a01f427a84f321c6200419d827107c61e4410d83428677064c19d8bbd08b23fea18cc39907c508a637783e307320aca097c12b04fe03cc16880e501c2035c11f892d00e6393404d84f509e613b40258067063206f41eb817d030a3c8c01886ef1c02198c0fa8bbd0cca19a44878ce7080a29da095c27f01e60b4407280e101ae0dbc11f892d00e6393404d84f509e613b40258293057201bc033812b1e461bbc09f86ed025e0c641eb817d030a00c40fa8e010cc61a54334904f0452339c5f485f5181108a61be82ed10da45bc20288e50bdd04be04d80f300e6012c13f812b1e461bb41b7892d027e1acc11f82d11c9a13d427184f3032a13b48a8826d254e04bc80790151f72403480c804308ca16ac2478897113a20441df85970c0e10145f1872917c104be07e812f113622ec9488455204904be22a812e83bb16ac021848e825f3eec80e90212036010c2328f10825709fc079823f1c9a026c0e381bd0256115c22f900a82573fc422a8ff281e7026c27a84e309e613b4025827f00ce1b1437486e3056604ac0798f23038e0574097864f08ee1a540c981dd207a39b481a902d0a860f042cb903b257a145c45d856f01f63fe20eec8e503ba10145f441dd8bea4b020c9c64f032619bc4114193832640f2097c0f3025609fc02586e30566026c36b839907c63c8c0ae81c7059a02e436a86d10dd21b9c27a84e309e613b48718067045204bc0448339066a30ec59880071f6620bc0ee43bd8f6249a219dd0131fe219e480a41dd83ba0cec8098ff1202a19e461e433b88be3fdc7fc92991ff907760ee833b077a117c7fe43bd8dee40ec94c90388677117c7f741dda006406437b9010825f09fc02590e309da026c27984e300fa13d436b86e70dd21b8c36886d501720acc09580f3059a3c8c0e3815d0452480c18f829300ce0ef43ef833b0e2e0cdc3918b3907820274097896713d627b421692b4825f02741cc83e302ba052490186c5032a30ec598846322e2323c0ed824f01ce14f4344812f20263fc40ee9014825f02741a88519209e04ba344c09d20823ff482281dd8cf2077228cc3510ea23fdc819902b1fce3dec03285188783023c1e043bd81e609fc02586e3056613cc04d84ed00ce0ef4299853b011e1f841e0c82f18750ef613f804b21c613b404d84f309c613d436b86e70dc61b4436a80b9056604ac07982cd1e46071c11480f302560cf404d43819c720d0a19ec6d504fe012c37182b324063c8c0ae86d707320f8c16686e90dce438c0848801000e19343f5422987320f8c901807d0d2a462c12787991d46042418f8229011a022477083430fca1a5a114d18b0cca480c362819500ce30ec0738463105e14f48f786f9013a07747fb9041202640cc8158fe71ef601940208e2883bb077407880fb1ee107761e0856f117622f495e83bd097609748138f770e1640c2097cff9206a4054816903b1fd23df41148065007503ce095804b0dc602e418f827f05661b54374809b0dce1b1427a84e309e613b4033836725160b3c9178ea701ae0384072834916620cf409781c70292055428881dd08c603cc9548aa081e7193c34a8a97090e03cc1c081938ce23fe2097c067009609fc276809b0dc60acc16780d7067a04ac598834901c202e436a8367245e4a2c37486e70d8a138c0c9865d1d4e0c7c03e84f509e6012c03388f708c6074c0978265152e03cc22a9014825f09c409786650702121c80f43818702402c3f89018890f1fc4820438181fa0e0481b90451fda281c817419380ce012c13f84ed01361b8c15982cf01ae064c19ed1671295064e033804b013604ac37180b90daa0d9c7d986d10dd21b1427a84e309e613b40c9866504fe0b3c1a480e501ae48bc15983671d4e4a2c05c831f21c6074c32e89870f2e1e4423184831dfe3c34321833d0d1240fc80b9047070303f42a28751252222ec45f92bd110612ec1c0901d080a121a0c9c27f013604ac16780e100fa13d40c9827103a52cc60f4859f1de92a8632d81dba08640fc80b9299208d064e13f82cf01ae48bc02586e305660d9c945812b0daa1b44374809b0dce13d427184f309da019c0e992c504ca261c3cb848303d2064c55081db152f407c8059021253240920edc455202a3f8c7dc9003201a45842d581da8327408c22a9016825709fc02586e3056602e436a86d10dd2026c27184ed00ce06f479188430cba0d9c16780f70f2e) (q (ReplayFast.packedGroup 6 0x13cc02180e909ea071c04d84ed04fe012c033804100e201bc0ee80bf047e0dbc100d12108ae42fa05fc19504fe1b8c36a82b31e3e456c8a390bf221e44d41e085c7045603e423291530a8e0022037c04301d2026c0b7804b04fe0a4c15c806f00ce02fc1b382cf245e01cc06b80e101ca1ba43718b3101720acc7d9815d1d4e198c893821b15d90776020807109c6010c07484f5038e026c025827f00ce05cc49682d1047e0dbc07081a383ba068c89284592185068e1e18195034607860918a9b03ea486a0d1c0fd02de08b40f081a30a823a020d1c0610a6a4b0c08c927f20f6068c82c41e1810a020c8314173878606540b790e304fe1b1436b86e30da21b541598155077203cc00387990782069c95d8f8103ba03f40b991572282437485c41dd8676444a0b9c08700c220ec29a9399023211a483d4109840e0e02038c92906c21b9c084404189c6010c07484f5038e026c276804b04fe019c0f086d70dc61b9c36882b300e201040e0817282ef118c1e186c50ace20bc1008e8682e70ee40b790e304fe05ac167922f01ae03840728ea71662198c08382d31d1207720b5c54502aa1b14393819502de0f0c07980070f320f040d3816b02e60b1c23485970b8e44ba0b9c17320e641b42338176834f45dc85a41778a8a07f482d907320da1d4407e84be82e71514030808304620464760853501e303ec84840418a8a010c13f804b0dc60acc0748155029202e418f86d10dce1b5c36284e309e601f40ca84f5038e026c0b7806109da438c033808d27160e2c1b38337018a3c0c1e180f3078214cc231890b067a19940b584bb0082020c11881191d8214d40788fa2808307f4839906d1f0603f4020416b914a4af48dd88bb0646069c0fe4071808609fc02581e10dc60acc1dc80e902aa052405c831f0da21b9c36b86c50e4e138c279807d032a13d40e3809b02de13b4871806700e202349c5838b06ce0cdc0628f03078603cc1e0820708c6242c71c844502d614f408d84bb114a46ec19190810346414a08dc177225100ee83790671f0e00ec83e40718d8a1c9c7d980711286077a038c11b02e608c40384173a102417483a906f1d0a171c2a78799058e0b04450827d20f901c6030808302320bdc8779129215e3c2c3cc82c12276152c47388af00e249fc41d817301f20f0c945910285ef153c0ba85c71e3644c487a879908ca0b0425d914f114209f69f888e682eb45f40ba411ba28a456489990831d12171c13e8119023507760308ec103b90b4e042808320c108a63e1822883c313d40218073013605bc271827f05a2007c07280e1047e393427981c703c2198c34742c580c2153c2e385d5237e429a119d09308ae43e20fed065046641320f0c6610ac10776883911121ba425a0bdd3990729042e06a884f089903a6536804b248a034448887c7021603a406980cb0786010c938831b007a13d40e3809b02de13b4871827f00ce138c37486e30da21b541bf80b905660ee41f181311bf63c0c8b3847f08c623f40fe817b03b72b54347417b863e1b5436886c50cb60f2c0bd83370b8a07840ed911103ba42520edc2c52292457489b875103b50b1611c85a9034242c416290c283c342ec0ee915882f714cc1a182071c72102c20b8e8903ca05ec04382d303c2456c162914285a744e489582c586a201920bdd13d22aa05ec83f41e180c2145c0f0846922960d4416241e191424af491488bb03c2069c84441e5a20a43fc888910b221a145c0f241dd834216a20edc59711424af497388bb0db626d47d5417780c2440c7d3913b215e0d442a5822b0075010e27a8043091a0b4c0ed8073009609fc791809b02de13b437786ed240209fc1b7892d00e63c8c09f823f242e09b408ac0eb25ae37e4397872b0bea36ca021c2d304fe076c1b7892d00e6012c16880d1248a3c8c09f86b3032a0d2407283c3047e393404d84ed09e6138c0bb914722123f5488d90f3225a03f408a85ab008608dc1aa8173257621141dd81dd0922118c28a82f682ef171c0bb853f222e44048769135046e03f4042854111a505de0bb8179046e3f4229fc465108a21341dd939903ba0c347ed448d84fe076c039804b05a2035c04d816f21c6019c271837f8f9217ac718878f0f2e0f5a169c27f03b60dbc496807300960b4406892451e4604fc35981950786393404d84ed09e6138c37786ed05a603ac1bf853e85a70dbc11f892d22b6444c8928fdf21ee452c2a080fd046e045404282d286ff08fc496856f0bde153c11b848d1fae443487a8115010a0dfc169448d8a9e24b43a890e91f9e43fc04281150086119416981730ada21141dd848c8bdf44743a890fa8adf450c3a891048a7f101460c41a9a37a06a204cc37706fa321a020c0410a7e146c2b78d33013117160428081010e3e7a28cc0f101f63e5a247c61d0c8209da243c46500c90f5e43d8a68879731f446b433ba5624262083c1072435076e13f804b0dc60acc32e81db073229b20edc04b0dc619743cb827f056602e436a809b02de13b414982b90dd213d43738f2306ce3ecc0f4894b03b508ee11d85c7209e171488391450ea2453211dc061058a172c8ac908722ba08ec88842c5a28641dc8a591050477020c76041db82de074c1298393108601bc467821b03b6064e0c983f507e22fca0edc23b03b633ac5db8d171a32) (ReplayFast.packedGroup 6 0x554309827481d327541f889a2818f037406f874b01b6113c066838f00da01a406389d3139a26043968e03203244242e39112818f01b421d83f1133a263c3968fa11a56446a062c06b1ace14aa061ce8d137e483429540bf8e3a47fa05dc2e71e9d02de32090c081671e74771409b884a109c582408786d21e0a042c7c3171101ce324827680df2cf462d85f5189d019630a8a1880c33004614404391ca0ffc020d1d9198500ee32085a2801f001c001400b83ca4052004c04b21c609fc03384ed013605bc02184f501d2065403e84f309c600241a480c3018e24441e486c50dae1b8c37386d10daa0f0c05c82b302920554079800f00ca002c0448339066a1be428880070a2a118c417803b0082171c8b184ba80830104884835721cd01061a5835121e500ee06380b700760104882834b21e100ee45292bd237622ec1918ef30ae1002e025827f21c6010c07484e300120d2448883c90dae1b4436a86e3056605240aa809b02de03cc03284f5032a01f427986e7001e02e418f83c30d8a031c06181c709da002c01d8061229644e47da870f008101860308119064638cc422912d1f524b9c36d4061a0f641c40958f888077031c061835706a2018403780730b8e00ea039d0650716416a037c119064638cc422927f25ce218412e838b1f3a1b6c875406180c20c8c426927f27322184020825d071643c2032d257034e37ea030d0690716417a020c59708d244ba01dd28f02f1003e1e186c5018e030c871800f1bf6069c030835706a201041c59103221a00ec8334061a10a456c01d9146808343d482e90ef00770464719400fa71602ec1ab8ed4801703a404d816f00120d2448883c904fe012c37182b301e61b5406380c309e613b403383c10fbe1f849c580bb0a760d5c0988ed4801309fc004823f0dce070400780e9008609fc0258009047e1b8c15981550292057405c86d50da21b9c37486c5245e0f0c1e983db09e6071c005864f0d2a138c04d816f08ee08e40ca84f509da438c03380071bf607740d3806f0a22118c01d86f90a2a08ec0bc8845109a4fc49cc854d008244ec05f912911ce43ba01dc27f0dc60acc0ae86d50da21b9c37486c50786193c34a816f08ee08e40ca90e30b8a00ec0b9804102d601942b6904f0a3100ee2a486e301720c7c3628239032a018405f803b023604642e5817480df00a42d1400f808609fc0258009047e1b8c05c86d50da21b9c91783d307b60db4005864f09c613cc074807d21c6019c9c580c507160cdc0ee81090ace412a004c09b02de09fc0258009125a0d9c37180f3056500262798043038e03a4005864f0d2a138c04d816f08ee065427a84ed009609fc03380090dd21b5c37186d10daa0acc0798ea725160b3c06b80e101ca041c039800f00de0f1c88c407380de0104039867111ca0fdc5fa4073878e426a037c5cb0325002607484e30136002c11c84f30086065427a81c709da09fc726807305a20dbc1e180e103c2003c2a180410b9600240bc80fd01f6213484a817b211d010602080fd01e101062a1823900c2020c83d81fd20a2416c3a88085107d003e0ca82010466003c22f90ae801f154411c85cb001205e405980f9109a49fc85d93990589002e27184f3008603a40ca84f5038e026c0b784ed009609fc020851500de003c7268073125a0b4411f8229010e002c11980f908aa4272005c0ed022a05dc005845f221905de22b91188017153c2e3800991a6002c0044115a176429c857854f08ca4692076c22b046e4272043c16f01c2071c04381e10459021e1e181c7010e03f407d90952122423c0d4830c810f15140e3816f003e039407083c30e4e06540258083010e05540ab82ad0566136c39086ed068608540fe811508be4152043c1950a8a0f0c04180610df207846f981fd08de1d4445b85750cca198482b90871cca41e2007c06f0e4e010428a84e309e6010c074819509ea071c04d816f09da012c871827f0d8a1b5c37186d1056605240aa83b90df203b42a281a3045603ec09881770f32003c0d38367245e07d40e6400f8082145403787270096438c276809b0086071c27a80e9032a13cc27186c50dae1b4413f86e3056605541dc86f901da15140b781a3045604c407d8067001e0f0c94582cf245e035c07080e51662198c2b0400f80c2020c043883b0a6a4e6400784bb20e6146c7c140878102021c7c24083810619aa0bbd38b023a000c0dc8197245e04648c6413181d2010c13f804b0dc60acc0aa86f9077202e436886d709c613cc0ca84f5038e026c8718067011e077428887d5023a04c474e8eff02ee4a2a0d1c06703461c1c0478b3103ba462c32c8e9e83bb023c3cc847f1e05068e28d85171f2103b628a80ed1d36429c85e879900e23e52076c22b01da3e9c6d38faf1f5a38dc2e381750f3204647518f8681db08ac04080ed034644c4894854f2311068e04085150a3a121c8a28f0b22761e64038c55d18d901be020851509c613cc074819509ea010c0e3809b09da012c871827f00de1b5c37186d10daa0acc0aa83b90df201c478f915b228e42fc89a8fb10f32171c115846501da147400491530a7a31b2038c0710346437489c851f1f69068e896851f1f5101c6856851f1f3101be27184f3008603a427a81c7013609fc7268073125a0b4411f836f01c2068c100404189c6))) (q (ReplayFast.packedGroup 6 0x109e31e863515cd1096213842515b517be210842b188517a61ff8c9c8bab03fc1124551925a15422e9c48102d10fde1fb8b0d0c7232aa2e5c7950511171e0c28c4c8b8b041c12b45b787420e422d7c1070a8d16ae8ef813e8b5318ec6aa41c983921a322d1c87318321fd22cbc5f517d915de5f185f517e115d65e2863f15c515ce31d8ae08adf06f4746456d85e2110c8ef455d8d461a941eb455185a20d841a0454f980618d45ef454d980e18d45f1454b81a203942c8446f8b6e11ba2a4c3ff19c1151e17388fe8a8b16643048a408a7b182c29e85e88a871e943ea86a110e11506496836f05e114fe0c482888a7b093c95745358c3231c226dc2d106de136a222c181088a0f7a295cfeb06850d2602681d484e31944772407381a6038c13840538c821e9c3ff815704ca18841a480730d2e49b402982248a4b10ac2168afc8a37146c6b585fd155103f63eb80fc8a37180c2fa8ab48a3310a492445178c6a35da147c5950ca218d472e8881051e04d40b78e0c839b12540e6451187fe32f2287c1bf0cd112fe017801d056104a609483de897736b46ec834d1b1112b68cf83de892318d431d8bca891b0edc5cb4487819e49f223fc42d165d01d603a80c088df2f5c2fc8bda88d3231c70e4467888611140734175803a05d21ebc16507ad11963238459052a095c24c82e688b3191c2cd810705ce12b413b44198d561e4c35482e70529105e2168af0882709840eb440b88260a521fbc63d16210f6e1328cde87af054401841398b2a04e21e9cad51ad10f361d28ec2825b04b462c43c9886e194414743c7969618f45b143c18732480408c81f8877f167c11c43bb824605a21dcc10701010e562198a0e87170e6c6b8881303de03c21c1c6091bfd0e062f88dcc86ff200471640c98e56032207cc64301f1089e177822686db1914132821f048a074a1b3c79d13b50cf619e850e86cb08b417d435791c20f3498343558b3208e2111c251004616742cd82a5053e00c20d2c0d1232d02768548f01216d019e04e81a500ce38d428b851f1e59020e041822286a30e3c19f434b9d6a16b2081c341068a040c1c743498c9233340ab862104ca1a44728821e867b077c85a923923b90046008837e867700441eb432780220f02191c011077d0c7e0088b30861b004464942f7802247e2173c011227d0b4e0088816859f004469642c7802230ea162c0111a350b060088c7a855b00447e0427d802248b213ac01124a5098e008922084bb0044789423b8022396a11cc0111cc108de00892648277004409d423580222162119c01119a108c600885d2845b0044468422b8022299a114c0111009086e0088ece8417004444a42018022498a0fec01106c9053e008814e83cb004419341e1802229aa0eec0110ae5073600888688383004447b41b980223a420d4c01110f9069e00888ea834700441314197802215da0bdc0111e6105e600891c282ef00446744175802223f20b9c01111bd05ae00888f4826300441c1412b80221cda08dc0110fd904660088510822b00448c340e78022039a084c01122e500c60088030820f00448b340fd8f5245e207cc72323fd03c6061877c81df0a4c95a40ed8fb220a2074c1551165037e31d848910921dc43b98a2309a9037662e882681b702f41e884e709a60bbc34c82f0819b1c8c0538344819320642928754818f0a4c09a91dc818b1e64061c0110191020e6cf822481031264532406d8022057c489406b821a474a034c121031d019e7b08f2a80bf1654404402380460bea02ec2fb0f2e39c201ac7292519008e3cb8250802b029c3918346802710ec70b401180260fd4202898100261014078806b00d20f7c7468433018a00442f886250c56265401a92030a56210c09a801512da22044b440158f5a10b4063888113150046034806b07be037406d8e1101e248dc09a806700d2075c0358e8d018a0f7c2198013080a0fd40ca80230ef61eac3e380152406057413a8011131618ec31e896512da25cc8bc85f51de225d2008c253002225b44aa896880231e6c036806b00d2019c02e842d25be0d744928359083245bc447820f04161fd4230808101de08d42a8835100be4b0c0418f3b00223cf200ac7c700ce03c403481d700d63a34062801307fe1e6c01a89c5002a099490588211c7e258c4dc8485094a18fc77189c08027030c00980f8818b01b403486191c95004e06180131476037c06e80cd00d601a403389a5071e0fc41be89d707be28ac51985af01d1004e061801301da2852009c0f1018601b403580690c32031407e89c7002a0fac0098e8f13ad03f607880c300d63efc07e40ed81e2030c07c80ed085a10844bb92b713c503b606180ed0dce28ca07ec9d707e2269207cc9c707f62692076c0c301da03e43768a2e81f31e743dd80f101f223841e8916f069e4d2c3fb8633132a193c31587ff1f2503e606189a507e20fec4eb89c711324ba429540f1818603c42038403134903c6061895d080a2512062c625246e030c0ae89c7018a3aea076c06b00d210cc1ef843b13ad0056034806703ae099400a40c793e618f43bc40c380d601a406180c681d31cb407640c78dd21bc406e80e901be1d2c066838f00d6019c06389d313021cb470180ed9c0a436a063c6e90de203a4034806707e60fac1f88e1f12fa25140ea81d7018e) (q (ReplayFast.packedGroup 6 0x209c257857484931bb401040e998ca008407785050c8a092202ec15d135500861fa8d0301de319419985050b4e0fd402e887b0c2a055407480ff00420db2074c0e90b0d169e28283f501de0ccc632805d10f60fd46818c6501de14143d686da80bb057402e8e150cb9017641f8c4700b9161e3f18cf48153484c05485870d2d0cce3e588cf18ca0e9c1fa866b256a0a4c69f879b124a1a740fc839319ea1dbc2d387cd066519ae3358c648e1731943d683a70f9619ac3bc84051aea17d40c9466b8cd6141236dc2650c8a055442a821f0526230c8d48902874f03bc2828c650583057463388fe81df0b0407783f50a0a0e9c4bb8870874f0b0407783f50a0a1f2c38588030c724bcc59442c187ea0e9c16085ff10290b062828c6505820fd436d84050ef21ebc3718bb0874f14140778c6505820e9c097c3f5025d0b061fa82c1102b10145d642c18a0a0fd463282c10cd604bc3e585ff119e1dbe95a877905261dcc0fd8135101119ae3e5842d084210147b3815512d50b06632897d01df0fd43b783f5058203bc3e5840524b903be07788150ef210143d786e30cd5205607783f50a0a319436dc6db103e205443046db91a61b6a160c0ef07ea141463282c11a0205742fc88351ed10b061608b088f67230422f8864858303bc1fa85051062207c16088e681df0fd4077876f9a1e3402077ca1b18ca0fd407784050a0a26044c387cb256a0a4c0fd813524ba1e6c1ae841d07ea1de43d9876f174d03be1fa850518ca26044c387cb137603bc4674987930e47a44304987885a2c9458f8b2701be2c824c0cc6507ea14144c0840510aa0a4c95a8bae930314146328155084210144b5c8430fb11b6e02286da874f25ac0ae83a692fb14144bbc15d1c2925d604689738112032c06b896d871e0d0a4b4c625094a09e43c9826c92cf238c462896589aa1dd428149638bea03724aec595070914a60468089068912be62082a7048a05640a48275093623f2122c2a70e460bec1228795254509161538c4105f609f43ca84ae81ff1854132864502aa1c2410f80ff03a209148ee8051015a03442968528928b1c7404690c8928710b47b348d3854e215202dc07b00b509261328155043e230c12440e984ca03a2423c42d0856235c2fa8af685830574160444b866a14ca0d4d2ff1b790176320862102ba26a41328225043e017407f844a804733e401184b10351209e38f862b0dc612848c1857f1b86291499484f68ccb209c65385f919550e7e0ab8ce3073e0b9a32bc2a71882382c0fc8497095207022aec96b1b8211647b744ab948a13da218c29f04f90e9e255855d11a6199472342c1858231041538657108e33e425881c0873f0e9c183839d883e091c85a424982aa1914132821f044a18ac1ce81d101fe460c2bf869504924aca02ec48f08620a7c02e439d98820a9c1cf88470f2a0e740bb91fc92273a74001490f860e0802485c1cb1d4e0a4c50948fd838207e2035c01500d6033247bc3451e3a0d1a47ac5ad03ca219a1a5c34b002923ae320909e91cf10b42148b0691bf15d41ac48d7885a10ac57a465d8cba2c8a430c42d08422c7240fc42d08562bba2aec81f12d6157472046579a2609d48fe87951b0d10564308f188717213c1c543db8c420f6a06fc5ff01bd0b663da82d880cb195c0324087882a021a469c59b19a9047602392c680671f7c1a380330689011e00c811d0fc21f5c023804901050e1631a838491a317fc72a45278a4e0bc2156c7c50559086e3eb821a841b18e4106441b8c7e106a3b7c76f243108ce3d482328a370e6488f440f8a36103a45fc399152522f631d8a90858331041604275988209d2100d123040107860f0824e8e03033438083ee91771ffc936447f884211fa3d9c7730f66140459048b7885610b457948af885610b458048a5885a108459a48a1885a1084595489d8926370a44dc475112f015c25948958862208211cc7a90b3225bc3a181510471220e6c58e1316d9042e06b810a90fb18e45ad487b99ea18f4591487199ea18d46804431894e12541eb81071c1110962128adf08622de2436c42914f921a6214842b18452186022811e90b310b45a8484d884210b45994849884210a464b449189222f6c31b8bc4908b333c31a8cae907f05744b7483b8c163152419c3070521163e2c78d6f0c062ada416c82d0c6a18f45b2482d9b0218e45a6482990522c3431d8b0a905318f431f8c98900b20145a7863b1681201631e863f1a81181e3038804904f17fc2fa8cb89047208c5a886391b09208e31a863d16d1205e2148b149023076409081d6900b350c31f8b508fe3182c41947ed87ae080a3a4c4a700aa09da1d4c625052a18946f782e684c33c946de41f184c21a520c3c3a90b42061c0f8813283ff1d240ff8f5320911f661fa8ba28ef710b42158ada8e6f10b42158afe867b072c1cd833c8e1f129c24a81c08e1733ec31a8802849f07e40fd815f0381092e127824b0bcd1c1e0e0806d04051b6e21584211869047e214842b023d1a461fa85748d1307e4101923921f915d62ba8ced0c7e2c822bac63d0c762c7a2b9c5750c7a15ca1e3cb4b078e35fa213c42714162f6a336c6371b7d19ae1fa8bb08a5714ac1a0410182020d0a332c59d02290d563d383548cc30b9c416465d8c7e33c232dc7ad0fe9181e31e863b1685) (ReplayFast.packedGroup 6 0x490c01041938b7e0082097c193080a3d9c4678505137615cc20b879b069e0f441ba846b15121eb44d68727025e00843ec83f5174a2ddc24484d508361a643bb84f9044e18320c9c1931436101401084170f5a1e6c2b98a890dda2ed41ba89ad0e5a11ac393813f0dc60bbc1cb8bb08327064c282815d046a3bda0c9c193145e2ffa387c5fb1df91a466a2809318ad064e387841703261a4409785f516111c3e28281f90f2e1c3a548ca530ca6295251bc4050ae503163ea80c492af0ddc8724951829a0e643d4829f00da08b441783ee929b255c4a8894d01be25624ffc08d06521fa44b949ef946e27bc92a89fe8a4f0c2429348cb8f62232a04cc099253522e615387a908ea22e48eb872312d929f64d38991131a17d41744985832e14ea10ec21d1309174e36885d281371c5c04d4a738732287435783d694e3032c1c79000816f071c05b496d8112032c4b64351811a022406580d706a129be31f884a8d63009c01486b086871ea42d8403d863600f41a14a6d8a96043a535c5fd14c22fcc2fd8c088df31be472281d094d305240ac803086af0d5c35c4a67871e14aa523c1090d1d1b0e8d786c2886326a40b18223094e12542188030942b28545fa4a41970a2dec5be896316fd28ee1f88d1494670fd45d24a2f87e2342a3dfcbe1181a2f446098bef09121efa515c1970a65288e2448ee28e1f1c3c4a54a1b880a1f6250ccd8703f20a7c3364605894a46422fec5fd0c0a17e452a45fd97d217f452c4a158c6e2f22509cae50c7a2f6247dc1c711f64912505c4a512950bae91c82ea90fb21f46de4a07885a2d4a4f9c30b073927b66d1834d1b8927ae93c92930441262e4c58ad893c71edc3da8dac93b748ac6dc46979b6a36442f98de2843308647ec869693af10b42108b3693ab1a6c4d5496b85e208bc35682fc877305941dc83d689f71f3c48b88c511c6240c44c8db11abe13ec6c647738ef21dc43d7884b19491d4e3cd835d0ef210743b987af0ea504a609482ae846308c41784693818625ac01841c983921a4a4e2c15102ca1ea401884750b891bee2e686fb078923762e6845511b9134e4e284d293a7057490049c587a224744e287ce939b27143bc49c79aee18ec6a849c58f5e1ec42038ab48fc7101c3f1436b8aca0daa082c1050a611d4e5a385011aed03a63a9856901d112ae255853093831c9c71d49bf8b3202041eb8e2284d71ffc2c5861d0c8209aa161d241058642d24dcc71b0b02233624f88cc936b292c31c8aca8587038416182469363195437b49ab89123be45a449a5814e124c786485b83ea091c227458f892a0f5a1fcc58f07f1213644f885b1099268e56b872b15b12606215898086cb1ea41b2499d89ca1a5a135d27704d61a5a4ccc611139d26560b2887a8b8b05942e2470381861c0c04682dc931f11ec8da92d093132624041498b8e5a2b4a4c4c0ad019e486a4c3c421152926062108c448b0f36542c38d2292fb3b5c6c9497b8f121e1c241496ba4761972382c0d101a61d2a381c74501861c1438180d70e1523fe6fb87d51dfd239e13481d691bf0c4432e44c3885610b45824325864a286223cc47909860daa469c89f0bea11fa461cfc3068115d62ba8d7c918326cc17a89e4916f189c14a87e723cd03b629288b701da235a450cad915a61734568489594e229cc2e68a6e89cf363c2738c5290f7041c44a48758d36212a430cde30ca236d242dc0ed1141215631c8d4c90971e747a04835a3da202240fc07f09ed1fce55687f2902b03ac3aa42bd857a31ca401c97b140628b42f98a1685ab0b5417047ed992213da3f1caa30c7a291a3b7c7b518950cee50f833a8e171ab416e91b50e951a1e075915c8cbb141c34345e395a636443008de289c31e2c3cb84e085d326244cd89a11a8e2632127c24f053e0a9438342e38fc21f7c3ea80031096197204dc5e3077d01e604d8f63166d016603c805885b70b6c17482e3218907fe4cc82e303fd0b6e7a282db1e990efe3ea86a719ee0efc01846f79bfa0daa36dc7d50d4e1d5a121c2432655008e11a802288e7095c3f4827880af015c04784730cdb07043f645a98c8e14e2175ce5f05b90b868ef82f085bb0bc4117808f018502ee05d82dd1e8e0b8486640bba1ae02ec863407985be0b8c03c405980b20bac2d4466b8cd60b7c1718f5a8cd73d3c17590d68cbb14ec77f45db805a00740b444818902146a03cc0791ebe1bdc7aa45a9a1a62dc486a40599e923d2a02bc05700b207ea2d3c2f51361161e17a8c568aeb18f45b044af81ca4bda1d3c1f9040601548ce436d8b5235ea13ac229034e28720edc92710b6076a124c66d1aa1091631b863f16b1082632187ff21b21614104927725650556320827710ea1ffc2c587d3033249dc2ed40ff961e18fc64d40ef961e18f465440e991c60adc69392b9153100861fa8021080a2eca010c02107ea0e9c074887a804303bc632850501fe008438f80e907ea09243cd86e30942460c6e184f902aa207c1ac834f120a10445da8cf30e5610149468b8682ab0914052814904e903fe1fa824901d231941d380210f362ed432b881f11be241449b836c81d3141407480ef0042319446980ff04ca0554322821f230615fc03285c9235600b4421921a86db1eb43958873066711543aa40e9874e008407783f50a0a319438580e90aea))))) (q (q (q (ReplayFast.packedGroup 6 0x49520c9d1f5244e0bf20a9cbef12aa2f820a3cc0517a2037c5f041118f4e16643e481851e7e399c14480cf898a069a050c29b186101f62c6807d022101c679f86d91a9d01be56a8e6e80b71b8c0c987cb0a6e016c418806e80b7064c3e5853700b601c403785ab0be2064c3d287cb1bf21cc42ff87c9030a3b1c2e5826504f2272c2798c4880b709d4038806f0b56064c37680a10e4247f402d810306461e1c1e68228814316ac0c98071232237e4050811f07ba2c22050c3a10f5a201c1c883dd0ef101c60c987cb0a6e028403887210b56064c24b84a90dda0c8c08180cf0e6102860c987cb0a6e16ac03886ed0952125c3908485032602844c783230206286c067c1a71a9d02862d5806f00e2033c3768193014212142b940cf8952125c39085bf0d421bb427684e9034e040c9288177028e4282038c485032601c406784150f96097a067c19300e2033c0a9811f0dda1f342f881930b561cc43cd82250d9d033e0a9806f0b56064c06781d70a2215220ebc6830be219140c9826503de05dc0f582910e61054e0c98153023e075a0edc7e50fb1075e1128b0882a7064c03884850b560e840a988070722075a0a9c6ed0b5601bc06786830c8a12a40c9848504ca18ac0f7817703d6193c14880bb0f9e24548b781db0e12054c09a821e852318ac1328d6713961954164807d1a6908961ee8df880e312140c987cb044a047c038825f9bf2234476341d78f96097a038c6a10e2601bc2d581930f961bb427684d709ca13a429b8df90b9201c4132864f0e4a1cc40eb859502de232a12fc54914f218ec20642258d421c4c24285ab03261f2c11286ed09ae13a429b8df91d8e01c431a85ff143508960378713090a16ac0c987a5101a12a419d83e8843f1f3c48b88c50a1621a43bc41ed857a31fa038c1851e6a179c0389216819f1914067825f03da249c11040a1926a087c3908645044a040c05041eb89ca1da20a9c9c71db20db2050d1fd0d4a1e1c3ca87930e42016c114814702fa07ac1a0405b8142054c02d410382061542112c745250e06143e484a9092e24d40d3862b0e421e9435e84d709ca17ac00881030521087e322826503de08948fe822902a6087a112c721074212a40bb8229020620ca0f7c3a103de051c0be91750265087e10f822503de02841144391922a45bc48b82b7185e0e4428c433b87421a843ea87a50a860cec35091910b7e1c4c1d0841b050e2042037c06f04eb064c4fb406f80de16ac0c984110bd209d423544738f4a16643078185094a172c239446b83261f2c23580bb0c061c942fc8ec688d716643e4860f030a129429e8e0f08e509d6208806f0b561f54389827512d11046376819308d6104440780ff032601bc47580bb0f961e6c492916f25ae10141ff8605173d10462d583a103261bb4235806f11d602ec3e5879b094a208496b87890f2603fc8fe8f191d2a0d3c4928433082245bc1c888731b9d18164dd845510e511ae302806e864710144b840ff87fe03fa027c04f08d509d62df91910a8609d215cc5990c1e0c8a037c19300de0ae405d88290b561cc4301c7cf122e245415b916f0b462c2215cc06f032620a42d5879b0c06203c3768359161217c43e682b88c070ffc0c98ebd032616ac414806f0dda180c3e685f10f361b3e1ac82b9926e23bc3e582b90a6d180e1d0882916122c5c40b85b70eca22d4756440d8f360d6448b92a50f9d01be0c99191090a0fa4037840d0b550fa6398857284e3360c1388b4e86830d041f4440d8e4216fc8c886a10a8610322dbc4291d510d0664492730681168e58b880f0b6e205a206c52702ed01be03781930a921034288c60307fe29fa206c06f03263c642a487cb1c422c6a05dc7b10f5e1442037c0bb03263c642d5879b0b462ce437686cf0be21eb41a78925081a45bc37b806f22d60ffc1bd89bb198d1bde0c982b88d9f064c2d18b391e322c222d1c1930dee1cc437b81930b563c6405d86ed0f9a18ac3cd8a37069e2494206916f05731f2c96b82b90866168c3fa84011da10ae60c2883710ba3a0c1d082b90c9e1b3c4cf9205086e34da37bc1931e3228dc58445739bf2286c1eec63b16cd02ee0c987cb017614da038c3dd00e2081a05dc5730d42464438985ab03261bb450484e90176150c0c286f71cfa01cc0e840bb8ae602ec2e3c40508dd15ce0c987cb0a6e46442d584d70dda1a8438981930ae626c42e345738e6202ee8c88485032616ac05d8573143737e461f8724931f101424849698c4a487c37684a50f4a25a413c815b02961e543c386a50d46172c11491b5131e06f40658e488b971e4c3c685ca941313b413c45a784f215448f844b18d3e169a24ec4e923f909d6258849d04e926ee39589de905315cc200882890ff0e8c43f499d86da3bc44e348cf9c7232241f048938f361eb44d6481185920b823ecc4e913390c4e31b8864829f0c4c0a7477789da13a40ec881121a116ae0c98c648acf01cc0e94103925a0b2408142918f920a4418085670bba36941f445678d1e159c08d446b9186481c06882d68327195c0c9441b941205da0c9c6b70326464401041938d6e064a113cbdf1772224c5f141938326089c24b81e081771a8438986ed09d213b41c480bb125a150416485aa872f16140e44235880e29745268a5b14be496c52842278d6e072c3e58193025e) (q (ReplayFast.packedGroup 6 0x7e014801f025d00a631281570fb622a42c984ed0052075200fc001003e1894733919b0b2600a60b787cb0e4a3b1c02185f91195007e35983f5016a0a4c3e582b30502007c3928ec7077a4b5a00fc2c51fc21cf417e40018f961acc379801f0356133408c87a907321adc9008293054a0a7c09a809b03620004012808f0a3600a41f784e510cd00a6065924501b200a44a684b30b22102427b85f105d1000635987cb0de6007c0d5811924021adc152829f03621ea4266825d028e0004208814d11ea004418fcc910275000639186b7053e0a94900825d07321ea404d84cd0f8e146c2ed83a71d8a098c4e790df0c9e1cec27484f509de1b446fd80010fc214c20a3c6b7053e0a94900825d03620e643d4809b052613342e087c70d8a0f0c3d68287029a1c1c11984631f1a1f7c467803d02e2064425e88a7248e018c0a283010be2240c55f8409028d0c0612e80110276162448942878d6e0a7c152920104ba0e64266851b0bb60e9c7628263139e193c21983dc836313343e3860b0b3220ec0a885eb2382062c64892450cbe13dc24a91b4835706ac35b81188357007c35987cb0de61f1c08c87a907320a9414f920103620f2c3188287029a316416691810da200240d587990b260c0432588f512a21c8c2728ede86031f2c1e58631035604d41cc87a90f8e1acc44d84f70ad21f2c1e58807123e10e448b88c5231e14041a088c70812473c552428787321ea43e383a70a36437c09386d1001206ac3cc41b18232480414f83990f961ea400f86b30de61f1c4a3815118b21b540048659050e1c8c323849f1dbe0f5c1dc817509de06cc0d8819f0a7636743a8923303050a1e1498947249a0af412284050bfa10b44a7411993ee007e35987cb0de604648c284cd0c3206147878f35003e16842cf92171d1a092c165828706021c8c294831f032e01ec25184f686031adc06f4287a33646d432f411982321adc35987cb0232112c0268723050e029c20087cb0e4a3b1c6fc87b112ba1f3a143c287075210043e587251d8e37e43d887cf122e23143298b090ca239642db83b31d720f3466342878e4a1ec41b5404d8e461bcc3e386251c2a191c023849f24163b7c3cb8459073e013414383010612437c28289852506065c04f841b01cd112e08c86b30f961bcc097920301be077e3e3862502ae1f6c45486491e521e5c27684a7044207540268287060e0c046e941939f6609ec3a08c6c82331acc3e586f303261c8c4ba86b30f961bcc0c987c70a3a077c9008135053e480c1498119092611fc3eb873f22e20c0c1938197089511fe5a385c7129e0e1644f895508fd077e2e387230f960a4c35980b50e4a3b1c6fc87b1077a165431a87cf25ae077c053838483bf253c40783a10e7e077c409451d8d661f2c37981930526189470a8047241605740ad87930f2e1c9476382b3073e0ef414082cb25ae2354369851083271f2c149819301be480c90088011672147419b85c722e21acc426894e8a3b25d49008149054a480c1cc87a90f8e046411d84c70c9a1fac79b8511059a4e2c53380d303ce23fc00145118f8e437c1f086dd03024cda06fc7cb03d63b1c06f8df88327274c3e582930d6607ac1fa87251d8e1ec41de85f90c6e253c96b87cf0d4e245c471819309be31ac407450b90ba353c21981a7010e270490a450581c206043c183e481d31cac07445039c7600c224cc6470092126428383350a7113461d086fa85a70b4c262801e8953116c1fbc4530eaa474473c40ef87fe03ba1b5c36b07530ffc1fb436b901e10043bc420b811a46e20e6c1cd0415088608383a88147192c0518e0682470dac103406b814e1c54325806b019a00544598221060a0c240878123071e28846fa853a892f21b41be82b488f3464c97d8caa88df1c543258edf07de141c127434197b62f8c5eb8341178911ae28384930d5a26ba21ec4c708f1106e37984cb09ed10561fa82f6882313a4799440d8f0a1fba200c46f08021992041c7170326020c19a827b05e2157c63643f5805e3afa1e2c3f5080a2eaa15fc2bf16b90b7e16f83c487d32c6431e8cb287bb17c42f043cd9e321c9c3968037102d0e56185885a8723127c0aa438197ea18e457243418ca23a62123c71707361dac185839482ab18740aa402d87360c2c4098193048e00b40ef433b909646cc34d848917bd0be64218fa507360e7217ac89912022382135c42d08522c4a0fdc7d50b322a3435786ad07321b6c4b7874303f6054438180cb04d5013e02788f685e71ec44b142c98e5a224c22a89de857f0ebc42542bd880e4a7a097c12f0d6e0a3a148c4890a050a3e20283ff172d07ee3ea8a7312dd04be3e58943080a28cc63281cb0f962a242828f6700421e6c31f8893124a1c9c44483f513062e8c097871703f607e40a4815907260b74177860c84eb1a6c26084d11df6226212fcb95184a0be465e42518e2203841b48230844b1a6c5374205949e2a0c17c8a62826f2c241c092de823b1cb45ce4081848a2cea026c6ab10fd012e35688de80931ab432e40478b36020200ed245023a0c6c025801b00661e4402482fb0fc21e3c02682511c8604dc3ea87d7057e3a94755801d0fbe28941798eaf1c4a14740238e75040a2d0417a8b2a8017179c005421f8f6e0a3a0f7c7b7087904e62fb813883d72d9c69e41d78c76) (ReplayFast.packedGroup 6 0xdbc494876c80730af43f1842d0f962734425869b081d007e4fb800580021acc002801f0d6e254c41c810b0559007e00280010d660c8c00f8615030a07a42668781242e3a348a88f0f04960b2c32a801101ce01ec473401f8f96007c30a81850f921bcc01487ff0b1626dc0978065024a01348bd826905a614d4073400580721b9c000800500721adc14f920102ba0564901858b00a6035406b80d902164aa416884ac80a7000400280390d660f4c31586b7240648041cc83c100a6027c2498208813f1eb438e82930292057409a87a90186029404f80dd11a628dc95a40dd8c56162c45d82af064a3c82061c7ad09f50296219858b0ffe0a4c0ae8135013e1ae4470916f0cb61fdc393864f0eda45b472b85c2813f2014202815280a7162c3ff871d0d6e0a7c900814902b2480c17c80c31962150402983df030208c407383310ab5014e2c587ff1e7236940f84039800a1adc149920102ba04d43e586b30072023406b8a7112e61c8c2028a7c8073000435987cb0c561bcc00292010782131c01c87230c8615fc24984f70a62071c8c5882e8073001435987cb0de61adc9008159029208ec1e084c70526057409a9203000200b404a843300a61eb401c890301ba39cc4aa8d4880a71ea4029409587321bcc3e386b7053e48040a483d30c56057490180f307c2060477781bb25060b34073810906b6106c8c588b880a71f3401c85f51ce6014c6a5888b1a91014e24484df236623a4469841d1f1a164c1484039806e00e44458606807300dc4458859256900de2028be0805b480c1cc87d50e2e00b441785110daa1c32002c725000a1cc401c86e70e4a001439880391bf216543d8832300021f2c3e780dd122e07ac15b87230c8601340298095006e4b5c052869d1f8e1c0201bc57f0f8e00dc6ac809e814b1f2c3e7891d103237e406e81eb122e1e7496b869d01d2240c99c85b7075e0fa4584409f809a15fc3e3803707c60f840be86d50a0500de21985e1242a193c39386951f6600dc1829292812b1e743cb83930f2a069c99c84c709261a74241850725ad014e00086b30f961c943d880051bf21cc406e81eb009a0c8c01c87230f8e0a4c1fa890325ae0acc0d382cb1fc20c3c86f83e107a61d0415d404d814a128c78640399bf216543d880010f961acc379871d0ffe162c4db862b100e037448b891503d60adc8b790d90c9e178472c88cb08661c9c0b7876d07be1dfc2d180ef1611001619180010d66001437387cb0072077c026812e80731904310841907ea1d242d781a705960a0401c83db09da22a201cd0df03021f1c1f083d30c823bbc20f851124e6135c26e86d30336132c04a86631d4214aa002c0010c821e9c3e586b30de6014c45d8155072204bc4078485052603fc8d9400180021b9c000800524020e640fc829f0072027c07d81ab004a037a0d5c7c9073207e414f8293240201543d4825d028e053406281ab0b0223d20d5c7ad249a06c40d5840508a6124419d41b1920603746ab41ab9b560bd420384051515051e3e4839903f20a7c90085db074e098c08cc81b07c903ee3738151073207e405d80df81aa035c085891107cd02ee3058599073207e402a87a90cda163c09d84c52382004492287ec813f00043738005073207e41498039000202d404f829f2402015405d858101be03c60a688f481bf1f2c1e58807122e23143188399074e09bc06f85e108660f7c16883610cd1037e09a8b4700e2231a05dc7cb0796201c48a916f122e238c3d6924d01ba13ec2698899048e35ac6c0922b1a4102d61cc81f9053e480406a80d7109e01a422683df07c61b5c168409f80021b9c00280390146201c48b8471073207e414987ad1206251c15e920100aa0a7c336813500021c7404f89b90932024419a8b5f04aa45c4452820e813f1acc0518947057a0e640fc8293249a18fc04f40a3880a17f204fc42d0ee500e6002839903f2000401c86e712a500e6002920102920574901839903f20a4c02a813500021c7401c808d1282213c4f083850ec24ad416e89fd12aa284201cc0010dce00141e0920102ba480c1cc81f9052604d43d68039168e171c3e78903122e245448f88c522de10e403884690e4e38ec1388d6c80e3194c2028be680730014900815d24062ce43d68149073207e414f829300aa04d4000871d0d66171c4818039014603c406182dd0662027c2a08070813f1acc59c82930f5a171c48180a305ba206c04f926e814710143df409f8f5a171c59c8445070a1de201cc0050f5a48040ae85c70f9e24548b7839903f20a7c000876106de00e4038c3df0376143a01cc7270866196a002c7cb0a6e000419186b3000a007c06f86e70646007c38e86190b0200a43e58ec71bf218d42ff87ad0072029c00a80cd01462cb428540398c3206140928253034a236c327880b1e1e13847418e8d09c64a4c496839d03a900a60c283f5233608ac0d3881b1a9d007e0c2860f1e7e007c03884cf0746069c15c82e70691007e08887e11245001600086e70f96001406f8515080200043a783c30e4a3b1c6fc80bb0b2a18d43e78917122a247c46291e108720d343288e590cfa19ec2e78a01007203ec7cd8570800b000419186e70f961894000801f1c2a127c9058581000a26e43c48797148a027c27b800d07c61c9476380bb086617e43e78ecb1229))) (q (ReplayFast.packedGroup 6 0x1e744e9811100c201dc0db92b51e0a24dc08e83fb06ee331c8bf892b10960bbc26086990d36097c170921d199e48ac64a41b790da0ad460f8518823b212c07d869b173901de3ce829901420a7408e8f2e80c31f0c37889d30dd206dc1d08061057610a41fd8f05126e01dc5c142bb98621bec616407796fe2e2c9568b8680c31ba43ce86b300c2028414a872d0f6a06ac713848511223c6403b9194852b48f461641b7823e3c1449b8295036e0fec5c141b7852a0fec5bf81b726950a566188c2d062a308207fc0ff189e18f457d40db81b64a32050c29501422e2a14ac299053a2e7a092c48d076e0a646134121824a0a5437487c30de204841cc83890d660a1c30b88570fba1a2490086b702be02e41a183e107ca10cc2ee82bf08060aec60185cd180d0aee5fe82bb0b9a2e1a15fc6b3112a0afc56485cd15890afe56082bb88560aec4718f051132145a15dc37b0856223c482846122ca19e43389110850f0e64102828705f648e40c7cc59103624441f180e1031d08161cc86b72402057c0a680b918b1048637482af0f3a0afc15d840307f610ac09091b104090afe43682d307fa2e4c15f8b9c85a7294c52d82bf8c6a21d214ac7c30d66188c37891e70fba1f9c37482950732480435b8165138a02e41428f7e852b2a140b382950576100c1fd8c1f15050a5614a83fd0df62e7214ac6fb14b5059e3cb83a3074a102c14a81cd02cd0aee20183fb14c50ae60b78a54855f0abc20183fb15010abe52c83fd17310a6e20183fb1485049614986b7024a100c14986b709190a1e933806980d208fc7648c5880d30f8c1f0921100d104960928286852317441ea4287949a0a6c53142778e5e0bd445a835684e30e947664269a4f614ca132c7450d0d098e38a843d0a0e120a12ac905126e053a129caab0c6a2b1a123c359126e24140a783fd02de32f2122caa907fa32ba120c2450c6e0902122cddb199d090665083fd153908ce245829084631e7431d8a2284571e744554219959618d4557420f8032102c3cb8c5884131e748d9892b076a13048f2896483f30c5c94641f1885e0ecc6408c7918c6321c39688ac83bf236449b8850837717cc0b741b18d360afa0d5c8e111c645bc482814e834b36d434b8850833716541d8805e83131ed4396834f121226b20a7c72d029d05be3db865125023dd20a7c3331cf104de19585870912358c68e8d1e825706042094127851a230a082c647020a16a2040c2450101030e4ed8d3a8003030c00b802700021acc15886b70645049614e92f8824329ec31a8a8081f70a748e58d9901f503fe31a88248103215404040fb8f3a457a061c0c3080e101452b40ef880e10145298a910c6a2962076d0df02423162061c0c300021acc93a828e8187030c14780ed01de480c000879d080a1dec07f85f101f60d3c35b8293256a46cc24282090aee049c2fa8b7f024a2fba093c4050f3a2df401b81259e5e1c5406dc72701b503fe000828f240610143bd87ad0ef203ee147840501da480c50940ef8f5a480c2e38001080a1dec213877881db0a3c4bb80c281d3034c2c1881e8187000407480ef240628dc09782930f5a03b407d884710961a6c3738405018503b651b812f05261eb43ce86b301da211c7828905069e46cc05e8405148215dc1bd9165065e147c5e385f5178903ee3598903129e105c17c88ae81db04bc14986b301da253a077c0e90f961c940f582f31bf103a607482c101d2000435980ef033a04ba079ced1198d03be320826502ae17541ed40e993a60004359819d00021f2c09781570c9222a437e8ec70e4a1254253831d0b3a1ec42fc89890f9e01140a78201122a010c49940498e46012419a889c81bf1adc14f920100aa21ea06ec4930092141c19a83051455030e19d8bce8053423401440b587fe10145ce40a594ca15bc13b409f8e4601ac066809b0206021c6a7409b903a21741d185508107002474640398c32049401481a500e61434081834710ba0904095401f8e2e19240ab88a90dfa129c24a87930b3a041c0418526800b1f548e34001803e1f2c00280010d6600e402986e70135015e3ff871d0d6e0a7c90087a90ec6151430483830c8221e44df821900ae49b400192732445026e01c801f0d6e0a7c1cc87a9054a1acc3e58001000a014c04d87c90526480409a84cd0c22027c046808f0196042c4b9924507c2000c39186d10eae226c4f48a8d09ee164c2b489ef0cfe256c20489a0813f184426686b7053e0e643d482a501361f24900825d10f6004409d8287031219543838237134a08cc47f830126ca4822029c7c90d6e0a7c15283990f521bcc38e87ff0b1601341f283e10312062c0858f3910f6203428d4039803e001401c87c700f61b9c029407b8732009406a810b20d5014e01c801f0d6e0a7c1529201000a000443d8053249a001c4d28706800f1f1c1cc87a90a360e9c09390df07c60b3436a86d90da237ec3eb800703ce0e3a029c001003e1adc14f82a510f600e43e380050f5a0a4c900839900a605343838c590daa01940c681b080cb1f5438b882f0e19014e3e3813507321ea428d83a7057a049c86f83e30c7e0b3436a86d90da210cc6fd87d70fba1f841c29293026d00e600f80050d6e0a7c14992010f96000435986f30e3a1ffc05a858b132a013401c83990c8a05342068c58809b) (q (ReplayFast.packedGroup 6 0x56006801f01b600543fd808503622fd200ac01f001a01840ab8015024209d437483fb199d055e06d800d02ce036c00681e302ae38541fd8c8c82cf06dc1c040db855e007e006801f0ff6033404281b101e503360b78166803f003431a801f019a036c13a86e907f632ba066c00d00c2005637484910a9a109c2a7819d03560a4c71380cd002a12141af810f0b59007e006801f0c6e07340f681570dd2385412482751aa907b600681e387f648fa0e6c63915ca06de0ab8e15142906c61fd8478803f1ba400f416f87f6100c53f416794ae0ff45cb40f38c6a2f6200fca85001a18d431c80610f8603cc8f387e502de007c31986b302ce06dc0d887190bae121412081ab1c4d06de081827f0e920aca0d8c20f18b200ac0e6416f853628fc1fe8adc81e7003431a8623003f091413a81ed1725003603087c30f46003400f83992402480c1e089d30d6e05bc079862f23ce1f74289847b0dd21adc1e0802f240204d49018399117e03240c0928309ee15a414981b7036237846d48b690d36165421689ab256a356c06e8de483631e7437d8c0303622d920dbcd810df636120b7c7c30ff61b948f381bf019103ce3d18061001a007c1e083990f8605bc8f387dd08f61adc4e992012406144c079802f026a1e7437488bf01924a0c27b8569036e04645f68b55036236ca0dbc79d17be363c5a681b186fa10b4432416f8c5e0032079c6b7078200bc900813513a6480c1cc87c30d8a22fc06481810d360a4c37d80f302322d5c2168231256a352c06e8db68233220422b8e1a81e70a4c42c884a81930e6408c8318803f1bc4374801f0192333c1fd8c02819303245cc827519a503261fd824d180d007e3e18061001a18bc37886e923ce1f9400f816f019216943ce86b301e633741be811f197a00e40148103013e359c6508c950ad6078a079c7c300c2003431786f10dd2479c3f280f3003d05be06480f30b4a1acc13a816f007200a4081809f1ace328c424823082df1e74144811f8be605ba079c3fb019316943ce86b301922e7460a842906b2082408f8905090a122401c802906962f3a064c79d01922e7c12a872d09520d62064c5a50d6610a4118824d17a603245f880390052027a064c4290f6a16540d8401f8f86003431791e70fba1ba437880610f3a03241fd81b7195e3374088837d197a19443db81f3102e114c97987f9003e03ca0f9c6e90de2465497080f3086e07cc64a41b781921bc40db827501b506de3e1800d0de218bc8f380c907f61f743748111036e194413a8cbe836f0b643788cc881931f0c006862f23ce1f7437486f10f3a03245cf8b93173a095408881b706b103263e1800d0c5e479c3ee86e90de21e74064811117c6091c5ef40c98f86003431791e70fca1ba437880610f3a0a541158c15023a1944214834f25c246540648433086e1c9c60989d1177d08ae00686f10dd20a540308429053208ac5f1429988521eec37486f10f3a1944115829917820a740f9c1f325e6007a14ecc1923290a662148e52852b1e745f6824717e107ce3e1873f074218bc8f387e50dd21bc41858813243a07cc170830d116d0a261fd8cbe82430fec66940db87f632ca006c0db00c204843e192010d6e0a7c15283990f461ba4034861710ae09740a3813b0fba093c23e847505124704648800d09ed097e2018aa91556049639792b508a60bd206dc6f1150a036c12f82750dd204920b7c16f08a6117213ac7b50e5a09d4483875505ca0b7a12fcb9701b70fec3788a85049a1ba406d424d8f3a091e214818883db0ff4529412180c21f0c0908399240228640178623092a479c3f385c482431f0c378862323ce2a143f386e902ce04841fd81250f6a1cb437d827505ca31a2092c4031505048631187c323ce1f9c0b386e90fba1f9437886b300c21e8c09087190b32372450e8485094e125426b8edd05121a64769824d06ce00c420a80ff051a246c1f6834482432a14157879d036e0d64092893703da04845ca41ed8bf64ab452d41b788522e545ce845b08a619444424125848e0ae2090c3fd14a904763da87b717d903fe2108429171d036e52d83fd1739018609086f10dd2018406d920313a6109c411882d183e03fa06dc0610de21ba409280db023a06741fd8845183e334c31a8cb2833b153446e854e823b04843e186f10dd218bc8f387dd00c2036c09286b3033a0e2408881b706ee0fec866811d19a6307c66741b797fa0dec866811d11ba300a08ec6750cce19cc84590cf1fa6432a06dc12501b60fec61888dd1859036e5c588dd170d01863e181210c5e479c3f286e90de21acc030811d00ee0e6490192750d6e49ac900829307ca05647318e5f01b613c439b8c1f0ef5036e03b839907c210cc1c48f05111e036c1bb866b08c23c1449b92b50f3a212c3b8869b141e4b843378dde81b71e7443a811e80ef01dc0db8f05120a4ad43ce834f10961a6c0f683fb198e036c66e41ed9826036c60a411f98062fb40dd8bde823b01843e181210c5e1bc41c486e90d6602841cc92030d6e49ac900829307ca398c08e84f10df61cda08ecf05120a24dc08e866b10ea07b2050c0a104be047c15a84d10a31097e7828905126e04741fd8c3104aa30b208ecb8b029e2e1a050c79d01420a54396825506b2125c1fb40618f86048431791e70fce1f743f286f10dd2) (ReplayFast.packedGroup 6 0x341cc80010016480c0ae8b6b00c627cc00786b911c223a48b7843904ee06946f1406396d60a4c03b400f9b2a36e408c8de6801701ec01e86b7053e0a941499201026a001c1cc800d00021acc03487850f0e003c1e580630162002c04b8085013a030c12f8d471ba9030e3be88131f4a1d8410a8554813b02c40668403130d025e3d4864b0b6603c2005c001001a01ec900813500c60f2c31886b707320a94149826f074e0eec2ed80971026107c735892d066a19ac279924509da138c069848724be512c042800b08be027204bc001001a018c058807793ae03ca007c07b007a1adc1cc800d0002251c0078051080610b45254051885a2baa007c00f052601446048aeb00ee2fcc95a80971835003e4eb800f00a301441498144810b100c54f401d803a2e3201ec07b0d6600f493a80070dce003403d803d24060004003812113a62dac14984c3010a210c09a80f2810b130c5b592b5021e05bc782884b236624dc3b8869b1cd2030c430871b06ee02120b7cb0518f2318c62b8eb71889043e03b810e823b31e4631811918ad00f6003800d00f60004359803d128e1adc9008293026a057c72f91f3023a1aec0228981035504768f98293023a007421580cc823b2e34215810e807b001c01e800d00f60e6400086b302420474344829309861b6c92792b502dd05c62018ad6823b01ec1cc86b3023a1a220a2c84b0d36100c569411d8526003400084c300f60e6492792b510961a6434d8a1d0faa37aa087c875182d033642587750d36033201ec00d00f61ea400086b3007a251c35b9201040a0a4c02a81350f0e1f1c1588e5f00c602c40878045239a3d9438882f1042e0854108875d1969043e4c080f28163100c10c406398122f9408c8bf2807b003400084c3007a01440318f05126e100c5658ab924562a52031c001001a01ec261803d00a20e6435981cb10860a4c91c805501723c1446c88750161014620189b4807b130c0da879d181201dc5358f7517e500762018a74801f06d46048077023a29ac5f983c91785001e03d800d00021acc028801d000e251c35b920100aa059c0ba83990f5248040a686b700aa1f24127859f018a118c14f85c1078649643628b03099e3e343ef87e1119e00f40b88191097a229c9238063028a0b3436a800f03060ce41c7810f13d6034c171400f83660dcc3a88cef001e154c0cf41758d6602e4158828523e602643ce925913f21c9c3aa89051b8e0d620b3cc1d08062b6200ec18524ea0f0435b859f03d2254a003c05100f6007490086b7053e059c05d800682cf1adc14f92010176051a00ec05100f60e6400680010d6602641c4815724b20484149923900aa146c05c823b0db60d544fc88c9003a060a028c07b0732003400086b300a2480c4a392010c620f2c09a819d02ea093c37980ed0cb2239436a806522ba268c395816682eb480c10287c70de50146006807b10020e643d4800100a2480409a86b7053e03ec3e38175029205740d687d70e7e0e74193822d066e0cd418191ff145619320d6cb6b0f3a275c49591e513da35f20bac0fb00f601449008399001a1ea400080ed035a1f5c0ba8a19000d06b64eb86b7053e0a4c90080070daa0f5c032924f03574ad46ea419d9bd2365c08c8dba82df2b5c0b3c40318350146006807b07321ea400086b301320e2409084bf247203ec3e3805102ae057493590df2506060c8d382f682af480403d40c3818630f2028c7c70d6648e4006800100f60e641378c59001202e4166805100aa210c0ab83d924f206b45658a4b04b23e3a0abc07b07321f1c137800d00020f8c36588e50ac1048635b807a81db1f1c07640fb801a4962079c79d109624ac3ba869b23ca364434b8500815b02b406040cd8bc620246c840b198b21f1c5698de316de1c3c6da40a18162076204bc71706161dac1068433127e4d2a042c79d109645fc8ca8699157501ee03d8001001a332a03dc00d0002466203bcc090c722baa030cc090c6a2f9200fc90510de0de494e8759065e06bc04b882b23920bb2006c6b30f860034013801701ae007c030839900ee1fec37291e705a20f940df8f2305f501de030801f001a1f0c3598b3f0732035c04687c30fca3e2c4b6926b07c10186378807b001a007c03086b3211a18b43e18351010a479c3f281b10dd201dc05040858c5e007a03dc00d003e021403d8990810b18b406c80d701aa186c32f86831c3101ee006801f0c5a265c030898d0be61bc4359800d211a007c06b80cb011202341c783cf0c5e0c82030c6b3001a423400f862d01ae032c31380850fce1fec7f28683088e0e3c211806107f626f2030c6b3211a25fc1e7838101f5007e00680d701aa00943e186b3019a0e64427801f0c2638f422683e2803f01840128017004e1adc158920102d20e6406a80cb011e0224046808b0f861e8c13983291ffe27fc7b587e11dc2479c372801f0ec224a41178a8f07ca1ac414840618f8601843fe861e80c3036406a801f0516197c3f3928509ae31d200fc7c300f500363e18af9001900561cc8287240201a414f86b6801b1bc400f8015001a01849018b4680c3007c00a80610d6e0a7c149920100aa00345a3918f01e215a406d840315820df43ac8c83120a1214471846f0d72094a06dc0f317e9007e006801500c2480435b8055053e041c4a38d290101)))) (q (q (ReplayFast.packedGroup 6 0x35c06a8025146a0b440858421151e47c413a8979143e28f451c89d92569001e03d86b3000e00f401686b7055a254a016c0490dce003403d8007007a012401d9203240205741e086b70f8e0e643d4802d0fae3e341ce873f0a2611ec181862b021213dc9418082805b013435983c10d6e1aa41cc802d0c56131c28882cd001204ac2268094805b1aa43e383990f521f5423d802c809b480c900815d07821adc3e383990f52190c02687d7073a144c41783350de90136354862b098e124c2bf8511001213da01dc049007a001c03d800d0002048437386b3009a48e425f82932406130c3e383990f5202641c482c1240249ac16390df07c20a0494181bf03060bdc01d80532146226c5a2807d00a2473490e84670d9a106a029d0df037e06041a982850f8e0f84029851103ce49ec07a857f0fca3aca029c281239a487475181b90d1d01463ce834f017a46cc95a81371909013635984bf0f521f543e383990d4e1e64900815d234d012603d803d2406001c1cc800d000204841498053240204d40ae804901f615d40e1804d00a2016434e8a0713ae26ac13b8d60809b1c743ff829f2402480c1cc864301f203f42c28067081a013491983e100ae0dc49a74049a40205741e0829324060e6402489f313ae0162029c12100f600f49018007001a1ea435984bf02ae05640ae80610de6014c06880e101ca49ec03f80630c8612cc331862b0b160192031c6b300ce12cc03140678ffe16141cb871b0719014e35986f30ffe014c3a685630aca15640e48643096618ac032c57922d9014e35986f300ca190c8bc8053269d01963ff86b3096618ac2c580630fd21db4037838680c7162c31587ff00c61ad434640638c560662030c6b31cbe48e425f87d524b21c448bc82c51f8a0baa02ccb452366212c34d8e6880af0e646e980c880a7478c31440519b2a37ac4ea8d62807b001c03d83990f521acc01e87c700a2014c900823700ae093c2cf8b03099e3e341098059059a0f841b886dc80b31f743228df10345015e900823702be053435b87c707321ea425f8e5f056202e486f83e10316015c3eb844d06e227e202bc18b0f8e0bdc2ec85df0bba12e41b886850422291a029c051007a001c03d839900a6480435b82a5053e097406f83a71331014e028803d000e01ec1cc86b30d121f1c1cc864112de08e42cc87430db618243ee88fb0d6e12fc05c846d07c201d405490a280a300f43e3800700f6003400086b300a2014c4a386b7240205340af820505260a7c09a80310386015c0b889a500ee3d0c02c405794c22fcc60d8be50bee351c4d28bd480a700f43e3807b073200340008053240203b435b82cd001201841d383e300ae1f5c0a0929302860684561405780f60e643e392010d6e0a9402b80ec80c301ec02986b7054a0e6401e920101da0b2c43d800680a701ec1cc86b300a61a2202cc2330109002e530800b15d5015e3d485d280a700f403d83990d66480435b80ed02ca02e2028c03d0f8e001c03d83990f521acc3ea86a7025a1e6416682cb00a21adc9008645040a01b44a88717105e01940c991f50e820cd408d83ad0345014601e87d500f61ea41cc87c70d4e04b4165800700a2120490040518f521f543538799020e16740b28365091d00f6003807b001a1acc0288057128e1adc900815f026a00f402987c900f60e6400687a900021acc37980b907c22ffc0b8807700b21f5c90781e70b724d3c92280ac80b31acc2d891790b26075c042403d80f6015c0038645001a1ea4359803c80af01ec02883990d66015c0a3868880af016403d800700a20034000806100ae1adc149806280c3001c02c80510a8a18243a1859912de190403d87c907321acc35b833d097e0d0c05c846d0fba0f8447d81e724f601d202cc0510f92001c03d83990d66016434487a912de05442cc87430189016638b81fb028d0146003800d00f61ea400086b300a2251c35b801505261e1402c80630e8e45e400e806702e20214030807788062aba033cc1b17ca2f54030c42b11790166359807b00a2001c322800d0f5200f2028c00702ae0184006800100f604d41cc87a90f3a016435b8293053e01a43c280630ffe1c7405f917910f218cc0e1805102e2021435c81d707a2281c1a7405180a2019a031c16701d6018c486817080b30034000807b07321ea435984c30de61ffc35b86890526015491c8641016e02e472f8c590f0a10348bc806702e21d9c3ad87d302aa23c402c406795d6305c1128bd480c31f540ab800700f60e6400687a900021acc03087170d6e0a4c152829f00d21e1c2a0807722f221e41d385db05f20f7c44b843303ce094492280ab089a038c17e82070e4e025c042875f00ce2b0a04bc2f5182d01de03d86b7053e1c5c2a08293000e0e6400680010d66059c0318077074e0f7c2198403114101de14f82a510f50186003807b0732003435980610d11018e46e8c1680c31ea4320803d90d61bca007c16701322052005cbf302722f92003c07b0f5200f490086b7054a0a7c005825d000e0f040c288391f7e254c2678f8d11e620f2003c0070dce01ec01e86b7053e0a94900800b04ba1f241498399001a1ea4000800f028e0534062806108062b0a030cc1718360184092400f80f600f435b829f240202ec005c00b0dce001a005c07b007a1adc1499201026a) (q (ReplayFast.packedGroup 6 0x11ec23a84f70ad200a42a582d100860f82014c00700221f0c00b86b70192060431683c10f520e6490081bf23ce1f7423d928308ea13dc2dd85691bee1f9c1a981350002274c37a83390052010e21989e304c21fdc49b88c509761dbc441402984c2158200bc0110c5a00044e983c70f860e64292862f23ce1f943ee92010d6e49ac09a815901920ac472f83e106864a0c14284330b26005c175837105c1005e1c4801713c600a46c58c5112fa07e2014c9e30f3e3edc97089ad0e5a36ba00bc8090cd62f72008c0010022005655e8c1108062b42008c3990f8600549008151031e1ada003c007002218b48d0401180b2001e0038043030a1f2400b80290e421e9437186190b960124029827915260aa400840498c321bb437181850e421b0426b8f3502063a3201ec31f09ed001e00386e30051001e0218029000e1bbc41886ed1d8e016c04b80751eba025431a8049007a10cc01486ef0086001c4188f5d00ea016c76380171492087a024c01700520184029804d0dde3b1c021800710623d7431a86ed012a2ac403a80970e4201b4154807b140a0f7c0c0817d009207ac536856b014a114c88e40498062037447a83ef25ae15a4024407b8052005c030800700da0aa4029804d0dde3b1c02188311eba18d43768095156201d404b805b0e4201ec1ef818102fa00c401e80a70c96292406e83ef130a33bc33592d709f20c0c17780ff0dfd01ee4968cef00f5018601486ef1d8e010c00388311eba18d4376809500ea0282026c0290dde3b1c021800710623d7431a86ed012a01d404b805b002e104401ec1eb0ad600f2024c4f90e521a7c25b40438a6e1bbc014c007002e00040248e7b02c219dc5c889dd0c361bc437480610fca010c01487b50e5a027c04d8083086615ac5ba40498002012473d86e9172101260038017000239ec0b086770092010c5c880610e5a4ab43288937127624f44628819087248d404192f3009a18d42f98f150699020e5e683fb193d010e60583fb19ad001e00386ed0085016e3928a868087005c00387210086006c01586a50542014c37186ef1412127425284a109ca3b1c29b809502da07ac3bb81d50ad614349128185067e24b402d4043800e1b8c0418017000e1c843d280430f92061454986190b961e5c3c883a51e6a04442718e7d03a9010e00386ef013a01d402140a58ad61eca03dcec7012a07ac2b5809709b60b441b792d70a9639da03acec7080243845434043800e1bbc04b80950e5a02740218e5900e9016e02d82db150e13f421f8681174101d603d8ab11d8e2a1c773807481431bbc04b84a103d615ac476803d150d027604180070dde025476380170c4a15740f5856b012e010c55688a2812f02d455940959e4e336a049c92d047e07d2041c5370dde001a008c0cf0021015e3d287930f1a1a8c02b407f91ca099203dc3a916d501b602987210b4d015e3e481a70a7e00c2029c7210d4a0a8413c4039820214aa003c001000e39ec3788b90800f005c00080071cf619dc5c889dd0fce248c3f286e90071001e0008e7b000e00045c84007800221f4024816104d6014c00381bb0099014e0008053000221f40b080570f42331202bc0010cee015c374804904d6005c4f18f2511560fec0f940658f9209c200bc28f002e01943168d3880cb005c02ccf590a6d00fe6438b731856359201dcb531856351200fc0eb1baa374463784b11a61005e00080171cf61bb400b80590a6e000473d803b1d8e3c9c00f8df90c6a019200fc01700b23b1c29b80011cf600ec39285f90f621f3c48e8819007e007c36f81ea80cb00fc76387250bf22c2421791d48077186403282cf00b5005e02c800117221bb402c80170a6e00045c8806d156201940f5803b25423b1c04c929519b501b63e4918500d9019625086e30e3e1e943e481850c32172c1678278802f01640008b9100761bb400b403b9d8e14dc9278635106213f200bc05900ca00045c883c30dc613f45588537032a4a84763803b002e047c660406580b2019466d8389013200045c892a11d8e14dc4188625003e10fc0f5807b012615ac715886480f74ca405780a080c724948b787f30e4e03ac350871323220bc4149804785de45fa00fc6251062129438f924b1c2a191c37180470e6a1d249bf8105003e029429184aa803f189470a864704ae11940ad80a503ee3a3414082dd01d2044c2554017955a018c1ae8925086a45bc00b8ded1b2e36ec827819b0ca227d43638fcc802f0d3c40c801f18c6005c6da401f915632046c88697052e165402f813d003d00ee60e8bf3182e00ec5d0407591560d6482781de80df1a84170406d88e6183c167406786f245fc1ac82ef120a4b2c393872b027e379a032ce931865018e21781f118ad0186378805280b31bbc02c40578002015a02cc001261d015e5cd87a1048e1ba46054053981e3362028c72d12624b2a01ec651007901367278cac809332ec1fd8bea807b19ec4438ed880771e84455402d84fe150200fc35906ea24bc220801e802f0de494b400d9bba39e46ec40078f3e1e8465640018d660004006807b0732001c013808d002e0094044808f01ae269c42789e50d6e0a4c1589201005a1f1c7e48a390216100c21083e10006257c95a920302ba18cc4a088b90dea2d12016c07b000e009c000800d0d6e0a4c42789e5134e) (ReplayFast.packedGroup 6 0x17451b8b090bea10144c64015880a2642006ccb7011a269c4f289b3001a10dc4ab400f800e000400780150dc6004200ac6e9001f001c06c80d50016042c00492030732035c06580011a6a0f840fb83df23e21f0c50f801114161bb45a38803109e0044620841701b2035406580d71a6a2584044808b001e016409a8b09038a08740ff89788023266c2028a30801f200c0418803142e280c5b5807900bd00364608a388017001c000800b0dde0c8c4e4400b93860fec4cd40098012002c3718399000e036406b80d50196009469a810b07cd002e00389490dde0026003800112b2100c4cd4007800e0e640058009001e1e3c3eb820300221b8c006401190723efc16682cb1b4a29a42678840801f0024371800b000e0e643d480091606003c006c0170013002c0038c37000e002c006920100a61f241cc80110d6e015400486ed07120052004d245001222c41f040158306115422f81170286484c0604011800e0034005804d24020154151805703b900360058007000200343ee86b712a6215c00a400d8016001c008800d00021bc400a400d8016001c0068011917e00bc007c3c124e900360008007002a002c3e4885724021adc02a81350c260e643d487d1001e2a9c008806507ca0f840b4800d049e0a7c2cf84c508ea04ec8e09245007900363f287c91cbe0ac41a182850b2606a4006856d00890036219879f0bde007420e8501124a45bc0068601159a39e4567401d8bde0d72008c6b700aa244413f80e101ca097432f813a801f1f243d48599235e02ea005c00b0dc6001c008804902ba04d49018001001e00a200bc0010dd20052008c001002a003e374800b800e002c901800f0dda0042007c00f000e002c9018947002207840c686b7240600441518053073248040a6818f0f861eac3c387850f1204d44a387cf122e247446282b71032005c926801d080a007c31d803717c62df401a8bde803f101c548401d8732480c4a392010d6e05340c787890f0a1e1c3d587c30022014c15187cf122e0adc00b813505261c4c016801d025210cc221806f05de26743e78917118a12d4038877909ce3bc48b4401d8d6e1c4c01682a300a648040a682d501c22a3c17f8371027d005e24d871f06fe22741318215080a490411a400f800e002c90180110dda001c00592030d6e0e64900814d031e1f0c0088053003a0a8c0f087870f0a1e241498947001e10ac0b38f4300f601dc201879f13163cba007c49b0e3e0dfc131889d0122085400792411301002e00b86ed002e013435f8017000e0124029800b003e00fc51b87ad0f3604d401d884700860d6449b84050aee18140a94043800e005c0298389009a002c851804300920a4c15182ab003e00fc02387ad029229a411481770076171c03e85f1073200b421e804b088a45c485a83111cfe04240b584f70a12071c09186948097211c03a403b946e00ea023ca370f3604d41cc83bb249a0af402d80930252107c21982ef065a099c033895518c23bc462f403f800e007c3d6801700a60134005804905560a8c0ae887b249a0af4051863f00771014025401f802e1bb400b804d0d7e001c00b8053008602641c4800b09860134851804905560a8c149813500c62d14360804700f600ec2f88b4500a602641c484c305460e6401f874501d60b0c776801e807f014c1c490a30f520264030807d05560a8c0a4822914d20a4c016843d007e45c4222831101ce042428484f712f606f4064403f968a0264261806d18de1e7c01f917f05de47dc79740619002193432c88e51dd61faa01dcb45098620d45a98c5700761a447154047968a014c04c84c307320eec00e807b00c201dc20f879f008d018e04c83890986057443d84a5003a3574031865911ca3ba2033ca3711ae2c22025c77b0ef1002e0248007009a005c15181350086014c1cc84a100d2002c033882714d21bb42e3807f01261114161804b0a0e38ec0cb870504d1020e5a387ad0f361f3c48c84050105019e3d684a10e3e0a4c09a805307320e9c2ed86ed00ce460c6e1857f148a0c6c93d84f701a2034c38285f11222512c09f87cf07be0bbc3f18917086612d4462807109ce3bc46d0406787961f3c48b88c501dd002e03480170092001c02682ab05460a4c09a804300a6002c0a488270dda2dac1c484c301320474033865911ca45c4774804680cf1a4c3a280eb0cb2239488a400b8942014c38f8293026a1bb41c484c3003a02640b3800b00ee019c8c18dc30afe291418d84f70be215d441a40678f3e18c41e58b6b04de019c02f8a0d212901a600b871f0092001c02682ab0546010c1cc815d10f6191c03486ed10021032041c425125501fe20b8b470ea501ee5f28c1d182e1e7c0c44075946e10143d6879b0ef20d642bb8905126e053c2cb822680db2d4c6a28a7718ae1a441bb8c2b1c5e16e4715405b882e28dc02d83f90592103a02dc41700b5018620b801d0132059c5a2808500ee1e7c1ac8c2b120a24dc0a78b6e801f007404c800f10be0cba02dc2bd139a18fc92640598cb22c2403f4053854e1ada021c6ef002f001c00080170086480409a8029805210146e5404d8d6e001a024d201000d010e00389d3002100a65f58ae918222f7431e8954802f1bc400380110c5a00044e987c307321ea400b9201078204d435b802f019206fc94191e70fba))) (q (ReplayFast.packedGroup 6 0x1214014800c801300ec0178be700622e5c01b8bfd001e1e74359800100122eec21081ef06ce2fd400f8eda801300043dc83c30d6600241cd8edb17f61354395801c805f00c45cb803717fa145400083c300062f64006803517760024024802f17f500d62108034806f1bc40074033802e0fcc52b403187d60042013c03b0ffa001405387231d6215fc1c6400787d6008a000c01107d6008c00786e9000e00cc00b80370002003c0138a130de200c201bc00f00721e2469486f1000e00cc00b8001006d00e600786230de2479c00787fd002e0004003802717ee0e040184037804e012c018c79d17fa2eac7a88bf8801f003c01840078cae003c01380370dde31bc5ff8dd7000e15d46be879f00a2343201bc00f0dd600c2008c017002100ce00b8bf68063005c5ff401d89820072015d2ab0e56006a013c017085a2b92012c0171701008e00b8b968043005c5fe401f8ffa001200ec8f9127242ac98640058c8a001200dc93b103247ea00ccd790e5635ea00ac01502ba21da00bc405006e1bc41f88001002e340c20280371a1209d43748d04802f101401b86e107e200041fd8c8b080a00dc00b8019054e30e400d86eb1a11006e00083f106ee10ac1fd8c8b0f6a1cb40fc8255086610dc25a890b19c900661f8800107f6322c3da8405006e072c67284370dd6342439681f90cae30e200bc00107e23412008c001175500365e4848917b1001e514800702ca0544006859b022a23f2003c4a500460aac151803d000d0036252894b002100261cd801c80070024001801080130024001860b000216643e088570fce372426b857c8013000c38c87e710ae0042001c0030e321f9c145859912964682001c5991cce47ac2eb8001092a000c00c86410b6a00240068017039e01cc8db400d82fe3bbc01881e5001a03da00bc5990c16429400b80030e2e12542eb91a308ee014c2f684c9060a1d2c1034017803219040018001002e022c04780d501b2279c006865f0f0e03dc7de40178bae12540018019001216d42cc8e670c1600c40bf81d3092a166473385d700060064004803102fe16d4320871723d6182c0398dfd00360c2c00b82070486016a00bd1a313f6005a00dc7170b7a25ac01c81fd2345002638b86af001100660018495094a1e9c0028ef700322514330875d1fc100666e4814b000612542cc8e670bae006c18680190cc1006e38b8027011a035c02280528033000c38b84950bae002618480528007006401584950b32399c00480270036243c001401b82ba09f2001d1eb0bae006c0048019094a12142cc8e6700061e9c00f828d11861f9414591a0803f0204407812f0f821f1400f80b31b95006e012802112de47ac2eb80190b32399c8e2864100061e9c0ed801a804b182c2cc892100431f048d04009a3d6175c00c812f00561254252860b000216643d3800912de151c41f814b224603dc1d589cf00aa00ca004d1eb0bae0064097802b092a12940048ef70cc2448c7f2880f13ba010a004c019005612542cc8e6723d6182c2eb87e90b6a230c027817f0042159c00440218fd223dc16b80d10a5d00260bf85290b32399c8f585d71186182c0bc8303030e1be41a381d30262002200cc02b092a129424285991cce47ac001860b00021e9c1498025009a05e4100817b1dde0a0419b8331073e01644e785af0442061c00c87e70f561f04010805700b7135c23b4057803e193c32f932b0aae1db40758dcb0d361a2c27f404d8002000c0158025092a1664733860b0f4e015c8d7803105ce05fc02681d480af47ac305805702fe052c42989fb24c211dc11e84d903a1015e3e08001000600ac01284950b32399c018829f2341009624a84a50c161664013802501aa448c07b89cf00ae008402a40578b321e9c36192af107e0eaa02ac7c11451010e78b820b128a27c451e8a2d06e6010a015d1eb0c16175c00084d7049600ac02b84af00a9015e24a860b09ae092c015805723d6175c000805d011a016a02ec60b049612548f585d700020b9c183805b8a5a3f2c12d40578b32399c8f585d7000237243f4852911861ce4043836908a20c1c6b980308057182c26b824b092a166473391eb000213b402d805712de197c06c84af1fba00aa02bc60b09ae092c24a85991cce0004224839f00ae05ea02dc60b09ae166423b85e50f1605fc24a85991cce47ac000844900b3338c015c02b0061015e06b844e80ab48c4446873302e60cfa001c5d700021f5c3ea87e10e324a1c0014033804e022435880330f31013e6e487f10fd2129c29480308037013c00d812680a70bc47e2827a809b136427586c880570a0c1408f5723990066015801923b6086a014c9a90051012e572863f179101264718967018e137a023c64908610116353870a808715ac189403f8f7a1cb421d81f8807b188c3128010806f0fc401b403b8f521e8c8d040378002342a01ac79d23660d741b38293083a289a017c937255500b606d800107e221c2014c64902c6088a00fcc17000228ea00ec3950ed60dc41c5400b8736002a00bc7930f2a04ca00ac15d18ce22da008c0010a41003e00083c4801b204c3ca91f480071124001400b90b60d8c7534009821a0e3a003c10704d900060038009001600040858838800300240059203000e213c000800f0c5a042c00885bf1882105c0068015104e) (q (ReplayFast.packedGroup 3 0x1c0048001006e10ec3dc83c30f3a000c00b8bc9001a2fec39589ad1d1610841778bbb001633ba006c03b13260004035846b05260a9414f85cd03820efc5fc40038006002400b843b00022fd45ec8be71792004c78488808007002400780310002000c0068b97193601044318723014e15a44664007801e006400a8006803300ec004800f000200b4002c7fd000a009c5e4802b1aa5002601d8037001e00c40008515001218ec00e801f002a00b45ec87fd000a006400d401f8062008a00ac015006500760078001199200341b64009802e002200dc01b1e0d00360b18623008e16742bd40098a2a00c45cb80090002) (ReplayFast.packedGroup 1 0x800f002e1bbc5fb40018022005c0078001006e2ff401f86e917f100060128001006e0082000c03b0012003c0008005003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42929 : (runProg 6 (evenMask 217) (s42929,get4 s42929 0) p42929).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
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
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h45 h54 h63 h64 h84 h94 h96 h100 h109 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s42929 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3315 u96 96) u127 127),Z7224,(R u1 Z5 1)⟩,⟨Z654,Z4582,Z654,Z654⟩,⟨(R u28 Z1409 28),(R Z5172 u84 84),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2255,Z5964,Z2255,Z2255⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3545,Z7388,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z843 65),Z4792,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),Z5305,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2480 u64 64),Z6268,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z3823,Z7711,(R u71 Z362 71)⟩,⟨Z1050,Z4933,Z1050,Z1050⟩,⟨(R Z1895 u45 45),(R (R Z5481 u45 45) u109 109),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6608,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z525,(R Z4130 u84 84),Z525,Z525⟩,⟨Z1205,(R (R (R Z5065 u45 45) u84 84) u109 109),Z1205,Z1205⟩,⟨(R u100 Z2068 100),Z5769,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u121 Z2952 121),Z6920,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3353,Z7261,(R u65 Z26 65)⟩,⟨(R Z702 u94 94),(R (R Z4633 u45 45) u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5194,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2281,Z6040,Z2281,Z2281⟩⟩,⟨⟨Z290,Z3644,Z7458,Z290⟩,⟨Z897,Z4859,Z897,Z897⟩,⟨(R u100 Z1750 100),Z5368,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u121 Z2538 121),Z6348,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u65 Z415 65),Z3866,Z7790,(R u65 Z415 65)⟩,⟨Z1077,Z4956,Z1077,Z1077⟩,⟨(R Z1949 u54 54),Z5546,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u126 Z2816 126),Z6700,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4176 u84 84),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1274 121),(R Z5086 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),(R (R Z5793 u45 45) u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6978,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3415,Z7286,(R u1 Z42 1)⟩,⟨(R u71 Z739 71),Z4734,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u63 Z1569 63),(R (R Z5227 u45 45) u109 109),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2386 126),Z6112,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u7 Z311 7),Z3696,Z7483,(R u7 Z311 7)⟩,⟨Z940,(R (R Z4880 u45 45) u109 109),Z940,Z940⟩,⟨Z1791,Z5388,Z1791,Z1791⟩,⟨(R u116 Z2602 116),Z6428,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z461,Z3918,Z7822,Z461⟩,⟨(R Z1124 u94 94),Z5008,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),Z5713,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2863,Z6761,Z2863,Z2863⟩⟩,⟨⟨Z577,Z4290,Z577,Z577⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5112 u84 84),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2189,(R (R Z5819 u45 45) u109 109),Z2189,Z2189⟩,⟨(R u121 Z3047 121),Z7055,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3471,Z7340,(R u7 (R u1 Z99 1) 7)⟩,⟨Z791,(R Z4766 u84 84),Z791,Z791⟩,⟨(R (R u32 Z1630 32) u64 64),Z5282,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R Z2452 u127 127),Z6188,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z3775,Z7627,(R u71 Z330 71)⟩,⟨Z976,(R Z4910 u84 84),Z976,Z976⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5415,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2694 116),Z6508,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z484,(R Z4052 u84 84),Z484,Z484⟩,⟨(R u71 Z1161 71),(R (R Z5034 u45 45) u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2021 71),Z5745,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z2911 116),Z6857,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z620,Z4405,Z620,Z620⟩,⟨(R Z1389 u92 92),(R Z5153 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2232,Z5844,Z2232,Z2232⟩,⟨(R u126 Z3198 126),Z7173,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3320,Z7237,(R u1 Z12 1)⟩,⟨Z663,Z4595,Z663,Z663⟩,⟨(R u28 Z1414 28),(R Z5176 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2269,Z5980,Z2269,Z2269⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3589,Z7394,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z851 65),Z4803,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5317,Z1729,Z1729⟩,⟨Z2490,Z6284,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z366 71),Z3829,Z7717,(R u71 Z366 71)⟩,⟨Z1056,Z4938,Z1056,Z1056⟩,⟨Z1909,(R (R Z5485 u45 45) u109 109),Z1909,Z1909⟩,⟨Z2767,Z6632,Z2767,Z2767⟩⟩,⟨⟨Z535,(R Z4148 u84 84),Z535,Z535⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5069 u84 84),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2072,Z5774,Z2072,Z2072⟩,⟨(R u121 Z2956 121),Z6931,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,Z7266,(R u65 Z30 65)⟩,⟨(R u7 Z707 7),(R (R Z4644 u45 45) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5201,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u100 Z2285 100),Z6056,(R u100 Z2285 100),(R u100 Z2285 100)⟩⟩,⟨⟨Z294,Z3651,Z7464,Z294⟩,⟨Z909,Z4863,Z909,Z909⟩,⟨(R u100 Z1754 100),(R (R Z5374 u45 45) u109 109),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2547 121),Z6368,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u65 Z424 65),Z3875,Z7798,(R u65 Z424 65)⟩,⟨Z1088,Z4964,Z1088,Z1088⟩,⟨Z1962,(R (R Z5559 u45 45) u109 109),Z1962,Z1962⟩,⟨Z2826,Z6716,Z2826,Z2826⟩⟩,⟨⟨(R u28 Z556 28),Z4192,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1280 121),(R Z5093 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2147,Z5799,Z2147,Z2147⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7021,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3427,Z7294,(R u65 Z63 65)⟩,⟨(R u71 Z746 71),Z4747,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5261,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u126 Z2393 126),Z6128,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 Z317 7),Z3713,Z7508,(R u7 Z317 7)⟩,⟨Z954,Z4886,Z954,Z954⟩,⟨(R u100 Z1796 100),(R (R Z5394 u45 45) u109 109),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2629,Z6448,Z2629,Z2629⟩⟩,⟨⟨Z469,Z3988,Z7827,Z469⟩,⟨Z1129,Z5014,Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5721,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2875 u127 127),Z6806,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z585,Z4308,Z585,Z585⟩,⟨(R u28 Z1349 28),(R (R (R Z5140 u45 45) u84 84) u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2204,(R (R Z5825 u45 45) u109 109),Z2204,Z2204⟩,⟨(R u121 Z3060 121),Z7071,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3503,Z7349,(R u71 (R u65 Z125 65) 71)⟩,⟨Z802,Z4775,Z802,Z802⟩,⟨(R u1 Z1672 1),(R (R Z5287 u45 45) u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2456,Z6212,Z2456,Z2456⟩⟩,⟨⟨Z334,Z3782,Z7639,Z334⟩,⟨(R u28 Z984 28),(R Z4915 u84 84),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5427,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 (R u100 Z2700 100) 116),Z6521,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨Z488,Z4082,Z488,Z488⟩,⟨(R u71 Z1169 71),Z5039,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,Z5754,Z2030,Z2030⟩,⟨(R u116 Z2921 116),Z6875,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4524 u45 45) u109 109),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1393,(R Z5158 u84 84),Z1393,Z1393⟩,⟨Z2238,Z5850,Z2238,Z2238⟩,⟨(R u126 Z3207 126),Z7184,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3324,Z7242,(R u1 Z17 1)⟩,⟨Z679,Z4608,Z679,Z679⟩,⟨Z1464,(R Z5181 u84 84),Z1464,Z1464⟩,⟨(R u100 Z2273 100),Z6004,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨Z247,Z3616,Z7437,Z247⟩,⟨Z859,(R (R Z4818 u45 45) u109 109),Z859,Z859⟩,⟨(R Z1738 u36 36),Z5324,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2503,Z6304,Z2503,Z2503⟩⟩,⟨⟨Z386,Z3835,Z7727,Z386⟩,⟨Z1064,Z4945,Z1064,Z1064⟩,⟨(R Z1922 u109 109),Z5497,(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u126 Z2800 126),Z6652,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z544,(R Z4156 u84 84),Z544,Z544⟩,⟨(R (R Z1234 u84 84) u96 96),(R Z5077 u84 84),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨Z2080,Z5781,Z2080,Z2080⟩,⟨(R u121 Z2960 121),Z6938,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,Z7272,(R u65 Z34 65)⟩,⟨(R u7 Z716 7),Z4688,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 Z1520 62),Z5205,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2291,Z6068,Z2291,Z2291⟩⟩,⟨⟨Z298,Z3666,Z7470,Z298⟩,⟨(R Z913 u84 84),(R (R Z4868 u45 45) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1758,Z5378,Z1758,Z1758⟩,⟨Z2556,Z6384,Z2556,Z2556⟩⟩,⟨⟨(R u65 Z431 65),Z3879,Z7808,(R u65 Z431 65)⟩,⟨Z1103,(R (R Z4971 u45 45) u109 109),Z1103,Z1103⟩,⟨Z1971,(R (R Z5564 u45 45) u109 109),Z1971,Z1971⟩,⟨Z2837,Z6731,Z2837,Z2837⟩⟩,⟨⟨Z561,(R (R Z4224 u45 45) u109 109),Z561,Z561⟩,⟨(R u28 Z1291 28),(R Z5097 u84 84),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2161,Z5807,Z2161,Z2161⟩,⟨(R u57 Z3021 57),Z7030,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3443,Z7300,(R u65 Z67 65)⟩,⟨Z754,(R Z4754 u84 84),Z754,Z754⟩,⟨(R Z1605 u127 127),Z5271,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u63 Z2407 63),Z6148,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨(R u71 Z321 71),Z3729,Z7558,(R u71 Z321 71)⟩,⟨(R Z966 u84 84),Z4892,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1817,Z5399,Z1817,Z1817⟩,⟨(R u116 Z2643 116),Z6468,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z476,Z4012,Z7834,Z476⟩,⟨(R u7 Z1139 7),Z5018,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R (R Z5727 u45 45) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,Z6815,Z2888,Z2888⟩⟩,⟨⟨Z594,Z4342,Z594,Z594⟩,⟨Z1359,(R Z5144 u84 84),Z1359,Z1359⟩,⟨Z2219,(R (R Z5830 u45 45) u109 109),Z2219,Z2219⟩,⟨(R u116 Z3114 116),Z7144,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩⟩,⟨⟨⟨Z158,Z3519,Z7376,Z158⟩,⟨(R Z808 u96 96),Z4779,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1689 65),Z5292,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2463,Z6232,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z338 7),Z3787,Z7669,(R u7 Z338 7)⟩,⟨Z1025,Z4923,Z1025,Z1025⟩,⟨(R u100 Z1862 100),(R (R Z5456 u45 45) u109 109),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u116 (R u100 Z2709 100) 116),Z6572,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨Z503,Z4096,Z503,Z503⟩,⟨(R u71 Z1175 71),Z5051,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2053 u36 36),Z5759,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z2939 57),Z6902,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z637,Z4548,Z637,Z637⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5162 u84 84),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2242,Z5886,Z2242,Z2242⟩,⟨(R u63 Z3231 63),Z7191,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3335,Z7247,(R u65 Z21 65)⟩,⟨Z689,(R (R Z4624 u45 45) u109 109),Z689,Z689⟩,⟨(R Z1495 u94 94),(R Z5187 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2277 100),Z6020,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨Z270,Z3633,Z7443,Z270⟩,⟨Z877,(R (R Z4851 u45 45) u109 109),Z877,Z877⟩,⟨Z1743,Z5363,Z1743,Z1743⟩,⟨Z2507,Z6328,Z2507,Z2507⟩⟩,⟨⟨(R u1 Z398 1),Z3860,Z7777,(R u1 Z398 1)⟩,⟨Z1073,Z4949,Z1073,Z1073⟩,⟨Z1926,Z5506,Z1926,Z1926⟩,⟨(R u126 Z2809 126),Z6672,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z548,(R Z4166 u84 84),Z548,Z548⟩,⟨(R u121 Z1265 121),(R Z5081 u84 84),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2112 121),(R (R Z5789 u45 45) u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2964 121),Z6945,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,Z7278,(R u1 Z38 1)⟩,⟨(R u7 Z723 7),Z4716,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1558 32),(R (R Z5214 u45 45) u109 109),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u62 Z2364 62),Z6092,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3690,Z7478,(R u7 Z306 7)⟩,⟨Z917,Z4874,Z917,Z917⟩,⟨(R Z1787 u36 36),Z5383,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2585 u54 54),Z6408,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z453,Z3883,Z7814,Z453⟩,⟨Z1114,Z5002,Z1114,Z1114⟩,⟨Z1975,Z5581,Z1975,Z1975⟩,⟨Z2848,Z6749,Z2848,Z2848⟩⟩,⟨⟨(R u28 Z566 28),Z4270,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1322,(R Z5105 u84 84),Z1322,Z1322⟩,⟨Z2185,Z5812,Z2185,Z2185⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7042,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3456,Z7306,(R u65 Z71 65)⟩,⟨(R u32 Z774 32),(R Z4761 u84 84),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u32 Z1614 32),(R (R Z5277 u45 45) u109 109),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6172,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z3759,Z7585,(R u71 Z326 71)⟩,⟨Z971,Z4901,Z971,Z971⟩,⟨(R u100 Z1848 100),Z5405,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u116 Z2649 116),Z6484,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z480,Z4028,Z7843,Z480⟩,⟨(R u7 Z1146 7),(R (R Z5029 u45 45) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2013 71),Z5734,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6833,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z598 u92 92),Z4364,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1384,(R (R (R Z5149 u45 45) u84 84) u109 109),Z1384,Z1384⟩,⟨Z2225,Z5838,Z2225,Z2225⟩,⟨(R u62 Z3193 62),Z7164,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3528,Z7380,(R Z166 u36 36)⟩,⟨(R u1 Z814 1),Z4788,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5296,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2472,Z6248,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z342 7),Z3805,Z7700,(R u7 Z342 7)⟩,⟨Z1041,(R (R Z4929 u45 45) u109 109),Z1041,Z1041⟩,⟨Z1871,Z5470,Z1871,Z1871⟩,⟨Z2738,Z6588,Z2738,Z2738⟩⟩,⟨⟨Z518,Z4116,Z518,Z518⟩,⟨Z1195,(R Z5059 u84 84),Z1195,Z1195⟩,⟨Z2058,(R (R Z5764 u45 45) u109 109),Z2058,Z2058⟩,⟨(R (R u57 Z2948 57) u61 61),Z6911,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z650 u109 109),Z4562,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1404 28),(R (R (R Z5167 u45 45) u84 84) u109 109),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2248,Z5926,Z2248,Z2248⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7198,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,Z7227,(R u1 Z6 1)⟩,⟨Z656,Z4584,Z656,Z656⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5173 u84 84),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2258,Z5968,Z2258,Z2258⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3550,Z7389,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z845 65),Z4794,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5307,Z1706,Z1706⟩,⟨Z2485,Z6272,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z363 71),Z3826,Z7713,(R u71 Z363 71)⟩,⟨Z1051,Z4934,Z1051,Z1051⟩,⟨(R Z1897 u45 45),(R (R Z5482 u45 45) u109 109),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2746,Z6612,Z2746,Z2746⟩⟩,⟨⟨Z526,(R Z4132 u84 84),Z526,Z526⟩,⟨Z1212,(R Z5066 u84 84),Z1212,Z1212⟩,⟨(R u100 Z2069 100),Z5770,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u121 Z2953 121),Z6925,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,Z7262,(R u65 Z27 65)⟩,⟨(R Z703 u94 94),(R (R Z4636 u45 45) u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u62 Z1507 62),Z5198,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u100 Z2282 100),Z6044,(R u100 Z2282 100),(R u100 Z2282 100)⟩⟩,⟨⟨Z291,Z3645,Z7460,Z291⟩,⟨Z899,(R (R Z4860 u45 45) u109 109),Z899,Z899⟩,⟨(R u100 Z1751 100),Z5370,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2541 121),Z6352,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u65 Z418 65),Z3868,Z7791,(R u65 Z418 65)⟩,⟨Z1078,(R (R Z4958 u45 45) u109 109),Z1078,Z1078⟩,⟨Z1951,Z5549,Z1951,Z1951⟩,⟨(R u126 Z2818 126),Z6708,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z553,(R Z4178 u84 84),Z553,Z553⟩,⟨(R u121 Z1276 121),(R Z5088 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2131 u109 109),(R (R Z5794 u45 45) u109 109),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6985,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3422,Z7287,(R u1 Z44 1)⟩,⟨(R u71 Z740 71),Z4735,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1590,Z5229,Z1590,Z1590⟩,⟨(R u126 Z2388 126),Z6116,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 Z314 7),Z3707,Z7485,(R u7 Z314 7)⟩,⟨Z941,(R (R Z4881 u45 45) u109 109),Z941,Z941⟩,⟨(R u100 Z1792 100),(R (R Z5390 u45 45) u109 109),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2611,Z6432,Z2611,Z2611⟩⟩,⟨⟨Z462,Z3967,Z7823,Z462⟩,⟨(R Z1126 u94 94),Z5009,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),Z5714,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2864,Z6764,Z2864,Z2864⟩⟩,⟨⟨Z579,Z4292,Z579,Z579⟩,⟨Z1341,(R Z5113 u84 84),Z1341,Z1341⟩,⟨Z2194,(R (R Z5820 u45 45) u109 109),Z2194,Z2194⟩,⟨(R u121 Z3048 121),Z7056,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3472,Z7342,(R u7 (R u1 Z100 1) 7)⟩,⟨Z795,Z4768,Z795,Z795⟩,⟨Z1659,Z5283,Z1659,Z1659⟩,⟨(R (R Z2453 u109 109) u127 127),Z6192,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z3776,Z7631,(R u71 Z331 71)⟩,⟨(R u28 Z978 28),(R Z4911 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5421,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6512,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z485,Z4058,Z485,Z485⟩,⟨(R u71 Z1163 71),Z5036,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2022 71),Z5748,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2914,Z6858,Z2914,Z2914⟩⟩,⟨⟨(R Z621 u45 45),Z4414,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1390 u92 92),(R Z5154 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2233,Z5845,Z2233,Z2233⟩,⟨(R u126 Z3200 126),Z7177,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3321,Z7239,(R u1 Z14 1)⟩,⟨Z675,Z4596,Z675,Z675⟩,⟨Z1447,(R Z5178 u84 84),Z1447,Z1447⟩,⟨(R u100 Z2270 100),Z5984,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3596,Z7400,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z4805 u45 45) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1734 u36 36),(R (R Z5319 u45 45) u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2498,Z6292,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z367 71),Z3830,Z7719,(R u71 Z367 71)⟩,⟨Z1058,Z4941,Z1058,Z1058⟩,⟨(R Z1919 u109 109),(R (R Z5486 u45 45) u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2769,Z6636,Z2769,Z2769⟩⟩,⟨⟨Z538,(R Z4150 u84 84),Z538,Z538⟩,⟨(R Z1231 u84 84),(R Z5070 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2073 100),Z5776,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u121 Z2957 121),Z6933,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,Z7267,(R u65 Z31 65)⟩,⟨(R u7 Z710 7),Z4666,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5202,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u100 Z2286 100),Z6057,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨Z295,Z3661,Z7465,Z295⟩,⟨Z910,Z4864,Z910,Z910⟩,⟨Z1755,Z5375,Z1755,Z1755⟩,⟨(R u121 Z2548 121),Z6372,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u65 Z427 65),Z3876,Z7799,(R u65 Z427 65)⟩,⟨(R Z1098 u54 54),Z4968,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z1963,(R (R Z5561 u45 45) u109 109),Z1963,Z1963⟩,⟨(R u63 Z2827 63),Z6723,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z557,Z4200,Z557,Z557⟩,⟨Z1282,(R (R (R Z5094 u45 45) u84 84) u109 109),Z1282,Z1282⟩,⟨Z2151,Z5800,Z2151,Z2151⟩,⟨Z3018,Z7024,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3428,Z7295,(R u65 Z64 65)⟩,⟨(R u71 Z748 71),Z4749,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5268,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u126 Z2394 126),Z6136,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u71 Z318 71),Z3716,Z7517,(R u71 Z318 71)⟩,⟨Z958,Z4887,Z958,Z958⟩,⟨(R u100 Z1797 100),(R (R Z5395 u45 45) u109 109),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2632,Z6452,Z2632,Z2632⟩⟩,⟨⟨Z470,Z3990,Z7829,Z470⟩,⟨(R u7 Z1132 7),Z5015,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),Z5722,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2876 u127 127),Z6812,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z587,Z4330,Z587,Z587⟩,⟨(R u28 Z1351 28),(R Z5141 u84 84),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2207,(R (R Z5826 u45 45) u109 109),Z2207,Z2207⟩,⟨Z3071,Z7077,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3505,Z7367,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z805 u96 96),(R (R Z4776 u45 45) u109 109),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u1 Z1674 1),(R (R Z5288 u45 45) u109 109),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2458,Z6216,Z2458,Z2458⟩⟩,⟨⟨(R u7 Z335 7),Z3783,Z7660,(R u7 Z335 7)⟩,⟨(R u28 Z987 28),(R Z4919 u84 84),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u100 Z1859 100),Z5429,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2703 116),Z6524,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z490,Z4084,Z490,Z490⟩,⟨(R u71 Z1171 71),Z5040,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z5756,Z2044,Z2044⟩,⟨(R u116 Z2923 116),Z6878,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z626,Z4532,Z626,Z626⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5159 u84 84),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2239,Z5864,Z2239,Z2239⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7185,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,Z7243,(R u1 Z18 1)⟩,⟨Z680,Z4610,Z680,Z680⟩,⟨(R Z1469 u61 61),(R Z5183 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2274,Z6008,Z2274,Z2274⟩⟩,⟨⟨Z267,Z3619,Z7439,Z267⟩,⟨Z864,Z4822,Z864,Z864⟩,⟨(R u100 Z1739 100),Z5325,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2504,Z6308,Z2504,Z2504⟩⟩,⟨⟨Z387,Z3854,Z7729,Z387⟩,⟨Z1067,Z4946,Z1067,Z1067⟩,⟨(R Z1923 u109 109),Z5499,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u126 Z2803 126),Z6656,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z545,(R (R (R Z4160 u45 45) u84 84) u109 109),Z545,Z545⟩,⟨Z1235,(R Z5078 u84 84),Z1235,Z1235⟩,⟨Z2083,Z5783,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z6940,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨Z35,Z3384,Z7273,Z35⟩,⟨(R u7 Z719 7),Z4702,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1553,Z5206,Z1553,Z1553⟩,⟨Z2348,Z6076,Z2348,Z2348⟩⟩,⟨⟨(R u7 Z302 7),Z3670,Z7473,(R u7 Z302 7)⟩,⟨(R Z914 u84 84),Z4869,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1763,Z5379,Z1763,Z1763⟩,⟨Z2560,Z6392,Z2560,Z2560⟩⟩,⟨⟨Z436,Z3880,Z7809,Z436⟩,⟨Z1105,Z4973,Z1105,Z1105⟩,⟨Z1972,Z5568,Z1972,Z1972⟩,⟨(R u63 Z2839 63),Z6732,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u28 Z562 28),Z4248,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1300 28),(R Z5098 u84 84),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2162,Z5808,Z2162,Z2162⟩,⟨(R u57 Z3022 57),Z7031,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3445,Z7302,(R u65 Z68 65)⟩,⟨Z758,(R Z4758 u84 84),Z758,Z758⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5272,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R Z2423 u45 45),Z6152,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u71 Z322 71),Z3754,Z7567,(R u71 Z322 71)⟩,⟨(R Z967 u84 84),Z4896,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u100 Z1845 100),Z5400,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u116 Z2645 116),Z6472,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z477,Z4014,Z7836,Z477⟩,⟨(R u7 Z1141 7),Z5019,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2007 71),(R (R Z5728 u45 45) u109 109),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6817,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z595 u92 92),Z4350,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1378,(R Z5145 u84 84),Z1378,Z1378⟩,⟨Z2220,(R (R Z5832 u45 45) u109 109),Z2220,Z2220⟩,⟨(R Z3120 u92 92),Z7155,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩⟩,⟨⟨⟨Z162,Z3521,Z7377,Z162⟩,⟨(R Z809 u96 96),Z4781,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u65 Z1692 65),Z5293,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2465,Z6236,Z2465,Z2465⟩⟩,⟨⟨(R u7 Z339 7),Z3789,Z7672,(R u7 Z339 7)⟩,⟨Z1027,Z4926,Z1027,Z1027⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5460,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6576,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨Z514,Z4102,Z514,Z514⟩,⟨Z1182,Z5054,Z1182,Z1182⟩,⟨Z2054,(R (R Z5761 u45 45) u109 109),Z2054,Z2054⟩,⟨(R u57 Z2940 57),Z6906,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z646,Z4554,Z646,Z646⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5163 u84 84),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2243,Z5890,Z2243,Z2243⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7193,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,Z7257,(R u65 Z22 65)⟩,⟨Z693,(R (R Z4630 u45 45) u109 109),Z693,Z693⟩,⟨(R Z1496 u94 94),(R Z5188 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2278,Z6028,Z2278,Z2278⟩⟩,⟨⟨Z271,Z3635,Z7454,Z271⟩,⟨Z879,Z4852,Z879,Z879⟩,⟨Z1744,(R (R Z5365 u45 45) u109 109),Z1744,Z1744⟩,⟨(R u57 Z2509 57),Z6332,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u1 Z402 1),Z3861,Z7781,(R u1 Z402 1)⟩,⟨Z1074,Z4950,Z1074,Z1074⟩,⟨Z1928,Z5537,Z1928,Z1928⟩,⟨(R u126 Z2812 126),Z6676,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4168 u84 84),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1268 121),(R Z5082 u84 84),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2117 121),(R (R Z5790 u45 45) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6955,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3390,Z7279,(R u1 Z39 1)⟩,⟨(R u7 Z725 7),Z4722,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5216,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R u62 Z2365 62),Z6100,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u7 Z308 7),Z3691,Z7479,(R u7 Z308 7)⟩,⟨Z919,(R (R Z4876 u45 45) u109 109),Z919,Z919⟩,⟨(R Z1788 u36 36),Z5384,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6416,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z456,Z3884,Z7818,Z456⟩,⟨Z1115,(R (R Z5004 u45 45) u109 109),Z1115,Z1115⟩,⟨Z1976,Z5582,Z1976,Z1976⟩,⟨Z2852,Z6751,Z2852,Z2852⟩⟩,⟨⟨Z573,Z4278,Z573,Z573⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R (R Z5107 u45 45) u84 84) u109 109),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2186,Z5814,Z2186,Z2186⟩,⟨(R u57 Z3032 57),Z7044,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨Z87,Z3458,Z7336,Z87⟩,⟨(R u32 Z777 32),(R Z4763 u84 84),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5278,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R Z2449 u109 109),Z6176,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u71 Z327 71),Z3760,Z7587,(R u71 Z327 71)⟩,⟨(R u28 Z972 28),(R Z4904 u84 84),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1849 100),Z5406,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2658,Z6492,Z2658,Z2658⟩⟩,⟨⟨Z481,Z4036,Z7845,Z481⟩,⟨(R u7 Z1148 7),(R (R Z5030 u45 45) u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2016 71),Z5735,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2905 116),Z6835,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z599,(R (R Z4390 u45 45) u109 109),Z599,Z599⟩,⟨Z1385,(R Z5150 u84 84),Z1385,Z1385⟩,⟨Z2226,Z5839,Z2226,Z2226⟩,⟨(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z7166,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3530,Z7382,(R u100 Z182 100)⟩,⟨(R u1 Z817 1),Z4789,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),Z5299,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2475 u64 64),Z6252,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z3806,Z7701,(R u7 Z343 7)⟩,⟨Z1044,Z4930,Z1044,Z1044⟩,⟨Z1877,Z5471,Z1877,Z1877⟩,⟨(R (R Z2740 u54 54) u61 61),Z6592,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z519,(R Z4124 u84 84),Z519,Z519⟩,⟨(R u32 Z1197 32),(R Z5062 u84 84),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u100 Z2061 100),(R (R Z5765 u45 45) u109 109),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2949 121),Z6912,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4564,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R (R Z5168 u45 45) u84 84) u109 109),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2249,Z5934,Z2249,Z2249⟩,⟨(R u126 Z3301 126),Z7199,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,Z7233,(R u1 Z7 1)⟩,⟨Z657,(R (R Z4590 u45 45) u109 109),Z657,Z657⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5174 u84 84),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2261,Z5972,Z2261,Z2261⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3566,Z7391,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z847 65),Z4796,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,Z5308,Z1712,Z1712⟩,⟨Z2487,Z6276,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z364 71),Z3827,Z7714,(R u71 Z364 71)⟩,⟨Z1053,Z4935,Z1053,Z1053⟩,⟨Z1898,(R (R Z5483 u45 45) u109 109),Z1898,Z1898⟩,⟨Z2758,Z6620,Z2758,Z2758⟩⟩,⟨⟨Z529,(R Z4136 u84 84),Z529,Z529⟩,⟨Z1224,(R Z5067 u84 84),Z1224,Z1224⟩,⟨Z2070,Z5771,Z2070,Z2070⟩,⟨(R u121 Z2954 121),Z6926,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,Z7264,(R u65 Z28 65)⟩,⟨(R Z704 u94 94),(R (R Z4638 u45 45) u109 109),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u62 Z1509 62),Z5199,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u100 Z2283 100),Z6048,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨Z292,Z3647,Z7462,Z292⟩,⟨Z907,Z4861,Z907,Z907⟩,⟨(R u100 Z1752 100),Z5371,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2542 121),Z6356,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u65 Z421 65),Z3873,Z7793,(R u65 Z421 65)⟩,⟨Z1079,Z4959,Z1079,Z1079⟩,⟨Z1954,(R (R Z5551 u45 45) u109 109),Z1954,Z1954⟩,⟨Z2821,Z6713,Z2821,Z2821⟩⟩,⟨⟨(R u28 Z554 28),(R Z4182 u84 84),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1277 121),(R Z5091 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2136,Z5796,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6988,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3424,Z7289,(R u1 Z45 1)⟩,⟨(R u71 Z742 71),Z4742,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1591,Z5233,Z1591,Z1591⟩,⟨(R u126 Z2390 126),Z6120,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u7 Z315 7),Z3708,Z7496,(R u7 Z315 7)⟩,⟨Z942,Z4884,Z942,Z942⟩,⟨(R u100 Z1793 100),(R (R Z5391 u45 45) u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2613,Z6436,Z2613,Z2613⟩⟩,⟨⟨Z465,(R Z3978 u84 84),Z7824,Z465⟩,⟨(R Z1127 u94 94),Z5010,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),Z5715,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2872 u127 127),Z6801,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z581,Z4294,Z581,Z581⟩,⟨(R u28 Z1346 28),(R Z5138 u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2196,(R (R Z5821 u45 45) u109 109),Z2196,Z2196⟩,⟨(R u121 Z3058 121),Z7069,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3498,Z7346,(R u7 (R u1 Z101 1) 7)⟩,⟨Z797,Z4769,Z797,Z797⟩,⟨(R u1 Z1663 1),(R (R Z5285 u45 45) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6200,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z332 71),Z3778,Z7634,(R u71 Z332 71)⟩,⟨(R u28 Z981 28),(R (R (R Z4913 u45 45) u84 84) u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5423 u45 45) u109 109),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2697 116),Z6516,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z486,Z4078,Z486,Z486⟩,⟨(R u71 Z1165 71),Z5037,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2023 71),Z5750,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z2916 116),Z6866,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R Z623 u45 45),Z4416,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1391 u92 92),(R Z5155 u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2236,Z5847,Z2236,Z2236⟩,⟨(R u126 Z3201 126),Z7179,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3322,Z7240,(R u1 Z15 1)⟩,⟨Z676,Z4602,Z676,Z676⟩,⟨Z1455,(R Z5179 u84 84),Z1455,Z1455⟩,⟨Z2271,Z5988,Z2271,Z2271⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3613,Z7420,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z854 65),Z4806,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1735 u36 36),Z5320,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2501,Z6296,Z2501,Z2501⟩⟩,⟨⟨(R u71 Z368 71),Z3832,Z7723,(R u71 Z368 71)⟩,⟨Z1060,Z4942,Z1060,Z1060⟩,⟨Z1920,Z5489,Z1920,Z1920⟩,⟨Z2770,Z6640,Z2770,Z2770⟩⟩,⟨⟨Z540,(R Z4152 u84 84),Z540,Z540⟩,⟨(R Z1232 u96 96),(R Z5071 u84 84),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u100 Z2074 100),Z5779,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u121 Z2958 121),Z6934,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3378,Z7268,(R u65 Z32 65)⟩,⟨(R u7 Z713 7),Z4668,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5203,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2287,Z6060,Z2287,Z2287⟩⟩,⟨⟨Z296,Z3663,Z7467,Z296⟩,⟨(R Z911 u84 84),Z4865,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1756,Z5376,Z1756,Z1756⟩,⟨(R u121 Z2550 121),Z6376,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u65 Z428 65),Z3877,Z7802,(R u65 Z428 65)⟩,⟨(R Z1101 u54 54),Z4969,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1966,(R (R Z5562 u45 45) u109 109),Z1966,Z1966⟩,⟨(R u63 Z2830 63),Z6725,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u28 Z558 28),(R (R Z4221 u45 45) u109 109),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1288,(R Z5095 u84 84),Z1288,Z1288⟩,⟨Z2157,Z5802,Z2157,Z2157⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7027,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3430,Z7296,(R u65 Z65 65)⟩,⟨(R u71 Z749 71),(R Z4751 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1603 u96 96) u127 127),(R (R Z5269 u45 45) u109 109),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R Z2396 u109 109),Z6140,(R Z2396 u109 109),(R Z2396 u109 109)⟩⟩,⟨⟨(R u71 Z319 71),Z3718,Z7518,(R u71 Z319 71)⟩,⟨Z961,Z4889,Z961,Z961⟩,⟨(R u100 Z1799 100),Z5397,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2634 u52 52),Z6460,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z472,Z4008,Z7831,Z472⟩,⟨(R u7 Z1135 7),Z5016,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R (R Z5725 u45 45) u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2877 u127 127),Z6813,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z590,Z4334,Z590,Z590⟩,⟨Z1352,(R Z5142 u84 84),Z1352,Z1352⟩,⟨Z2210,(R (R Z5828 u45 45) u109 109),Z2210,Z2210⟩,⟨(R u28 Z3081 28),Z7079,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3508,Z7370,(R u71 (R u65 Z127 65) 71)⟩,⟨Z806,Z4777,Z806,Z806⟩,⟨(R u1 Z1677 1),(R (R Z5289 u45 45) u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2459,Z6220,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z336 7),Z3784,Z7666,(R u7 Z336 7)⟩,⟨(R Z993 u52 52),Z4921,(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5454,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6529,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z491,Z4086,Z491,Z491⟩,⟨(R u71 Z1172 71),Z5044,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2046,Z5757,Z2046,Z2046⟩,⟨Z2928,Z6888,Z2928,Z2928⟩⟩,⟨⟨Z628,Z4540,Z628,Z628⟩,⟨(R u28 Z1397 28),(R Z5160 u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2240,Z5866,Z2240,Z2240⟩,⟨(R u63 Z3228 63),Z7187,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,Z7244,(R u65 Z19 65)⟩,⟨Z683,Z4614,Z683,Z683⟩,⟨Z1484,(R Z5184 u84 84),Z1484,Z1484⟩,⟨Z2275,Z6012,Z2275,Z2275⟩⟩,⟨⟨Z268,Z3620,Z7440,Z268⟩,⟨Z868,Z4824,Z868,Z868⟩,⟨(R u100 Z1740 100),Z5335,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2505,Z6316,Z2505,Z2505⟩⟩,⟨⟨(R u1 Z389 1),Z3858,Z7731,(R u1 Z389 1)⟩,⟨Z1070,Z4947,Z1070,Z1070⟩,⟨Z1924,Z5501,Z1924,Z1924⟩,⟨(R u126 Z2806 126),Z6660,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z546,(R Z4162 u84 84),Z546,Z546⟩,⟨(R u57 Z1244 57),(R Z5079 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2086 57),Z5784,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z6941,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,Z7274,(R u1 Z36 1)⟩,⟨(R u7 Z720 7),Z4704,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1554 32),Z5208,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u62 Z2360 62),Z6080,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3677,Z7474,(R u7 Z304 7)⟩,⟨Z915,Z4871,Z915,Z915⟩,⟨Z1765,Z5380,Z1765,Z1765⟩,⟨(R (R Z2581 u52 52) u54 54),Z6400,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z440,Z3881,Z7811,Z440⟩,⟨Z1108,Z4975,Z1108,Z1108⟩,⟨Z1973,Z5577,Z1973,Z1973⟩,⟨(R u63 Z2840 63),Z6733,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u28 Z563 28),Z4254,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1302 28),(R Z5099 u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2180,Z5809,Z2180,Z2180⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7033,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3446,Z7303,(R u65 Z69 65)⟩,⟨(R u32 Z770 32),(R Z4759 u84 84),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5274,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2432,Z6160,Z2432,Z2432⟩⟩,⟨⟨(R u71 Z324 71),Z3756,Z7582,(R u71 Z324 71)⟩,⟨(R Z968 u84 84),Z4898,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1846 100),Z5401,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u116 Z2646 116),Z6476,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z478,Z4022,Z7837,Z478⟩,⟨(R u7 Z1143 7),Z5024,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2010 71),(R (R Z5729 u45 45) u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6818,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z596 u92 92),Z4358,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1379,(R Z5146 u84 84),Z1379,Z1379⟩,⟨Z2222,(R (R Z5833 u45 45) u109 109),Z2222,Z2222⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7157,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3522,Z7378,(R Z163 u36 36)⟩,⟨(R Z810 u96 96),Z4782,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u65 Z1694 65),Z5294,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2467,Z6240,Z2467,Z2467⟩⟩,⟨⟨(R u7 Z340 7),Z3801,Z7678,(R u7 Z340 7)⟩,⟨Z1032,Z4927,Z1032,Z1032⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5465 u45 45) u109 109),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2732,Z6580,Z2732,Z2732⟩⟩,⟨⟨Z515,Z4110,Z515,Z515⟩,⟨(R u32 Z1187 32),(R Z5057 u84 84),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2055 u36 36),(R (R Z5762 u45 45) u109 109),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z2945 57),Z6909,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z647 u109 109),Z4556,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R (R Z5165 u45 45) u84 84) u109 109),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2245,Z5910,Z2245,Z2245⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7195,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,Z7258,(R u65 Z23 65)⟩,⟨(R Z699 u94 94),(R (R Z4631 u45 45) u109 109),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1497 u94 94),(R Z5190 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u100 Z2279 100),Z6032,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨Z287,Z3637,Z7456,Z287⟩,⟨Z882,Z4854,Z882,Z882⟩,⟨Z1746,Z5366,Z1746,Z1746⟩,⟨(R u57 Z2512 57),Z6336,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u1 Z404 1),Z3862,Z7787,(R u1 Z404 1)⟩,⟨Z1075,Z4952,Z1075,Z1075⟩,⟨Z1931,Z5538,Z1931,Z1931⟩,⟨(R u126 Z2813 126),Z6680,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z550,(R Z4170 u84 84),Z550,Z550⟩,⟨(R u121 Z1270 121),(R Z5083 u84 84),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2119 121),(R (R Z5791 u45 45) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6975,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3412,Z7283,(R u1 Z40 1)⟩,⟨(R u71 Z733 71),Z4724,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1566 63),Z5217,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2367 62),Z6104,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u7 Z309 7),Z3692,Z7480,(R u7 Z309 7)⟩,⟨Z926,(R (R Z4877 u45 45) u109 109),Z926,Z926⟩,⟨(R Z1789 u36 36),Z5385,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u116 Z2589 116),Z6420,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z459,Z3885,Z7819,Z459⟩,⟨Z1121,Z5005,Z1121,Z1121⟩,⟨Z1977,(R (R Z5709 u45 45) u109 109),Z1977,Z1977⟩,⟨Z2854,Z6757,Z2854,Z2854⟩⟩,⟨⟨Z574,(R (R Z4284 u45 45) u109 109),Z574,Z574⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5108 u84 84),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2187,(R (R Z5817 u45 45) u109 109),Z2187,Z2187⟩,⟨(R u57 Z3033 57),Z7049,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨Z88,Z3469,Z7338,Z88⟩,⟨Z780,(R Z4764 u84 84),Z780,Z780⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5279,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6180,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z3762,Z7602,(R u71 Z328 71)⟩,⟨Z973,(R Z4905 u84 84),Z973,Z973⟩,⟨(R u116 (R u100 Z1850 100) 116),Z5409,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2665,Z6500,Z2665,Z2665⟩⟩,⟨⟨Z482,Z4042,Z7850,Z482⟩,⟨(R u7 Z1149 7),(R (R Z5031 u45 45) u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2018 71),Z5736,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2909 116),Z6836,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z602,(R (R Z4392 u45 45) u109 109),Z602,Z602⟩,⟨Z1386,(R Z5151 u84 84),Z1386,Z1386⟩,⟨Z2228,Z5840,Z2228,Z2228⟩,⟨(R u126 Z3195 126),Z7167,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3531,Z7383,(R u100 Z185 100)⟩,⟨(R u1 Z823 1),Z4790,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),Z5300,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2477 u64 64),Z6260,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z3809,Z7702,(R u7 Z344 7)⟩,⟨Z1046,Z4931,Z1046,Z1046⟩,⟨(R Z1893 u45 45),(R (R Z5473 u45 45) u109 109),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6600,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z522,(R Z4126 u84 84),Z522,Z522⟩,⟨(R u32 Z1200 32),(R Z5063 u84 84),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2064,(R (R Z5766 u45 45) u109 109),Z2064,Z2064⟩,⟨(R u121 Z2950 121),Z6913,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z652,Z4576,Z652,Z652⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R (R Z5169 u45 45) u84 84) u109 109),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2252,Z5950,Z2252,Z2252⟩,⟨(R u126 Z3302 126),Z7201,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3319,Z7234,(R u1 Z11 1)⟩,⟨Z661,Z4594,Z661,Z661⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5175 u84 84),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R Z2268 u36 36),Z5976,(R Z2268 u36 36),(R Z2268 u36 36)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3570,Z7392,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z849 65),Z4797,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,Z5310,Z1720,Z1720⟩,⟨Z2489,Z6280,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z365 71),Z3828,Z7715,(R u71 Z365 71)⟩,⟨Z1054,Z4937,Z1054,Z1054⟩,⟨Z1903,(R (R Z5484 u45 45) u109 109),Z1903,Z1903⟩,⟨Z2766,Z6628,Z2766,Z2766⟩⟩,⟨⟨Z532,(R Z4146 u84 84),Z532,Z532⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5068 u84 84),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2071,Z5772,Z2071,Z2071⟩,⟨(R u121 Z2955 121),Z6927,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,Z7265,(R u65 Z29 65)⟩,⟨Z705,(R (R Z4640 u45 45) u109 109),Z705,Z705⟩,⟨(R u62 Z1510 62),(R (R Z5200 u45 45) u109 109),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2284,Z6052,Z2284,Z2284⟩⟩,⟨⟨Z293,Z3649,Z7463,Z293⟩,⟨Z908,Z4862,Z908,Z908⟩,⟨(R u100 Z1753 100),Z5373,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2544 121),Z6360,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u65 Z422 65),Z3874,Z7795,(R u65 Z422 65)⟩,⟨Z1082,Z4960,Z1082,Z1082⟩,⟨Z1957,Z5552,Z1957,Z1957⟩,⟨Z2825,Z6715,Z2825,Z2825⟩⟩,⟨⟨Z555,(R Z4184 u84 84),Z555,Z555⟩,⟨(R u121 Z1279 121),(R Z5092 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2138,Z5798,Z2138,Z2138⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7017,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3425,Z7291,(R u65 Z62 65)⟩,⟨(R u71 Z745 71),(R (R Z4743 u45 45) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1600 u96 96),(R (R Z5260 u45 45) u109 109),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2391 126),Z6124,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 Z316 7),Z3710,Z7497,(R u7 Z316 7)⟩,⟨Z943,Z4885,Z943,Z943⟩,⟨(R u100 Z1794 100),(R (R Z5393 u45 45) u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2625,Z6440,Z2625,Z2625⟩⟩,⟨⟨Z467,Z3986,Z7826,Z467⟩,⟨(R Z1128 u94 94),(R (R Z5013 u45 45) u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),(R (R Z5717 u45 45) u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2873 u127 127),Z6802,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z583,Z4306,Z583,Z583⟩,⟨(R u28 Z1347 28),(R Z5139 u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2198,(R (R Z5824 u45 45) u109 109),Z2198,Z2198⟩,⟨(R u121 Z3059 121),Z7070,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3501,Z7348,(R u71 (R u65 Z115 65) 71)⟩,⟨Z799,Z4774,Z799,Z799⟩,⟨(R u1 Z1666 1),(R (R Z5286 u45 45) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2455,Z6208,Z2455,Z2455⟩⟩,⟨⟨(R u71 Z333 71),Z3780,Z7636,(R u71 Z333 71)⟩,⟨Z982,(R Z4914 u84 84),Z982,Z982⟩,⟨(R u100 Z1857 100),Z5425,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6520,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z487,Z4080,Z487,Z487⟩,⟨(R u71 Z1167 71),Z5038,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2024,(R (R Z5753 u45 45) u109 109),Z2024,Z2024⟩,⟨(R u116 Z2917 116),Z6869,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R Z624 u45 45),Z4516,(R Z624 u45 45),(R Z624 u45 45)⟩,⟨(R Z1392 u92 92),(R (R (R Z5157 u45 45) u84 84) u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2237,Z5848,Z2237,Z2237⟩,⟨(R u126 Z3202 126),Z7183,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3323,Z7241,(R u1 Z16 1)⟩,⟨Z678,Z4603,Z678,Z678⟩,⟨Z1461,(R Z5180 u84 84),Z1461,Z1461⟩,⟨Z2272,Z5996,Z2272,Z2272⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3615,Z7436,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u65 Z856 65),Z4811,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1736 u36 36),Z5323,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2502,Z6300,Z2502,Z2502⟩⟩,⟨⟨(R u71 Z370 71),Z3833,Z7726,(R u71 Z370 71)⟩,⟨Z1062,(R (R Z4944 u45 45) u109 109),Z1062,Z1062⟩,⟨(R Z1921 u109 109),Z5492,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2771,Z6644,Z2771,Z2771⟩⟩,⟨⟨Z541,(R Z4154 u84 84),Z541,Z541⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z5074 u84 84),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2076,Z5780,Z2076,Z2076⟩,⟨(R u121 Z2959 121),Z6935,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3380,Z7271,(R u65 Z33 65)⟩,⟨(R u7 Z714 7),Z4686,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 Z1518 62),Z5204,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u100 Z2288 100),Z6065,(R u100 Z2288 100),(R u100 Z2288 100)⟩⟩,⟨⟨Z297,Z3665,Z7469,Z297⟩,⟨(R Z912 u84 84),Z4866,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1757,Z5377,Z1757,Z1757⟩,⟨(R u121 Z2551 121),Z6380,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u65 Z430 65),Z3878,Z7804,(R u65 Z430 65)⟩,⟨(R Z1102 u54 54),Z4970,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1968,(R (R Z5563 u45 45) u109 109),Z1968,Z1968⟩,⟨(R u63 Z2836 63),Z6726,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4222 u45 45) u109 109),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1290 28),(R Z5096 u84 84),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2159,Z5804,Z2159,Z2159⟩,⟨(R u57 Z3020 57),Z7028,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3441,Z7298,(R u65 Z66 65)⟩,⟨(R u71 Z751 71),(R Z4752 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5270,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2401,Z6144,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z320 71),Z3722,Z7519,(R u71 Z320 71)⟩,⟨(R Z964 u84 84),Z4891,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1805,Z5398,Z1805,Z1805⟩,⟨(R Z2635 u52 52),Z6464,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z473,Z4010,Z7833,Z473⟩,⟨(R u7 Z1137 7),Z5017,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R (R Z5726 u45 45) u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2878,Z6814,Z2878,Z2878⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4340 u45 45) u109 109),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1358,(R Z5143 u84 84),Z1358,Z1358⟩,⟨Z2212,(R (R Z5829 u45 45) u109 109),Z2212,Z2212⟩,⟨(R (R Z3092 u52 52) u64 64),Z7124,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3509,Z7372,Z141⟩,⟨(R Z807 u96 96),Z4778,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u1 Z1678 1),(R (R Z5290 u45 45) u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2461,Z6224,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z337 7),Z3786,Z7668,(R u7 Z337 7)⟩,⟨Z1023,Z4922,Z1023,Z1023⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5455,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u116 (R u100 Z2706 100) 116),Z6532,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨Z493,(R (R Z4092 u45 45) u109 109),Z493,Z493⟩,⟨(R u71 Z1174 71),Z5049,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2052 u36 36),Z5758,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z2933 57),Z6889,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z631,Z4544,Z631,Z631⟩,⟨(R u28 Z1398 28),(R Z5161 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2241,Z5869,Z2241,Z2241⟩,⟨(R u63 Z3230 63),Z7190,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3333,Z7245,(R u65 Z20 65)⟩,⟨Z685,Z4616,Z685,Z685⟩,⟨Z1487,(R Z5185 u84 84),Z1487,Z1487⟩,⟨(R u100 Z2276 100),Z6016,(R u100 Z2276 100),(R u100 Z2276 100)⟩⟩,⟨⟨Z269,Z3632,Z7441,Z269⟩,⟨Z875,Z4849,Z875,Z875⟩,⟨(R u100 Z1741 100),Z5337,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2506,Z6324,Z2506,Z2506⟩⟩,⟨⟨(R u1 Z392 1),Z3859,Z7775,(R u1 Z392 1)⟩,⟨Z1072,Z4948,Z1072,Z1072⟩,⟨Z1925,Z5504,Z1925,Z1925⟩,⟨(R u126 Z2807 126),Z6664,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z547,(R Z4164 u84 84),Z547,Z547⟩,⟨(R u57 Z1248 57),(R (R (R Z5080 u45 45) u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2093 57),Z5786,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2963 121),Z6942,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3386,Z7277,(R u1 Z37 1)⟩,⟨(R u7 Z722 7),Z4712,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5213,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u62 Z2362 62),Z6084,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u7 Z305 7),Z3689,Z7475,(R u7 Z305 7)⟩,⟨(R Z916 u84 84),Z4873,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1779,(R (R Z5382 u45 45) u109 109),Z1779,Z1779⟩,⟨(R (R Z2582 u52 52) u54 54),Z6404,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z452,Z3882,Z7812,Z452⟩,⟨Z1109,Z4977,Z1109,Z1109⟩,⟨Z1974,Z5578,Z1974,Z1974⟩,⟨(R u63 Z2842 63),Z6744,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z564,Z4260,Z564,Z564⟩,⟨Z1313,(R Z5100 u84 84),Z1313,Z1313⟩,⟨Z2183,Z5811,Z2183,Z2183⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7038,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3452,Z7304,(R u65 Z70 65)⟩,⟨Z771,(R (R (R Z4760 u45 45) u84 84) u109 109),Z771,Z771⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5275,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2434,Z6168,Z2434,Z2434⟩⟩,⟨⟨(R u71 Z325 71),Z3758,Z7584,(R u71 Z325 71)⟩,⟨Z969,Z4899,Z969,Z969⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5403,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u116 Z2648 116),Z6480,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z479,Z4024,Z7839,Z479⟩,⟨(R u7 Z1145 7),Z5026,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2012 71),(R (R Z5730 u45 45) u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6832,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z597 u92 92),Z4362,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1381,(R Z5148 u84 84),Z1381,Z1381⟩,⟨Z2224,(R (R Z5835 u45 45) u109 109),Z2224,Z2224⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7163,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3525,Z7379,(R Z164 u36 36)⟩,⟨Z811,Z4784,Z811,Z811⟩,⟨(R u65 Z1695 65),Z5295,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2469,Z6244,Z2469,Z2469⟩⟩,⟨⟨(R u7 Z341 7),Z3803,Z7684,(R u7 Z341 7)⟩,⟨Z1038,Z4928,Z1038,Z1038⟩,⟨(R u100 Z1866 100),Z5469,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2735,Z6584,Z2735,Z2735⟩⟩,⟨⟨Z517,Z4114,Z517,Z517⟩,⟨(R u32 Z1193 32),(R Z5058 u84 84),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u100 Z2057 100),(R (R Z5763 u45 45) u109 109),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z2946 57),Z6910,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z4560 u45 45) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1403 28),(R (R (R Z5166 u45 45) u84 84) u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2246,Z5918,Z2246,Z2246⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7197,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,Z7260,(R u65 Z25 65)⟩,⟨(R Z701 u94 94),(R (R Z4632 u45 45) u109 109),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1498 u94 94),Z5193,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2280,Z6036,Z2280,Z2280⟩⟩,⟨⟨Z289,Z3642,Z7457,Z289⟩,⟨Z895,Z4857,Z895,Z895⟩,⟨(R u100 Z1749 100),Z5367,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2518 57),Z6340,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u1 Z405 1),Z3863,Z7788,(R u1 Z405 1)⟩,⟨Z1076,Z4955,Z1076,Z1076⟩,⟨Z1937,Z5540,Z1937,Z1937⟩,⟨(R u126 Z2815 126),Z6688,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z551,(R Z4171 u84 84),Z551,Z551⟩,⟨(R u121 Z1271 121),(R Z5085 u84 84),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),(R (R Z5792 u45 45) u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6976,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3413,Z7284,(R u1 Z41 1)⟩,⟨(R u71 Z736 71),(R Z4733 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1568 63),Z5220,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u62 Z2368 62),Z6108,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u7 Z310 7),Z3694,Z7482,(R u7 Z310 7)⟩,⟨Z938,(R (R Z4879 u45 45) u109 109),Z938,Z938⟩,⟨(R Z1790 u36 36),Z5387,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u116 Z2599 116),Z6424,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z460,Z3886,Z7820,Z460⟩,⟨(R Z1123 u94 94),Z5007,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),Z5710,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2855,Z6760,Z2855,Z2855⟩⟩,⟨⟨Z576,Z4286,Z576,Z576⟩,⟨(R Z1339 u94 94),(R Z5110 u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2188,(R (R Z5818 u45 45) u109 109),Z2188,Z2188⟩,⟨(R u121 Z3046 121),Z7050,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3470,Z7339,(R u7 (R u1 Z89 1) 7)⟩,⟨Z788,(R Z4765 u84 84),Z788,Z788⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5280,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6184,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z3763,Z7615,(R u71 Z329 71)⟩,⟨(R u28 Z975 28),(R Z4907 u84 84),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z1851 100),Z5410,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u116 Z2693 116),Z6504,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z483,Z4044,Z483,Z483⟩,⟨(R u71 Z1158 71),(R (R Z5032 u45 45) u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2019 71),Z5743,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2910 116),Z6838,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z605,Z4402,Z605,Z605⟩,⟨(R Z1388 u92 92),(R Z5152 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2230,Z5843,Z2230,Z2230⟩,⟨(R u126 Z3197 126),Z7169,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3534,Z7384,(R Z188 u84 84)⟩,⟨(R u65 Z840 65),(R (R Z4791 u45 45) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5304,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2479 u64 64),Z6264,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z3818,Z7708,(R u71 Z361 71)⟩,⟨Z1049,Z4932,Z1049,Z1049⟩,⟨Z1894,Z5479,Z1894,Z1894⟩,⟨(R (R Z2743 u54 54) u61 61),Z6604,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z523,(R Z4128 u84 84),Z523,Z523⟩,⟨(R u32 Z1202 32),(R Z5064 u84 84),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u100 Z2067 100),Z5768,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2951 121),Z6919,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z653,Z4580,Z653,Z653⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R (R Z5170 u45 45) u84 84) u109 109),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2254,Z5956,Z2254,Z2254⟩,⟨(R u126 Z3304 126),Z7218,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42929 ok42929)
