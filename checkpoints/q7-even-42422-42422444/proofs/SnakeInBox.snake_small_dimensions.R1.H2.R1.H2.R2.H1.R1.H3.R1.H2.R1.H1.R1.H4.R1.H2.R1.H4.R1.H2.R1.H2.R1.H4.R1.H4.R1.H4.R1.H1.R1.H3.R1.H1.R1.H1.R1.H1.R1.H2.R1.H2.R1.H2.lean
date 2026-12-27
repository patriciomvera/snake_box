import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s15971 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1026940568519573594) (lf 548869) (lf 548869)) (node (lf 91882494582086001678942224) (lf 972859989864153110) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6510288969) (lf 3162443)) (node (node (lf 1812111379) (lf 1103503967247908926) (lf 1812111379) (lf 1812111379)) (node (lf 104466155389082) (lf 882795693897973796) (lf 104466155389082) (lf 104466155389082)) (lf 1099008066820260036) (lf 17046683659)) (node (node (lf 14698373275) (lf 6789149491433807593480) (lf 14698373275) (lf 14698373275)) (node (lf 48933703852101) (lf 8191291225207982391364) (lf 48933703852101) (lf 48933703852101)) (lf 17114718439) (lf 136347495694376)) (node (node (lf 8412526040113556504708) (lf 828739301948194828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16107839692) (lf 3211535) (lf 131953878499386))) (node (node (node (lf 9463472261) (lf 1103478674856214536) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 6789140497428692369440) (lf 12282388627) (lf 12282388627)) (lf 122610379350219) (lf 3359067)) (node (node (lf 99516339626131) (lf 6051162634893771505672) (lf 99516339626131) (lf 99516339626131)) (node (lf 13624713411) (lf 828753595599355942) (lf 13624713411) (lf 13624713411)) (lf 66527500755045) (lf 8855247889082935050268)) (node (node (lf 720662262378037388) (lf 7231952413996934955016) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175202411205714526218) (lf 972891875701358672) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 1859795) (lf 11543511084)) (node (node (lf 26940786663433) (lf 720657311219318804) (lf 26940786663433) (lf 26940786663433)) (lf 1744981) (lf 3375389) (lf 14362083414))) (node (node (node (lf 4899282953) (lf 1103500666028621846) (lf 4899282953) (lf 4899282953)) (node (lf 34638307581975) (lf 855771897110446112) (lf 34638307581975) (lf 34638307581975)) (lf 1826911) (lf 3482023)) (node (node (lf 12282159251) (lf 675614715594063880) (lf 12282159251) (lf 12282159251)) (node (lf 117111747289283) (lf 999890383721447462) (lf 117111747289283) (lf 117111747289283)) (lf 62129453998121) (lf 1116987273641295912)) (node (node (lf 6509830173) (lf 972852292208869384) (lf 6509830173) (lf 6509830173)) (lf 121509793849541) (lf 136905573990584) (lf 131953475846196)) (node (node (lf 89464347826477860678565896) (lf 936830093333495828) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9003002018649834291348) (lf 3440941) (lf 136354877866086))) (node (node (node (lf 112711552835717) (lf 1103483075587145776) (lf 112711552835717) (lf 112711552835717)) (node (lf 3825639465) (lf 747687702794911780) (lf 3825639465) (lf 3825639465)) (lf 6913040483) (lf 1080958476085461003)) (node (node (lf 3825475593) (lf 7674566185375712411656) (lf 3825475593) (lf 3825475593)) (node (lf 8412670172896167501956) (lf 882806689014251576) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1941733) (lf 16107044904)) (node (node (lf 8338730055520019054755) (lf 7453160222693544607756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5302214727) (lf 991329) (lf 9371972909123995729972)) (node (node (lf 95119232770189) (lf 747680008495218710) (lf 95119232770189) (lf 95119232770189)) (lf 122060220809366) (lf 3506491) (lf 9150611993433217990732)))) (node (node (node (node (lf 1204357) (lf 1144039658134208608) (lf 1204357) (lf 1204357)) (node (lf 16107577516) (lf 6272631660065350516762) (lf 16107577516) (lf 16107577516)) (lf 136903762043081) (lf 3293515)) (node (node (lf 12013707411) (lf 1103500669115629636) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 90166933372964) (lf 69823216705591) (lf 69823216705591)) (lf 1892455) (lf 1080983764853276683)) (node (node (lf 18143888236557) (lf 7453232278088559411208) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729259970569) (lf 936859778536783942) (lf 57729259970569) (lf 57729259970569)) (lf 7584161841) (lf 1144039658134208552)) (node (node (lf 88858040197222780681601030) (lf 972854491232124940) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6107603027) (lf 3326223) (lf 131954818023496))) (node (node (node (lf 10000375941) (lf 134699301781512) (lf 10000375941) (lf 10000375941)) (node (lf 1387139475112869924) (lf 738678306798600224) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 999920078253867210) (lf 3490145)) (node (node (lf 117108525670533) (lf 630578721601978376) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235375299) (lf 8191183122324250886182) (lf 15235375299) (lf 15235375299)) (lf 62129454243913) (lf 10469769244)) (node (node (lf 990879889489035404) (lf 828737105206640648) (lf 990879889489035404) (lf 990879889489035404)) (lf 119860459299010) (lf 2040053) (lf 139649520484396)) (node (node (lf 57727112241161) (lf 6789149498030877360148) (lf 57727112241161) (lf 57727112241161)) (lf 1531272257522401300) (lf 3522845) (lf 14630518874))) (node (node (node (lf 13422895236) (lf 1103503965234642976) (lf 13422895236) (lf 13422895236)) (node (lf 101717107957911) (lf 8781532972581023940640) (lf 101717107957911) (lf 101717107957911)) (lf 69825498701903) (lf 3539315)) (node (node (lf 2214780949) (lf 5903651732698609958920) (lf 2214780949) (lf 2214780949)) (node (lf 125907840344261) (lf 828755794622611498) (lf 125907840344261) (lf 125907840344261)) (lf 16040960171) (lf 1116991671687872552)) (node (node (lf 2886000675) (lf 7674755336560062316552) (lf 2886000675) (lf 2886000675)) (lf 114912724033677) (lf 16376496348) (lf 8412634130898297126964)) (node (node (lf 12550774955) (lf 6789122477532624715798) (lf 12550774955) (lf 12550774955)) (lf 65427317907527) (lf 3244337) (lf 139654620758136))) (node (node (node (lf 112161729912964) (lf 1103500667773452336) (lf 112161729912964) (lf 112161729912964)) (node (lf 12416630964) (lf 8781397866791225835556) (lf 12416630964) (lf 12416630964)) (lf 15369789603) (lf 12214255627)) (node (node (lf 10330573028833030750228) (lf 6125057697579801018376) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 98531217821735768159698950) (lf 1071957873766481976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175177933) (lf 1035937872303685672)) (node (node (lf 55528894308389) (lf 7453178237092054122508) (lf 55528894308389) (lf 55528894308389)) (lf 7449731143) (lf 3514795) (lf 12214599734)) (node (node (lf 1062946280693907596) (lf 7231952421693516349462) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526426882133) (lf 3277119) (lf 8412679184486756958292)))) (node (node (node (node (lf 1597587) (lf 9150621013826612281444) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 7453250302382673575962) (lf 3959857203) (lf 3959857203)) (lf 136354006221000) (lf 3342673)) (node (node (lf 14161207443) (lf 134704133701702) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866551) (lf 1071946878650482724) (lf 140200551866551) (lf 140200551866551)) (lf 61029808136231) (lf 1080989262411497483)) (node (node (lf 1279039888305586188) (lf 8781397851398063046664) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 57730333745161) (lf 972891874627551302) (lf 57730333745161) (lf 57730333745161)) (lf 132507057660081) (lf 1144050653250650152)) (node (node (lf 15436406946) (lf 5903633724897170210836) (lf 15436406946) (lf 15436406946)) (lf 14295916739) (lf 3326231) (lf 125358016593996))) (node (node (node (lf 13221666949) (lf 134699302060040) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740181) (lf 747685506053357600) (lf 101716973740181) (lf 101716973740181)) (lf 999919527894007962) (lf 3457381)) (node (node (lf 954848892909928580) (lf 666607516339306504) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 55530505183301) (lf 7674701309857208188966) (lf 55530505183301) (lf 55530505183301)) (lf 57731273269289) (lf 136349911810076)) (node (node (lf 1826977) (lf 855758702970912776) (lf 1826977) (lf 1826977)) (lf 42336231399437) (lf 8523800679) (lf 1116987273641721900)) (node (node (lf 31338833158153) (lf 828743702276407316) (lf 31338833158153) (lf 31338833158153)) (lf 117112149942421) (lf 3375401) (lf 15435874400))) (node (node (node (lf 221195) (lf 134701180829732) (lf 221195) (lf 221195)) (node (lf 105015642841239) (lf 909815092638990368) (lf 105015642841239) (lf 105015642841239)) (lf 14967070935) (lf 3219847)) (node (node (lf 3825475607) (lf 6051252706886319079432) (lf 3825475607) (lf 3825475607)) (node (lf 125908377247941) (lf 828759093157494832) (lf 125908377247941) (lf 125908377247941)) (lf 16040681643) (lf 13422362664)) (node (node (lf 11476967587) (lf 936823496263729160) (lf 11476967587) (lf 11476967587)) (lf 8117504253868195217548) (lf 17114710238) (lf 8855392017465150701620)) (node (node (lf 26941055131685) (lf 7969714098252183502870) (lf 26941055131685) (lf 26941055131685)) (lf 103367511432038939215151126) (lf 3391797) (lf 9150566955237920948296))) (node (node (node (lf 2214731789) (lf 134702523007032) (lf 2214731789) (lf 2214731789)) (node (lf 1531963) (lf 765702103586127908) (lf 1531963) (lf 1531963)) (lf 1859779) (lf 13690830859)) (node (node (lf 50031738724379) (lf 7010501413119470108680) (lf 50031738724379) (lf 50031738724379)) (node (lf 57729259987013) (lf 936853181466984510) (lf 57729259987013) (lf 57729259987013)) (lf 15906480301) (lf 1117004865827602472)) (node (node (lf 125906229436579) (lf 738667311682322444) (lf 125906229436579) (lf 125906229436579)) (lf 62127843418185) (lf 3227913) (lf 139650191573046)) (node (node (lf 3154468903) (lf 8781532967083465801750) (lf 3154468903) (lf 3154468903)) (lf 66526426882121) (lf 3178821) (lf 9150611997831264501844)))) (node (node (node (node (lf 1409359877) (lf 1103458883646619656) (lf 1409359877) (lf 1409359877)) (node (lf 12148170915) (lf 936833390257684506) (lf 12148170915) (lf 12148170915)) (lf 1558297154224275530) (lf 3490133)) (node (node (lf 3557007381) (lf 1103503968992739416) (lf 3557007381) (lf 3557007381)) (node (lf 1597507) (lf 792724798580326438) (lf 1597507) (lf 1597507)) (lf 130857387704486) (lf 94568469331996)) (node (node (lf 88521223348365) (lf 6789194527430081380360) (lf 88521223348365) (lf 88521223348365)) (node (lf 119311039013001) (lf 118754235842630) (lf 119311039013001) (lf 119311039013001)) (lf 679987) (lf 8855247897879028072492)) (node (node (lf 31338833174565) (lf 6051252713483388846100) (lf 31338833174565) (lf 31338833174565)) (lf 14430134419) (lf 3522841) (lf 126458065109076))) (node (node (node (lf 188423) (lf 1103464382010146836) (lf 188423) (lf 188423)) (node (lf 1098979476296319124) (lf 828750297064472608) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 14832804045) (lf 3408231)) (node (node (lf 954862087519248516) (lf 6124994647185017716744) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 97926681079912863791333380) (lf 936839987327451174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 66527500738633) (lf 8855392004271011168284)) (node (node (lf 1564823) (lf 8191237149027105013768) (lf 1564823) (lf 1564823)) (lf 114912724082885) (lf 7986667575) (lf 9371981911925203976236)) (node (node (lf 57728186064937) (lf 936830091722801172) (lf 57728186064937) (lf 57728186064937)) (lf 9003002018649834406084) (lf 3244331) (lf 131956697071716))) (node (node (node (lf 80999653353768227677749252) (lf 1103478676869480486) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 855784546461073558) (lf 1071944679627227168) (lf 855784546461073558) (lf 855784546461073558)) (lf 6510338129) (lf 1080949679992307723)) (node (node (lf 5973155863) (lf 6789122469836043321352) (lf 5973155863) (lf 5973155863)) (node (lf 7822338331541218279556) (lf 909823886718713904) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 130857723052202) (lf 14630469672)) (node (node (lf 12013854883) (lf 5682272791614206427148) (lf 12013854883) (lf 12013854883)) (lf 5436465227) (lf 1040505) (lf 1026919677798645812)) (node (node (lf 1351106279510458380) (lf 6494001593950499291158) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 122060287959250) (lf 3522869) (lf 9150620998433449492552))) (node (node (node (lf 3288604689) (lf 134702523285560) (lf 3288604689) (lf 3288604689)) (node (lf 105015911211163) (lf 828752496087728164) (lf 105015911211163) (lf 105015911211163)) (lf 1603338648727339076) (lf 786443)) (node (node (lf 12550643867) (lf 8191093033839028895752) (lf 12550643867) (lf 12550643867)) (node (lf 44535120453641) (lf 936856480001867844) (lf 44535120453641) (lf 44535120453641)) (lf 110621361578709332299202606) (lf 117654187327528)) (node (node (lf 810742502000967812) (lf 8191120057635816423436) (lf 810742502000967812) (lf 810742502000967812)) (lf 101553901350691461298454544) (lf 3195149) (lf 117660227125306)) (node (node (lf 7449600047) (lf 82470351978518) (lf 7449600047) (lf 7449600047)) (lf 6510288981) (lf 3227975) (lf 1117010363385905238))))) (node (node (node (node (node (lf 286739) (lf 9371972930014716657754) (lf 286739) (lf 286739)) (node (lf 11216124826914795094032) (lf 999881587628425238) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 8120967257) (lf 3195211)) (node (node (lf 1812127763) (lf 134702925938750) (lf 1812127763) (lf 1812127763)) (node (lf 102816283967642) (lf 909817289648947236) (lf 102816283967642) (lf 102816283967642)) (lf 1099008066820260004) (lf 109957605818379)) (node (node (lf 981886983818403986) (lf 7010510420318724866056) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 57729796874309) (lf 936856481612562500) (lf 57729796874309) (lf 57729796874309)) (lf 1974385) (lf 1035953265466703912)) (node (node (lf 1026919682631049348) (lf 7453340366678639755276) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 16107839688) (lf 3244303) (lf 139650460008506))) (node (node (node (lf 10000343173) (lf 1103483072902791176) (lf 10000343173) (lf 10000343173)) (node (lf 12550824099) (lf 7231862355198526914592) (lf 12550824099) (lf 12550824099)) (lf 122610379350171) (lf 3440987)) (node (node (lf 117108525670547) (lf 6272523563778688778248) (lf 117108525670547) (lf 117108525670547)) (node (lf 14161584323) (lf 7453313359374526644262) (lf 14161584323) (lf 14161584323)) (lf 57731273498697) (lf 100066027552796)) (node (node (lf 990879889489084564) (lf 828737102924939272) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175256455500754599946) (lf 999913473465630800) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 1859763) (lf 125355869110316)) (node (node (lf 57727649128487) (lf 7674584206371291693076) (lf 57727649128487) (lf 57727649128487)) (lf 1531272257522516036) (lf 3440925) (lf 126458199326806))) (node (node (node (lf 79791760605864921497911300) (lf 1103478676466827296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 93696104730989123407855654) (lf 882793492593016864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 53332690034775) (lf 3359091)) (node (node (lf 118209782145171) (lf 7674521149379438624776) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840311491) (lf 1071947978162110502) (lf 125907840311491) (lf 125907840311491)) (lf 66527500509225) (lf 12080021544)) (node (node (lf 1297089471455658000) (lf 999873890375745544) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 112713566560397) (lf 2007277) (lf 136351522422836)) (node (node (lf 90067113590792198824411146) (lf 999880488116797460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1761367) (lf 3457325) (lf 139653412798566))) (node (node (node (lf 112711552966797) (lf 1103486374122078256) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639541) (lf 7674593222366639472676) (lf 8120639541) (lf 8120639541)) (lf 15504023779) (lf 12080021515)) (node (node (lf 5972959241) (lf 7969714090555602108424) (lf 5972959241) (lf 5972959241)) (node (lf 56630687899719) (lf 909828284765225016) (lf 56630687899719) (lf 56630687899719)) (lf 1941709) (lf 16643981352)) (node (node (lf 1351717) (lf 7674521151578461880332) (lf 1351717) (lf 1351717)) (lf 6375989323) (lf 925793) (lf 109963377180726)) (node (node (lf 97318390243469) (lf 765694404723032086) (lf 97318390243469) (lf 97318390243469)) (lf 1777753) (lf 3522875) (lf 9150666036628746534988)))) (node (node (node (node (lf 1335429) (lf 1080990361923141728) (lf 1335429) (lf 1335429)) (node (lf 1966257) (lf 7453223280784909303834) (lf 1966257) (lf 1966257)) (lf 136903762026697) (lf 3490125)) (node (node (lf 14161191059) (lf 1103503967650562116) (lf 14161191059) (lf 14161191059)) (node (lf 1432179320012849198) (lf 8781559996377811468324) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 61029942616135) (lf 125351037239307)) (node (node (lf 1279039888305635348) (lf 7674593206973476683784) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 57730333810761) (lf 972888576092618822) (lf 57730333810761) (lf 57730333810761)) (lf 62129454063665) (lf 1080990361923141672)) (node (node (lf 88859811120685952419553286) (lf 7674755338759085572108) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 6107619411) (lf 3211543) (lf 136352864600136))) (node (node (node (lf 11074117765) (lf 1103496267042521096) (lf 11074117765) (lf 11074117765)) (node (lf 1387139475112869908) (lf 8781388857392947822624) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 999920078253867162) (lf 3514795)) (node (node (lf 117110136348821) (lf 5903624711100845686792) (lf 117110136348821) (lf 117110136348821)) (node (lf 1017928978064244931) (lf 828753597881057318) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 62129454243881) (lf 125354795368476)) (node (node (lf 1319067) (lf 7231979435594699227144) (lf 1319067) (lf 1319067)) (lf 1679437) (lf 2007269) (lf 954857685445673004)) (node (node (lf 31339370061861) (lf 747678908983590932) (lf 31339370061861) (lf 31339370061861)) (lf 121510599237843) (lf 3277089) (lf 131956025983066))) (node (node (node (lf 13422895236) (lf 1103478676735262756) (lf 13422895236) (lf 13422895236)) (node (lf 105015777091751) (lf 909815090625691680) (lf 105015777091751) (lf 105015777091751)) (lf 52232909938767) (lf 3252619)) (node (node (lf 1543675913) (lf 693629114103578632) (lf 1543675913) (lf 1543675913)) (node (lf 112713432342661) (lf 909820588183830570) (lf 112713432342661) (lf 112713432342661)) (lf 15906463915) (lf 1144013269854748712)) (node (node (lf 3422871587) (lf 909801898499457032) (lf 3422871587) (lf 3422871587)) (lf 121510062301325) (lf 2089087) (lf 7896161325630509187124)) (node (node (lf 12550758563) (lf 7231844335302459260950) (lf 12550758563) (lf 12550758563)) (lf 52232641372183) (lf 3260721) (lf 954873078608461896))) (node (node (node (lf 918828892453707908) (lf 1103503966308384816) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 136351858475188) (lf 765702101304426532) (lf 136351858475188) (lf 136351858475188)) (lf 1892579) (lf 12482723851)) (node (node (lf 10330573028833030750216) (lf 6272631650169745866760) (lf 10330573028833030750216) (lf 10330573028833030750216)) (node (lf 1646665) (lf 936849884542795832) (lf 1646665) (lf 1646665)) (lf 16175177901) (lf 1117002666804314152)) (node (node (lf 55528894341157) (lf 6789122472035066576908) (lf 55528894341157) (lf 55528894341157)) (lf 7449862223) (lf 3547567) (lf 125356540198966)) (node (node (lf 1062944631225090188) (lf 7969822184643240591382) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 5973401685) (lf 3309887) (lf 9150548947436481200212)))) (node (node (node (node (lf 1597603) (lf 9150666049822886068324) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 7674611231267590848538) (lf 3959873587) (lf 3959873587)) (lf 136354006204616) (lf 3391829)) (node (node (lf 14161240211) (lf 134704670638150) (lf 14161240211) (lf 14161240211)) (node (lf 17114325179) (lf 6789167522324991524902) (lf 17114325179) (lf 17114325179)) (lf 108203214782563847118798886) (lf 1144046255204073483)) (node (node (lf 88521223397525) (lf 6494019600652427411464) (lf 88521223397525) (lf 88521223397525)) (node (lf 119311039013061) (lf 999913472794427462) (lf 119311039013061) (lf 119311039013061)) (lf 132507124990160) (lf 98967589650476)) (node (node (lf 126456052375714) (lf 6493929535256949604372) (lf 126456052375714) (lf 126456052375714)) (lf 14295916691) (lf 3408153) (lf 139651667968076))) (node (node (node (lf 13221798021) (lf 1103472078054785036) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 765699904562872352) (lf 99517816152213) (lf 99517816152213)) (lf 14832853205) (lf 3506533)) (node (node (lf 954862087519248530) (lf 7674512142180183867400) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 55531042054213) (lf 855775195645329446) (lf 55531042054213) (lf 55531042054213)) (lf 66528037642341) (lf 139648446742556)) (node (node (lf 1269911) (lf 882780298453483528) (lf 1269911) (lf 1269911)) (lf 44535388872717) (lf 8523800663) (lf 8855464070661142249516)) (node (node (lf 57728185999397) (lf 855765300040679444) (lf 57728185999397) (lf 57728185999397)) (lf 121510599237829) (lf 3408169) (lf 16107044960))) (node (node (node (lf 352267) (lf 1103496268921569316) (lf 352267) (lf 352267)) (node (lf 855785096552530086) (lf 936836690403262496) (lf 855785096552530086) (lf 855785096552530086)) (lf 17114587355) (lf 3416479)) (node (node (lf 5972959255) (lf 6125039683181291503624) (lf 5972959255) (lf 5972959255)) (node (lf 117111747289221) (lf 828759095439196208) (lf 117111747289221) (lf 117111747289221)) (lf 15235375275) (lf 13690830888)) (node (node (lf 12013838499) (lf 972852293282758664) (lf 12013838499) (lf 12013838499)) (lf 8707800064226900869260) (lf 17114710206) (lf 9150539922645040398388)) (node (node (lf 26941055131661) (lf 720658410730946582) (lf 26941055131661) (lf 26941055131661)) (lf 122610110882003) (lf 3424565) (lf 1117002666804510792))) (node (node (node (lf 5435957261) (lf 1103496270263746616) (lf 5435957261) (lf 5435957261)) (node (lf 34638576115739) (lf 6789194542823244169252) (lf 34638576115739) (lf 34638576115739)) (lf 1859747) (lf 14227767307)) (node (node (lf 10404224881745549475850) (lf 7231862342004387381256) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 40136939708425) (lf 104460584534078) (lf 40136939708425) (lf 40136939708425)) (lf 1957999) (lf 963886874261880872)) (node (node (lf 125906229502117) (lf 6789149493632830849036) (lf 125906229502117) (lf 125906229502117)) (lf 62128917192777) (lf 3293449) (lf 963870382258569270)) (node (node (lf 4228243499) (lf 909809593067552790) (lf 4228243499) (lf 4228243499)) (lf 8120901719) (lf 3342661) (lf 8412697199984778100822)))) (node (node (node (node (lf 2483101701) (lf 1103463281693196296) (lf 2483101701) (lf 2483101701)) (node (lf 12148170899) (lf 909811794104107034) (lf 12148170899) (lf 12148170899)) (lf 1558297154224275482) (lf 3539285)) (node (node (lf 5704491029) (lf 134704670769240) (lf 5704491029) (lf 5704491029)) (node (lf 4765294659) (lf 792724800862027814) (lf 4765294659) (lf 4765294659)) (lf 15503999142) (lf 7822194192156302082076)) (node (node (lf 121506840682645) (lf 7010555456314998652936) (lf 121506840682645) (lf 121506840682645)) (node (lf 114362699776136) (lf 122052770775110) (lf 114362699776136) (lf 114362699776136)) (lf 1666396739890462770) (lf 9150395803058917769260)) (node (node (lf 22542605918217) (lf 6493974571253223391252) (lf 22542605918217) (lf 22542605918217)) (lf 14698569923) (lf 3195163) (lf 131955623329876))) (node (node (node (lf 319495) (lf 1103472078591655956) (lf 319495) (lf 319495)) (node (lf 1098977826827436180) (lf 7453313356075991760928) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 14832803997) (lf 3342697)) (node (node (lf 1237015) (lf 6493929528659879837704) (lf 1237015) (lf 1237015)) (node (lf 97926681115941660810297348) (lf 91266445000742) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 66527500738601) (lf 11543085096)) (node (node (lf 1826967) (lf 882780300735184904) (lf 1826967) (lf 1826967)) (lf 121510062301387) (lf 2039929) (lf 116560312827956)) (node (node (lf 57727649128457) (lf 81370840350740) (lf 57727649128457) (lf 57727649128457)) (lf 9003002018649834406036) (lf 3260715) (lf 136354743648356))) (node (node (node (lf 81000833945388945089052676) (lf 1103483074916057126) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515577) (lf 6494001601647080685604) (lf 1515577) (lf 1515577)) (lf 53332689952801) (lf 327691)) (node (node (lf 2214764553) (lf 7010483398720960593928) (lf 2214764553) (lf 2214764553)) (node (lf 8412634141899923931268) (lf 972874282441424944) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 129757540335786) (lf 786472)) (node (node (lf 15235080355) (lf 6272568601973985820684) (lf 15235080355) (lf 15235080355)) (lf 5436465223) (lf 1040497) (lf 1116991671688233012)) (node (node (lf 1351104630041640972) (lf 6789149499130388987926) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 999917878962176150) (lf 3408183) (lf 9372026963314640552008))) (node (node (node (lf 5436088337) (lf 1103489673596534846) (lf 5436088337) (lf 5436088337)) (node (lf 102816351084699) (lf 828752498369429540) (lf 102816351084699) (lf 102816351084699)) (lf 1603338648727339044) (lf 15435874315)) (node (node (lf 14698127515) (lf 738665112659066888) (lf 14698127515) (lf 14698127515)) (node (lf 57730333745223) (lf 972885277557702724) (lf 57730333745223) (lf 57730333745223)) (lf 16175194343) (lf 1117010363385823272)) (node (node (lf 1026919682631049378) (lf 765688909446594572) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 132505178579145) (lf 3244301) (lf 12483035194)) (node (node (lf 1450033) (lf 1071939182068809750) (lf 1450033) (lf 1450033)) (lf 66526426865737) (lf 3260743) (lf 9150611998930776129622))))) (node (node (node (node (node (lf 548883) (lf 1035953265466703968) (lf 548883) (lf 548883)) (node (lf 1450156) (lf 6272613645666841002010) (lf 1450156) (lf 1450156)) (lf 119311441764553) (lf 3244363)) (node (node (lf 10134659219) (lf 134703328313412) (lf 10134659219) (lf 10134659219)) (node (lf 855786745484361882) (lf 936838887815823396) (lf 855786745484361882) (lf 855786745484361882)) (lf 1099004218327990436) (lf 116554675683339)) (node (node (lf 1286173) (lf 7231871349203642138632) (lf 1286173) (lf 1286173)) (node (lf 44535120437257) (lf 972885278631592004) (lf 44535120437257) (lf 44535120437257)) (lf 62129856913489) (lf 1080989262411497512)) (node (node (lf 1368103) (lf 909804095509413900) (lf 1368103) (lf 1368103)) (lf 1728595) (lf 3260687) (lf 9150485882748046737466))) (node (node (node (lf 11074084997) (lf 1103486371437723656) (lf 11074084997) (lf 11074084997)) (node (lf 12550824083) (lf 738678304516898848) (lf 12550824083) (lf 12550824083)) (lf 122610245066955) (lf 3539291)) (node (node (lf 117110136283283) (lf 6493884492663606050824) (lf 117110136283283) (lf 117110136283283)) (node (lf 15235326147) (lf 7674674288259443916838) (lf 15235326147) (lf 15235326147)) (lf 57731273498665) (lf 102265050841116)) (node (node (lf 990879889489084556) (lf 7674674271766769500168) (lf 990879889489084556) (lf 990879889489084556)) (lf 14698520779) (lf 1728691) (lf 131952938975276)) (node (node (lf 31338833174537) (lf 738671709728833556) (lf 31338833174537) (lf 31338833174537)) (lf 1531272257522515988) (lf 3473693) (lf 131955757547606))) (node (node (node (lf 1122436) (lf 1103483074513403936) (lf 1122436) (lf 1122436)) (node (lf 93696104730989123407855638) (lf 7674728328156437577760) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 69825498701915) (lf 3391859)) (node (node (lf 14429905047) (lf 7969669054559328321544) (lf 14429905047) (lf 14429905047)) (node (lf 125908377182403) (lf 792726997603581994) (lf 125908377182403) (lf 125908377182403)) (lf 108807751488355205353373736) (lf 98962489376808)) (node (node (lf 1319068) (lf 74773770584072) (lf 1319068) (lf 1319068)) (lf 121510062301381) (lf 2007261) (lf 139650057355316)) (node (node (lf 10994520702000933650442) (lf 1071938082557460500) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 52232641470535) (lf 3506477) (lf 136355548954736))) (node (node (node (lf 94568470126724) (lf 1103489672657010736) (lf 94568470126724) (lf 94568470126724)) (node (lf 8120639529) (lf 8191102056431446442020) (lf 8120639529) (lf 8120639529)) (lf 1876195) (lf 98962489376779)) (node (node (lf 5973155873) (lf 720650714149552136) (lf 5973155873) (lf 5973155873)) (node (lf 98530627489893313900199942) (lf 936849882932101176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1941677) (lf 17046683688)) (node (node (lf 29140078370853) (lf 5903651734897633214476) (lf 29140078370853) (lf 29140078370853)) (lf 7449731147) (lf 3318163) (lf 116560447045686)) (node (node (lf 130304007577741) (lf 792716002487304214) (lf 130304007577741) (lf 130304007577741)) (lf 53332287348821) (lf 3211583) (lf 9372026965513663807564)))) (node (node (node (node (lf 1597573) (lf 1144040757645852768) (lf 1597573) (lf 1597573)) (node (lf 1466419) (lf 6789149501329412243482) (lf 1466419) (lf 1466419)) (lf 119311374647496) (lf 3178833)) (node (node (lf 10403111059) (lf 134703328591940) (lf 10403111059) (lf 10403111059)) (node (lf 11732696719070832541742) (lf 936838889426518052) (lf 11732696719070832541742) (lf 11732696719070832541742)) (lf 61029942616103) (lf 136347495694347)) (node (node (lf 1279039888305635340) (lf 8191102041038283653128) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 48933703852041) (lf 999910174259494982) (lf 48933703852041) (lf 48933703852041)) (lf 132507192107185) (lf 1117019159478976552)) (node (node (lf 88859811120685952352403462) (lf 8191264172823892541452) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 14430150867) (lf 3227927) (lf 139651399532616))) (node (node (node (lf 13221601413) (lf 1103500665089097736) (lf 13221601413) (lf 13221601413)) (node (lf 1387139475112755220) (lf 6494001599448057430048) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 999920078253801626) (lf 3375461)) (node (node (lf 117110136283269) (lf 6124985639985762959368) (lf 117110136283269) (lf 117110136283269)) (node (lf 1613893) (lf 8781478932684030279718) (lf 1613893) (lf 1613893)) (lf 66527500755017) (lf 126454307012636)) (node (node (lf 1319063) (lf 855758700689211400) (lf 1319063) (lf 1319063)) (lf 44535388921925) (lf 2007253) (lf 9150539918246993887276)) (node (node (lf 26940786647049) (lf 7674638249566820237332) (lf 26940786647049) (lf 26940786647049)) (lf 119311307530437) (lf 3227943) (lf 139652607492186))) (node (node (node (lf 1638537) (lf 1103483074781839396) (lf 1638537) (lf 1638537)) (node (lf 105015777091735) (lf 936836688792567840) (lf 105015777091735) (lf 105015777091735)) (lf 69825364451415) (lf 3449251)) (node (node (lf 5972877333) (lf 7674539163777948139528) (lf 5972877333) (lf 5972877333)) (node (lf 125908377215173) (lf 936842186350706730) (lf 125908377215173) (lf 125908377215173)) (lf 16040878283) (lf 12214255656)) (node (node (lf 6644097059) (lf 7969930263337716285448) (lf 6644097059) (lf 6644097059)) (lf 130306155323533) (lf 8523735103) (lf 954862083492184116)) (node (node (lf 102266125508770) (lf 720658408449245206) (lf 102266125508770) (lf 102266125508770)) (lf 65426780905495) (lf 3309873) (lf 963880277863219272))) (node (node (node (lf 9961593105863934033926) (lf 1103486374658949176) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 16644513974) (lf 7453250307880231714852) (lf 16644513974) (lf 16644513974)) (lf 15504007363) (lf 1080966172666970123)) (node (node (lf 10330573028833030733832) (lf 6493992579054663139336) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 44535120453701) (lf 882809987549134910) (lf 44535120453701) (lf 44535120453701)) (lf 15906676941) (lf 112156629106728)) (node (node (lf 99517413499043) (lf 7453205258689818394636) (lf 99517413499043) (lf 99517413499043)) (lf 1712209) (lf 3178761) (lf 126456051843126)) (node (node (lf 1062946280693858444) (lf 828744801788035094) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 66526963769431) (lf 3350935) (lf 1026937269984690260)))) (node (node (node (node (lf 106663500726404) (lf 9150666050922397696102) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282405043) (lf 8191120065332397817882) (lf 12282405043) (lf 12282405043)) (lf 1794139) (lf 3424597)) (node (node (lf 7748434236364146507923) (lf 16442523718) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325175) (lf 6789194543922755797030) (lf 17114325175) (lf 17114325175)) (lf 131407143526567) (lf 10469310492)) (node (node (lf 88521223397517) (lf 765686708141637640) (lf 88521223397517) (lf 88521223397517)) (node (lf 114912455598217) (lf 114356189265990) (lf 114912455598217) (lf 114912455598217)) (lf 132507124990128) (lf 7822230229749414133804)) (node (node (lf 15436529831) (lf 7674521155976508391444) (lf 15436529831) (lf 15436529831)) (lf 14698602707) (lf 3424537) (lf 14227865684))) (node (node (node (lf 7231862348606289805445) (lf 1103483073171226636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973625493) (lf 792721502327144480) (lf 101716973625493) (lf 101716973625493)) (lf 14832853197) (lf 3539301)) (node (node (lf 954862087049461892) (lf 666607518621007880) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 55531042086981) (lf 882796793409601574) (lf 55531042086981) (lf 55531042086981)) (lf 62129454227529) (lf 9150485866255372320796)) (node (node (lf 1564827) (lf 7674728314962298044424) (lf 1564827) (lf 1564827)) (lf 1495239061920104460) (lf 8523800631) (lf 9150611975841031946284)) (node (node (lf 57727112224777) (lf 7674728321559367811092) (lf 57727112224777) (lf 57727112224777)) (lf 121510599237781) (lf 3457321) (lf 16643981408))) (node (node (node (lf 614411) (lf 1103500666968145956) (lf 614411) (lf 614411)) (node (lf 855785096552530070) (lf 972865487422292000) (lf 855785096552530070) (lf 855785096552530070)) (lf 17114587351) (lf 3383707)) (node (node (lf 3825393673) (lf 6272613635771236352008) (lf 3825393673) (lf 3825393673)) (node (lf 125908377182341) (lf 855780693203468336) (lf 125908377182341) (lf 125908377182341)) (lf 130857723248842) (lf 14227767336)) (node (node (lf 15235063971) (lf 999873891047030792) (lf 15235063971) (lf 15235063971)) (lf 8707854109071898132620) (lf 17114579134) (lf 963869282746941492)) (node (node (lf 24741897609229) (lf 738672806958759958) (lf 24741897609229) (lf 24741897609229)) (lf 119311441748119) (lf 3473717) (lf 8486529204579442917448))) (node (node (node (lf 2214731785) (lf 1103500668310323256) (lf 2214731785) (lf 2214731785)) (node (lf 34638576050203) (lf 792723699068698660) (lf 34638576050203) (lf 34638576050203)) (lf 1876069) (lf 14362001419)) (node (node (lf 10404369013426366930954) (lf 738665110377365512) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 48933703852103) (lf 936853183077679166) (lf 48933703852103) (lf 48933703852103)) (lf 69826572574823) (lf 116554675683368)) (node (node (lf 125905692565637) (lf 765688907164893196) (lf 125905692565637) (lf 125905692565637)) (lf 101553310987325458780586000) (lf 3326217) (lf 109963645616186)) (node (node (lf 4228243495) (lf 936831191234428950) (lf 4228243495) (lf 4228243495)) (lf 53332287332425) (lf 3162439) (lf 1026938369496318038)))) (node (node (node (node (lf 4630585349) (lf 1103469878763061256) (lf 4630585349) (lf 4630585349)) (node (lf 12550856883) (lf 6125057710773940551712) (lf 12550856883) (lf 12550856883)) (lf 1558297154224209946) (lf 3359063)) (node (node (lf 5704687637) (lf 134705073422430) (lf 5704687637) (lf 5704687637)) (node (lf 5033730115) (lf 7010591501604692099110) (lf 5033730115) (lf 5033730115)) (lf 15973802150) (lf 98966515908636)) (node (node (lf 121506840682637) (lf 792708305905909768) (lf 121506840682637) (lf 121506840682637)) (node (lf 118760746287240) (lf 130849266532422) (lf 118760746287240) (lf 118760746287240)) (lf 2007251) (lf 9371756731943835041836)) (node (node (lf 57727112241189) (lf 720657308937617428) (lf 57727112241189) (lf 57727112241189)) (lf 14698569875) (lf 3244315) (lf 136353669906516))) (node (node (node (lf 581639) (lf 1103483073708097556) (lf 581639) (lf 581639)) (node (lf 1098979476296204436) (lf 7969822190140798730272) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 14832738461) (lf 3285391)) (node (node (lf 5838921751) (lf 6789077433839769534472) (lf 5838921751) (lf 5838921751)) (node (lf 117111478853827) (lf 936839988938145830) (lf 117111478853827) (lf 117111478853827)) (lf 57731139051561) (lf 94564442800168)) (node (node (lf 1827007) (lf 909801896486158344) (lf 1827007) (lf 1827007)) (lf 130306155323595) (lf 16712106200) (lf 12080382004)) (node (node (lf 57728185999369) (lf 7969930269934786052116) (lf 57728185999369) (lf 57728185999369)) (lf 9002984002601856041108) (lf 3309867) (lf 139653278580836))) (node (node (node (lf 81000834017446539126980612) (lf 1103478677137915946) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772813353) (lf 6789149506826970382372) (lf 31339772813353) (lf 31339772813353)) (lf 12986944728738332016672) (lf 11543085067)) (node (node (lf 5972959253) (lf 7231844327605877866504) (lf 5972959253) (lf 5972959253)) (node (lf 8412670170696942895236) (lf 96764003139632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 130857051963562) (lf 15301640232)) (node (node (lf 12013887651) (lf 7231799293808627335180) (lf 12013887651) (lf 12013887651)) (lf 6376005711) (lf 1040481) (lf 8855464075059188760628)) (node (node (lf 97318390292645) (lf 747680006213517334) (lf 97318390292645) (lf 97318390292645)) (lf 118761685926038) (lf 3522871) (lf 8412670172889455689804))) (node (node (node (lf 5436219409) (lf 134702925660222) (lf 5436219409) (lf 5436219409)) (node (lf 104466155454634) (lf 7453340379872779288612) (lf 104466155454634) (lf 104466155454634)) (lf 125909316706469) (lf 16107044875)) (node (node (lf 102814874558611) (lf 8781388844198808289288) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933166964745) (lf 107759119417412) (lf 48933166964745) (lf 48933166964745)) (lf 17114734831) (lf 125351037239336)) (node (node (lf 1026915284114751620) (lf 792710504929165324) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 131955422757064) (lf 3326221) (lf 125356808634426)) (node (node (lf 62125695672361) (lf 8191264178321450680342) (lf 62125695672361) (lf 62125695672361)) (lf 5973385289) (lf 3293511) (lf 9371972927815693402198))))) (node (node (node (node (node (lf 548899) (lf 1117018059967332448) (lf 548899) (lf 548899)) (node (lf 16107577516) (lf 720660609754202138) (lf 16107577516) (lf 16107577516)) (lf 136903762043093) (lf 3260747)) (node (node (lf 10403094675) (lf 1103496271069052996) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 972867685371658276) (lf 1564735) (lf 1564735)) (lf 1099008066820014244) (lf 119853210615819)) (node (node (lf 18143888236565) (lf 747672309632122888) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166948361) (lf 999906876395864132) (lf 48933166948361) (lf 48933166948361)) (lf 62129856716849) (lf 1117018059967332392)) (node (node (lf 56628540153895) (lf 936825693676290060) (lf 56628540153895) (lf 56628540153895)) (lf 5839167571) (lf 3293455) (lf 13422559304))) (node (node (node (lf 13221568645) (lf 1103489669972656136) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 7453223284083444187168) (lf 1482805) (lf 1482805)) (lf 122610245001371) (lf 3318163)) (node (node (lf 99516339626117) (lf 630578719320277000) (lf 99516339626117) (lf 99516339626117)) (node (lf 14161633475) (lf 7969822193439333613606) (lf 14161633475) (lf 14161633475)) (lf 66528037642343) (lf 116558702215196)) (node (node (lf 990878240020267148) (lf 7969822176946659196936) (lf 990878240020267148) (lf 990878240020267148)) (lf 14698504387) (lf 134155586912434) (lf 136350985551916)) (node (node (lf 57728185999399) (lf 6494001592850987663380) (lf 57728185999399) (lf 57728185999399)) (lf 1531270608053633044) (lf 3490077) (lf 139652339056726))) (node (node (node (lf 13422895236) (lf 1103500666699710496) (lf 13422895236) (lf 13422895236)) (node (lf 101717107957927) (lf 882793494874718240) (lf 101717107957927) (lf 101717107957927)) (lf 69825498701911) (lf 3424627)) (node (node (lf 117659959222418) (lf 675614717875765256) (lf 117659959222418) (lf 117659959222418)) (node (lf 117111747322053) (lf 792726999885283370) (lf 117111747322053) (lf 117111747322053)) (lf 16040960203) (lf 1080962874132037672)) (node (node (lf 2617548835) (lf 1071931485487415304) (lf 2617548835) (lf 2617548835)) (lf 130306155323589) (lf 1941725) (lf 9150485879449511854132)) (node (node (lf 11611234467) (lf 6493974572352735019030) (lf 11611234467) (lf 11611234467)) (lf 47834326425623) (lf 3178801) (lf 139654083887216))) (node (node (node (lf 112160656171140) (lf 134701986136112) (lf 112160656171140) (lf 112160656171140)) (node (lf 136901614297269) (lf 747687705076613156) (lf 136901614297269) (lf 136901614297269)) (lf 15369789635) (lf 1080962874132037643)) (node (node (lf 5973155849) (lf 8781370829800298774536) (lf 5973155849) (lf 5973155849)) (node (lf 98531217785703672605851654) (lf 101162049650744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177957) (lf 1026930672914726952)) (node (node (lf 55528357437477) (lf 6272586616372495335436) (lf 55528357437477) (lf 55528357437477)) (lf 6375989319) (lf 3350935) (lf 117659958689846)) (node (node (lf 130303739076749) (lf 792716004769005590) (lf 130303739076749) (lf 130303739076749)) (lf 48934106603593) (lf 3244351) (lf 963886874932985940)))) (node (node (node (node (lf 1335443) (lf 8855473108646722584676) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 7453232287984164061210) (lf 3691421747) (lf 3691421747)) (lf 136354006221012) (lf 3244369)) (node (node (lf 12013723795) (lf 134703730999366) (lf 12013723795) (lf 12013723795)) (node (lf 12819325111) (lf 999889284209819684) (lf 12819325111) (lf 12819325111)) (lf 57731273252903) (lf 139646433230859)) (node (node (lf 1279038238836817932) (lf 747672311913824264) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729796874249) (lf 111057654333510) (lf 57729796874249) (lf 57729796874249)) (lf 132507191877809) (lf 1117024657037197352)) (node (node (lf 12215181474) (lf 8781559983183671934988) (lf 12215181474) (lf 12215181474)) (lf 14698586323) (lf 3293463) (lf 13690994764))) (node (node (node (lf 11074183301) (lf 1103503963624030216) (lf 11074183301) (lf 11074183301)) (node (lf 101716973740197) (lf 6789149504627947126816) (lf 101716973740197) (lf 101716973740197)) (lf 990912328639266970) (lf 3391845)) (node (node (lf 810733704834072708) (lf 6493920521460625080328) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 46734412161093) (lf 855775193363628070) (lf 46734412161093) (lf 46734412161093)) (lf 66527500754985) (lf 131951865233436)) (node (node (lf 1564833) (lf 7674701293364533772296) (lf 1564833) (lf 1564833)) (lf 44535388921869) (lf 2007221) (lf 1026915279752134700)) (node (node (lf 57727649128485) (lf 792714905257377812) (lf 57727649128485) (lf 57727649128485)) (lf 119311307530389) (lf 3309863) (lf 15301640288))) (node (node (node (lf 106507) (lf 1103489671851704356) (lf 106507) (lf 106507)) (node (lf 101717107859607) (lf 87967910117408) (lf 101717107859607) (lf 101717107859607)) (lf 69825364418639) (lf 3187075)) (node (node (lf 2214780937) (lf 693629116385280008) (lf 2214780937) (lf 2214780937)) (node (lf 125907571875973) (lf 972870983906541610) (lf 125907571875973) (lf 125907571875973)) (lf 16040878251) (lf 12482723880)) (node (node (lf 11208532131) (lf 8191291192222633558024) (lf 11208532131) (lf 11208532131)) (lf 130305886822541) (lf 69826438225983) (lf 8412670159695316156468)) (node (node (lf 1417261) (lf 7674566193072293806102) (lf 1417261) (lf 1417261)) (lf 103367511432038939215151174) (lf 3375413) (lf 9150548940839411433544))) (node (node (node (lf 1140957193) (lf 1103489673193881656) (lf 1140957193) (lf 1140957193)) (node (lf 16644513972) (lf 8191120070829955956772) (lf 16644513972) (lf 16644513972)) (lf 15504007331) (lf 13422362635)) (node (node (lf 1269787) (lf 6789140484234552836104) (lf 1269787) (lf 1269787)) (node (lf 48933166964805) (lf 909831583300108350) (lf 48933166964805) (lf 48933166964805)) (lf 15906676909) (lf 1080976068271767592)) (node (node (lf 125905692565667) (lf 738667309400621068) (lf 125905692565667) (lf 125905692565667)) (lf 53331750395977) (lf 3211529) (lf 131953610063926)) (node (node (lf 4228259887) (lf 7674728322658879438870) (lf 4228259887) (lf 4228259887)) (lf 6510288983) (lf 3547567) (lf 1117009263874277460)))) (node (node (node (node (lf 872488965) (lf 9372063008604333998182) (lf 872488965) (lf 872488965)) (node (lf 12550840499) (lf 909811792090808346) (lf 12550840499) (lf 12550840499)) (lf 52232909840411) (lf 3473749)) (node (node (lf 1220629) (lf 134704133898320) (lf 1220629) (lf 1220629)) (node (lf 139650796044470) (lf 7010555472807673069606) (lf 139650796044470) (lf 139650796044470)) (lf 15973802210) (lf 6641602571436743295004)) (node (node (lf 121506572230797) (lf 7674611221371986198536) (lf 121506572230797) (lf 121506572230797)) (node (lf 119310502109321) (lf 1071971067906097222) (lf 119310502109321) (lf 119310502109321)) (lf 132506990543024) (lf 810742497369554988)) (node (node (lf 26940786663461) (lf 675621314945531924) (lf 26940786663461) (lf 26940786663461)) (lf 14430134467) (lf 3490073) (lf 125358553464916))) (node (node (node (lf 73735) (lf 134699570216972) (lf 73735) (lf 73735)) (node (lf 1098979476296319140) (lf 7231952427191074488352) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 14832853149) (lf 3359079)) (node (node (lf 7822230220957683957892) (lf 5903633718300100444168) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97926090784102505085681668) (lf 909818389160575014) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 62129454227497) (lf 8412670146501176623132)) (node (node (lf 1826971) (lf 7969876220142187741192) (lf 1826971) (lf 1826971)) (lf 1495237412451287052) (lf 7986798647) (lf 9371972904725949218860)) (node (node (lf 31339370061833) (lf 909808493555925012) (lf 31339370061833) (lf 31339370061833)) (lf 119311307415701) (lf 3195179) (lf 17046683744))) (node (node (node (lf 42334217805837) (lf 134701181108260) (lf 42334217805837) (lf 42334217805837)) (node (lf 828762948696850582) (lf 999887085186564128) (lf 828762948696850582) (lf 828762948696850582)) (lf 139652943790294) (lf 10469212171)) (node (node (lf 5972877321) (lf 6493974564656153624584) (lf 5972877321) (lf 5972877321)) (node (lf 8412670172896167502018) (lf 882802290967740464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 130857723248810) (lf 14362001448)) (node (node (lf 11476983971) (lf 1071931485487693832) (lf 11476983971) (lf 11476983971)) (lf 8707854109071898083468) (lf 140203706269886) (lf 9150548929844295155764)) (node (node (lf 26941055082509) (lf 738672809240461334) (lf 26941055082509) (lf 26941055082509)) (lf 122610110881943) (lf 3506485) (lf 9150611991234194735176))) (node (node (node (lf 3288473609) (lf 1103503966845255736) (lf 3288473609) (lf 3288473609)) (node (lf 1414162721943142426) (lf 792723701350400036) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 57731139018789) (lf 14630469643)) (node (node (lf 10537361555) (lf 7674584199774221926408) (lf 10537361555) (lf 10537361555)) (node (lf 57729796874311) (lf 909834881834991684) (lf 57729796874311) (lf 57729796874311)) (lf 13503521126143398363182) (lf 1117009263874179112)) (node (node (lf 125906229436549) (lf 7453250294686092181516) (lf 125906229436549) (lf 125906229436549)) (lf 101553901283135817486237712) (lf 3178765) (lf 116560715481146)) (node (node (lf 7449468967) (lf 999881586957139990) (lf 7449468967) (lf 7449468967)) (lf 66526963769429) (lf 3211591) (lf 1080981565830070358)))) (node (node (node (node (lf 4630618117) (lf 1103472077786349576) (lf 4630618117) (lf 4630618117)) (node (lf 12282388643) (lf 6493992592248802672672) (lf 12282388643) (lf 12282388643)) (lf 1558295504352788506) (lf 3424599)) (node (node (lf 46732801187861) (lf 5682227753418909384712) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033746499) (lf 7231952430489609371686) (lf 5033746499) (lf 5033746499)) (lf 62129454243941) (lf 8412526031313100505116)) (node (node (lf 121506572181645) (lf 792708308187611144) (lf 121506572181645) (lf 121506572181645)) (node (lf 99739700883462732043010058) (lf 8191291228506517274698) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007219) (lf 9371783753541599313964)) (node (node (lf 31339370061863) (lf 7674566191972782178324) (lf 31339370061863) (lf 31339370061863)) (lf 8043744303020015894674) (lf 3277083) (lf 139652204838996))) (node (node (node (lf 1122313) (lf 1103483073842315286) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 828750299346173984) (lf 1499191) (lf 1499191)) (lf 995415378645057692) (lf 3309935)) (node (node (lf 10256777044238822162438) (lf 7231799291609604079624) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 125907571876035) (lf 972868785957175334) (lf 125907571876035) (lf 125907571876035)) (lf 66528037642281) (lf 1080958476085461032)) (node (node (lf 1318945) (lf 936823494653034504) (lf 1318945) (lf 1318945)) (lf 114912724082829) (lf 16712106168) (lf 125356405981236)) (node (node (lf 89464347826474012186542088) (lf 8191291198819703324692) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9003002017000365523092) (lf 3375405) (lf 131956831289446))) (node (node (node (lf 112710479093893) (lf 134701583482922) (lf 112710479093893) (lf 112710479093893)) (node (lf 3825655849) (lf 7010510435711887654948) (lf 3825655849) (lf 3825655849)) (lf 1859683) (lf 94564442800139)) (node (node (lf 5973155861) (lf 720650711867850760) (lf 5973155861) (lf 5973155861)) (node (lf 8412670172895966150788) (lf 1071953475719970864) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1974509) (lf 15435874344)) (node (node (lf 15235113123) (lf 675616914617319436) (lf 15235113123) (lf 15235113123)) (lf 7449747535) (lf 991345) (lf 9150611980239078457396)) (node (node (lf 97318390292621) (lf 7969741119849947774998) (lf 97318390292621) (lf 97318390292621)) (lf 122060287959190) (lf 3359035) (lf 9371909871923351961676))) (node (node (node (lf 1204243) (lf 1103500668712976446) (lf 1204243) (lf 1204243)) (node (lf 104466155454618) (lf 7674701308757696561188) (lf 104466155454618) (lf 104466155454618)) (lf 130307497435301) (lf 16643981323)) (node (node (lf 120409073885339) (lf 6494001586253917896712) (lf 120409073885339) (lf 120409073885339)) (node (lf 57729259986953) (lf 7969930296323065118788) (lf 57729259986953) (lf 57729259986953)) (lf 140203907735783) (lf 131948912312360)) (node (node (lf 1026919682161262724) (lf 792710507210866700) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 14027423944) (lf 3162383) (lf 126456320278586)) (node (node (lf 11215841098488869093392) (lf 936831192845123606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8120901717) (lf 3342663) (lf 9372026971011221946454))))))
set_option maxRecDepth 524288 in
private def p15971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11dc3734bc782ba057c2934bc58376067c5554bc383ea2d8a5e0c02903be01a25dfc1dd036f05440e6419f833e247c0d28a9a833f06e40cf81b7121d2ef6019864893bb27e44fd848d13b92eee20b831e977300bc05a4bb7806600521b4c36909160b9a5dac43d00c604a25abc46108f518de1c383e5074918b631b862c817311845ab40b3817200240594bb389be1522170c4e70a2d05be234816f09050b5e16b800d05c12ec615082d8975f083c2ec8228975b0e3c1df4bab81fe049a5d4c38d07792e9e2908483090200cc15182d8974b0e341dd4ba383920a0a5d0c43701fe10aa5cfc05100aa2e541c486230c2a0e925cec46908ce00525cdc09f021d2e662328482972f084413b4b958712107a5c9c00902f12e4621a842e8c7318e42494b8f805a019a146c27505192e36297852b02fd2e1600e807703760c2402145e788d61352145c1ef0b0e179c1454b838042019a5c0c17b02fa086411c405d80e6007c199805c8c87138432141c583e2052413a824103892c7e18c804c961b143c1c145eb88e617aa584cb0d06ba0d9c5844b0d963e0d6c5864b79887615222c0c05303e616042c480070bfe0b925b4c1190289183602981f30c19160602981f304ea16022dcc2a505b107162dc81c496ab2de402d4b438012011232ac4650901144628885488c9b193410440f384ea03ca163c405071a0b1a327c29b05c9193627485488c930a9416e464388ca136a320c33300b518fe08f834b00cd00062bf85890ada17fc000463d966a05f2000c04300020b92315c5290a9109ae297852904d516e631585b88ad70dec28b451b8ad6146a08ec11d0a910a9615282a30a4d079e0f385488c572db45a1418b8076062a038c07116d1167e0f9859e8387014c0e1420383de080a2c6c1f50b19187e0278b828b6f00bc2db430b861a0c2a021c037008503ce02880f2831300ec0c4405d809e0172173c03d05cd016602780588643015419042e5807a0b92174c03d05d103d602880f4831b00ec0c640bf807202fa18fc055063d016e027805a838b014c0e2432380aa0c8a29ec5290a791806326861e8b2b19342ca457f8c9e15fa2f7c64f0c01178e2f785e28bb317bc2ec45a98bde16a22ccc5ef0b3118a631586288c3318ac30c460b8c56182a2d3c62b0b4d18c632086308c77195432146378caa18da2f6c5ed0c7518462f686108be717b42f946278c4e18fa2d5c63d0b55146e324851a8c87190c28d4b4380762e1259bc43b168508ce0178232890714ac241423b8a5e08ea1ddc52d077512062958480890f14ac24344858a5612121e0c52d07810ef629683bc877314b41dc43bf8a5a0efa11cc52f047108f6297823c846f14bc11b464b8a5e2cda2f5c471002917a627185488b8719042e145bb89be145a29ec4090a7907fe0f7807903fd167e02982750b3e03ca225c44d089617a4146459f838a16ec2cf45e78c4e17aa2d6c1f500762e045aa85ad0c96179a5c5c01105bd011e0138046970f2e1c0c74b89804e01122c0c58103891616012804880db16140364b8780160112283c50706ed19162fa856c8c73191431c418b831601b25c2c1f116a919462fb86038ca2180a2c6c051010609042c64b83802e01722c1c58300d9194e5b380588b07160c2b880428b131624036457f8afe01b22f4c5e900d9191632986450a352e0613a828a8b9315c42e44b7f86920dfa2e6c5030415062e2e6818a8bd3161431e85e896fb073c10245bd8c4e16f25bdc15103d117fe2f685fe96cf2d9c0364b5b82a205e2306c27500da2d6c079437980da0de4306857e96f315c42bd41c384ea070a5bbc44310112dd609581288b7718f42dd4b6b8c2217b42be41e383c62daa2eac027009516d62ea86410b69161e2c3806c8c27194c3094b73842208aa5b8c21104512dbe1a480688b6f08d40bc458180da16042db4b6d8c9616b22b8c64b0ae1163601c806d0b1a02fa2efc6550bbd15e6328857896af11ec28d8b570c592dae01580648b9b17342d64b69821201b402d8b678afe193c2bb4b65804201922b3c5ff00da159c2c44b638b0601b22fcc64b0bf12d8601180448b1b16342e6c64b0b0515962b285cc96bf18f42cf4b5d82d21fd22cdc6510b3517d632785f496b7166c2c0c6510b01181e2cf863d0c0d2d66012804496af195432145af8aca16ba0c1c021008905ee0bd800b03052d560a4818896a7053c0c74b51829e06425a7c00d002605e218ac0270629177627f8552858f14b41638439077115ae2b585dc8a8314b42038540969b05640ad8526969714a4205853c969303c408545d18ca617425a3c52f042a08e25a2cb3500292d0e294838d080e02ac1dd462187120e92122c0bd0489185632686148b2f188432a85a08a7f14a429f45698ad2165a5a0c6550c412cfe294853c8c8f106c28d86230c9a191a30ec6550c39174e32685d287a314e41f780bd07a12cf61c383a29677054c0a88282846708cc04480ae96732ce44a682f712812ce6185895105f624fa185c30b05ea251259bc217046d2cd60a981550a4d2cce045839e808f0c5c0234b31810a02c2597c5290a811836327860c965b0a845964315862a011a596c33906512cae0bb817100292ca6278851d164f10f42a44b2582ae0732317c6530c5d0e4e290818f09350e461c8839300291066221838b0831) (ReplayFast.packedGroup 6 0xf9c1fa840307de1faa1f3c3f107f60f9a1f8c7e70fde0fc43e543fb87d20fec3e643e78fa60f9c3fc4c4384fe04bc0914c4184fe08961118225002930fe5048137182530f6267852697af14ac5eb4c3b8a56088c234852698730eb459f4c3782ca08a2617cb3502f1304e10e829104fd2fee10e829104f92f861c68be08c031804311410b8282042a5f2c4eb0a911fce22287f294e705ac5394be1880e0f625e2c011001a02ba5e1c04101d92e6610e84588feb11343fa4b97806600bc1df46bb82d605a435d46278ac21eba2fec6270bf92d5e04e83a494db0974114463394da18ca59ec40d167d2cee2ae8768967302f430d859901d12a2e1bd85128dfb059437e4a7d84b614fa154c2a7055129ce0b486bc94df0fdc3fa4a6d8c320ea23abc21d0ead282e0b48b5694130a442aa498f856a2cf22cbc55d0d01130e2cb8b94895b130c25687028d57050435547f3888e1fca4c1c5290f91196632c87948f8b157c3e285630f691f263e485598ac215643db47c98f9215743da497787c62cfa3e7c011001a02d23cec00d02fd1746137884c84571744309822b0a320e923abc5290a4d1a4e00a822506170e64293414d829a0c2a348c0450635165e2cb8b9a8d1b1ef42ae87ae8d1719043ca46878d0e1a262ae855b0f651a1e3e385630f6d1a162ae87a08c7f18fc39e46838c3e1cf2336c03306ad199e1bd82c9063519960b489a48cc304d42aa465f97d20ea232cc5610f3919062ae879e8c7f15743a2461f8ac61d021fac3f507ee0f943e7460b87ee0f943ab460986ca18222e2c03f178917065fd8be4807700ec5e1428d83e60a322dfc36d167115ae0d28a7289930bfc60944598a5a2f82213c0730c811076274856a838707cc0e1420380f2080a19bc4370cbd05660ac8c2e866b139c5cc42b180de187a13cc21704f90436014863e80d719940288055009e014c19b84df09ca1384330869102d6076c2df85df083e19b4158806b12ee25a42648279131e0cd44c1406b8562137c19b84e10d221994333804f00aa014c272866102d6076c2df85df083e19b45a0832b00a2109c5088a6d021a00ac220806b083a03fc34444278562137c19b84e10d221994027805500a61394330816b03b616fc2ef841f0cda014426481cb0b822a2c505827914fa0cd62a685530d250ac626f833709c21a443328667009e015402984e50cc205ac0ed85c50c160cd42df8b4100a2132c32c896705621104213841d0d110ac6027805312f2116415846598996137c19b84e10d221994027805500a61394330816b03b616fc2ef841f0cda2d04028810d08821074344842714122cec2e0c02b0301043602a804f0cce014c33081db0b8a182c19a85bf0bbe107c33685a716820cac02882b1021a1704344845908390436028804f00a61964035810d0056116c537465f81fe10b22e0c54701fe10ac2928282883f01440298b96866f19942b182b18cce151c02a804f00a61394270865f0d1605ac0ed85c10b7e17142e98b410c160cdc15682b1056a1a1420f83b9077e1a0c04b868d04c608b220fc05100aa0e141c7841f0d0d1a0e3458683056a102c3424c35843a094a619c09d17a5199e27186708ccb199426f85630ccd2f3e2528bce8b6712940b381bf16ae18bc2d94c31801e00240bf4c2f848e064a616c523093530ae23284e1090530a610b827e83e305240f84b3985f229120a6c14d16710c2e0a689510616254a613c8e5118e032445a4189828e07d40c44c2582a205f2611c38f0855142e29382a508df11bc00a437983de01f4285837887df0fac1f783f30fdd308629685290825307e21c83be983b14741f043a387120e8a60dc2f316052916522830506122c5260cc4810a420efa60bc439071a0efa60ac8dd11c20bb446f4c1385ee304a522ca4515f12fa630d85d904592c6629283e0829b053417e82ff05f22c8257ec0ff17d129161878afc8623290c17c8a44829b0534186830f1631053658883111629052e0a6814b0c75304e17889349823118c2414c0f8a420f72602cc05121d30362978b2680e3014403849e993d2033c51b49cd9592074c568499d939a032c4ce431f853e0c7a605c4e70901172623084788403172410040d9916e036446c4c099186301e06488b2980b065c48f4c03819e036c4ca4c018612294a5ffc1a311d92ff646981a311ad2fee0d481bb14592fe60ee820497ef10dc2a44bf5935e22bc0d489a697e7298c0d488f694e706840cd8a7297e313bc2434bef833625425f6c46309352fae04e863697d3087413f4be7804201225f2ca35034228c25f1c46b092d1d3e1a186b785420ca234fcb4d031d182619084f70c4e182205fc083017d0aa6154852683e307c40c6455f8ac2157c3d946478c8e026404e86b68c8f1a7c04d874e81e3084c07886468837106c2cb810c89ff13fc2a84be1871a149a5efc02300952f762a38125024600a40344bb1890612040198bb097b7086c052823a83d313c403181e897b30afc1678014971700245c549ef9202258e54f82f31541257604d8bd2865b27bc4b1832d12b927be197833113dd2f5e273854897ab083c11544f989f2189c2c3462187f2188229cc407167d091629c824497a70e1c1f583a497a3176430d46318c6211e25e7c16716ad2f361ca842e8acf159c1724bcb82ae06425e4c309036a)) (q (ReplayFast.packedGroup 6 0x6340a3814b0b6207022c5c13112a2294c09d80cf13fd1086041804d09920d0458182f312a10d0617c82ed127505260a68049004e052417d82f105ee2bfa0a4c14916060bbc590414985da0bd45824083810601344a2813b026205244fc42d98a5204441d68b4c8293033c5274083809a137c289813109f61dfc0a68421127e237c1818933029201ec22b813d027604dc1e18407125a230446581110106241c35b824106b202fc49e858b09a21d3c2cd8915114e0424079414989be144c27d813111be05244838111076e22c409d8271819223020a4c4df0efe145c28984fb127e04c446f8271026e232c16c8325099a134448a814906820edc458813d0102041c2cf892c86832ec416b42d9885e2f3461c840c84e301ec1d98341022224f448383590d6e105421b843508460b5c4658c2b0c8600cc0f18bbf05b2229c138829902120c8c30380f48d6f115c09e813b026e0f0c49688c10b1a232a210c131061e293409d80cf13e90d061a084210d6d2a2e06d89b882232d44615811094b7002c00982dc822314a429f819102b2002c324405780ae027c0884a4589d22a2a4d3c1a90376269a2f6c4f1164d131600b84c50d8217b42ba49cd85fe29124c0c1a9037606d452d4947891e251a476c8df091e234a452c5b516e1228e4e689809143228c47688a103a22292476c1d303aa23b2489c46309362d4c60848eb97fe23a2451c8a311d6075c489466789da199a539c4ed09011fc6275862a80cf072403381ea8e5f20c439788968eb3077c5b2472f85f2225238bc7f102d21bda362c6c50eb2059c38b46fd94e61bf43974b5d96ba1be23f6c52b0a5a14bc3f686f502d21d3206fc0dd019a037c294852f04de329e41f812d10892e3e1a48b8e892714dc249477f89fa1dfa652c50109ad2de62968b789947022400a4c9f826e10a2185c30b0029313e2808550866f0c9419b4c0588aa15525c8c137189d126628084988487061c109824293d7249c60288fa924f249c0d0819b14ed249e53381ad1535231601b8039007a23020a1c45b028522f62a38124902b0e3c5c848138a5a10cc2a4477f8aa204f42a946678592199c5ac84868edb00ac034475f89da121a387c43b077d179e27d85e68d931f0c3bf82890ed91b0603780428ad7067c2b544a7894e204c383870f093e1c3225fc7070d9205ac36044b382ca059c3af44a7897e12cc38284a70e0512ce25084b30e1512fe25784bb097e203a409c815102612ac4084815894a12dc40a45cb828616ac2e540e593d6039406980d1124d03964f588bd01ca23124f5c0e301c2033c4f54b4d969a06425e3c9c105f226ea4cbc0cf132d264e5e381cc9177002464f48af932622ec45741818066005416281809943014c0288966993f004416d45f38be615f264ec4ef0901055e0ab818e993704b40914c99804602d22fec7b702821aca27bc48b05d217f427b4b91864a2e4262ec085018d1cc603b82010085060601981808e5b1cb41fc87308e57100c1ff872a8c13085462e406d889e01b2283c33f07010a7e14f848b0c1101f603e85068b0700dc2c14c9786c20a7c172415f839a057c26a499381b6033c4c94c238866308a31bcbd10c6d18ee06580c911c90846108863a992b02f44f04b098a5a149c1d7823a8bbb148c12c435388822c220b7c4ef02dd0d461a9854706a113fe27f85dc992700b40188120861731cc1854c9188ce0b1424042a7854e121a45dc0db019222ea647c137085d31fe112843b18fe0052646c0310169310609781208dc7005407e8c4085570e5c155426384c61b8a050c1770141322e0978c28989f04f413f4b5b88ca120c6438b5a884f007c21341538a46054c6274c89842e08e25c9c00f1725321e0198480990b0a8400a4b0986c62c22153c2d908ce120a132c2a70651095e12b813904a5098e13182650d85320e10a8526990303ec2154c7f814603f462140a1965631d4050474398e6149a050c0a104711b3e36786cc8ad71d0c477856b14b931f617b830f124531ee0e684da98f3120c291846708d208ec63bc0a100292d6e23284db16b6120a63ac21904360052639c21f18e52dbe0168b6e98d70f54293474398d61d0a639c221002931c61bf851695ab2b5449881a1156531be46383cb12891b3e14486ce98db1e9c22187ac98d706b40cb890095a702ac11e491986262cfa3f2c92915a6068455540f781ee04823a1ca950ad62462371c74304c21b8a3edc77705121d920dcc7db06de1f920cfc19f037a06e40d388fe81130224045852698d313942a44c6598ca2a540d4891898cf04c40914c65834606ec480433d867a1522237c2910bb911b6236846e974b0b041df4b6b802605f2393c16b0e4d17be2028ba486eb2dac1ba44ff827a13fa2bbc5ef0aed318e2748b26874f2f441d34c5d84ce31721d1c2b50745318621e8c5a98bf099c29f4c5d815608e262dc4e90c55316625a84b70da116ce0c385b28927061c2494c578016003c05a4c5596b20c6a629c02901693146134853e989f120401981788c03024406344198c021062626c3970a4d312e0538177047529b655a8047121d083e107816514d93126016812687a30e2c22183d0988f2f642404c45849609f23f7c1fd0db51f360a7849a8f97081428a4621813a18821fdc46309090fd6034812687e314ac231852687cf) (ReplayFast.packedGroup 6 0x250206cc0e501b1181e29785488bcf13940e484da8bbb177456381d514ed17760eb81d314e1174609a8c408413143c10445cb879626fa2e0c217047516c60a784208b2308bc2934495892a149a24bc2ed0c9d0d6609b855482b7063c0ca815b092d0c861ac829d0641163e0f7857e89ef014c0f98b6288430a945db41ff8b9607fa1ebc3d7126e0be457f43d785da0bcc4a643d38c4e1eea1e6c76b05121df206cc0d911c628f406a89d081b3036406b80e713910f1e3b482890ef50da6429884f066620ca1b2c01b040909f6395872c84ab095434d809d0d2d095604c809b0e29090621b8c80831327a407080d51395006e00d827d0a5214bc13781890a8a14ac296852f09d606c441e8b59109a090443a8047163e060c1e3825510f221cc1ab847706661f7404e8748848306240d880df107906260c4824085d30a6c1b442418a5a14bc64c40b78a5e14a4137401b8a5214bc137801b031214a4296852f048202dc1748263079902de08c80b68483006c0c4852d0a5e06c44228c5301b60ba20d8c5290a5e098a00dc1b10482006c294852d0a5e073c1378263078e01bc43c81b50d8215bc2bc8059020a02cc1b242d980660b7a12ac5290a5e0b62120c25504820624294852d0a5e09bc1318bb905d20f36065812d107d0f1e294852f04de098c41a42d984de098c43742558a5214bc1378263109902de01480b6848309040c485290a5e095407085d084ab14b429780db17720ba2120c5290a5e09bc1318844831314a4297826f0a5e14a413182d90a5e14ac618884d00360f1c042883f001e147c29681cf019e02cc4228105025e046412a886d106a063c037805910b615ec0cd824116da06221e3c2d906cb14bc294826304de0ba406580db194d0ba6294852f04de098c41e42d980120b620d9c5290a5a14bc17481b307ca0fb43a941b385d214a429781b30fd90ba6295852905d21fb41f4880702d21c02174c52b0a5214b41f283ed0e2d0b66022827c83670fa43ad41b185d606c40d982d9112e221c44882ff0baa20aa16cc1b305b2223444282fb05fe222458f882685b314a4297831504de14a4297826310e221e417f8822836714a4297826f03660c24294852f04c621e20d9c1b304fb14a4297826f04c6208a0d9c2eb009906c617581b106060c14026883083630bac0d88be706da1cbc17b830f105106c6275836d0a260bac2a2852b0a5a06cc16b81b106aa06f626881ea83670bac446830f009a209a0d8c5450a5614b416b803306aa0a8416e419f833e29ec555819b1251067e0cf81a9033a23ba0cfca5d036a24020a4c14914ce06f44744149836206cc48740bf850604d413e4071833e31943f2400789be001c0a48b3f0a7e163c20683d7026201c428a82e9017e162c58f82d9069708d40f842d9816607c60c681f70696309c16c81a103e10d2e1a581a9037603244ec434b915e068c06488b883ef17045fe88e4817f001c26f80710a2a0ba459f80bf038b2c7c0a340bf800e0dfc59f8b1f000e137c2948549026e01c428a82e9167e052420683d307ae04f41a581ed067602fc2c781310a7e16341348c29132607dc5198a0713a628c40e28a4083ef001c26f85290a9204dc0388515027a0ba459f8149081a0f4c1eb834b03da0cec05f853f04d230a41a281f686970d2c1bf41f789be001c294877f167e163c2c680710a2a0ba40988149081a0f5c1e9899301060f342108309148501c62c884df0efe001c2c781310a522cfc0a48549081a0f5c1e983c30882143c026837f06560d2c1a28435067619542f384d509b204f409b83c708be148c12c8b91177e01c2078c19d035223f2038c50300e2163407886df03ee29642ee8491149d07de4768bc91492122c52140f1944628745128a27053a0d845158a2903ee13da038c50301e201c42d8829f91f6275c0678a2880e3231414f85dd03ee066c4a588e51152233c49d8365003e01c22eeca31121e033c4f0429f836a06744818907121207e414f45b18b62297c530848b0d9116c624681a90d9223c22d7c5350b3f28740d488d08a6b06d40ce88d281e3167c07885fd145629640da88e681e314d42ae87a90d521dec1c480f08b3f2cec3b845918efe0524345458f98c20dfa2c5c77f0b15163636d81410d29162e36d855d0dc9108617f82f3148d0f3646988db119223540e288b685d32cfc0a484fb05d20f1e2948b4c85d30f4c206418d97ea063445a81a113550b6606489e083e303244f3418d934e068c456414793d6051c4c088ea831705ac394414b8d861aec36e4149800e1dfc59f840708ae0dfc09b8814828f27ac0d781b5033a23fa088c38b079d02fe2ee84df0a52149c3ab821f18f5001e003877f01071e342ae8786800f10842ea808302921084098814b028e0bfc17b88e1000e0edc603400789be144c27d8083027a052c0a382ff05ee24bc0a48421026e233420683c3080e0444485848f03ea090405f858f0b2216bc2ff81f1031a245c00384d105d20d844a4414b8276020c0a582ff05ee230a0a5c13b0106162c17c88c6828f020c2c582f9028e04f4498414789be144c27d80830b160be42108149028e090416c890e828f14fc26f85170a2613ec041814904b61084098858b05f2239403d835b03f60b644878147026e233a0a3c1f5007a01442c68b6305c60f1c1e68b6d0316))) (q (q (ReplayFast.packedGroup 6 0x241c24589108fbb2a8417c8aa48f1304e43c447d994aa254c0678a008eab00c42ac42dd80620b723a6c33b06fd0386246894681a3034407044c996d60b72058c011001a02c21a0c4c906810e4e29083928e970b441be470d8276155211cc237047200bc59846f58dea1d521f6cb9d18e611621f4c3e90e960fb43a646bb8e1a1aea3eac1410e411d5e10587568e1b1c3416280a08e2702a40518b9c8d772b4c055870d00662e02355c6bb0296059c38945bf89de120c2918c4b18f10f3e35587ae86030c042df43b18a660f3a0a1c07b0285022e1d8808a8f9b10dc5d542c388ce0b0a212c0510849000601e80008b1f01e42c741ff80f207fa033c4e500cd029e2708b5a81430284053475595c22b9c1768aea84331494118821889f300c416f421989f2086405282d318e90fde097855487d30fdc1f487548a3f10145d4423d842e08f21cac7f30729126e080842e847b077405f41718a3e126a053c237047a029c63a40f782e22cac3eb80f685df0dac17743938f9a0e4a3ddcb8f03d913264e684c912660c0c49f46f598fa249417f8ae48de70e6459544a18a5611f425042c3858629ca2afc3290c85156604480b0895f157c2ac84ff0ac21b6c25787b08d830b44539408b8116323232ac4ef0f7513662778654896b1b0437944a1875a149a0a9c52302a6120a228c44310190fce1f98a6f0fd10e56328880086a30e5422843018602128418084b482bf057c26c42cb805a04a2030c2cb00c20d42379c6f307da1bd23bac5430a2d029605680a500290e9e1488afc87130e241d38b7280c7018c21e81248ec713a460646b98ec61ae43ba478b826609623c4c133185112d625a87d48cc314b421d8bb2884322ec2104411826e198218fc417063d049e5ba812687830efc1e0838d08211e1e0558c888dd317442aa46e78266326a25dc77f0975138e2978bb289bb138c65244bb8f12158c3c344a18976128437444b5895e1b9a1fac78b0ac21e1a19bc46b0a021372141c43701fe0cdc5d080a705050cde2e0821701fe0cdc25a8ba307e917ae2f585268faf029c63b40e1918e03844e940d181aa034447247bb82e607b23c6c1a113c11df62198bac8b5f16bc51488e5033628c23afc09b13211d762778b788eaf018c27881ec8e1b02ac3878525047106260c489208dd7062445f80d111b913ae2758606850714941cd81cb83960a0a34fc031189109ee293827b132516fe2df869f102212f43ec469f896212943eb45bf8dd61c1c251870c86830d044a88c1b1629126e29185250d3e126a1a0c5bf068225123a8cbcb18691d3e09d81390aa913b627682d108723062164c2c914e50f0621d83c08e93053c0c946938a5630ec349414f88d2053c24146fd852a3012362c6fd0d891be629683e711351096027805512d1099621282648bcb1bc43f184b70fc1166e144878086173134185436186c227cc1b189f686c30d9c1b089fc851b0a3413a85e50b3603d2365c52707370e741cd80148d830fa41fb86f889af31bc4aa41c789ca11cc0e384d6840301dc0dd8201170919463fa88088c67008c651418b83161b2c0b381690e3916d6029804f12e90c7e18f8651192d07062da81c082eb13bc0ba816f17b1100e15a863308051a9639e81410d39040e081813301260f82351cb730bae169c0a08b48890f10045e1417582ea120204ac0c3012905d65ce8175090d19560b78c468c7709941ee45c58d4a1acc14486a28b03268445581bb1335125e4d0863b13a507d612483dc83e707d40f98a92879b0f343de400f801e10ba1e7c38b089a0f3a0d2c4a903490d0617b834086bf2604493407d86be01f2186c1a106190c7e1b0831e86b70d6c24b44f988722e9224cc46b093112e600b86c0895b138432a43d7809e32821a1c03d0b010a2e03c828a861b07ec2e243078a5e320a180c4b909590bf60178b4485eb00b4150834305b50ba617882e885df153c27c40e581ca0f5c17e82f505de24d2072c0e5061a0c1c180893e861b2be4186893281cb039457d46318152028c236453789d62de2121c537048509161098244892711842494617856a263c318861681cb0394588445188a20902397c16502ce1d72396c439077105860e581608e5728bc4ed80cf120117ce2718b26856f007c15b85f300b51c5e4d28a290192275a0ccc19b036a2ad20a4c149033114362868548898b06d4184847709891c562918221043e2f6460546a781320274353470585921d7a007cc9f0205002e005800f0161192601886488e0708d45dc46b985121e322c8c363177512d6017802b024d127e1338b46834f14bc2c8853e833f12d424f84a90dcd05260cf81a7029112d637484b50e05069625184b10e0906660cf8149034a066447d46b7801e00240be46a9973a1212350c4e5039207aa34dc43918b5167e26f833500661952078c0f115862a440cd895681e303c448881b514d114d634d85350b3e1a8422d8bf28d4329940d488f88a6b14d40da819d121a116c485469b8d3628a4547845b15191a6e34d86a1033628c422d8ac08d43239422d89548d372fbc55e469789fa154a23cc4850a4608ea201c2b508f10b4e1698c1e87ff0ffc04d809d0d410ffe35c80990ea10fbe1f7869707fe100c3f345dd8bba25fc4b881d112f51a5e1f787f907de0fe43f54627888a1fda072c3d7060a) (ReplayFast.packedGroup 6 0x39c4f78b2d1546105c36c411f941a2aa407a8a9f00620edc05a8c7505320a841728aa30bee105c301832281eb283454e8017009e2aa401b829d0c9e2a8c2fc84f716c62a4c0fc84d115590016550803f10b608cc0028a9f13de0a6c17285ff0aea052425c40058a460edc3aa40038a4600fc09f80e3154e13e406d89a90e56021403a803710b600a409c8133141a03d462e80030ab20edc2028be113de0fd2001c75315420f0c0288a9d0052216c082811f0006057400a8299000a0b942fc8b6303de2a545e081df0c99001617580e716fe27ba001caa100a22a4c0f9860d09ee161c00280030bf216f40e182e5039e039c5b789ee81eb04cc506805102722a740148aa9010a08fc10e821f042a31cc06280af016a0a64082839b076e078454981f300da2a843a989ef0acd01b613a8051089609d402880f5051a2d7c03641e1953a07340e781df03c22a542b581ff0db2110c36b437586660dd421345098ae20c3618684b889f304ec39544eb829e063a264c183028d0d2e1a581c4853b0a7419885910aee016a25fc3b719190a1614284bf05fe0bdc47044bf949a0c3c46f44b3882a115a24bc17b10ae11b625f846d09661c9c38d44958846115a236c70709661cd222ecb370c1202b43c3442184ce02b21d1c53f0e910e6604c86a2850b1bb44724225844a0a121cac395073225140d18906873306ec0d08aba872b2b7448e81a915310e4e56a8393037606a454b43939236068c4814171969a1254123817086df0a9417e4125825204940438c9882970e640a5873f02ca1c8a167c547041607b2154c195156508a635681410f61086635781410f6506de28486e082f318c4387405f8552035c274837b00be199c61240f784320e543fe40d78cc20aa406b8c25005e00ac0db87cd0efe009401981630f921a34345853d063a0c6c1f1836d01f217440908c2904fe04fc31f820d0a7e096c11485d70c3218a407b878f07461ea207bc55d18da117206bc2a902a212b401982bf0eda06dc167812f01ee05e2069c0d301ae2392154c2a90efe1f2219ec4df0a2905660ac82f10612237a19dc55d0f850aa65fc852918c6137c638421b8a2207b210cc3950dfd07965a180c6834f0cec19e41558a5e0a9427c40ad84da0554056846b0726069a056c0ad02aa067e0b8823a82fb1b3c372416d8ab617f205fc157017d02b611a823102aa1fb42068bdb015a11b20acca4305fe23720aac04d0fe609b40aa81590d360dfa0acc7ed0fe6020c0aa8341076613ac10285ba82ab1fd413682a90ff20564019816d099205f40aa8497167d05b6117852f02da17b4210415985521fd43fc87dd0baa09b4385819f100208ec10d8159018e08643ab837d0c0e1e7c0f2814706de200e4a880cb13fd07960f2812684331754400823b02b2067c1038147167e103410c836f06fa25444ff80cb0f3d1c2e3ee85d50a5e200411d815918d2081c38548018a5e08c405586488e17051c3684497875a069a154c7f501061fe42ea82a9033e1a1c0a2874f05b90aa61368497167d020e25d8082834b0aa4194419f833e13040d284bd101d067e0d2819f0e151fe634384bb070601341a047f5895a1fb4615822f094210323f9c40d0fd90ef61c883bc8fdb2cfc13646cd8d9a02f436b475b933e238406589ce8ea72a841b38aa88e33317c3a447138a5217b204ac22101291bae63984a08d8f075456246bf94fa1372355c711094a205a237c46f0e25059e0b387190d7d059e0b3816b0d8d098636d82610e791a7e2b183fe8cdb096c375460b887602a434f870e84af149412b44758eb6182c3a9439988ea1aaa04ac3990129006e00d8be480bf10f402f866c8fd70bf43cec0130f391f8e579849115651d460e480be82c3088c0b04493894a124a0b0c47302c10e6e21b839a8183088406042ef83f20bba37cc5290df11a8620788748bcf072403386a10fc600343be85e70a4602fa2f3c3290bcd1c660b487188e270a443a88bfa8dc71484389870e835b26944d781ad11690b3e16782bf0dc51fa62778c108d43019c01686a08fcf2f2c62243ed85aa0b141f6453b8a7613763a487c8866f0d0418d84ba84b311ac26e8258852b0dfc1a0426589fe064212cc46b0a4e313c132833681830a5406082588e1b0a5438682588f8b085c05f47498efe1f1227cc4f905b208ea37dc17318551bde0c38c94896b13843a443e5896a1c0437d83e50ded11b62368b088c871ebc2b187b88abf157c15086428fcb300c60443f782620fda3f1c06700521a823edc8af1336235c06589c6878f0f1c3db47b589f62f8a3cfcbc711691ac63da86b086233054188830518010a0e5c88282892f0edc05842dd892e309a058c0b105b91de61e682b30f3d0e6e1cd842a8ecf23643f18a36891b12342458aae85131e9c3b382890ef11e7e3ed879e8f6b05043da47e385e628e2007c01108660c9c00747df826604e413f46ff96ee200a068c0d1125228fc06789ec8de7110c3ef45bf82e616fa288c51107051bbe20b894a8ddb294c17c8a4e892f125c06d8996890b14bc2938c4d0de511e6235845886df11e41b783730ddd11e637f83710dd911a6242847908d2119c3eb47dd887610f416b419983322a02073c7dd1201035606a8aa701ae276a06ac0e701aa277a3f0c7e1091a123c57447e19542122c55640e181c2)) (q (ReplayFast.packedGroup 6 0x7c20fec3a302ee1dfc07d8173040e09cc37083f703ed05de0bb80fb848207e407d8b1f008e009434841e18f7e1ee43b785b30e4903ee1d1822f046a09043a481f90a7a08cc29781e1054a055401982570e2610f435b863d03fa03ec1cf4257874605143a7823504e61dfc13a87490746051438c824103f214f43a782330b1a095a11dc56304a507861d183f7046a1d3c0f0877f04161f6a0f0c1f906360fdc129877f0476078212bc6cd0d2a1d7c36a423b83f60e8c13982410e9e0d2a0fcc04d03f21dfc1c1833683f31c641d180ad0e920904119852f047608bc0fc8bbc84771d2412083a3046614bc12b823b1856192210ac1450429095e38c83a3015a1d3c22a8b1884a71d2462f87490516065412982410efe1ecc3d786db0ed21ec412b825f030e000c1198795051a12ec29e87a10e9e3252146c041056629b2145c4990e9214fc13981e3833e08c40f142538e32094c5a98c2a84a72fb438c828b0efe06543d986db0ed21ec4255818704a62a6c3f7872085171dfc37d820682ef05dc0224275841607c2139c74904ce2d4a12cc77f0415095e25584b71009094e32a817309910946105814683c714bc0f14241967e1d2211cc121026e1ba20d1c7ef0d79065e0d18197145a06bc5184197833a065c51a41a3943e28740d18a288467099c5a5840701590856368858d050907fe3ea869883fb0fdc09141f988fa12120c4c66d031107ce2b1879483c712640ab825883c3158c3704159828a1634073c15901cd003e1c7800e8193023c0644103826e040a0efc2470fcd042e04c810a83872cdc29b80ad0d75070613385390159062e10b875082eb199c0ba800902de2cfc294833508ca12b436583130abe077417040c1818205d20aec4df0f95050e2708912823f07f437240398072051208cc9e7123e032c4d7410983822dc2083c1fd02ca070461b40f7813a100a07ac9b90b962652077c6a70d39039e5278a4705e6239206ec41907a1035e205874908161f2206ac19109c2053a066c4930c5a1722064c249018d02e613888de8103321c241407d83161c2439b81650ec101ee19284e9086a152421a851d093501ce36082d10dc501be01982db08160b6202ecbf90f89016e3f8868680b32cfc37e840c804313fc345401f8406163c2e3401d991e115a00bc415165900161f48474800700744808005000628bc09680d4800b000c5178145003e2a9402c8383003a2404555800505fe2a82002c059020a005c5568aab0a0600844b9801d120201bc01b804f000628bc3f0812f153a0bbc0024017804225cc00e8901002e01bc00f8aa5161a2a541bf830d06562d5202cc02112e600744808017003e2a940018a2f05d60c4c02d850306f60164287812f152a01c454e81ef0e62073c0e981d71526035c52e4059953e2a8455582eb020a00844b9801d1202005c0378aad05d217dc2ff85790aea016418681cf040a2a5202dc2eb020a00844b9801d1202016c186820b1529016e0108973003a240400b806f003e2a942b7857900b60cac1c0401d803e2a9458f801c8073104c21d83c0803b00745538003145e033403d4021830624040018a2f025a276c0658b691351007e0018a2f028a007c0018a2f023226a40108901019601ea010c183003f25cc0018a2f025628340988aa91542007c1b680e700ba276c1e58081154604bc54e8021007201cc0278aab00fa2a7450684d106862a4a00fc01f17122a7a040c32f063d01f655687e10a0a0bba02ec003025a28ba00fc01f05d60c140268900803f25cc00f8003145e00841998073040a073c02e857d0c2217341bb401f803e240454a89730a120ccc2bd86050c1e0ac403e81d3155a2a4c26883211545007e4b98045004a2974555847715420ccc00f8003145e0a6c15c85f1026217d4554835b079601ee09689da80db164c076402186ba00160988aa88007000c480800513b6032400e40058266001200ecb61135100160018901000a26a406e8aa71686011c54f8a0d13520204083805102762aa402682eb06322a945558aa10ea601ec22d803d06ea25cc010801d018e04e412b8a9d06f2183454a8a9316b21d6452e86a9048211dc2aa80f6803b041c1e1835b0bf616ac0a1400580062d844804003800600fc09f80e3154e13e455480db13521cac042807515421d4c0028a0d00da03bc1d083b718462a7c4f7801d053602e40578bc5005225cc084829d056e2a8c19583288173007409c8a9d141a01440428075006e30a411b81630172078c1028bbf12e6073c0f981090ca502e614d801d00a201d401b803f152a07bc2c78b630b0617c42fc8c6505760b9417383c3078a0f2406380b9047e09cc14540ef847202ca036c139010a01d442d810501ea08dc07783d506de01b207ac139020a021403a84bf00da03be12980c680db00fc4f78a9f0ea62a84042885b07860f5407a8973005217aa002c03f027e04cc3954003807e04fc0718aa709f2036c4d4872b010a000c4b98005047e094410e821f042a12fc54f815d15421d4c0368133141901b600b8aa900ea042414e8aa301de2a7400b8aa9006e047c0e18a9303e601b20e1c04f039a13440e78aad00b207e45b3415d810a12fc4b14005800625cc01f813f01c62a9c27c8aa901b626a4395808500ea04e40998c5d141a0f0c5508753021200141a8811f0082) (ReplayFast.packedGroup 6 0x2ae411f84d1159a04cc50c85ad03522c52031c40904d9015602a84d113c501560e781d303a2257c4ea80538056019a028c36706c62c2c56d80511312074c2688ace80a3073c033802b09a22a1c0e88ace809f06a44ec4049921e25142488956807318dc1164035894a282a00ac34f117a04a404384be800719e42b0806300060264331800b0149000e33c80150ce6196c03180030cba19fc028804f00a6043c2d185a50b2a170c01a81db03562d2c0f1866e806b000c32e804f00a6076200ac0630cfe0144027809b021e168c30a895d0cea005429e866e802b018c028804f0136043c2d085df00a6168c30a805516822e5433b867907f20e9428c82770cd60ea415785630ce201ec33e4003802a195c01a8677014a19fc01c800300a2013c33c867508860e2c0a0841a807302940058663006a018c339867700a2015402784c2806b00d405f80390016198a01cc051009e089c0318049007219cc5cd809f0b46174c5ea825d0cb5012601a80bf009219ac113806b0cfe14a42a486691826108c5044063802a195a024c035002a014433c86570d02002c331841f0bc2169c08540358a96029200ac67f00c614a400a8677006a085c1414015809219a433c80150cba01a4005859680d3014402a866300d62de43398b950c46174c107865a809314fc33c806304ce198c0348677009201ac5bc867280d319e41d3859680cf0cfc0344063814a014402980630822019c2aa855109a228540978a0507ae014402984fd0a0e03ec5094067827a1a5c04a4063801614a40318067002a002c061806b02bd030e02a805100a6284400a8b25141e140433d805100aa285c2478a1a812b19f42b1867880cf045c0614063884a0d6409a8424802b1c4c00a8067084a04cc0318055009e263404a83df081204ac1bf896d131603ee22d8678812b0054027805500ce1094099896100c6263433a83cb1309019e0318067002a03ec04a810303d10256029804f07ae04cc4ad8979012a16d41e586748207318410540fb89a2018c2a880a481cb1de435c406380ce0054028804f00a604dc098813b027a10944b38063024225944ac84d10aa6115c31d840917be033c44f40c380d61522033c52900ce002c01a4067886e016a00ac529014a002c01a8015014a002c2948067087631a2033c6730cee014402a8b950cc618942f1841f0cd5005605280670392005205fc5970d1d02962cb8678812b04cc2948b190349019e08b852918d1012604e83f9173d00e60358812806b01ac5fb402f842e02fa014c0fb0e79009e2ae85fc804b1f943ad401585260a02001c407165e002c0018268801f2dec0f64003802a000c11084e5014a003c5bc80ae802b003c272852d006200bc0148015058e10e410d8356802b14e4007802f015214ec35f80a5006200a401180150a0609bc0a286b1144228dc4b588d9098a28fa00ac38d002a101402440158d7e0294001821d001e00c405480390a76008c120837d09ca14b42a483b501c9003e001800f071a0b4c08180150066009428f829507e90056001800f071a0b4c01c8103043a005405286bf0a76009c5c1802d0a3e09041bf86bf0dea09241f081310d620c42013c00f004e019c28f804d0069019e1c683b3009303141ee4027802a0514007838d077e009c35f80a505a6000c10e80150a76040c01c85ef0482148c00684e50d620ca426a80c3050900e62728812802b13945bc400f89ca2de4001821f0442139401c8015012a040c2918c8509aa019c10e80a50d7e14ec007814504821ac40244103871a101c0fa85408093139406180490509030e58687ba812b000c10f8221002a019c10e80a50d7e0e343be83bd0e1e101c29d82410096051413786b10ecd019e15e851e8073000c29180a509ca00e4240821f02fd00e6001821f044202941f6817e800700e40618407080a000c22c846508f2029435f80670876051404a802504de0c044d8892901b628fa04ac46508e605fa033c52d18d100e60618003071a14b401c85eb012a05241c6877d182e1c3c03381028073030c2038405000602941c682d303d61df438780390bce013435f853b04821ac407341eb8a5a05261d98c688187031460784588007116423c80a50d7e030c0018405080e11c4232847309ca00540178023005202a40f581450291000e052845908e6030c232847909ca1afc1c6852d0fd606442f58031004600a4054872d03d6134c59f853b028a09bc3588003146e288446c8a3b12d6066c19886f084831f443a387850fa60e6435a40c381861164607852d076a31a2052c241071a0c1c238847301490906005849f0f9105261378bcb060205242c68a3e82cf059c399416d82da086211dc40909b9038e1e784b70431034e3ec80d301c507f623382aa83f31804064852681c7231c07189d283c7050424341e18ac620120cfcc310e05063e2ae873c82ef15743ca413f813a2fa207dcb730ef5002e3bf87490e3207e429e874f04761b840058177032a03ec2df87b90f4a1dbc3df84a50ded03ee38c8177032a002c3bf823b0dc203ec12083a304b6081c0a3835f008e11a40f0400b8efe08ec37080fb0e9209041d182330e32002c10c8259027d05de1d1871901f6078a005c195033e002c0c7413f87ee065a07dc2530ac60e8c3a7823501f605dc3bf8173040e09cc37081fd027e)))) (q (q (q (ReplayFast.packedGroup 6 0x605b80010d2e260a000c13d0a5214b428e803d0002020c00183d907ce224c17f86f880073084000c079007a041405b850301c214a4296800306260004435888b113a2e140dd85730aca001460e840e800b038443581391102080c09688488003038418983e305d6096c28185290a5a103c1e18c1d017604e4000886510ce218c14d836705ca17e40028075025a210a002c03701c213dc01d885d049e055a000c03700ee00141b38001111a220c32781ef01e500061b381bb000221ec3278645170900061b3807703de0002002c077006e221444a887d170a07bc2b8820100260252001c1050a3a0f64001803d063a0384294852d001e0f94002884b0376215a001c085020a02dc1bd82eb007a00dc28180e10a5614b4297889910d221fc449807703de0d9c04c856d063a226c5c581bb0086000400180190796211c646812d1071021601e8139025e021442080cf108d021628e83d9021501e601e80b700f206c443b8085108a038443080370a0621e443881bb06ce04e4001886c810b04b403ccc1d021614a429681b10d4100f628e803d00f220b41ed810a80f314a4296840f183a00f641780e110420414294852d010a20b420783c3105200f41b3841305d60c4c413864f027217fc41281ef013e01e4096881c810b038441085290a5a150c29780df103602146298bb9103207b440f81d704f9042e294852d07dd00ee070803b012a07bc42c4105816e03843ba40b7816e0412007c03301c214ac29685430a5e05ec3ce8b8d05be0d2400741058362208c43c80e110c206ec0db40058a5614a4296852f000a0f940d9816907e61fea081c5290a5e098c05b84af10f103ee29585290bc903ce2ff809e81c30d9410540c98a5614a42978496818b11b441d40c38446072a060c18d01961e3408c40bf90062702052c6c5017d0126070804881030294368400d801a020410240a7846a14fa006cb3f09ce145c06184e70102030428b80c5001a12b419c80a6801b139c040800d02a614ac61584ad0b3e1bac2dc40c598a203065eb84e70a2e030420484e7095a0d1463840c189ce317c2758517163e030403880c30159030627385170182030e18984ac8183317c58f840d03861b441d98158801b00345a78c9105860a9a040c46509de02040b780c90182031459f80c3081a14ac38a86ca818b13bc241817318a1030606480c509de030c59e80c10c550326277862b193a0ecc59f40c58eba13bc241817318a2030c59e871502e9030e277848302e602040b7852b0a7a14fc134830b000e092458c40c19696199c21f40bf8e7a2dc43bd40b58f6215743bf87c280c71afc45281be80bf12343f1405983ba017a010c02103e61e6a010c68b0042019c32c40218daa02fc3cb868b004202d403180590cb102fe345800b0e7605a435f80210f3202fc25286d4817f02fc3b280210f321184345847b001618d45d7873a817f196435f879500421e6462f86d50e7600d431a85d916e21ddc320821d004211bc1488c1303be1e2a05ac4e7001602d40a9870c816b139c0a78264814b009416e8285061e0bdc13888b0803f002c61740038006007a000c003000100ee001803a813f000c2c44099800615fa04ac00316c502463e3811f0e51021e62f84dc80ff166c3e3407b8016017414b406b888a11343b940698f5a15743d440558efe0152033c00b18a101964a28bdf1375015602a87aa80c705bc0c880c080ab158c3d44053813a08aa028c1d303ae29aa009c1cf00d20154035820906c60d9c0e7844100a2004c268806310be219c03281d100a62142031c36708820d8c028801300c6019c124824f099a04e401f8c6b0aaa0d9c1ca86e5089e1b5a033c36708820d8c009806309a2133403380c7098e09ac2a4826d08121d32033c1cf0012023c04880670a4e019641b885f03a6219a031c4d115a2073c56488a303a2014c53c401395c62b64009800900fe023c048808d142e223c0e78527099e2b2c0e9898516de019409c8af7020a2bbc0798b0f0b3a15c45c2401395b2223c09c8aef002601ec0318133019204b40638a17149608fc1278ab70342036c2d689b715961c0c2678a830a4e075c5998985021a10b2031cad9111e073c1ea80631596074c0e88985150600ac5a2406387aa04e444784cf025a264c13d8a4b18520314031837f111e17cc05980db136d01ee44781cf00f60f545f080871596133c4c98b9904d9021e44781cf03a607444c28a8316de1db417e8c1680f704e4577888f0266032409680c7142e292c11f824f156e068406d85ad136e2b2c1d78c3c8027223c009800d00f60e4404380c90bd5021e0068013072210140438acb099e0aac160837e80f7223c0e7807b07aa021c56584cf05560c4c1bf83450bd1021e006888f039e074c0e8898515062dbc0fe863c80f70034009813915de04cc09680c7142e292c11f824f156e068406d85ad136e2b2c05a8c29039901ae02a8b7d067a0dac1b38adf027211042ab836b06ce01ac0e786e10dca11240d1406b83762c7202ac36706d627ec220836100d20d9c0e7805504122792034c36706ba27d41b3835d16220d9c1ae836b08822b9458b8353112201a4266807b18d6023c0968a4d09a22b340438be1151608c43818c5300d5021e1368ae480f722440fc4069849e0934034406b930e0754542406995e2) (ReplayFast.packedGroup 6 0x4342fe81450dca08ac0d1804111c9006600c82568097137402d804b043e102c0d2809102de011c372804102c1024626e821f081605d40d2816f014230aa02dc4dd0396016a025c04b0396042a025c0ab0152030c06c84dd0dca012c02087450e521e0c0b28161001a02443e381df021105863a286e50e5205940bd87bd03e623ea08ec041126104362ea8bdf02dd0416341877f0c7d03ee119801e81b32d2c26e4005839a0012041c23101b2083c04140d9928624f420b88ca81a300cc00040a1972602540c04055806e0152041c223119901c6038820103de24e2038c94f03d62c02036c09d00a601b202ec00b00620a5a02cc03117b212b2018c4dd006210846448bdf023a01c402e80590b1901c603880e7014208aa018c07100ba016410b87df04a605142c680e701420204018808281430d1c1a2860681071f7c12e8105032d01c61bf805d00b2094c10a405d806e0dfc10b87df00ba01c41cb819680e301c4043802f010608d40b087d68107094c02c82170fbe020407c8c8a80e3094c10b87df023a0344038818903da07ac35f892280e3137410b823708ba0264050810c80bb137412982170fbe1174210811d081a036202cc0590c96006426e80590b8205b422e821700ba30ac07d80710106066c54482091501020e26e8071042e01642e0816d08ba30ac07d8253128a24ec0418951033300dc1bf407180ba01640b68253033a06a447a81ed0331016603887c502da08f402c820683331374129845d042e170461580fb11e5017626e807102da094c22e8087005e085c0e0805d120e06640f685c1185603ec482405d80e2021c01781b503fa017453041c189ba243c55d8209156a082c01b800d05ad06660fe81ed03322412038c253010e00bc0a38071046a085c3ef811d03e10666086847f013200cc01b847d174e1a4a0b6c4dd0332021c0178217014e322412981c1028a05b4006810d00ba07dc01083cf03e6003c56b893b03422ad20cbcb9107c105b60a28087001600bc105816d032d09765c883de814f029c26e4199810e00bc10b85c10c962f7c00c8233028a16bc0108c2b01f60f3c0f9800f033224ea12bc53f09b9041629083af0209094e5ef85850b81065e0cb8b5903ed093e1e684a502f9093626e8b4b001a0df20d2c233034904460f1811082b305d40ac410783be041a094c43d025109260eb83548127024c0ee41d189de14840e884d9174d090e3d1844d08a1001607f8004848322cc4e081fd137108ce29c84dc8447252420b894e83ab088c32140c3887603fc0ba81db0186182c0ea8c7e811f1804063808f00f108c64aa86ef119d08ae1158a4d14a607f4470422b8456080c10788e48457237c1008a4e8173009416e8201041e02e2028c8a103fa0142110cc3909b9068e26e89190345078659f84dc8347068c1c141b3879e316410c41a38f6a068a0d5c1fd1339069e26e853f167e08cc1344159839605620d2c0190d75068e0d981ab034a07843bf81a3034e07d416683d283c306cc11084a6834b06cc0d5855d03c20b341e984a5034907862ae81b3035607d40d241b3845607842ae81b30f61078611581e10efe1f0c25286e48457078400682238efe1a320f0c1e10442246410d86e103e6203a110c2cd0e9507862818919007a31641be82d103c1087e0ba81cb0775086e01e81f50dc1020e1768082841f0bdc041420985e6020a101c2f901050806187808283fb0bfc04141f985f6020a020c041010507d6258808283e712f404141ef8606020a0f6c2f1010507ae184808283d30ff404141e786e6020a0f1c2e30105077e260808283bb10541cf4005885600120edc42f00090766218800483af0c940024101820200120eac3270009074e229800481ff03fc00241d1873a00120e6c4370009072e2198004833f08d40cf41098d7e04220a4c1490355072635f8242820f1afc08341b188c605ca028c1b100a225d40e8897c80a3014436341c3963e2cfa073c0e7010504fe010813f0c4106fe1a080828367129436d406780ce1d220a6c14d0105033625280cc82e302540b841b194d625bc0e98a74835714ec3e041a78a761aaa0d2c53b0e01068e29d871082f3128c0414175871e00120b9c21d00f105c65cb817e82df1df4002415f82f201e20acc4290009054e6118004829f010c2504149900a00344054135855e020a095c09b12ba0fac59c412989d2021208fc169062a020c25e804111f504760958c8a803f007c3d286850efe1e9a00fc5630f410006000801e822f00040b8410f8002069a086c0011779042e0008c68820b00042ac4103800218ca07dc0010c9103ce000850c81c300042d840df80021d0a064c0011699031600085ec816f000408e408980020222056c0010a15027e00081e681330004152409580022cd2042c0010a9101e6000852680ef091c6164075886a0012034c001172e18f202ac66106f9010e16282d518e500f62548082807710040414037800217ca00cc0870159004e1b88082801f0acc041400580aa01a2000c00116b2003c081800101c2151429585290a8614bc0028319062e145c0c181ed06ae0324236836901f5001600280df02060004070852b0a52150c297885508da060c0f6400580022d842a180e1000a07b4081852b0a5214bc062400f809a0002002c1830001000e3ca809d0e79)) (q (ReplayFast.packedGroup 6 0x8cc11d8021157e0fe43d9409f80ce08fc2a580b30a9a027a033c067031d02ce279815c813f12240ca818b052e017a033c227047e0242000c00100cd025635f812a80ef01dc12b4093833e095a014c6bf0051022e35f824480f71afc0754075848e095a037c6bf045901b6043805c80070fdc001405982b6127202bc31b037d013e0c680c1019606ec02740518f1e1114379404780b200ee01d820f040222c201dc8b5040626ea01cc20f03fa253a015c0510bb9000e3da86868003078437e81350002011c0018057081a01b41fb802b0e0a0afc12c814701aa00ec3f48c1101262f7401c402b87ee095c35f81350002011c001805700da1d3c0378c3f010e0f8c3bf820b0822051c6498247007602641c282df165200ac05d813f0c3d01be0438145016601ba036c25900d901be3bf808700de0ffc32384b705b901be06189a1115606d44cc406d84ae04d400080470006051c12581d30aa9015e12b8001075a000c02381350efe015c2a9811704a1015e12b877f04960942001c001010e000c1d683b30067053c0b8400380060004043840d062600cc29082a300ae0b242788c3103ba01d404f816c80af1afc000840d0066000c61f82ad010e0a8c03781d102ae015c0b1813e806700cc043809502fe11f415f80de80af021c0a840038002021c0688b930a4a0eb404580e1010e0004023877f040e04d40c6807b0005000602b80d7026a01b43bf82070072000418d80ed01d2148c38640e9826a015c000877f00da081c18d83f701ae00e40c18239010e03a2076c25707ee060c043803b049614842aa8137024203a662b87cf020502ee043814a8073021c0a280b3007207fc12a89a1133602ec0d7899880db01b402b800118a902ee5ac858080db015c06b808700da02cc0a2813517e202ec12c80c3133626640d789a081871dfc04386a5018619941e740bb810e1dfc0b0406d8002015c06b806d063501ee010809d0c3d01b63bf808703060fdc0928b59059d000602b80d7026a1dfc0438001016630fc03680c5070101b612b86bf010e315c04b825907c61dfc2db81c5007606441c283fb005601b42eb85630c3e059c116406d8c320e94010402b810e1cf43ca80a517a22d5a000c25704b2015c1fb877f0002092c01d85550a4200ac61f81370242141c1c08b29069a2c9426d402b80ae0964000803b0a420fdc05480d7026a1dfc043806d193a00ac03d80210d4a030c04e81ac80f7021c12c83f701521dfc0b0858080db021c01c825503fe1602015c257010e092c2aa803b0a4232743ce8c3103ba074a000c3f70152035c09a808703ee063403680010d4e1a92000c135038a0fdc11c877f00560e04062800080db149438640578efe1fe2029c4ad029e30aa01dc2570496045c2a940398d7e008407780b300f600e40b2822d0bae15a430c8c33003e0424020803b01da197c5ab800f0a320f3c0068107043100e635f8145016603bc010807b039e163436d869500a6042400f8beb0072186c0b1814b0b521c1402b86d280a71afc01086db07f2014c2c980e9017626840d5806c80f7073c35f86c3028a1cf435283f9134201ec084801f17a6157430d87450b321dfc0768207007e16020bbc447089a0f1c0ec84d1044905be0e6801a81df03bc04d802082cf1cbc0b3416d80ea09220b0c69f0005055e001877b0e7a0e243ca40a584c2029202dc05b0f6d0556221844d0f6d05463bf861e826b1dfc097c6e10ac61b6a07ac021001e04d43c840e38aba1b6a054c1c309b9003600684dc80df01bc26e4007800e1372048cc5109b9016604889c100b202a43bf86e5025e08144d640a98122270410380a88123270404880e3015302a44d640e38122082a061c0e30b1902a609781b6812313743da877f00b202a404880c28153137402c877f0dca003405483c3138212cc4df84430ca2129412140c3828a17f44cf405989ba02a41e180c304ae096c2a5805902ee089c1c38689001a09a459f83e3074a186c2ec855d0052054410e801b02aa09fc24a813301e9055626e80c300b2089c0548257167e0f8c0bb8387074a157412d861b0bb200a4147826882a305ec36289a281531374054853d003d04be0dd81af11662d644d141098a7a1372061c4dd169602a2055c6270ffd02a64e089b9048207e40f689bd008e26d2048c1cd0fe101ee26e81df0e8207cc006873e80b315742a5873d010e1b6c02c807b01220a5c05485c08123024453f8ab1033a2bd2048c087005e0a5c5c380aa805f021c017407b810e2d4c02c80870a962d6403d8297018501ee02c8087012201ec061cab1125e06a457a409180b2095c1c9822f0fbe08d4097802480b302442a58257050e030c117823502121f7c13c8c2902a22d640128145006e03f402c8155063504262a58087078d030e14380870186055c13c83c68187021c1e385c10186298c54681a916c223da061c0c3157a06d45b0890a818706740cd8b6112a102a605480c316c224ba061c0a904ae08d40438297005e2d8448588f7033a2542054c257046a021c0548297005e030c53181a91519030e0cd81b5157902ae49780a994fe06d457a40a192ee1372048c0870a9600c402e804d078e24bc02086da807707a401d879480b7079c0dc404b809603640e581750122016c1dc409189ba102c0a285fd021a039c26e840b00b7) (ReplayFast.packedGroup 6 0x340128031009a002c04386c902fa093c0028041127600b409485c5005e0062001c00d004a00c4026800b010e000c01c817d079a00141e381f30082239449d8141006e00b201cc025001a007401e803509d2303401c403d803a0094006806d009a00ec094802d008224aa01dc01d00730034012806d009a010401c814503e60f3c46d4039804a01b4026811c806f1d8c2e24005800a039201ac00501e900ce0028092805f0014058402d800a0b5a015c029016a1efa014c5030029009600a8021004a009e3da87b0804b00043da833b00430084011c01b03a900860098105013a041400e8035020a00740b486350bb201ba00ec58b025d006e00680148033026c45a4017831a029c0a3401580021a1a009c021000b00143da8012800b00740f080d90706015c1d9810b003a001400980d9070608ac00c81e100ae0ecc00d8017004a0054119802303fe009c1e781b308d605ac0b9808f0e2d009e0098025002a06c40a14023804a006c1df8013002a01a40d8847f1225006611980d90032041200dc013003611ac044401b83c20ed411980d90032005c1db80af0046015c1c184df0109005e002843b002e048c051801a802f08cc00a80d9003203f400b401b8466036400c8015002f005c10e8090802f004c0f0843b000a00940af83b7059602b2009c0d9009a03640098233002e0004259802b02aa007a00bc0d90706036400b80050266009c014822b0346006c06940178466004c3bf84b301b2001401380290456005c0d18a5714a2105c50340298466004c3bf84b30cc2003406c801f04520f3c0aa81e302f22c6a013c6610efe003406c8013000a08cc02380e7045205e41e7401381b2004c0ac802703ae0dfa013c01302a6001402b814d076e014a009c0150202072c00a8085004a076c09e84cb050100160128015003a051421d81e101ae01540df83b70026001407f8c66802700040a281e101ae015400e8003046604c4015843b037e0edc37380370cc201440aa82430156004c01e80be804b005429281e1075e0eac012814501f2310a012c1e1075e035c0ba82210466000400e8025004e00cc0178046804f00741108056804b00741198175000212cc0f083ab075e035c11080370cc20154373802500b60164222805102aa004c3fb401d83c2035c026401b876e00b401d40158002036400a8145004d00560d380150072006c01485cf0c3a07841f18233003a12cc3db804d010e03ec0aa83b1008605ec3628a8f03fa23e2021c0730499009e0d380150072006c01485cf0f6e021c39e877b003a08cc3d0838b0a66084422f80270d820932014c0870052029404b803389da0932013c0870e7a0134119817b0d8a00bc514804b008d006e119801d034e12cc04380150e7a00e4026801b004e00cc021843909da00bc023822102e2012c5148a5702aa2d72025c3cf023e1632023c4b3003e055458d8b0704122552021c37f007100be02681a301ce00bc1e74033976a0dfa013c0270071006e00a81a7010e1edc0f0801d0072025c1db83af076a00a42e7861d0036009e0a280c506fd006e02680e703c20f8c1198027018a006a013c01f004e05542998111045100760ba81a7009a0054119801d02a604cc00f86db0066010426b40338db607cc02187af00ee0fc200ec03902ea072c1198033003900e601c810d008e07840df83b7009604ec01d404b83c204340df83b700a6054a023c0390262017201cc233009a00e40aa80fa807312cc015c02b00722c4c1008942808707cc0fa81df029100ae591895504062c6a013c07708d601e200ac02b002a010c015804b002a08cc2ea80470346009c25988e514ae111402086e4808f17540158015004e08aa021c04d004e039a019c10f06fd00560cc8014805b068c16e40158066069c0f0804d009600ac119805704560edc1d6801500860b5403c8047173a018c046803a802b07840d3804d00ae0eb41db802b045600cc21d8233009612cc0438171008e018c09980810a6a01d404c805f005a0b6c00a808480c712cc06d808280bf014c0904033834e0784026802b00ae0edc0198053826600ea019c3b70242014c17a401b80360df2015c1e1034e1574372802b028a10ec001804d010e015c1d680c900be082c019814680bf16ec29b82048057069c3728003009a0514043838306fe003427480c5040a05ec03e8147030a2f2c05b802b0e3a1c7c39c804103ea018a02ec1450876054c0898115024d012e2ae804a80b301c416e403b817200ec0124049800e01242ae87b0809313cc02c402f83e61632007c55b0edd001e071805d004201240fa800709ea12240078741013a01040328491009a243c45a8c570321003e02e800d004201242a584f30d1a003c020800d03ea122426f8513015200bc49d8a5b032101760248233003e078c0fa8041009a2512024c00709ea13cc024855d0f65012606c8a4503c20f8c00680210aba1ebc39e878f08c2129407b4007800e021c59d402f80820122003c4f50912152c11f8067005e0174026805f01c6061c0fa82a90a9e0104003895480bf013411f805d00621b8410d807f023900be033823f09ea12242a584f3013e1b84017829700fe1e040e485db0c5e017c25a81930f72071c5e78724805f1b8410b802f0fbe061c27980b30916042400f80bd13b902ce4f080bd003e))) (q (q (ReplayFast.packedGroup 4 0x4ec0048011005a036c52c8a41002e295a016c021010e001c2a589c51366270c00bc1770511003e00d8005001e038c0108007005a00bc0cd801705ba00cc14f401780060084002800f0212038c0168087000e05140988017023208140b7806b1386032c50140178036051404b80330236005c07980f0805f000c0848ac3153600bc4f080cf019628c44d58145023603ca017c08718ba04b44d580db146100b600281fb0376068400b809701b6013c0968a30801f0084043800e8053000c00d8021010e002c29880070a96042401380e3030e004c00f855d070e02f43d78461094a18e401689e1041a1f7a013c021010e0652005c0230006009c010800b010e00a400987710d66042400f85fd012900a601480a10006009c010800b0dca129423080130f8e0424094801f0c2e1e4a013c02500161f0a00ec10900050016050801b002a007401280870aba1ebc3b48005004d00b61e3877b0426146c045401d80360754001801d03c200543bf823b003e1edc00685fd0032110c2598955094a1ed43e14019804a0734271400d8efe00940438771017a004c04a807b0d66164c309898f02521e4a002c01d091212940c38195121d000e00a802500da01340098003000a003400c8129005a00d449580410dba1b7c0bc8aec8033004c001803b000b) (ReplayFast.packedGroup 2 0x21c00481e103ca1dc40c180a90f260c5c05e800d065a17f406e80188013001400180a9030613a420e8a4516b2011410281bd00c1001e01f8005800a1ed400a40058056006c0108087001600a40718005094a1daa002c003000a002c01480270212008404380070a96003c099813918ba04b43c480c70c02)) (q (ReplayFast.packedGroup 1 0x1da436d801d003e079405e81e1062e005400480490f1e0ad406689f109f61ec2005c0870049001e00a8003000a001c2ae877f0212008c0508025003e) (ReplayFast.packedGroup 0 0x2000c002801b0016004c00387af0f6e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15971 : (runProg 6 (evenMask 217) (s15971,get4 s15971 0) p15971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h12 h32 h64 h76 h79 h84 h87 h94 h96 h99 h112 h116 h117 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s15971 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5817 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1205,(R Z7288 u116 116),Z1205,Z1205⟩,(R u12 Z2260 12),Z3661⟩,⟨⟨(R u1 Z392 1),Z6590,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7544 u116 116),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R Z2607 u116 116),(R (R Z4467 u32 32) u96 96)⟩,⟨⟨(R u79 Z641 79),Z6808,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1829,Z7809,Z1829,Z1829⟩,(R u117 Z2862 117),(R (R Z5176 u84 84) u112 112)⟩,⟨⟨Z915,(R Z6994 u99 99),Z915,Z915⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),Z3384,(R (R Z5518 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5986,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1277 121),Z7401,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2323,Z3733⟩,⟨⟨Z472,Z6717,Z472,Z472⟩,⟨(R u65 Z1692 65),(R Z7590 u99 99),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2668,Z4949⟩,⟨⟨(R Z699 u94 94),Z6840,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1894 u53 53),(R Z7844 u116 116),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u121 Z2961 121),(R (R (R Z5240 u32 32) u96 96) u112 112)⟩,⟨⟨Z976,(R Z7080 u116 116),Z976,Z976⟩,Z2136,Z3451,(R (R (R Z5618 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z6218,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1358,(R Z7459 u116 116),Z1358,Z1358⟩,Z2401,Z3830⟩,⟨⟨(R u79 Z531 79),(R Z6757 u99 99),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1743,(R Z7630 u116 116),Z1743,Z1743⟩,Z2685,(R Z5071 u84 84)⟩,⟨⟨(R u12 Z771 12),(R Z6865 u99 99),(R u12 Z771 12),(R u12 Z771 12)⟩,Z1955,(R (R Z3120 u123 123) u128 128),(R (R Z5349 u32 32) u96 96)⟩,⟨⟨Z996,(R Z7165 u116 116),Z996,Z996⟩,Z2188,Z3530,(R (R Z5645 u32 32) u96 96)⟩⟩,⟨⟨⟨Z292,Z6494,Z292,Z292⟩,⟨(R u12 Z1408 12),(R Z7494 u99 99),(R u12 Z1408 12),(R u12 Z1408 12)⟩,(R u57 Z2509 57),Z4243⟩,⟨⟨(R u12 Z563 12),Z6788,(R u12 Z563 12),(R u12 Z563 12)⟩,⟨Z1764,(R Z7746 u116 116),Z1764,Z1764⟩,(R u126 (R u117 Z2803 117) 126),(R (R (R Z5124 u32 32) u84 84) u96 96)⟩,⟨⟨Z859,Z6911,Z859,Z859⟩,(R u7 Z1990 7),(R u64 (R u62 Z3276 62) 64),Z5407⟩,⟨⟨Z1108,(R Z7225 u116 116),Z1108,Z1108⟩,(R (R Z2241 u99 99) u123 123),Z3595,Z5741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5842 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z7308,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,Z2276,Z3668⟩,⟨⟨(R u65 Z421 65),Z6614,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1566,(R (R Z7550 u99 99) u116 116),Z1566,Z1566⟩,Z2613,Z4639⟩,⟨⟨Z654,Z6812,Z654,Z654⟩,⟨Z1834,(R Z7818 u99 99),Z1834,Z1834⟩,(R u64 Z2896 64),(R Z5182 u84 84)⟩,⟨⟨Z938,(R Z7018 u99 99),Z938,Z938⟩,(R u57 Z2089 57),Z3390,(R (R Z5595 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6002 u99 99),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z7409 u116 116),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,(R Z2342 u125 125),Z3762⟩,⟨⟨Z484,(R Z6729 u116 116),Z484,Z484⟩,⟨(R u65 Z1704 65),Z7594,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2672,(R (R (R Z4984 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z704 u94 94),(R Z6846 u116 116),(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1919 u69 69) u103 103),(R u126 (R u121 Z2992 121) 126),(R (R Z5246 u32 32) u96 96)⟩,⟨⟨Z980,Z7097,Z980,Z980⟩,(R (R Z2162 u46 46) u58 58),Z3458,(R (R (R Z5625 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z6338,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1370,Z7467,Z1370,Z1370⟩,Z2409,Z3841⟩,⟨⟨(R u12 Z547 12),Z6764,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1750,(R Z7645 u99 99),Z1750,Z1750⟩,(R u117 Z2749 117),(R Z5086 u84 84)⟩,⟨⟨(R u1 Z823 1),Z6869,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1963,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z5367⟩,⟨⟨(R u117 Z1058 117),Z7192,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z2206,Z3547,(R (R Z5652 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z6518,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z7500,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,(R u121 Z2542 121),(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R u12 Z569 12),Z6793,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1791,(R Z7753 u99 99),Z1791,Z1791⟩,(R u126 Z2812 126),(R Z5133 u84 84)⟩,⟨⟨Z879,Z6926,Z879,Z879⟩,(R u7 Z1996 7),Z3337,(R (R (R Z5436 u32 32) u96 96) u112 112)⟩,⟨⟨(R Z1126 u94 94),Z7249,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2245,Z3610,Z5755⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5855,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),Z7337,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2293 u76 76) u112 112),Z3696⟩,⟨⟨(R u65 Z428 65),(R Z6634 u99 99),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1592,(R Z7566 u116 116),Z1592,Z1592⟩,Z2632,Z4683⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z6817,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1838,(R Z7823 u99 99),Z1838,Z1838⟩,Z2920,(R Z5192 u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z7038,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,(R u121 Z2117 121),Z3430,(R (R Z5602 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6022 u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1317,(R Z7421 u116 116),Z1317,Z1317⟩,(R Z2347 u125 125),Z3780⟩,⟨⟨(R Z488 u76 76),(R Z6741 u99 99),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1724,Z7600,Z1724,Z1724⟩,Z2676,(R (R Z4989 u32 32) u96 96)⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z6854 u116 116),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,Z1931,(R u57 Z3029 57),(R Z5296 u112 112)⟩,⟨⟨Z984,(R Z7135 u116 116),Z984,Z984⟩,Z2171,Z3508,(R (R (R Z5633 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6374 u99 99),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1379,(R Z7477 u116 116),Z1379,Z1379⟩,(R u79 Z2440 79),Z3868⟩,⟨⟨(R u12 Z552 12),Z6779,(R u12 Z552 12),(R u12 Z552 12)⟩,⟨Z1755,(R Z7690 u99 99),Z1755,Z1755⟩,(R u117 Z2761 117),(R (R (R Z5115 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z6876 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1972,(R (R (R Z3258 u123 123) u125 125) u128 128),Z5379⟩,⟨⟨Z1077,Z7198,Z1077,Z1077⟩,Z2212,Z3564,Z5685⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6542 u99 99),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1447,(R Z7510 u116 116),Z1447,Z1447⟩,(R u121 (R u117 Z2550 117) 121),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z609,Z6797,Z609,Z609⟩,⟨Z1821,(R Z7777 u99 99),Z1821,Z1821⟩,(R u126 Z2818 126),(R Z5146 u84 84)⟩,⟨⟨Z899,(R Z6957 u116 116),Z899,Z899⟩,Z2042,Z3353,(R (R Z5442 u32 32) u96 96)⟩,⟨⟨(R u7 Z1141 7),Z7271,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2250,Z3632,Z5777⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5954,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1270 121),(R Z7378 u99 99),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2316 u46 46) u61 61),Z3713⟩,⟨⟨(R u12 Z452 12),Z6690,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1659,(R Z7581 u99 99),Z1659,Z1659⟩,(R (R Z2661 u116 116) u123 123),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨Z689,Z6829,Z689,Z689⟩,⟨Z1862,(R (R Z7828 u99 99) u116 116),Z1862,Z1862⟩,(R u57 Z2947 57),Z5205⟩,⟨⟨Z972,Z7068,Z972,Z972⟩,(R u121 Z2125 121),Z3439,(R (R Z5612 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6102,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1337 u94 94),(R Z7446 u99 99),(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u126 Z2391 126),Z3786⟩,⟨⟨(R Z492 u76 76),Z6751,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1735,(R Z7613 u99 99),Z1735,Z1735⟩,Z2680,Z5018⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z6860,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,Z1951,(R u57 Z3034 57),Z5306⟩,⟨⟨Z988,(R Z7153 u99 99),Z988,Z988⟩,Z2183,Z3521,(R (R Z5640 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,Z6406,Z268,Z268⟩,⟨(R Z1393 u123 123),(R Z7488 u116 116),(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u64 Z2462 64),Z4111⟩,⟨⟨(R u12 Z556 12),Z6783,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1760,(R Z7712 u99 99),Z1760,Z1760⟩,(R (R u117 Z2769 117) u125 125),(R (R (R Z5119 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z851 65),Z6901,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1981 7),(R u64 (R u62 Z3265 62) 64),(R Z5397 u112 112)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z7216,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R (R Z2236 u99 99) u123 123),Z3570,Z5700⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z6562 u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1487,(R Z7524 u99 99),Z1487,Z1487⟩,(R (R Z2581 u54 54) u58 58),(R (R (R Z4443 u32 32) u96 96) u112 112)⟩,⟨⟨(R u79 Z628 79),Z6803,(R u79 Z628 79),(R u79 Z628 79)⟩,⟨Z1825,(R Z7798 u99 99),Z1825,Z1825⟩,Z2850,(R (R Z5158 u84 84) u112 112)⟩,⟨⟨(R Z911 u84 84),Z6979,(R Z911 u84 84),(R Z911 u84 84)⟩,Z2055,Z3373,(R (R Z5512 u32 32) u96 96)⟩,⟨⟨(R u7 Z1149 7),(R (R Z7276 u99 99) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u12 Z2255 12),Z3645,(R Z5800 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5827,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1207 u32 32),(R Z7290 u116 116),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u12 Z2261 12),Z3663⟩,⟨⟨(R u1 Z398 1),(R Z6594 u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7546 u99 99),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R Z2608 u116 116),(R Z4487 u112 112)⟩,⟨⟨(R Z650 u69 69),Z6809,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1830,(R Z7810 u116 116),Z1830,Z1830⟩,Z2878,(R Z5178 u84 84)⟩,⟨⟨(R Z916 u84 84),Z7003,(R Z916 u84 84),(R Z916 u84 84)⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),Z3385,(R (R Z5520 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5990,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1279 121),Z7403,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2325,Z3737⟩,⟨⟨Z473,Z6719,Z473,Z473⟩,⟨(R u65 Z1694 65),Z7591,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2669,(R (R Z4953 u32 32) u96 96)⟩,⟨⟨(R Z701 u94 94),(R Z6841 u99 99),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1897 u53 53),(R Z7846 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z2962 121),(R (R Z5241 u32 32) u96 96)⟩,⟨⟨Z977,Z7090,Z977,Z977⟩,(R (R Z2157 u46 46) u58 58),Z3454,(R (R Z5620 u32 32) u96 96)⟩⟩,⟨⟨⟨Z164,Z6306,Z164,Z164⟩,⟨Z1363,(R Z7461 u99 99),Z1363,Z1363⟩,Z2402,Z3833⟩,⟨⟨Z535,Z6759,Z535,Z535⟩,⟨Z1744,(R Z7632 u116 116),Z1744,Z1744⟩,Z2686,(R (R (R Z5075 u32 32) u84 84) u96 96)⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z6866 u99 99),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,Z1957,(R u126 Z3204 126),(R (R Z5350 u32 32) u96 96)⟩,⟨⟨Z1044,(R Z7170 u116 116),Z1044,Z1044⟩,Z2189,Z3531,(R (R Z5646 u32 32) u96 96)⟩⟩,⟨⟨⟨Z293,Z6498,Z293,Z293⟩,⟨(R u12 Z1410 12),Z7496,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R u121 Z2535 121),(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u12 Z564 12),Z6789,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1773,(R Z7748 u99 99),Z1773,Z1773⟩,(R u126 (R u117 Z2806 117) 126),(R (R (R Z5125 u32 32) u84 84) u96 96)⟩,⟨⟨Z864,Z6912,Z864,Z864⟩,(R u7 Z1992 7),(R u64 (R u62 Z3278 62) 64),(R (R Z5431 u32 32) u96 96)⟩,⟨⟨Z1114,(R Z7231 u99 99),Z1114,Z1114⟩,Z2242,Z3596,Z5750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5844 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z7314,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,Z2282,Z3677⟩,⟨⟨(R u65 Z422 65),Z6618,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1574 u15 15) u32 32),Z7556,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,Z2619,(R Z4651 u112 112)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6813,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1835,(R Z7819 u99 99),Z1835,Z1835⟩,Z2897,(R Z5184 u84 84)⟩,⟨⟨Z942,Z7022,Z942,Z942⟩,(R u57 Z2095 57),Z3424,(R (R Z5596 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6010,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z7410,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,(R Z2344 u125 125),Z3763⟩,⟨⟨Z485,Z6733,Z485,Z485⟩,⟨(R Z1706 u99 99),(R Z7595 u116 116),(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2673,(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z6848,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,Z1924,(R u126 (R u121 Z2996 121) 126),(R Z5270 u112 112)⟩,⟨⟨Z981,(R Z7105 u116 116),Z981,Z981⟩,Z2163,Z3472,(R (R Z5629 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z6358,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1372,(R Z7468 u99 99),Z1372,Z1372⟩,Z2412,Z3854⟩,⟨⟨(R u12 Z548 12),(R Z6772 u99 99),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1751,(R Z7667 u99 99),Z1751,Z1751⟩,(R u117 Z2755 117),(R Z5087 u84 84)⟩,⟨⟨(R u1 Z825 1),(R Z6872 u116 116),(R u1 Z825 1),(R u1 Z825 1)⟩,Z1965,Z3211,Z5373⟩,⟨⟨(R u117 Z1067 117),Z7194,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2207,Z3548,(R Z5665 u112 112)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6522,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z7505 u99 99),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,(R u121 (R u117 Z2544 117) 121),(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R u12 Z571 12),Z6794,(R u12 Z571 12),(R u12 Z571 12)⟩,⟨Z1818,(R Z7761 u116 116),Z1818,Z1818⟩,(R u126 Z2813 126),(R Z5136 u84 84)⟩,⟨⟨Z882,Z6936,Z882,Z882⟩,(R u7 Z1997 7),Z3339,(R (R Z5437 u32 32) u96 96)⟩,⟨⟨(R Z1127 u94 94),Z7253,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u12 Z2246 12),Z3611,Z5759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5860,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),Z7338,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2294 u76 76) u112 112),Z3708⟩,⟨⟨(R u65 Z431 65),(R Z6638 u99 99),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u79 Z1595 79),Z7568,(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2635,Z4727⟩,⟨⟨Z679,Z6818,Z679,Z679⟩,⟨Z1855,(R Z7824 u99 99),Z1855,Z1855⟩,(R (R Z2925 u116 116) u128 128),(R (R Z5195 u32 32) u96 96)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7042,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u121 Z2119 121),Z3433,(R (R Z5607 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6046,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,(R Z7432 u116 116),Z1322,Z1322⟩,(R u126 Z2380 126),Z3782⟩,⟨⟨(R Z489 u76 76),Z6743,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1726,(R Z7603 u116 116),Z1726,Z1726⟩,Z2677,(R (R Z4990 u32 32) u96 96)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z6856 u99 99),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,Z1937,(R u57 Z3030 57),Z5300⟩,⟨⟨Z985,(R Z7143 u116 116),Z985,Z985⟩,Z2173,Z3509,(R (R (R Z5635 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6382,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1389 u123 123),(R Z7481 u116 116),(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u79 Z2443 79),Z3875⟩,⟨⟨(R u12 Z553 12),Z6780,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1756,(R Z7695 u116 116),Z1756,Z1756⟩,(R u117 Z2764 117),(R (R (R Z5116 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z6879 u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1973,(R (R (R Z3259 u123 123) u125 125) u128 128),Z5380⟩,⟨⟨Z1079,(R Z7200 u116 116),Z1079,Z1079⟩,Z2216,Z3566,(R Z5691 u112 112)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6550,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1459,Z7512,Z1459,Z1459⟩,(R u121 (R u117 Z2551 117) 121),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R Z620 u15 15),Z6798,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1822,(R (R Z7780 u99 99) u116 116),Z1822,Z1822⟩,Z2825,(R Z5148 u84 84)⟩,⟨⟨Z908,Z6961,Z908,Z908⟩,Z2047,Z3357,(R Z5474 u112 112)⟩,⟨⟨(R u7 Z1143 7),(R Z7272 u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u12 Z2252 12),Z3641,Z5790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5958,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1271 121),(R Z7386 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2318 u46 46) u61 61),Z3715⟩,⟨⟨(R u12 Z453 12),(R Z6694 u116 116),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u1 Z1663 1),(R Z7586 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2663 u99 99) u116 116) u123 123),Z4927⟩,⟨⟨Z691,Z6830,Z691,Z691⟩,⟨(R (R Z1867 u99 99) u116 116),(R (R Z7830 u99 99) u116 116),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5206⟩,⟨⟨Z973,Z7071,Z973,Z973⟩,(R u121 Z2126 121),Z3443,(R (R Z5614 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6114,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1339 u94 94),Z7447,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u126 Z2393 126),Z3800⟩,⟨⟨Z493,Z6753,Z493,Z493⟩,⟨Z1736,(R (R Z7616 u99 99) u116 116),Z1736,Z1736⟩,Z2681,(R (R (R Z5060 u32 32) u84 84) u96 96)⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R Z6861 u116 116),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,Z1952,Z3071,(R (R Z5342 u32 32) u96 96)⟩,⟨⟨Z989,(R (R Z7156 u99 99) u116 116),Z989,Z989⟩,Z2185,Z3522,(R (R Z5641 u32 32) u96 96)⟩⟩,⟨⟨⟨Z269,Z6410,Z269,Z269⟩,⟨Z1394,Z7490,Z1394,Z1394⟩,Z2463,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨(R u12 Z557 12),Z6784,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1761,(R Z7714 u99 99),Z1761,Z1761⟩,(R (R u117 Z2770 117) u125 125),(R (R (R (R Z5120 u32 32) u84 84) u96 96) u112 112)⟩,⟨⟨(R u65 Z853 65),Z6905,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1984 7),(R u64 (R u62 Z3266 62) 64),(R Z5401 u112 112)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7217,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2238 u123 123),Z3574,Z5706⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6570,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1490,(R Z7529 u116 116),Z1490,Z1490⟩,(R (R Z2582 u54 54) u58 58),(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R u79 Z629 79),(R Z6804 u116 116),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨Z1826,(R Z7799 u99 99),Z1826,Z1826⟩,(R u117 Z2852 117),(R Z5163 u84 84)⟩,⟨⟨(R Z912 u84 84),(R Z6980 u116 116),(R Z912 u84 84),(R Z912 u84 84)⟩,Z2068,Z3375,(R (R (R Z5514 u32 32) u96 96) u112 112)⟩,⟨⟨Z1182,(R Z7277 u99 99),Z1182,Z1182⟩,Z2256,Z3647,Z5805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5838 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z7295,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,Z2270,Z3665⟩,⟨⟨(R u65 Z415 65),(R Z6602 u99 99),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1499 u125 125),(R Z7547 u99 99),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R Z2610 u116 116),(R Z4563 u112 112)⟩,⟨⟨Z652,Z6810,Z652,Z652⟩,⟨Z1831,(R Z7813 u116 116),Z1831,Z1831⟩,Z2884,(R Z5180 u84 84)⟩,⟨⟨Z917,(R Z7016 u99 99),Z917,Z917⟩,Z2083,Z3386,Z5530⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5994,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1280 121),(R Z7404 u99 99),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2332,Z3741⟩,⟨⟨Z476,Z6720,Z476,Z476⟩,⟨(R u65 Z1695 65),Z7592,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2670,(R (R Z4966 u32 32) u96 96)⟩,⟨⟨(R Z702 u94 94),Z6843,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u117 Z1905 117),(R u121 Z2963 121),(R (R Z5244 u32 32) u96 96)⟩,⟨⟨Z978,(R Z7093 u116 116),Z978,Z978⟩,(R (R Z2159 u46 46) u58 58),Z3455,(R (R Z5622 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),Z6310,(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1364,Z7463,Z1364,Z1364⟩,Z2404,Z3835⟩,⟨⟨(R u79 Z538 79),Z6760,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1746,(R Z7636 u99 99),Z1746,Z1746⟩,Z2692,(R (R Z5081 u84 84) u112 112)⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R Z6867 u99 99) u116 116),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z810 u72 72) u76 76) u96 96) u112 112)⟩,Z1961,(R u126 Z3205 126),(R (R Z5351 u32 32) u96 96)⟩,⟨⟨(R Z1049 u53 53),(R Z7172 u116 116),(R Z1049 u53 53),(R Z1049 u53 53)⟩,Z2200,Z3533,(R (R Z5650 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6502,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u12 Z1414 12),Z7498,(R u12 Z1414 12),(R u12 Z1414 12)⟩,(R u121 (R u117 Z2538 117) 121),(R Z4287 u112 112)⟩,⟨⟨(R u12 Z565 12),(R Z6791 u116 116),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨Z1787,(R Z7749 u99 99),Z1787,Z1787⟩,(R u126 (R u117 Z2807 117) 126),(R (R (R Z5126 u32 32) u84 84) u96 96)⟩,⟨⟨Z875,Z6917,Z875,Z875⟩,(R u7 Z1993 7),Z3326,(R (R Z5433 u32 32) u96 96)⟩,⟨⟨Z1118,(R Z7241 u99 99),Z1118,Z1118⟩,Z2243,Z3608,Z5751⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5846 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1235,Z7322,Z1235,Z1235⟩,(R (R Z2290 u76 76) u112 112),Z3689⟩,⟨⟨(R u65 Z424 65),(R Z6622 u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1579 u15 15),(R Z7559 u116 116),(R Z1579 u15 15),(R Z1579 u15 15)⟩,Z2620,(R Z4667 u112 112)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6815,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1836,(R Z7820 u99 99),Z1836,Z1836⟩,Z2908,(R Z5185 u84 84)⟩,⟨⟨Z943,Z7024,Z943,Z943⟩,(R u121 Z2112 121),Z3425,(R (R Z5597 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6014,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z7412,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,(R Z2345 u125 125),Z3775⟩,⟨⟨Z486,Z6735,Z486,Z486⟩,⟨Z1712,Z7596,Z1712,Z1712⟩,Z2674,(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z6849 u99 99),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,Z1925,(R u126 (R u121 Z2997 121) 126),Z5275⟩,⟨⟨Z982,Z7123,Z982,Z982⟩,Z2164,Z3501,(R (R Z5631 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),Z6362,(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1373,(R Z7469 u99 99),Z1373,Z1373⟩,Z2413,Z3861⟩,⟨⟨(R u12 Z550 12),Z6774,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1752,(R Z7668 u99 99),Z1752,Z1752⟩,(R u117 Z2757 117),(R (R (R Z5089 u32 32) u84 84) u96 96)⟩,⟨⟨(R u1 Z827 1),Z6874,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1966,(R u64 Z3220 64),(R Z5375 u112 112)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z7195 u99 99),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2209,Z3550,(R Z5673 u112 112)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),Z6534,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z7506,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,(R u121 Z2547 121),Z4411⟩,⟨⟨(R u12 Z572 12),Z6795,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1819,(R Z7774 u116 116),Z1819,Z1819⟩,(R u126 Z2815 126),(R (R Z5141 u84 84) u112 112)⟩,⟨⟨Z895,Z6940,Z895,Z895⟩,Z2030,Z3351,(R (R Z5438 u32 32) u96 96)⟩,⟨⟨(R Z1128 u94 94),(R Z7255 u116 116),(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2248,Z3613,(R Z5768 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5866,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1265 121),Z7340,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2295,Z3710⟩,⟨⟨Z436,(R (R Z6646 u99 99) u116 116),Z436,Z436⟩,⟨(R u79 Z1598 79),Z7578,(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2652,(R (R (R Z4908 u32 32) u84 84) u96 96)⟩,⟨⟨Z680,(R Z6822 u99 99),Z680,Z680⟩,⟨Z1857,(R (R Z7825 u99 99) u116 116),Z1857,Z1857⟩,(R (R Z2926 u116 116) u128 128),Z5198⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z7048,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,(R u121 Z2121 121),Z3434,(R (R (R Z5610 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z87,Z6062,Z87,Z87⟩,⟨Z1328,(R Z7442 u116 116),Z1328,Z1328⟩,(R u126 Z2382 126),Z3783⟩,⟨⟨(R Z490 u76 76),(R Z6746 u116 116),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1729,(R Z7610 u116 116),Z1729,Z1729⟩,Z2678,Z5000⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z6858,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,(R (R Z1948 u46 46) u54 54),(R u57 Z3031 57),Z5301⟩,⟨⟨Z986,Z7147,Z986,Z986⟩,Z2175,Z3512,(R (R (R Z5636 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6386,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1390 u123 123),(R Z7484 u116 116),(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R u79 Z2446 79),Z3881⟩,⟨⟨(R u12 Z554 12),Z6781,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1758,(R Z7703 u116 116),Z1758,Z1758⟩,(R (R u117 Z2766 117) u125 125),(R (R (R Z5117 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z847 65),(R Z6881 u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1974,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z5383 u112 112)⟩,⟨⟨Z1082,(R Z7208 u99 99),Z1082,Z1082⟩,Z2219,Z3568,Z5693⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6554,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1461,(R Z7515 u99 99),Z1461,Z1461⟩,Z2560,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R Z623 u15 15),(R Z6799 u99 99),(R Z623 u15 15),(R Z623 u15 15)⟩,⟨Z1823,(R Z7789 u116 116),Z1823,Z1823⟩,Z2830,(R (R Z5150 u84 84) u112 112)⟩,⟨⟨Z909,(R Z6975 u99 99),Z909,Z909⟩,Z2052,Z3359,(R (R Z5509 u32 32) u96 96)⟩,⟨⟨(R u7 Z1146 7),(R Z7273 u99 99),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2253,Z3642,(R Z5796 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5970,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1274 121),Z7398,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2319 u46 46) u61 61),Z3716⟩,⟨⟨(R u12 Z456 12),(R Z6702 u116 116),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u1 Z1666 1),Z7588,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2664 u99 99) u116 116) u123 123),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨Z693,(R Z6832 u99 99),Z693,Z693⟩,⟨(R (R Z1868 u99 99) u116 116),(R (R Z7832 u99 99) u116 116),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,(R u121 Z2952 121),Z5207⟩,⟨⟨Z974,(R Z7075 u99 99),Z974,Z974⟩,(R u121 Z2128 121),Z3445,(R (R Z5615 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6130,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1340 u94 94),Z7449,(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u126 Z2394 126),Z3823⟩,⟨⟨(R u12 Z503 12),Z6754,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1740,(R Z7625 u116 116),Z1740,Z1740⟩,Z2682,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z6863 u99 99),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,Z1953,(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z5345 u32 32) u96 96) u112 112)⟩,⟨⟨Z990,Z7163,Z990,Z990⟩,Z2186,Z3524,(R (R Z5642 u32 32) u96 96)⟩⟩,⟨⟨⟨Z270,Z6450,Z270,Z270⟩,⟨Z1396,Z7491,Z1396,Z1396⟩,(R Z2476 u46 46),(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u12 Z559 12),Z6785,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1762,(R (R Z7716 u99 99) u116 116),Z1762,Z1762⟩,(R (R u117 Z2771 117) u125 125),(R (R (R Z5121 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z854 65),Z6909,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1986 7),(R u64 (R u62 Z3267 62) 64),Z5405⟩,⟨⟨Z1103,(R Z7220 u99 99),Z1103,Z1103⟩,(R (R Z2239 u99 99) u123 123),Z3579,Z5711⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z6574 u99 99),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7533,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2596,(R (R Z4459 u32 32) u96 96)⟩,⟨⟨Z631,Z6805,Z631,Z631⟩,⟨Z1827,(R (R Z7801 u99 99) u116 116),Z1827,Z1827⟩,(R u117 Z2853 117),(R (R Z5172 u84 84) u112 112)⟩,⟨⟨(R Z913 u84 84),(R Z6985 u99 99),(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2077 u103 103) u112 112),Z3380,(R (R Z5515 u32 32) u96 96)⟩,⟨⟨Z1195,Z7280,Z1195,Z1195⟩,(R u12 Z2257 12),Z3649,Z5806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z5841 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R Z7305 u116 116),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,Z2271,Z3666⟩,⟨⟨(R u65 Z418 65),Z6610,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,(R Z7548 u99 99),Z1553,Z1553⟩,(R Z2612 u116 116),(R Z4623 u112 112)⟩,⟨⟨Z653,(R Z6811 u99 99),Z653,Z653⟩,⟨Z1833,(R Z7815 u116 116),Z1833,Z1833⟩,Z2888,(R Z5181 u84 84)⟩,⟨⟨Z926,(R Z7017 u99 99),Z926,Z926⟩,(R u57 Z2086 57),Z3388,(R (R (R Z5591 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5998,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1288,Z7405,Z1288,Z1288⟩,Z2336,Z3756⟩,⟨⟨Z483,(R Z6724 u99 99),Z483,Z483⟩,⟨(R u65 Z1703 65),Z7593,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2671,(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R Z703 u94 94),Z6844,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u117 Z1914 117),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R Z5245 u32 32) u96 96)⟩,⟨⟨Z979,Z7096,Z979,Z979⟩,(R (R Z2161 u46 46) u58 58),Z3456,(R (R Z5624 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z6334,(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1369,(R Z7466 u116 116),Z1369,Z1369⟩,Z2407,Z3837⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z6762 u116 116),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1749,(R Z7641 u116 116),Z1749,Z1749⟩,(R u117 Z2748 117),(R Z5085 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6868 u99 99),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1962,(R u126 Z3207 126),Z5361⟩,⟨⟨(R u117 Z1056 117),Z7191,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2204,Z3545,(R (R Z5651 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R Z6506 u99 99),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1424,(R Z7499 u116 116),Z1424,Z1424⟩,(R u121 Z2541 121),Z4303⟩,⟨⟨(R u12 Z566 12),Z6792,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨Z1788,(R (R Z7752 u99 99) u116 116),Z1788,Z1788⟩,(R u126 Z2809 126),(R Z5132 u84 84)⟩,⟨⟨Z877,Z6920,Z877,Z877⟩,(R u7 Z1995 7),Z3328,(R (R Z5434 u32 32) u96 96)⟩,⟨⟨Z1121,(R Z7246 u116 116),Z1121,Z1121⟩,Z2244,Z3609,(R Z5754 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),Z7326,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R Z2291 u76 76) u112 112),Z3691⟩,⟨⟨(R u65 Z427 65),(R Z6630 u99 99),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u79 Z1591 79),(R Z7564 u116 116),(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2623,(R Z4671 u112 112)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z6816 u116 116),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1837,(R (R Z7821 u99 99) u116 116),Z1837,Z1837⟩,Z2914,(R Z5190 u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z7026,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,(R u121 Z2115 121),Z3428,(R (R (R Z5601 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6018,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1316,Z7413,Z1316,Z1316⟩,(R Z2346 u125 125),Z3776⟩,⟨⟨(R Z487 u76 76),Z6737,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1723,(R Z7598 u99 99),Z1723,Z1723⟩,Z2675,(R (R Z4988 u32 32) u96 96)⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z6851,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,Z1928,(R u126 (R u121 Z2998 121) 126),(R Z5292 u112 112)⟩,⟨⟨Z983,(R Z7126 u116 116),Z983,Z983⟩,Z2166,Z3505,(R (R (R Z5632 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6370,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1375,(R (R Z7472 u99 99) u116 116),Z1375,Z1375⟩,Z2418,Z3866⟩,⟨⟨(R u12 Z551 12),(R Z6777 u116 116),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1754,(R Z7669 u99 99),Z1754,Z1754⟩,(R u117 Z2758 117),(R (R (R Z5102 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z840 65),Z6875,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1969,Z3231,Z5376⟩,⟨⟨Z1076,Z7197,Z1076,Z1076⟩,Z2210,Z3563,Z5678⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6538,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),Z7509,(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,(R u121 Z2548 121),(R (R Z4423 u32 32) u96 96)⟩,⟨⟨Z599,Z6796,Z599,Z599⟩,⟨Z1820,(R Z7776 u99 99),Z1820,Z1820⟩,(R u126 Z2816 126),(R Z5145 u84 84)⟩,⟨⟨Z897,(R Z6952 u99 99),Z897,Z897⟩,Z2041,Z3352,(R (R Z5440 u32 32) u96 96)⟩,⟨⟨(R u7 Z1137 7),Z7267,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u12 Z2249 12),Z3620,(R Z5772 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1268 121),(R Z7377 u99 99),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2310,Z3712⟩,⟨⟨Z440,(R Z6682 u116 116),Z440,Z440⟩,⟨(R (R Z1601 u87 87) u96 96),Z7579,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,(R (R (R Z2660 u99 99) u116 116) u123 123),Z4921⟩,⟨⟨Z687,Z6824,Z687,Z687⟩,⟨Z1859,(R Z7826 u99 99),Z1859,Z1859⟩,(R (R Z2930 u116 116) u128 128),(R Z5201 u112 112)⟩,⟨⟨Z971,(R Z7051 u116 116),Z971,Z971⟩,(R u121 Z2123 121),Z3437,(R (R Z5611 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6074 u99 99),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1336 u94 94),Z7445,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u126 Z2384 126),Z3784⟩,⟨⟨Z491,Z6749,Z491,Z491⟩,⟨Z1734,(R Z7612 u99 99),Z1734,Z1734⟩,Z2679,Z5015⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z6859,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z3033 57),Z5302⟩,⟨⟨Z987,(R Z7152 u99 99),Z987,Z987⟩,Z2177,Z3519,(R (R (R Z5637 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z267,(R Z6394 u116 116),Z267,Z267⟩,⟨(R Z1391 u123 123),(R Z7486 u116 116),(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R (R Z2448 u103 103) u112 112),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u12 Z555 12),Z6782,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1759,(R Z7710 u116 116),Z1759,Z1759⟩,(R (R u117 Z2767 117) u125 125),(R (R (R Z5118 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z6883 u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1976,(R (R Z3261 u125 125) u128 128),Z5388⟩,⟨⟨Z1088,(R Z7213 u116 116),Z1088,Z1088⟩,Z2222,Z3569,Z5696⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6558,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7520 u116 116),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2576,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R u79 Z626 79),Z6801,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1824,(R Z7797 u99 99),Z1824,Z1824⟩,(R Z2848 u53 53),(R Z5155 u84 84)⟩,⟨⟨Z910,Z6976,Z910,Z910⟩,Z2053,Z3372,(R (R Z5511 u32 32) u96 96)⟩,⟨⟨(R u7 Z1148 7),(R Z7275 u99 99),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2254,Z3644,(R Z5799 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5974,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1276 121),Z7400,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2320 u46 46) u61 61),Z3719⟩,⟨⟨Z459,Z6715,Z459,Z459⟩,⟨(R u1 Z1672 1),Z7589,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2667,Z4946⟩,⟨⟨Z696,(R Z6837 u116 116),Z696,Z696⟩,⟨Z1893,Z7834,Z1893,Z1893⟩,(R u121 Z2953 121),Z5234⟩,⟨⟨Z975,Z7077,Z975,Z975⟩,Z2131,Z3446,(R (R Z5616 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z6194,Z141,Z141⟩,⟨Z1341,(R Z7451 u116 116),Z1341,Z1341⟩,(R Z2396 u112 112),Z3824⟩,⟨⟨(R Z519 u15 15),Z6756,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1741,(R Z7628 u116 116),Z1741,Z1741⟩,Z2684,(R Z5070 u84 84)⟩,⟨⟨Z758,(R Z6864 u99 99),Z758,Z758⟩,Z1954,(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R Z5346 u32 32) u96 96)⟩,⟨⟨Z994,Z7164,Z994,Z994⟩,Z2187,Z3527,(R (R Z5644 u32 32) u96 96)⟩⟩,⟨⟨⟨Z291,(R Z6466 u99 99),Z291,Z291⟩,⟨(R u12 Z1402 12),Z7492,(R u12 Z1402 12),(R u12 Z1402 12)⟩,Z2507,(R Z4227 u112 112)⟩,⟨⟨(R u12 Z562 12),(R Z6786 u99 99),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨Z1763,(R Z7717 u99 99),Z1763,Z1763⟩,(R u126 (R u117 Z2800 117) 126),(R (R (R Z5122 u32 32) u84 84) u96 96)⟩,⟨⟨(R u65 Z856 65),(R Z6910 u99 99),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1987 7),(R u64 (R u62 Z3275 62) 64),Z5406⟩,⟨⟨Z1105,Z7223,Z1105,Z1105⟩,(R (R Z2240 u99 99) u123 123),Z3589,Z5724⟩⟩,⟨⟨⟨Z387,Z6586,Z387,Z387⟩,⟨(R (R Z1496 u94 94) u125 125),Z7534,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2605,(R (R Z4463 u32 32) u96 96)⟩,⟨⟨Z635,Z6807,Z635,Z635⟩,⟨Z1828,Z7808,Z1828,Z1828⟩,Z2856,(R (R Z5175 u84 84) u112 112)⟩,⟨⟨(R Z914 u84 84),(R Z6990 u116 116),(R Z914 u84 84),(R Z914 u84 84)⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),Z3382,(R (R Z5516 u32 32) u96 96)⟩,⟨⟨(R Z1203 u32 32),(R Z7285 u116 116),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R u12 Z2258 12),Z3651,Z5815⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15971 ok15971)
