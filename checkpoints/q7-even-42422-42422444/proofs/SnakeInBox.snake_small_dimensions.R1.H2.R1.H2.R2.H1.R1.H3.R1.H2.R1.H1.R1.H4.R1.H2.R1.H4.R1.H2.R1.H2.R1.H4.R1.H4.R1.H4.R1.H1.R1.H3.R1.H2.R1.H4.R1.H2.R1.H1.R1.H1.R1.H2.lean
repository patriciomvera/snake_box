import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s24638 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 128653330300956) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 128657893703776) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058124478159274122) (lf 7010501419716539875348) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3195149)) (node (node (lf 221195) (lf 15435874344) (lf 221195) (lf 221195)) (node (lf 1351106279510458404) (lf 1117021358502264918) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 103367511432038939215151174) (lf 7969876227838769135638) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3211591)) (node (node (lf 1220629) (lf 1116987273641639980) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 6272631650169745866760) (lf 135802505322647) (lf 135802505322647)) (node (lf 1144037465621479582) (lf 828752498772082724) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3252619)) (node (node (lf 18143888187405) (lf 12482838586) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570617411) (lf 6051225687487578062860) (lf 5570617411) (lf 5570617411)) (node (lf 69826438291503) (lf 7969876249829001691198) (lf 69826438291503) (lf 69826438291503)) (lf 15033171975))) (node (node (node (lf 1335431) (lf 8486511165991677591580) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 116554004594760) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731143) (lf 891794094777827348) (lf 7449731143) (lf 7449731143)) (lf 3277083)) (node (node (lf 7526974222789667537028) (lf 981901273039798312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 6124949611188743929864) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 7453250302382673575962) (lf 66526963769429) (lf 66526963769429)) (lf 3490125)) (node (node (lf 100615985488019) (lf 14227767348) (lf 100615985488019) (lf 100615985488019)) (node (lf 66524279119913) (lf 7969741112153366380552) (lf 66524279119913) (lf 66524279119913)) (node (lf 15369789635) (lf 972868784883105830) (lf 15369789635) (lf 15369789635)) (lf 94567328481320)) (node (node (lf 4228128799) (lf 1053944574500323386) (lf 4228128799) (lf 4228128799)) (node (lf 55531042086981) (lf 6789140486433576091660) (lf 55531042086981) (lf 55531042086981)) (lf 1728691) (lf 123154362794056))) (node (node (node (lf 4630683653) (lf 1053936877918584872) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 1117021358502264904) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 8191327227616722354196) (lf 1728595) (lf 1728595)) (lf 3375401)) (node (node (lf 1302663) (lf 1144039658134208552) (lf 1302663) (lf 1302663)) (node (lf 12550856883) (lf 7231790284410349322248) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 7969759139746015428640) (lf 1794139) (lf 1794139)) (lf 3473755)) (node (node (lf 2214764553) (lf 125351037157428) (lf 2214764553) (lf 2214764553)) (node (lf 12819325083) (lf 828737105609293832) (lf 12819325083) (lf 12819325083)) (node (lf 15369543845) (lf 891806189405732906) (lf 15369543845) (lf 15369543845)) (lf 94567060389932)) (node (node (lf 14966579351) (lf 16643981384) (lf 14966579351) (lf 14966579351)) (node (lf 56630687948871) (lf 7969885229540465754124) (lf 56630687948871) (lf 56630687948871)) (lf 17114783927) (lf 1144037459983581280))) (node (node (node (lf 1122439) (lf 1026920777309929512) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 9150611997831264501844) (lf 129204227498147) (lf 129204227498147)) (node (lf 1531270608053633044) (lf 7969732112650693017622) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3473717)) (node (node (lf 1187981) (lf 11543314476) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 8191029983444245594120) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701915) (lf 6789149506826970382372) (lf 69825498701915) (lf 69825498701915)) (lf 3457383)) (node (node (lf 85232590957989897477251082) (lf 119858981978166) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911309487) (lf 6124985642184786214924) (lf 105015911309487) (lf 105015911309487)) (node (lf 2040037) (lf 108859033698352) (lf 2040037) (lf 2040037)) (lf 12483387450)) (node (node (lf 2886000675) (lf 136353669906516) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061188648968) (lf 7305604288900155785236) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 17114775742) (lf 1035913683047710748)))) (node (node (node (node (lf 286731) (lf 1144000075715379228) (lf 286731) (lf 286731)) (node (lf 88255274378863047984037892) (lf 128658162139236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1495237412451287052) (lf 8191093040436098662420) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3162383)) (node (node (lf 1269899) (lf 112155286896680) (lf 1269899) (lf 1269899)) (node (lf 95119232770189) (lf 9371972930014716657754) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 8191327228716233981974) (lf 1777753) (lf 1777753)) (lf 3342663)) (node (node (lf 46732801187861) (lf 8634103141776224976940) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925142) (lf 7231862342004387381256) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 8191237164420267802660) (lf 1843297) (lf 1843297)) (lf 3473785)) (node (node (lf 88521223397525) (lf 119859250413626) (lf 88521223397525) (lf 88521223397525)) (node (lf 14161584323) (lf 7231817308207136849932) (lf 14161584323) (lf 14161584323)) (node (lf 974947) (lf 891820485741428804) (lf 974947) (lf 974947)) (lf 15301959780))) (node (node (node (lf 1597579) (lf 8634103132980131954716) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 1053958868151468104) (lf 127005338427555) (lf 127005338427555)) (node (lf 1827023) (lf 7231952420594004721684) (lf 1827023) (lf 1827023)) (lf 3473693)) (node (node (lf 253969) (lf 125351037157416) (lf 253969) (lf 253969)) (node (lf 12819226795) (lf 7231754255613330292744) (lf 12819226795) (lf 12819226795)) (node (lf 8120901717) (lf 7305739400187512029210) (lf 8120901717) (lf 8120901717)) (lf 3424597)) (node (node (lf 100066162565254) (lf 15301640244) (lf 100066162565254) (lf 100066162565254)) (node (lf 16644513974) (lf 828737101985349640) (lf 16644513974) (lf 16644513974)) (node (lf 15504007331) (lf 7305739406784581795878) (lf 15504007331) (lf 15504007331)) (lf 327691)) (node (node (lf 6375596059) (lf 9150611983537613340730) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 8191093036038052151308) (lf 125908377182403) (lf 125908377182403)) (lf 8121147495) (lf 116557292945492))) (node (node (node (lf 13221568645) (lf 426024) (lf 13221568645) (lf 13221568645)) (node (lf 31338833158153) (lf 1117004865827684428) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839151171) (lf 6125039690877872898070) (lf 5839151171) (lf 5839151171)) (lf 3260715)) (node (node (lf 1695903) (lf 1144050653250650152) (lf 1695903) (lf 1695903)) (node (lf 12550824083) (lf 8191020976244990836744) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224209946) (lf 7305739403486046912544) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3318163)) (node (node (lf 5972860937) (lf 1053967664244621364) (lf 5972860937) (lf 5972860937)) (node (lf 105015911211163) (lf 7969876220142187741192) (lf 105015911211163) (lf 105015911211163)) (node (lf 13208400242012121219142) (lf 7969885246033140170794) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 1053936880133685292)) (node (node (lf 53328528777233) (lf 123158993305676) (lf 53328528777233) (lf 53328528777233)) (node (lf 113263053914246) (lf 6789077440436839301140) (lf 113263053914246) (lf 113263053914246)) (lf 1693419988264353848) (lf 85765396955164))) (node (node (node (lf 1122313) (lf 12482723880) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 9371999948313946046548) (lf 129205167055019) (lf 129205167055019)) (node (lf 117112149942421) (lf 765694403246637078) (lf 117112149942421) (lf 117112149942421)) (lf 3408183)) (node (node (lf 1204243) (lf 119858310889516) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 7969687068957837836296) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 69825364418639) (lf 6789167521225479897124) (lf 69825364418639) (lf 69825364418639)) (lf 3457387)) (node (node (lf 120409073885339) (lf 128655075131446) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551866527) (lf 7010429357724455305228) (lf 140200551866527) (lf 140200551866527)) (node (lf 1630363545429098570) (lf 7305793459875714990136) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1008908580172857402)) (node (node (lf 11476967587) (lf 15301640278) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 6272613642368306118676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1040505) (lf 9150404801462079504412)))) (node (node (node (node (lf 548899) (lf 9371900838335818137628) (lf 548899) (lf 548899)) (node (lf 125355869642914) (lf 136354877866086) (lf 125355869642914) (lf 125355869642914)) (node (lf 112713566560397) (lf 7231871355800711905300) (lf 112713566560397) (lf 112713566560397)) (lf 3293455)) (node (node (lf 42334217805837) (lf 125351037042728) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 9371972933313251541088) (lf 1433647) (lf 1433647)) (node (lf 5973401685) (lf 6789122479731647971354) (lf 5973401685) (lf 5973401685)) (lf 3162443)) (node (node (lf 954848892909928580) (lf 9372062976718496792620) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1515577) (lf 738665113061720072) (lf 1515577) (lf 1515577)) (node (lf 15101272225) (lf 8191327236412815376420) (lf 15101272225) (lf 15101272225)) (lf 3416479)) (node (node (lf 88521223348365) (lf 128655343566906) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 6051252709085342334988) (lf 15235342531) (lf 15235342531)) (node (lf 811059) (lf 972886378545872966) (lf 811059) (lf 811059)) (lf 15704342539))) (node (node (node (lf 7158066364012550996100) (lf 9150638988642703196188) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 128649974693960) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101190349) (lf 7453367392674450538516) (lf 15101190349) (lf 15101190349)) (lf 3195173)) (node (node (lf 1187979) (lf 1026940568519524392) (lf 1187979) (lf 1187979)) (node (lf 11215841098488869093392) (lf 5534689829625983565832) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120901705) (lf 6125057710773940551712) (lf 8120901705) (lf 8120901705)) (lf 3359063)) (node (node (lf 3825393685) (lf 17046683700) (lf 3825393685) (lf 3825393685)) (node (lf 2031801) (lf 972852292208689160) (lf 2031801) (lf 2031801)) (node (lf 1876069) (lf 828753598283710502) (lf 1876069) (lf 1876069)) (lf 123154362794024)) (node (node (lf 10805829787) (lf 13690830920) (lf 10805829787) (lf 10805829787)) (node (lf 125908377182341) (lf 7969759128750899150860) (lf 125908377182341) (lf 125908377182341)) (lf 8523800663) (lf 125353386082390))) (node (node (node (lf 11074183301) (lf 123151745187880) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 9371999943915899535436) (lf 1400875) (lf 1400875)) (node (lf 14295916691) (lf 7305631311597431685142) (lf 14295916691) (lf 14295916691)) (lf 3522861)) (node (node (lf 1140957193) (lf 1008900880973856812) (lf 1140957193) (lf 1140957193)) (node (lf 11363446580124630417428) (lf 6051207670890045292552) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610245066907) (lf 7305793446681575456800) (lf 122610245066907) (lf 122610245066907)) (lf 3391845)) (node (node (lf 5973155873) (lf 1144050653250650164) (lf 5973155873) (lf 5973155873)) (node (lf 1417373) (lf 891787500392595464) (lf 1417373) (lf 1417373)) (node (lf 15504007335) (lf 891813885987192880) (lf 15504007335) (lf 15504007335)) (lf 1138740)) (node (node (lf 88521290514576) (lf 136353133035596) (lf 88521290514576) (lf 88521290514576)) (node (lf 1035941177349128326) (lf 7969669061156398088212) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 136905708208312) (lf 1026906483658653724))) (node (node (node (lf 79791760605864921497911300) (lf 1116994970222805032) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695816810634) (lf 1026943867054456918) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 972894631594852500) (lf 7231952421693516349462) (lf 972894631594852500) (lf 972894631594852500)) (lf 3522875)) (node (node (lf 12013707411) (lf 128654404042796) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 6789122469836043321352) (lf 105015777091735) (lf 105015777091735)) (node (lf 140202833862875) (lf 891802890870849572) (lf 140202833862875) (lf 140202833862875)) (lf 3309935)) (node (node (lf 8043492070650799079562) (lf 9150539923744552026166) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019321196298414) (lf 7969660049559096819724) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15772434634) (lf 882806689416904760) (lf 15772434634) (lf 15772434634)) (lf 13691347020)) (node (node (lf 12013854883) (lf 17046683734) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 7305631310497920057364) (lf 120410282221763) (lf 120410282221763)) (lf 3252619) (lf 10469572636)))) (node (node (node (node (lf 1204357) (lf 1144000075715493916) (lf 1204357) (lf 1204357)) (node (lf 125355869642884) (lf 139654620758136) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 747678909386244116) (lf 5302214727) (lf 5302214727)) (lf 3326231)) (node (node (lf 112711552868493) (lf 139646433034280) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 5460866824533992112136) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 6789140494130157486106) (lf 66526426882121) (lf 66526426882121)) (lf 3342667)) (node (node (lf 116558702747780) (lf 12482723892) (lf 116558702747780) (lf 116558702747780)) (node (lf 3825655849) (lf 7010510420318724866056) (lf 3825655849) (lf 3825655849)) (node (lf 7181475939) (lf 7969759143044550311974) (lf 7181475939) (lf 7181475939)) (lf 10470121500)) (node (node (lf 720662262378037388) (lf 1035930175722291258) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 7231844329804901122060) (lf 1613893) (lf 1613893)) (lf 2023635) (lf 16644137080))) (node (node (node (lf 2483101701) (lf 94562832187432) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 1035951066443415624) (lf 26940786663461) (lf 26940786663461)) (node (lf 15101173905) (lf 7453376399873705295892) (lf 15101173905) (lf 15101173905)) (lf 3227943)) (node (node (lf 1695889) (lf 1117015860944044072) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 6124985639985762959368) (lf 1466419) (lf 1466419)) (node (lf 136354476007636) (lf 7969732118148251156512) (lf 136354476007636) (lf 136354476007636)) (lf 3490135)) (node (node (lf 5972959255) (lf 1053954470104891444) (lf 5972959255) (lf 5972959255)) (node (lf 1414164371814629402) (lf 7305739390291907379208) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1603336999258325028) (lf 7969876236634862157862) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 136348770959400)) (node (node (lf 10671579287) (lf 15033172040) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 7231952416195958210572) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 17114800375) (lf 1117012563684425818))) (node (node (node (lf 73735) (lf 12214255656) (lf 73735) (lf 73735)) (node (lf 90068884532267570048622602) (lf 1117009263874195540) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 6272631657866327261206) (lf 1744981) (lf 1744981)) (lf 3309873)) (node (node (lf 3288473609) (lf 100067101294636) (lf 3288473609) (lf 3288473609)) (node (lf 34638441930791) (lf 7010438362724686807048) (lf 34638441930791) (lf 34638441930791)) (node (lf 122060489179290) (lf 8191246169420499304480) (lf 122060489179290) (lf 122060489179290)) (lf 3539301)) (node (node (lf 1269787) (lf 12214403126) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 5534689831825006821388) (lf 69823216705567) (lf 69823216705567)) (node (lf 127008828350631) (lf 972881979022753840) (lf 127008828350631) (lf 127008828350631)) (lf 136348770959412)) (node (node (lf 123156108132496) (lf 123159530176596) (lf 123156108132496) (lf 123156108132496)) (node (lf 48933166948361) (lf 6125012668180596998164) (lf 48933166948361) (lf 48933166948361)) (lf 8523604031) (lf 8412490002516081475612))) (node (node (node (lf 9195012228) (lf 704552) (lf 9195012228) (lf 9195012228)) (node (lf 26941055131685) (lf 1053967664244621398) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 7305766419586253045782) (lf 52232775720983) (lf 52232775720983)) (lf 3350935)) (node (node (lf 14161207443) (lf 9150503889449974857772) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 7969714090555602108424) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202699612367) (lf 7305739405685070168100) (lf 140202699612367) (lf 140202699612367)) (lf 3391859)) (node (node (lf 1286173) (lf 9150593966940080570422) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 6272568601973985820684) (lf 1597507) (lf 1597507)) (node (lf 129207784521898) (lf 891813888671662136) (lf 129207784521898) (lf 129207784521898)) (lf 704523)) (node (node (lf 8338730055520019054755) (lf 136354072559706) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8043708269824413548682) (lf 720657311621971988) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3383707) (lf 119857237147676))))) (node (node (node (node (node (lf 286725) (lf 136349911810076) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 136354475212896) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 7231862348601457147924) (lf 1679437) (lf 1679437)) (lf 3260685)) (node (node (lf 352267) (lf 15704342568) (lf 352267) (lf 352267)) (node (lf 1351106279510458380) (lf 1144050653250650198) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 103367511432038939215151126) (lf 8191237156723686408214) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227975)) (node (node (lf 3557007381) (lf 9150566939844758159404) (lf 3557007381) (lf 3557007381)) (node (lf 135801968320663) (lf 738665108900970504) (lf 135801968320663) (lf 135801968320663)) (node (lf 9371954918371161129118) (lf 7969849213937586257956) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375481)) (node (node (lf 1279039888305635348) (lf 112162668904506) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 6644359235) (lf 6125012663782550487052) (lf 6644359235) (lf 6644359235)) (node (lf 13503516619794991923246) (lf 7969885257028256448574) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 15033171979))) (node (node (node (lf 1597575) (lf 8634085118581622439964) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 1008922871206674504) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449862223) (lf 972858889278455828) (lf 7449862223) (lf 7449862223)) (lf 3293467)) (node (node (lf 7527046280383705464964) (lf 1026937269984591912) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 6272523563778688778248) (lf 7449468967) (lf 7449468967)) (node (lf 6510288981) (lf 765696606430642202) (lf 6510288981) (lf 6510288981)) (lf 3539277)) (node (node (lf 819742003734659206) (lf 704564) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8120639541) (lf 747672312316477448) (lf 8120639541) (lf 8120639541)) (node (lf 15369789603) (lf 91266847473702) (lf 15369789603) (lf 15369789603)) (lf 102263909990440)) (node (node (lf 6375612447) (lf 1116994970223034426) (lf 6375612447) (lf 6375612447)) (node (lf 97926090784102505085681668) (lf 7010501415318493364236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 135255098540210) (lf 126452897726536))) (node (node (node (lf 9463472261) (lf 1116987273641295912) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 1144050653250650184) (lf 31338833174537) (lf 31338833174537)) (node (lf 5839167571) (lf 6789095455934860443670) (lf 5839167571) (lf 5839167571)) (lf 3408169)) (node (node (lf 1433735) (lf 1053968763756265512) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 7305577260705321746440) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 972865486348222496) (lf 52232909840411) (lf 52232909840411)) (lf 3490139)) (node (node (lf 3825475605) (lf 136347495612468) (lf 3825475605) (lf 3825475605)) (node (lf 12550824107) (lf 7231979435594699227144) (lf 12550824107) (lf 12550824107)) (node (lf 125909249589412) (lf 972870983906361386) (lf 125909249589412) (lf 125909249589412)) (lf 94563771711499)) (node (node (lf 14966841503) (lf 17046683720) (lf 14966841503) (lf 14966841503)) (node (lf 98530627489893313900199942) (lf 5903633724897170210836) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16577781943) (lf 1117019160754192486))) (node (node (node (lf 1237127) (lf 1035927976698888232) (lf 1237127) (lf 1237127)) (node (lf 129205167038635) (lf 9371972926716181774420) (lf 129205167038635) (lf 129205167038635)) (node (lf 1531272257522401300) (lf 747680004737122326) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3506485)) (node (node (lf 10805715081) (lf 112161729380396) (lf 10805715081) (lf 10805715081)) (node (lf 65424633159703) (lf 675614718278418440) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701911) (lf 7010510435711887654948) (lf 69825498701911) (lf 69825498701911)) (lf 3359083)) (node (node (lf 85232590957989897410068490) (lf 123157516910646) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309471) (lf 6272559594774731063308) (lf 105015911309471) (lf 105015911309471)) (node (lf 16644882660) (lf 7231979461982978293816) (lf 16644882660) (lf 16644882660)) (lf 102259413696523)) (node (node (lf 3422871587) (lf 139652204838996) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 7969687075554907602964) (lf 1663051) (lf 1663051)) (lf 140204243140798) (lf 1116978477548339228)))) (node (node (node (node (lf 548875) (lf 9150503880653881835548) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 136354743648356) (lf 125905692565667) (lf 125905692565667)) (node (lf 182524098150412) (lf 6272640663966070390804) (lf 182524098150412) (lf 182524098150412)) (lf 3211535)) (node (node (lf 1400971) (lf 116553870278696) (lf 1400971) (lf 1400971)) (node (lf 11611234445) (lf 8486529217773582450784) (lf 11611234445) (lf 11611234445)) (node (lf 53332287348821) (lf 972859990266806294) (lf 53332287348821) (lf 53332287348821)) (lf 3408201)) (node (node (lf 117108525670547) (lf 9150611975841031946284) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 7305649318299359805448) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321433) (lf 7969885242734605287460) (lf 15101321433) (lf 15101321433)) (lf 3539321)) (node (node (lf 10805813403) (lf 123157785346106) (lf 10805813403) (lf 10805813403)) (node (lf 15235326147) (lf 7305604284502109274124) (lf 15235326147) (lf 15235326147)) (node (lf 974931) (lf 8191327254005001420868) (lf 974931) (lf 974931)) (lf 15436144742))) (node (node (node (lf 1335443) (lf 9150611967044938924060) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 1117009263874179144) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 7305739396888977145876) (lf 13893198023) (lf 13893198023)) (lf 3490077)) (node (node (lf 647185) (lf 126450683002920) (lf 647185) (lf 647185)) (node (lf 12819226791) (lf 7305541231908302716936) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 7453313352777456877594) (lf 66526963769417) (lf 66526963769417)) (lf 3473749)) (node (node (lf 819742003734659206) (lf 15435874356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16644513974) (lf 882780298319101960) (lf 16644513974) (lf 16644513974)) (node (lf 15772442819) (lf 7453313359374526644262) (lf 15772442819) (lf 15772442819)) (lf 1138728)) (node (node (lf 4228112407) (lf 9371972912422530613306) (lf 4228112407) (lf 4228112407)) (node (lf 125908377247941) (lf 6789149493632830849036) (lf 125908377247941) (lf 125908377247941)) (lf 8121147479) (lf 116554004594699))) (node (node (node (lf 10000375941) (lf 116553870114856) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061833) (lf 8486529206778466173004) (lf 31339370061833) (lf 31339370061833)) (node (lf 5839151123) (lf 720658406972850198) (lf 5839151123) (lf 5839151123)) (lf 3309867)) (node (node (lf 1695919) (lf 11543150636) (lf 1695919) (lf 1695919)) (node (lf 837769598262853778) (lf 666607519023661064) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1558295504352788506) (lf 7453313356075991760928) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3342687)) (node (node (lf 5973155861) (lf 1117018059967332404) (lf 5973155861) (lf 5973155861)) (node (lf 855786745484361882) (lf 8191237149027105013768) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13208400242012121219110) (lf 891806192090267690) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 1144008871808172043)) (node (node (lf 10625756950164884652048) (lf 125358016593996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1035941177349128326) (lf 7010438369321756573716) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712130777) (lf 10469310492))) (node (node (node (lf 4899020805) (lf 102260353220648) (lf 4899020805) (lf 4899020805)) (node (lf 129205167022243) (lf 9372062998708729348180) (lf 129205167022243) (lf 129205167022243)) (node (lf 119311307415701) (lf 7969759134248457289750) (lf 119311307415701) (lf 119311307415701)) (lf 3359035)) (node (node (lf 1812127763) (lf 123156845821996) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 6051252706886319079432) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364418591) (lf 7305676355290286866468) (lf 69825364418591) (lf 69825364418591)) (lf 3539307)) (node (node (lf 120409073901723) (lf 136351656640566) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551833775) (lf 7231790286609372577804) (lf 140200551833775) (lf 140200551833775)) (node (lf 1630363545429098538) (lf 7453367412465659838520) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1116994971498381370)) (node (node (lf 12013838499) (lf 15435874390) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 720657307461222420) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1040481) (lf 102265050841116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026906483659030556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 139653412798566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13758931085) (lf 7305658332095684329492) (lf 13758931085) (lf 13758931085)) (lf 3326223)) (node (node (lf 80999653353768227677749252) (lf 126450682888232) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 8634112177562782056544) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348809) (lf 7231844337501482516506) (lf 53332287348809) (lf 53332287348809)) (lf 3195211)) (node (node (lf 116558702747794) (lf 12214255668) (lf 116558702747794) (lf 116558702747794)) (node (lf 31339772813353) (lf 6272640657369000624136) (lf 31339772813353) (lf 31339772813353)) (node (lf 123709958062240) (lf 972867686848200740) (lf 123709958062240) (lf 123709958062240)) (lf 3383707)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (node (lf 14161633475) (lf 6125039685380314759180) (lf 14161633475) (lf 14161633475)) (lf 679987) (lf 15704612970))) (node (node (node (lf 1089541) (lf 9371999917527620468764) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 136347495612488) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695949) (lf 7969876226739257507860) (lf 1695949) (lf 1695949)) (lf 3309861)) (node (node (lf 1187975) (lf 1117012562409111592) (lf 1187975) (lf 1187975)) (node (lf 11215841098488869093392) (lf 5682263782215928414216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136904298930389) (lf 738678303040503840) (lf 136904298930389) (lf 136904298930389)) (lf 3408215)) (node (node (lf 5972877333) (lf 119852807815220) (lf 5972877333) (lf 5972877333)) (node (lf 1531963) (lf 74774173057032) (lf 1531963) (lf 1531963)) (node (lf 195719848542276) (lf 7305766428382346068006) (lf 195719848542276) (lf 195719848542276)) (lf 125351036780555)) (node (node (lf 10805829783) (lf 14227767368) (lf 10805829783) (lf 10805829783)) (node (lf 1026937276964839618) (lf 828739301008605196) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 7986798679) (lf 126452897726550))) (node (node (node (lf 13221666949) (lf 126450682724392) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 1008922871206690900) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 7969714098252183502870) (lf 14698569923) (lf 14698569923)) (lf 3178801)) (node (node (lf 2214731789) (lf 1053936877918650412) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 6124994647185017716744) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245001371) (lf 7969876233336327274528) (lf 122610245001371) (lf 122610245001371)) (lf 3424613)) (node (node (lf 5973155849) (lf 102266795671606) (lf 5973155849) (lf 5973155849)) (node (lf 12483657884) (lf 7969903241739952013320) (lf 12483657884) (lf 12483657884)) (node (lf 16577781959) (lf 909828284765110320) (lf 16577781959) (lf 16577781959)) (lf 9060401204)) (node (node (lf 1008894837821505680) (lf 139651667968076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964805) (lf 8191029990041315360788) (lf 48933166964805) (lf 48933166964805)) (lf 2089087) (lf 1116978477548240924))) (node (node (node (lf 79174032212100) (lf 589864) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913990596238000266) (lf 1053965465221333078) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 117112082825364) (lf 7305739397988488773654) (lf 117112082825364) (lf 117112082825364)) (lf 3211583)) (node (node (lf 14161191059) (lf 136350985551916) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 7010483398720960593928) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 972867685371478052) (lf 123710025195679) (lf 123710025195679)) (lf 3342703)) (node (node (lf 8043618172539944263818) (lf 1008906378532274230) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1144019321196298398) (lf 8191020978444014092300) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 15772434602) (lf 7453376419664914595896) (lf 15772434602) (lf 15772434602)) (lf 14227767307)) (node (node (lf 15235080355) (lf 123159932829786) (lf 15235080355) (lf 15235080355)) (node (lf 129206375243971) (lf 7453205263087864905748) (lf 129206375243971) (lf 129206375243971)) (lf 3318163) (lf 112160655638556)))) (node (node (node (node (lf 1335429) (lf 9150566931048665137180) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1035940071326974024) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 7231889370199221420052) (lf 6375989323) (lf 6375989323)) (lf 3408153)) (node (node (lf 112710479093893) (lf 954875276826345512) (lf 112710479093893) (lf 112710479093893)) (node (lf 3154468903) (lf 5682227753418909384712) (lf 3154468903) (lf 3154468903)) (node (lf 5973401673) (lf 6272640667264605274138) (lf 5973401673) (lf 5973401673)) (lf 3391821)) (node (node (lf 5838725143) (lf 102259413696564) (lf 5838725143) (lf 5838725143)) (node (lf 66524279136297) (lf 7231871349203642138632) (lf 66524279136297) (lf 66524279136297)) (node (lf 7181492323) (lf 828753594659766310) (lf 7181492323) (lf 7181492323)) (lf 981870486713761803)) (node (node (lf 1302559) (lf 1116994970222919738) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 7305631306099873546252) (lf 46734412161093) (lf 46734412161093)) (lf 2023603) (lf 17046683659))) (node (node (node (lf 4630585349) (lf 94563771711528) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174565) (lf 1117015860944044104) (lf 31338833174565) (lf 31338833174565)) (node (lf 1679505) (lf 7969885233938512265236) (lf 1679505) (lf 1679505)) (lf 3260711)) (node (node (lf 1302667) (lf 1035953265466703912) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 666607514862911496) (lf 3691421747) (lf 3691421747)) (node (lf 16644776148) (lf 747685502295261216) (lf 16644776148) (lf 16644776148)) (lf 3359067)) (node (node (lf 3825393673) (lf 1035944469373550644) (lf 3825393673) (lf 3825393673)) (node (lf 1414162721943142426) (lf 7453313342881852227592) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 195719848296484) (lf 7969885243834116915238) (lf 195719848296484) (lf 195719848296484)) (lf 837764092583575563)) (node (node (lf 12819095707) (lf 15301640264) (lf 12819095707) (lf 12819095707)) (node (lf 1026937276964839556) (lf 7305739392490930634764) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16712130791) (lf 1026943869403299936))) (node (node (node (lf 188423) (lf 100060390408232) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 8486511196778003169364) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1531272257522516036) (lf 738672805482364950) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3375413)) (node (node (lf 3288604689) (lf 9150404810258172526636) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930775) (lf 7231799291609604079624) (lf 34638441930775) (lf 34638441930775)) (node (lf 120410617757850) (lf 972865487824945184) (lf 120410617757850) (lf 120410617757850)) (lf 3359079)) (node (node (lf 50031738724379) (lf 112162400469046) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732412989545260630046) (lf 5682263784414951669772) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1108012517094375590) (lf 891820483057057840) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 12214255627)) (node (node (lf 123156108116112) (lf 125358553464916) (lf 123156108116112) (lf 123156108116112)) (node (lf 1477229061188665412) (lf 693635709696950292) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 69826438225983) (lf 10469408796))) (node (node (node (lf 9664798854) (lf 14630469672) (lf 9664798854) (lf 9664798854)) (node (lf 26941055131661) (lf 1117018059967332438) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 7969849206241004863510) (lf 48934106488855) (lf 48934106488855)) (lf 3547567)) (node (node (lf 12013756563) (lf 9150539918246993887276) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 8191075019440519381000) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202699612319) (lf 7453313358275015016484) (lf 140202699612319) (lf 140202699612319)) (lf 3424627)) (node (node (lf 18143888236565) (lf 9150611981338590085174) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 675616913140924428) (lf 4765294659) (lf 4765294659)) (node (lf 69826438324327) (lf 8191327247407931654200) (lf 69826438324327) (lf 69826438324327)) (lf 1138774)) (node (node (lf 1351717) (lf 139652607492186) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 6125057704176870785044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3178761) (lf 123155772080156))))) (node (node (node (node (node (lf 548869) (lf 139648446742556) (lf 548869) (lf 548869)) (node (lf 29140078338053) (lf 139653010145376) (lf 29140078338053) (lf 29140078338053)) (node (lf 42336231399437) (lf 7305649324896429572116) (lf 42336231399437) (lf 42336231399437)) (lf 3293453)) (node (node (lf 614411) (lf 16643981352) (lf 614411) (lf 614411)) (node (lf 1351104630041640972) (lf 8412724223781565628506) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 103367511405016791359471638) (lf 7969885235038023893014) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260743)) (node (node (lf 5704491029) (lf 8412724198492798189612) (lf 5704491029) (lf 5704491029)) (node (lf 7010591510958326464662) (lf 6789140484234552836104) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1144037465621381278) (lf 7305793448880598712356) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3408249)) (node (node (lf 1279039888305635340) (lf 116560715481146) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 6272586616372495335436) (lf 13356277955) (lf 13356277955)) (node (lf 13503584176538181550126) (lf 8191246185913173721150) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 15033524320))) (node (node (node (lf 1204363) (lf 9371954881531346681884) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1026937269984591944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695947) (lf 81371242823700) (lf 1695947) (lf 1695947)) (lf 3375389)) (node (node (lf 7527046286980976582794) (lf 1117009263874179112) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 630578717843881992) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 7010591495007622332442) (lf 66526426865737) (lf 66526426865737)) (lf 3375445)) (node (node (lf 86871553228934) (lf 14630469684) (lf 86871553228934) (lf 86871553228934)) (node (lf 8120639529) (lf 765686706665242632) (lf 8120639529) (lf 8120639529)) (node (lf 15772475619) (lf 7010591501604692099110) (lf 15772475619) (lf 15772475619)) (lf 327687)) (node (node (lf 2080595991) (lf 8486529196882861523002) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 7305649320498383061004) (lf 117111747289283) (lf 117111747289283)) (lf 2023543) (lf 136348502523976))) (node (node (node (lf 10000343173) (lf 1144008871808172072) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061861) (lf 8486457149184428113996) (lf 31339370061861) (lf 31339370061861)) (node (lf 6107603027) (lf 7969687076654419230742) (lf 6107603027) (lf 6107603027)) (lf 3457321)) (node (node (lf 1695879) (lf 1117019159478976552) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 7453151213295266594824) (lf 12282388627) (lf 12282388627)) (node (lf 1558297154224275530) (lf 7010591498306157215776) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3539291)) (node (node (lf 5972959253) (lf 139646433148980) (lf 5972959253) (lf 5972959253)) (node (lf 12550824091) (lf 7305766411889671651336) (lf 12550824091) (lf 12550824091)) (node (lf 1892455) (lf 7305739408983605051434) (lf 1892455) (lf 1892455)) (lf 981879282806915083)) (node (node (lf 1318945) (lf 116561923440716) (lf 1318945) (lf 1318945)) (node (lf 98531217785703672605851654) (lf 6124994653782087483412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1144050661371723958) (lf 1117021359777448042))) (node (node (node (lf 1368199) (lf 1053942375476805672) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 9150621005030519259220) (lf 102816082649251) (lf 102816082649251)) (node (lf 119311307530437) (lf 6789149499130388987926) (lf 119311307530437) (lf 119311307530437)) (lf 3522869)) (node (node (lf 1187977) (lf 116559775957036) (lf 1187977) (lf 1187977)) (node (lf 93696104730989123407855654) (lf 5903651732698609958920) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909938767) (lf 7305658340891777351716) (lf 52232909938767) (lf 52232909938767)) (lf 3391851)) (node (node (lf 120407194837147) (lf 125356540198966) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551866551) (lf 666609713886167052) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925227) (lf 7305766438277950718008) (lf 1925227) (lf 1925227)) (lf 102260353220619)) (node (node (lf 6644097059) (lf 14630469718) (lf 6644097059) (lf 6644097059)) (node (lf 58829979623499) (lf 6051252713483388846100) (lf 58829979623499) (lf 58829979623499)) (lf 17114579134) (lf 1144000075715215388)))) (node (node (node (node (lf 286739) (lf 8486457122796149047324) (lf 286739) (lf 286739)) (node (lf 125905692565637) (lf 139653278580836) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980293) (lf 747678905225494548) (lf 13758980293) (lf 13758980293)) (lf 3244303)) (node (node (lf 1663115) (lf 119852807815208) (lf 1663115) (lf 1663115)) (node (lf 11611185293) (lf 8634103170363527299168) (lf 11611185293) (lf 11611185293)) (node (lf 48934106603593) (lf 6051252716781923729434) (lf 48934106603593) (lf 48934106603593)) (lf 3457353)) (node (node (lf 117108525670533) (lf 9371972904725949218860) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 7969732104954111623176) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025179297) (lf 8191246171619522560036) (lf 123710025179297) (lf 123710025179297)) (lf 3187075)) (node (node (lf 10537361557) (lf 125356808634426) (lf 10537361557) (lf 10537361557)) (node (lf 13624729795) (lf 7453178237092054122508) (lf 13624729795) (lf 13624729795)) (node (lf 974899) (lf 972885279034245188) (lf 974899) (lf 974899)) (lf 15435874315))) (node (node (node (lf 1597587) (lf 9371972895929856196636) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 1144030862041055304) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 7969822183543728963604) (lf 14966972619) (lf 14966972619)) (lf 3522845)) (node (node (lf 647199) (lf 128649974693928) (lf 647199) (lf 647199)) (node (lf 104465350082726) (lf 7969624018563054534664) (lf 104465350082726) (lf 104465350082726)) (node (lf 6510288969) (lf 7969822186842263846938) (lf 6510288969) (lf 6510288969)) (lf 3490133)) (node (node (lf 2214780949) (lf 15704342580) (lf 2214780949) (lf 2214780949)) (node (lf 16644513974) (lf 891787497708060680) (lf 16644513974) (lf 16644513974)) (node (lf 15772442787) (lf 7969822193439333613606) (lf 15772442787) (lf 15772442787)) (lf 9060286504)) (node (node (lf 6375596055) (lf 9150639005135377612858) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289221) (lf 6789167508031340363788) (lf 117111747289221) (lf 117111747289221)) (lf 8121147447) (lf 119855827861590))) (node (node (node (lf 11074117765) (lf 5771788328) (lf 11074117765) (lf 11074117765)) (node (lf 10920724715757726105608) (lf 8634103159368411021388) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14698586323) (lf 6789122477532624715798) (lf 14698586323) (lf 14698586323)) (lf 3326251)) (node (node (lf 7600842271574581133446) (lf 94563771777068) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387139475112869924) (lf 5682272789415183171592) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 12765570287405265141786) (lf 7969822190140798730272) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3514795)) (node (node (lf 3825475593) (lf 1144039658134208564) (lf 3825475593) (lf 3825475593)) (node (lf 1532077) (lf 882780301137838088) (lf 1532077) (lf 1532077)) (node (lf 13208400238163494748198) (lf 855785088431358000) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1105972)) (node (node (lf 123705863954589) (lf 126457528238156) (lf 123705863954589) (lf 123705863954589)) (node (lf 126457193447558) (lf 7305586274501646270484) (lf 126457193447558) (lf 126457193447558)) (lf 16712130745) (lf 954848888546983964))) (node (node (node (lf 4899086345) (lf 981886979388424232) (lf 4899086345) (lf 4899086345)) (node (lf 6862972516324592599178) (lf 1026940568519524438) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118761551708356) (lf 972859988790083606) (lf 118761551708356) (lf 118761551708356)) (lf 3391803)) (node (node (lf 10134659219) (lf 125355869110316) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 6125039683181291503624) (lf 101717107957927) (lf 101717107957927)) (node (lf 105785658228184424664121374) (lf 7969759141945038684196) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260783)) (node (node (lf 120409073868947) (lf 139650191573046) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551833759) (lf 7305577262904345001996) (lf 140200551833759) (lf 140200551833759)) (node (lf 1630361895557480490) (lf 7969876246530466807864) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1105992)) (node (node (lf 15235063971) (lf 15704342614) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 6789122476433113088020) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 991329) (lf 837755298369716252)))) (node (node (node (node (lf 1106053) (lf 1053928081825906716) (lf 1106053) (lf 1106053)) (node (lf 125355399856260) (lf 136355146301546) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713499443340) (lf 7453232284685629177876) (lf 112713499443340) (lf 112713499443340)) (lf 3227927)) (node (node (lf 81000833945388945089052676) (lf 128649974579240) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 9372063007504822370404) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 7305631313796454940698) (lf 66526963769431) (lf 66526963769431)) (lf 3260747)) (node (node (lf 116558232961156) (lf 1008906378532012084) (lf 116558232961156) (lf 116558232961156)) (node (lf 3825655861) (lf 747672308155727880) (lf 3825655861) (lf 3825655861)) (node (lf 1859683) (lf 765703199339659302) (lf 1859683) (lf 1859683)) (lf 9060401163)) (node (node (lf 10805813389) (lf 139650460008506) (lf 10805813389) (lf 10805813389)) (node (lf 15235375299) (lf 6272613637970259607564) (lf 15235375299) (lf 15235375299)) (lf 1666396739890462770) (lf 16644104312))) (node (node (node (lf 872488965) (lf 9372062967922403770396) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 1053962166686400584) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1843407) (lf 8191237155624174780436) (lf 1843407) (lf 1843407)) (lf 3162407)) (node (node (lf 1302673) (lf 1026943867054456872) (lf 1302673) (lf 1302673)) (node (lf 1369121227842879504) (lf 5903624711100845686792) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 136354476007636) (lf 6789140497428692369440) (lf 136354476007636) (lf 136354476007636)) (lf 3424599)) (node (node (lf 2214780937) (lf 126450682888244) (lf 2214780937) (lf 2214780937)) (node (lf 34638576050203) (lf 7010591485112017682440) (lf 34638576050203) (lf 34638576050203)) (node (lf 195719848542244) (lf 7969849215037097885734) (lf 195719848542244) (lf 195719848542244)) (lf 126452897726504)) (node (node (lf 12819112095) (lf 704584) (lf 12819112095) (lf 12819112095)) (node (lf 954875284410613892) (lf 972854491231944716) (lf 954875284410613892) (lf 954875284410613892)) (lf 7986798647) (lf 136348502523990))) (node (node (node (lf 13221798021) (lf 136347495333928) (lf 13221798021) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1026937269984608340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569875) (lf 8191075027137100775446) (lf 14698569875) (lf 14698569875)) (lf 3211569)) (node (node (lf 3288473613) (lf 1116987273641361452) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112755220) (lf 675614714117668872) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122060489244874) (lf 8191237162221244547104) (lf 122060489244874) (lf 122060489244874)) (lf 3457381)) (node (node (lf 10330573028833030750228) (lf 8264979114614571089974) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 1564735) (lf 8191327221019652587528) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 972878680487821360) (lf 16577781927) (lf 16577781927)) (lf 119852807651339)) (node (node (lf 123156108132508) (lf 14227783764) (lf 123156108132508) (lf 123156108132508)) (node (lf 40136939708425) (lf 675621315348185108) (lf 40136939708425) (lf 40136939708425)) (lf 8523735135) (lf 774704901304713244))) (node (node (node (lf 79174032212100) (lf 13690830888) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 1117015860944044118) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 118761551593620) (lf 7969822184643240591382) (lf 118761551593620) (lf 118761551593620)) (lf 3277119)) (node (node (lf 10403111059) (lf 139649520484396) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669479) (lf 7231844327605877866504) (lf 135802102669479) (lf 135802102669479)) (node (lf 140202833862863) (lf 7010591500505180471332) (lf 140202833862863) (lf 140202833862863)) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 1035927976699150390) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1144019321196232862) (lf 666609718046916620) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15772237994) (lf 7969885253729721565240) (lf 15772237994) (lf 15772237994)) (lf 14228217940)) (node (node (lf 12013887651) (lf 125358956118106) (lf 12013887651) (lf 12013887651)) (node (lf 129207314784459) (lf 7969714097152671875092) (lf 129207314784459) (lf 129207314784459)) (lf 3326211) (lf 116558702215196)))) (node (node (node (node (lf 1597573) (lf 9371927859933582409756) (lf 1597573) (lf 1597573)) (node (lf 56628540153895) (lf 1117004865827602504) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731147) (lf 828743699055116308) (lf 7449731147) (lf 7449731147)) (lf 3424537)) (node (node (lf 112711552835717) (lf 1026932871938015272) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 5903588682303826657288) (lf 4228243499) (lf 4228243499)) (node (lf 8120901719) (lf 6789149501329412243482) (lf 8120901719) (lf 8120901719)) (lf 3440973)) (node (node (lf 5838921751) (lf 589876) (lf 5838921751) (lf 5838921751)) (node (lf 8120639543) (lf 7305658325498614562824) (lf 8120639543) (lf 8120639543)) (node (lf 15504023779) (lf 891803990382477350) (lf 15504023779) (lf 15504023779)) (lf 1116978478823964700)) (node (node (lf 2214846491) (lf 981886979388653626) (lf 2214846491) (lf 2214846491)) (node (lf 55530505183301) (lf 7969714092754625363980) (lf 55530505183301) (lf 55530505183301)) (lf 1859795) (lf 9060401224))) (node (node (node (lf 2483134469) (lf 981879282806915112) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 1144039658134208584) (lf 22542605918217) (lf 22542605918217)) (node (lf 1843345) (lf 8191246162823429537812) (lf 1843345) (lf 1843345)) (lf 3309863)) (node (node (lf 1433739) (lf 1053967664244621352) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 6789068426640514777096) (lf 3959857203) (lf 3959857203)) (node (lf 16644833497) (lf 6789149504627947126816) (lf 16644833497) (lf 16644833497)) (lf 3391835)) (node (node (lf 5972877321) (lf 1053958868151468084) (lf 5972877321) (lf 5972877321)) (node (lf 12819325107) (lf 7969822176946659196936) (lf 12819325107) (lf 12819325107)) (node (lf 15369789637) (lf 8191327237512327004198) (lf 15369789637) (lf 15369789637)) (lf 11543085067)) (node (node (lf 14966579355) (lf 15435874376) (lf 14966579355) (lf 14966579355)) (node (lf 56630151028807) (lf 7969822179145682452492) (lf 56630151028807) (lf 56630151028807)) (lf 16712130743) (lf 1035951068658057312))) (node (node (node (lf 319495) (lf 100061329932328) (lf 319495) (lf 319495)) (node (lf 96218878664867) (lf 9150593983432754987092) (lf 96218878664867) (lf 96218878664867)) (node (lf 1531272257522515988) (lf 6789140491931134230550) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3391797)) (node (node (lf 9731940489) (lf 102266124582956) (lf 9731940489) (lf 9731940489)) (node (lf 31339772698647) (lf 7305586267904576503816) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 6272640672762163413028) (lf 1826911) (lf 1826911)) (lf 3408231)) (node (node (lf 85231410240267290920763402) (lf 116560447045686) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732696719070564040734) (lf 5903624713299868942348) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1892581) (lf 972885277557686320) (lf 1892581) (lf 1892581)) (lf 1035927978913873974)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (node (lf 12101460469257547055112) (lf 6789095454835348815892) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 140204310257855) (lf 85766739230748))) (node (node (node (lf 9664798852) (lf 15033172008) (lf 9664798852) (lf 9664798852)) (node (lf 24741897609229) (lf 1144039658134208598) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641372183) (lf 8191210135125922136086) (lf 52232641372183) (lf 52232641372183)) (lf 3342661)) (node (node (lf 14161240211) (lf 9371900847131911159852) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 720650714552205320) (lf 105015642742935) (lf 105015642742935)) (node (lf 1144037465621479630) (lf 7969822192339821985828) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3506547)) (node (node (lf 18143888236557) (lf 9150620988537844842550) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 6789077436038792790028) (lf 5033730115) (lf 5033730115)) (node (lf 61030076833871) (lf 972878681964478520) (lf 61030076833871) (lf 61030076833871)) (lf 14630469643)) (node (node (lf 29140078338083) (lf 125359358771296) (lf 29140078338083) (lf 29140078338083)) (node (lf 8634058124478226456714) (lf 738671705970737172) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3227913) (lf 125354795368476))))) (node (node (node (node (node (lf 155659) (lf 1116978477548503068) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (node (lf 182524098199620) (lf 7969732111551181389844) (lf 182524098199620) (lf 182524098199620)) (lf 3326221)) (node (node (lf 1155211) (lf 17046683688) (lf 1155211) (lf 1155211)) (node (lf 11611234469) (lf 9150593986731289870426) (lf 11611234469) (lf 11611234469)) (node (lf 103367511432038939215052822) (lf 8191246163922941165590) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3293511)) (node (node (lf 5704687637) (lf 9150593961442522431532) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 7010501413119470108680) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1144036915530023070) (lf 7969876235535350530084) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3449251)) (node (node (lf 1279038238836817932) (lf 12482953274) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 6789095450437302304780) (lf 13624713411) (lf 13624713411)) (node (lf 110621361574202983892762670) (lf 8191327250706466537534) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 15301640203))) (node (node (node (lf 1335435) (lf 8486529180390187106332) (lf 1335435) (lf 1335435)) (node (lf 100617059360931) (lf 1035944469373550664) (lf 100617059360931) (lf 100617059360931)) (node (lf 1695943) (lf 7010591491709087449108) (lf 1695943) (lf 1695943)) (lf 3440925)) (node (node (lf 7527046286980775231620) (lf 123151745466408) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 6789032397843495747592) (lf 11745452199) (lf 11745452199)) (node (lf 5973385289) (lf 7231952423892539605018) (lf 5973385289) (lf 5973385289)) (lf 3391829)) (node (node (lf 100065692762246) (lf 15033172020) (lf 100065692762246) (lf 100065692762246)) (node (lf 1515702) (lf 6789167505832317108232) (lf 1515702) (lf 1515702)) (node (lf 15504007363) (lf 7231952430489609371686) (lf 15504007363) (lf 15504007363)) (lf 1105960)) (node (node (lf 4228112411) (lf 8634103149472806371386) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 7969732107153134878732) (lf 125907840311491) (lf 125907840311491)) (lf 8523817079) (lf 136348770959432))) (node (node (node (lf 11074084997) (lf 100059182432296) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 9371900864724097204300) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107619411) (lf 6051252714582900473878) (lf 6107619411) (lf 6107619411)) (lf 3195179)) (node (node (lf 1433759) (lf 1117021358502264872) (lf 1433759) (lf 1433759)) (node (lf 12550824099) (lf 7969660047360073564168) (lf 12550824099) (lf 12550824099)) (node (lf 1558297154224275482) (lf 7231952427191074488352) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277151)) (node (node (lf 3825377289) (lf 1026943867054456884) (lf 3825377289) (lf 3825377289)) (node (lf 12550758555) (lf 7969849198544423469064) (lf 12550758555) (lf 12550758555)) (node (lf 61029808136231) (lf 7969849217236121141290) (lf 61029808136231) (lf 61029808136231)) (lf 1053936879865249836)) (node (node (lf 6509830173) (lf 13690912844) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 6272568606372032331796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 2039929) (lf 774704900767809564))) (node (node (node (lf 1630343) (lf 1116992771199516712) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 9150639019429028773972) (lf 129204361715875) (lf 129204361715875)) (node (lf 119311307530389) (lf 7969741119849947774998) (lf 119311307530389) (lf 119311307530389)) (lf 3359031)) (node (node (lf 1319057) (lf 11543429164) (lf 1319057) (lf 1319057)) (node (lf 93696104730989123407855638) (lf 6789095448238279049224) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 69825364451415) (lf 7969741127546529169444) (lf 69825364451415) (lf 69825364451415)) (lf 3441003)) (node (node (lf 120407060603027) (lf 126456051843126) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551866543) (lf 6789068428839538032652) (lf 140200551866543) (lf 140200551866543)) (node (lf 61030076604459) (lf 7969849224932702535736) (lf 61030076604459) (lf 61030076604459)) (lf 981886979388424203)) (node (node (lf 11208532131) (lf 15033172054) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 6125039689778361270292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 140204243140798) (lf 100066027552796)))) (node (node (node (node (lf 548883) (lf 9150539909450900865052) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 128658296356966) (lf 94569074278532) (lf 94569074278532)) (node (lf 13758980237) (lf 6789149498030877360148) (lf 13758980237) (lf 13758980237)) (lf 3260687)) (node (node (lf 1155085) (lf 123151745351720) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 9150612004428334268512) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526426882133) (lf 6125039693076896153626) (lf 66526426882133) (lf 66526426882133)) (lf 3490121)) (node (node (lf 85771907383428) (lf 9150638997438796218412) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 8191093033839028895752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321377) (lf 891802893555384356) (lf 15101321377) (lf 15101321377)) (lf 3219847)) (node (node (lf 10537361549) (lf 126456320278586) (lf 10537361549) (lf 10537361549)) (node (lf 14161600707) (lf 7969687071156861091852) (lf 14161600707) (lf 14161600707)) (node (lf 811091) (lf 8191327255104513048646) (lf 811091) (lf 811091)) (lf 15436177510))) (node (node (node (lf 1597603) (lf 8634112140179386712092) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 123151745466440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972615) (lf 7231979442191768993812) (lf 14966972615) (lf 14966972615)) (lf 3277089)) (node (node (lf 81605370723245044590002182) (lf 136347495612456) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055115281) (lf 630578722004631560) (lf 26941055115281) (lf 26941055115281)) (node (lf 8120967257) (lf 7969885237237047148570) (lf 8120967257) (lf 8120967257)) (lf 3539285)) (node (node (lf 1543675913) (lf 16643981364) (lf 1543675913) (lf 1543675913)) (node (lf 16644513974) (lf 909801896485978120) (lf 16644513974) (lf 16644513974)) (node (lf 8634112179769926238370) (lf 8191183122324250886182) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9060401192)) (node (node (lf 6375858207) (lf 9372062984415078187066) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311429) (lf 7453250294686092181516) (lf 125907840311429) (lf 125907840311429)) (lf 8523800679) (lf 123154362794070))) (node (node (node (lf 13221601413) (lf 119852807651368) (lf 13221601413) (lf 13221601413)) (node (lf 10920724719606218129416) (lf 9371972922318135263308) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14295916739) (lf 7010483406417541988374) (lf 14295916739) (lf 14295916739)) (lf 3457325)) (node (node (lf 1187857) (lf 981879282806980652) (lf 1187857) (lf 1187857)) (node (lf 1387139475112869908) (lf 5903633718300100444168) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610245066955) (lf 8191183119025716002848) (lf 122610245066955) (lf 122610245066955)) (lf 3375461)) (node (node (lf 5972959241) (lf 1053968763756265524) (lf 5972959241) (lf 5972959241)) (node (lf 1532061) (lf 7969885227341442498568) (lf 1532061) (lf 1532061)) (node (lf 15504007367) (lf 882806686598234160) (lf 15504007367) (lf 15504007367)) (lf 425995)) (node (node (lf 123705863938193) (lf 128656551526476) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457663250566) (lf 7453160227091591118868) (lf 126457663250566) (lf 126457663250566)) (lf 16711884985) (lf 1008892084880736284))) (node (node (node (lf 4899282953) (lf 1053944574500093992) (lf 4899282953) (lf 4899282953)) (node (lf 8633859947400709554314) (lf 1117012562409111638) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 118761551708308) (lf 7010591492808599076886) (lf 118761551708308) (lf 118761551708308)) (lf 3506491)) (node (node (lf 10403094675) (lf 126455380754476) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091751) (lf 720650710391455752) (lf 105015777091751) (lf 105015777091751)) (node (lf 123710025195727) (lf 828752495148138532) (lf 123710025195727) (lf 123710025195727)) (lf 3285391)) (node (node (lf 6862900449933387776138) (lf 1116992771199664182) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 860289795624386718) (lf 7453151215494289850380) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 129207851638955) (lf 8191237175415384080440) (lf 129207851638955) (lf 129207851638955)) (lf 589835)) (node (node (lf 11476983971) (lf 16643981398) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 7231844334202947633172) (lf 120410416455883) (lf 120410416455883)) (lf 3187075) (lf 8486340029205837201436)))) (node (node (node (node (lf 1138821) (lf 1116978477548617756) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 139653681234026) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 7969741118750436147220) (lf 1695823) (lf 1695823)) (lf 3277079)) (node (node (lf 81000834017446539126980612) (lf 136347495497768) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 9372063008604333998182) (lf 4228259887) (lf 4228259887)) (node (lf 6510288983) (lf 7969714100451206758426) (lf 6510288983) (lf 6510288983)) (lf 3293515)) (node (node (lf 954848892909928580) (lf 1116992771199516724) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524279136309) (lf 6789149491433807593480) (lf 66524279136309) (lf 66524279136309)) (node (lf 6913040483) (lf 6789167522324991524902) (lf 6913040483) (lf 6913040483)) (lf 10469212171)) (node (node (lf 10537312397) (lf 981886979388538938) (lf 10537312397) (lf 10537312397)) (node (lf 8338874188302428700867) (lf 6789122472035066576908) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2023651) (lf 16643981323))) (node (node (node (lf 1409359877) (lf 11543085096) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1117012562409111624) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1843405) (lf 882786898207604756) (lf 1843405) (lf 1843405)) (lf 3211559)) (node (node (lf 1433745) (lf 1035951066443415592) (lf 1433745) (lf 1433745)) (node (lf 1369121227842846736) (lf 6051198663690790535176) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 15034163412) (lf 7305649331493499338784) (lf 15034163412) (lf 15034163412)) (lf 3473751)) (node (node (lf 3825475607) (lf 136347495497780) (lf 3825475607) (lf 3825475607)) (node (lf 1414164371814629418) (lf 7231952413996934955016) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603336999258325028) (lf 7305793449980110340134) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 128652189450280)) (node (node (lf 14966595743) (lf 14630469704) (lf 14966595743) (lf 14966595743)) (node (lf 1026932878448541828) (lf 7010591487311040937996) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 7986667575) (lf 136348770959446))) (node (node (node (lf 1105927) (lf 139646432870440) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 1053958868151484500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981901281160872082) (lf 6125057705276382412822) (lf 981901281160872082) (lf 981901281160872082)) (lf 3260721)) (node (node (lf 2214731785) (lf 1144008871808237612) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 6789077433839769534472) (lf 1499191) (lf 1499191)) (node (lf 122060489244826) (lf 7969885240535582031904) (lf 122060489244826) (lf 122060489244826)) (lf 3506533)) (node (node (lf 10330573028833030733832) (lf 9150422830154240180278) (lf 10330573028833030733832) (lf 10330573028833030733832)) (node (lf 69823216705591) (lf 972852293685411848) (lf 69823216705591) (lf 69823216705591)) (node (lf 15503777959) (lf 101162452189232) (lf 15503777959) (lf 15503777959)) (lf 123154362794036)) (node (node (lf 1008894837821505680) (lf 119860995244116) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964745) (lf 6051225691885624573972) (lf 48933166964745) (lf 48933166964745)) (lf 8523735103) (lf 94568469331996))) (node (node (node (lf 79174032212100) (lf 14227767336) (lf 79174032212100) (lf 79174032212100)) (node (lf 1417261) (lf 1144037459110920278) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 8191183113528157863958) (lf 52232775721031) (lf 52232775721031)) (lf 3309887)) (node (node (lf 12013723795) (lf 1116987273641525292) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 7305631303900850290696) (lf 105015642841255) (lf 105015642841255)) (node (lf 140202833862815) (lf 7231952429390097743908) (lf 140202833862815) (lf 140202833862815)) (lf 3359091)) (node (node (lf 8043618172539877081226) (lf 1116992771199778870) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019320927797406) (lf 6051207673089068548108) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 129207784521898) (lf 8191246182614638837816) (lf 129207784521898) (lf 129207784521898)) (lf 1106006)) (node (node (lf 15235113123) (lf 126458467762266) (lf 15235113123) (lf 15235113123)) (node (lf 129207314768067) (lf 8191075026037589147668) (lf 129207314768067) (lf 129207314768067)) (lf 3350935) (lf 10469687324)))) (node (node (node (node (lf 1204359) (lf 8412724189696705167388) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1144026463994478664) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989319) (lf 882786895388868628) (lf 6375989319) (lf 6375989319)) (lf 3195163)) (node (node (lf 6346382602072256233604) (lf 1117004865827602472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 6051162634893771505672) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 7305676349792728727578) (lf 53332287332425) (lf 53332287332425)) (lf 3457357)) (node (node (lf 84023517546408279781031942) (lf 13690830900) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3825639465) (lf 7453232278088559411208) (lf 3825639465) (lf 3825639465)) (node (lf 15772459235) (lf 909818389160394790) (lf 15772459235) (lf 15772459235)) (lf 94567060045864)) (node (node (lf 2214846487) (lf 1026922976333447226) (lf 2214846487) (lf 2214846487)) (node (lf 55531042054213) (lf 6125057699778824273932) (lf 55531042054213) (lf 55531042054213)) (lf 1859763) (lf 9328836680))) (node (node (node (lf 4630618117) (lf 1008900880973791272) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061863) (lf 1117019159478976584) (lf 31339370061863) (lf 31339370061863)) (node (lf 123159128408208) (lf 909808495971876884) (lf 123159128408208) (lf 123159128408208)) (lf 3326247)) (node (node (lf 1695883) (lf 1117018059967332392) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 7010429355525432049672) (lf 3959873587) (lf 3959873587)) (node (lf 136354476007636) (lf 7969741125347505913888) (lf 136354476007636) (lf 136354476007636)) (lf 3440987)) (node (node (lf 5973155863) (lf 1144030862041055284) (lf 5973155863) (lf 5973155863)) (node (lf 12819325099) (lf 8191183105831576469512) (lf 12819325099) (lf 12819325099)) (node (lf 15369789605) (lf 828755793683021866) (lf 15369789605) (lf 15369789605)) (lf 11543863340)) (node (node (lf 12819095703) (lf 15704342600) (lf 12819095703) (lf 12819095703)) (node (lf 56630687899719) (lf 7305793435686459179020) (lf 56630687899719) (lf 56630687899719)) (lf 17114783975) (lf 1117015861950873696))) (node (node (node (lf 581639) (lf 1008906378532012072) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 8634103163766457532500) (lf 129204361732267) (lf 129204361732267)) (node (lf 12544182333624451366932) (lf 7010501420816051503126) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3424565)) (node (node (lf 10805715085) (lf 9150422824656682041388) (lf 10805715085) (lf 10805715085)) (node (lf 30239992635415) (lf 7969669054559328321544) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690034775) (lf 747687701318516772) (lf 53332690034775) (lf 53332690034775)) (lf 3424615)) (node (node (lf 85232590831888008332066826) (lf 12214517814) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251522628260181950494) (lf 6051198665889813790732) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 2040039) (lf 972886377069330480) (lf 2040039) (lf 2040039)) (lf 12482723851)) (node (node (lf 2885984291) (lf 128657088397396) (lf 2885984291) (lf 2885984291)) (node (lf 1477229061188665352) (lf 7231817312605183361044) (lf 1477229061188665352) (lf 1477229061188665352)) (lf 17114775774) (lf 1026906483658752028))) (node (node (node (lf 106507) (lf 15301640232) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 1144040757645852758) (lf 26941055082509) (lf 26941055082509)) (node (lf 65426780905495) (lf 7305793441184017317910) (lf 65426780905495) (lf 65426780905495)) (lf 3162439)) (node (node (lf 7748434236364146507923) (lf 1026915279752052780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 6125057697579801018376) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008928926708908190) (lf 8191183121224739258404) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539315)) (node (node (lf 15944730714125) (lf 9150639002936354357302) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 7969669056758351577100) (lf 5033746499) (lf 5033746499)) (node (lf 69826438291535) (lf 7305793463174249873470) (lf 69826438291535) (lf 69826438291535)) (lf 14630871130)) (node (node (lf 29140078370853) (lf 126458870415456) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058123378647646346) (lf 6789140490831622602772) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3178765) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p24638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88e02e8222823f016c08f43e7810a0f9a1f5c08507d5025603f809484b7020c12d43ed810a0fb212cc08304b11b4e38386fa8d9b1c1c36f46b58e0e1ad230ec7070c391a6e38386d28d231c4434d46098e1a182233dc70d0d2119c633d86708ccb19ec33246518cf61942316c67b0c591b0e36686c28d731b3435c46ad8d9a1ab2350c6cd0d411a3e366868e8c571b3431546e98dea1ba2370c6f50dc11a7e37a869e8d1b1bd434646d58dea1b522fac7130be91b8e38986e28db71c4c36d46798cf21bca365c6790d9519f633c867c8d931b2437846338d9218ca363c6ef0d8d18be377862e8c631c3c31845958dfe165237bc6fd0b2917d637b8594802717d40094e59866a069c14e835a9c9f01747274e49884e39226e5c08b1b9537360458dcc9b8301446e04dc38116370a1fcc08d07f1029e04380a68147021c051422f80ca08ba1fdc08d07f50ffe04683fe846f019411b423380ca08ca118c065046108d6032823484eb022c13a426d811609b2137c08b04dd09c604582709b47022c6d14273811609ca094c063025104ae031812a80f7018403d40a1810e028204fc087013d029604380a4824f018c093412580c604926cfc0891b3d05c6044817082df02240b74175811205d21e6c06707990f3e03383ce9b6b0e346da4d9b80ca366a091c0630245395e29580309c831984327c6f50c9d0ac614b80db056136c62878db089cb139c2728e4106bd395628681d487a3019c1e846778d9219da597c23f04862cba714c5990bc51a6633c8698843f0a5406a821f04f638a2729c0ef0061183e2f58804815f183c0574073808601840394dad808e36b2728c429019918ee31a809680fb012403e45fb8c7617ea340c61f0d0139260328e488c1702bc349860a9c8b0dfc7224dfd9bfa02ba727c29b043d393634086938e1e1a4a1fec08d07f91006046840081d7069c04080ea9c9710a428340eb81d60b846ff4611806a025a306c0af0c221b2437885848bfb02bc30685fd00e139262ab83ce8c27184c0574e478abe0cc2722c56707d917c602c85f08c1318240574df79bee0882720ce41015d1be638886f90b2938a6049863d9c5218f2721c051021d37f66fe82229c83183c33ac6ef0ce9192e364864a9c7f018c0e081248d1319e43444e3d9bca388a31ac635015d38ee0f4820e9c73182c0574e3783ce19fa6f9c0631be5095619a82549c6b111c26f84c69c67137c5484e3181060952336c7110cd938be2ae82149bcf0af46f34e2d8b9e0cc2715c64b1c531b2430246458cc21bd432246bd8e221af2713c611015d1a9e38886a69c4b0af41674e23857a0b32710c90309ce24022f9c0dd0be50ce60ad82bd0671387e02380748e030184072807a8c731c0431c45fd8e0217f203cc061008a01e26ffc05b015e37fc08f4339859a376c19c466b8e2619aa70ec0e70a220762702ca150bd2285a323c6471c0a0aca300c70f0c0137ee2ca8dfb0d9d18de31b8e1b8e1e191a6fecdfd0c71384602e8e109c3306740be8e17815e025431ac6090e1a17fa2fbc0d504fe0aca2f9c0870086027a2f7c689015e17dc30940058c6a18f42f785f30bf61a1c00246838c1a02ba2f8c0af0c1218342f785f10bf61a0c002c00500e1385638086829c2718f436486869c2307841104e0f83220742706c37f08fa0f1a705c04700ed382604982b11c0f1804702c70f0ca9380e0468e01884a033230ac7010c2937fe30a8dfd8e02183232cc0af0c220ad42f98658800b00141e2467f85560194177822e8c431bbc310461f8e1e187a31dc70d0cfd05ce044817280e70374039412381da048a30bc6170dde18ea6fdc7130ded086604582189b6702346d94df98be618f2372c7110dc937de31e80af0be6184210cc2a904e10846108801b043105de0448176843f078410f417781ea05da6fac2b1015e194c38686089be706fc0914df180ca0aac0f382309bdf0074017820e9bdb012403a4373811205da1b8c373018e0dc26f5c0c906e9376e6ed866a83e307c40f985a29bd3056c0c14de7859e3796382865d8e2219726f1c5b3077e12026f0c1c306ea377e06585049bbb07ac01846678e26199a6edc7130cb50b9e08e82e685cb0aec10e82e48df71bec2ca4dd98c4e1aa638386a88d771aec38986249baf16e42f045f98bf21aec2624dd58e261aea6e9c4810d4b1a94358c7130d6137466e785a28cbf1c1c32f4dcf805600b42974dcd855209b26e5c2a704dd37262468dc78886116a6e2c019005a0ed26e1c1e9050e09b26e0c0f1021d36961c68da49b7f0234215838d080136f6076810e9b77043c01582148d0b02d405c84fe8aa702e406481d28793019c1e4454f8d0a1bbc30b43cb8796153c2a985a29b73070427e85c1025536de05f80c5006107ae0f581ed0b4536d6033842b079136ce21684009b6310a46d7c1b709fd36b6071807683b702cc06081d683ab076c05a81d49b5723d41a689949b5323cc1a689929b4f16e42e8407780c201da6d2c08d08560fe2280c08d070e369227ec501019213f203ac06101ca01d26d2c40d084a0fe26d1c1ef04d91b4638886d09b4316842cc81b903760c226cfc0fd02e1367622784510061366e0f782a7046d366626f84470989365e2498d92892b365c24a84991371365e4da84ab13cd36564f78a03092627026c9c3bf07b5) (q (ReplayFast.packedGroup 6 0x4fc5784f6d8c2e3db47b88abd1ee704dc5584f7180c601840a18f6f825a2b5a7b6c0630c2e01845678ab502622bc27b5c01f002a045230bc617029a04d40a08bc88c2f185c5f6813b1785185e09781471899047e1128617023d333e09a8cce97ef04bc09a8bf68e5b173c3964f65820e389433186ad0d491e8e7828e248e5b1d34396478b818202cc0ec472d8abe15847af80c1016607647b4872d0f161dda396c0610e5a1e8c7b285471ec62d023c5cf69077e1e2a7b4c06700c601847b3cc73167204d46644f6580ca018458b8d1b048e33827b1c241047a33ba3a6c727063e1d327b0c2411aa13d7e00a802104291ade34686b68d7316cc35c8de284430a5437f4005800a08827aec59d0b4207e27adc2751eb30d341374f57837204927aac1dd1ea70a8c1104471803a008c014802f1b3a11c2788c38707f138ae2e085e08d2f0a6406a86828c4713441b9460383e208ba1f4c3e90b061b2434b4001866a09ec301815d0002003471546038c461884325860304aa000c0494e678986058a715c2931c5539961ca85a28c9b0a6c11242af80be151c042856703c20abc7338220855f0abc12b8e650c990abe1578f110b053d461d880510a853d3e0c681188d831ba43604f4d8dc6196a7a5c125061d3d26332870b0b913d1e0118015086e0eda7a2c063024a009406646bb80ca08c401380cc830b131c35d81849e8716fc2ef42d1873e118c35586af0daa199429c859105a13c1e28c85328b17162c2c68f069e830e742994f3f889a143c28884d71d1e3b0279ec1b51db53cee1fa84149e73145c29984071e6f1a8436b4f358a3e097c2b94f33809e029a798cd7116820f546bc4f2f962e349c1ea8d289e5b345c69585671a613cae28c8f298a6a3b0e76186d89a47159c6914ce385b6338a793c3551e4b16fc2f04f23840214ea790c08d0112136237bc6f70d5a116a78fc6ad0ded3c761038e229e37087464e4bdd97da2f740be8b669e3314d478bc6d50cc13c5615d8103059d3c4e15d82ce9e231b247134f0f97ca05f45af4f0d8cba388a785c51904a615aa781c3e5098916de04680891e050b9e2db82e68d4b110c248845c890716dc08e8491020a120c352845c9e13146412983e50ad93c1e22e82cf1e0b19943574f03889a136a780c6d50a653bfe1008ed09dfb146429a4ca5811a022c2ba45ef8bde32923c2c5ed0f093bee5d0817d19313be60bf8b9c8bdf2edc0be8cc4878717bc1e148a3985a32b40bf8bbc91370a9c0f782309117228c44d839d11153bde2c4858f09013bd633583369de707d40fb85a29de3020c1498e269ddf079c1184eed9d8e0d440504e4d88320dfc1e38e4d07d93bae20e837f0a8e0f1a774c0d501b62a72773c1bb069205ba772c4d70a013b8e28c85389dc32dc409e8b589dbf0a5414c8c189dbb130c1f34e2b84f638aa74ac27b1d2938c602881149c57024c7158e309db7022c15480cc9db3015401841df8526077c13c82569daf06e407a812a877710ac1dd4ed583760d24154836e9da734b416d8c669da3145c29a4ecf8886122c22e4ecd8db61b3a08cc0ef02dd044e08c801902253b2e226846c9d9312cc76043bb871a0f421d9c3b3003a0eea763c0e101453b1615d8ec38cca0b32760c44d08dd133627384cc9d7f11342394ebd8756150a75dcddb1c493ae628f85709d6f0aa41ba4eb5821a11ca759c5230a4200c2758c44d09a93abe2cc84d4839f073c0e680cc9d5b111c2664eab8212061a754c65105093a9e13185728d3f1a7c360433b857a0cea752c1e904dd3a8604280831d413a8e214843d01993a8628c856c9d3f1114265468780ba1a1c70a8df90d0600241104e9d8032083a74dc04f01410d7e19a835e9ceb014410a45fb81ce39d2038c3c50bf601c274cc1b701ce39422a7c05b08fa1bcc2a7811e9d2f14942b8435b852e389c33b835a9d2b0354202803f0c75356e6ae8d5f07b2356a6aec3d507ae3572749c1b901ea05ba748c4d11b3d3a3e07781b1031205ba746c16f02e603f426a464784f2191a72bc52d1cad3a2e2e985069d1317042ef4e8787220e3c2d145958b2a0cda742c42f07a13a0e28781d89d0300ac0874ccb82fa332a73fc561066139f60c981d09cf7006403b4e79818e074273bc0cb087d39d628781d69ce7070c1b74e71866a069c0ae4e6f836a0742736c37b078539ae33c863e9cd33844733c63f1ccb19e42c14e63805a0f22730c38b0771397e2608db086030c0417c85a29cbb10bc1e74e5b8a3e15da722c2bd066d386621383c89c1b15841084e09805e0eda6fec47d023d165633885949bef065c04f4dbb8bea196a35cc6b90ded36e6199836e9b2b1504108471381c2104c05146478526077c323825687170e2c1c485a28e23011403b470f852a08e406a803d04fe1c1a386c0e7087d0c360768e42860b0c142cd830c8e0f01fc704421f80fe087a31dc07f0c751bfe02e8df68dfb01746fe46fb81a638621e5c0670795001602f800484ab020c12a42b7852e0ada37ac0851c8903ae15080ea8de7106c70646f180a236ea377c4951b29184603f86108dbf018c6dc407180b201c20aec08102b9025e03f809684af020c12b415f8102057a0b1c08102c50f1602f83c4812701fc04943e9810a0fa21e1c05f07850f1e02f83c682c302040b0422580ba0892110c05d0441) (ReplayFast.packedGroup 6 0x2dfc0328c67052a030c060805700423d3c1368c4518d606740be821f00020b5c1b78c7a8c6307941c183bd07020f5c1f38631026a330a318c1e507060ef41c083d707ce3dfc1c183bd070209043b486308f77081c16a87359e2e14ea318c3d7004600541db855d0e6a151c09a8cda8c1b0a6c7084381877a0e0c03180670c1a32141c081e50eae143c7c0460d870207941c187570a1e3da41de83d9070207941c187570c1a39fc7a3460d8a1e019c0318cd1026a31fa1f3c01f002a064c08743bd870207941c187570ed20f9c0338061077a18343dd8aab07a62aa2306c06700ca0184011801500420edc3dd8aab15421bec2ae8aa5155e3dec54f43bd87ce143c032806300c20ef4569813915d90ef61f3850f00ce01840118015004218341db8531077a2bdc06986fb16162cb40ee803d047209fc14a8209056618c432a43bd802a008c1db850f00421bec2ae8ae308f61ecc03f806100ae0ef42a38afd16662c440cf80d3052a08e43dec27f1be91836287860c8d270f4c596460d80c601843068adb02722bd2306c06100ce018c1e98add02722bda1f3c0c50a1e0304033806500c6018402b8023169e2b7c5908af9033e1eec556807f01a61ef45a4837b16621cb45ab8295084238e4309860d0d2619e42e985830aca141c1fd84c116a610141f347bd80c201945908023002a00841db86fb0aba2c34598872d1ef11eee05980151dd91ebe05980151bed1e5611c82208ed310dc1c0475d803e00541a8810e8eaf03040598e7d0a250e0e1c080610706142c7168b3e8e633bdc2a4472780ce38b459c438387020e0c1ea806700c6142c2888c87026a33621c1c1e507060e0231dc46b1ed50e0e00f8015070611ac08a438380c6142c2888c83026a33521c0c7950e4e1efc1c087bd070612242d485c90e0a19740f2801f002a1d5c0878e25069e1da21c0c79507020194030863b162e1574594873104723d7c582463b8e4e0cc21c1cbcf0f2a07943ae83d707060194010863a8ebb2f545e787950e4e1efc06280c100c601845e98b5515be2d2c5ed87bd0f5e141423f875d0b92019c03287050da21eec2ad4bdb877e1eba5eacf6b03c90e0e1ea80651a720e0c6ae4bcf979e1c9c033806106622ce231dc6fb0c761cc25e9c7950e4e1efc24c87ae979f1e541c042df826a2fc20f2c06100ce07945618c3d00c62f3416f850b027a30ea564c4131dd90b7e3ca81e500c2019c561806518260e0c61041e583ca0f5416f81da87070904398438180de1cc2171c5411ebd0b7e0f283d700c60b7c6208bd30a222fda16fc0630a16143c5e8813517e907960308ac903ca1c9c3ce84bd158d079603080631562143c55a81390a162b1a0f1c1e503c617d2007c54705461a0c70a83c7001e0e0c1c08dff05c60b7c2e485f50e051eee1cc85150a7a14cc3dd47958a121e525e3c10f06a2083a5a5c0c501820184236844d09fe2d541e98b4a978b018c3a3c13518d91bee2a08e748c7718ec11e82471a4118ee6738601848233ca1f4c65d05a9076e06280b3087e100c0328015004218ec6088c37183e108437d83e91862103c5b5834f069a01fc0ed860104fe083c60143e980ca30442a382a308420314059843f0806030c010837f07d215942b38f5918351bee0328c11186e151c15184210806030c01086fb18620dfc1f485650ace09d460d46fb80ca304460f824101b230dc1518403018600842078b6b00fe1bec1368c1b04f6384431e86108c77100c2068413179e18ec5e28b6f187e01fc2108746978b2f3c04284190e8f1bec3c58bc68df703040598057003e09dc1a8816f03ae18045f58b65184a2f6c01a82a30df51806031805701b2090414a8df505661954300861116ba067c5ac463b818202cc032806300ae007c6068bc5182a2d8406c8edf083200d43a3827706a218ec0b781d7034a067c647474780ca306460a80c3004209b42ba8c0b04f6159c3a34bcf818202cc032806300ae0d3c1a681d7178e2f9c6068bc5182a2d8406b819f1dbe021420c80350c761bec13d8bd9068e302a5e3c063178e2f5409a8bf8978f018c5e38bf3026a2f3a5e3c54705461084061806300420dfc1f485650ace09bc5e3813517d12e6e09a8cc697172e2c64a817f17352e2e0c0817b171531462c9858d09012b96033806318a204bc5f84ab387ea15c254ec4650969183603280611642015c5ab872d054618323aec06500c22c840318adf0b8216fc2ee872d0eba2d1a3cac7270bda1e5254dca9b156a2a640be8ab295372a6c54e817f15c92a6e0c0817b15353e1e1518b408007004400180709f0b145c2994f6d80c601847b6475d85c21d727c1c10708c53e0609a8cd69a3b11ec62b4ce599ca091c68e47b1847208f459847a19d863b42396c06700c22d5c2a38b4e8e4f158406080b303b21cb40308015004208543d0879d0f623e04393823916613e0611e87268f63018c0308c61161a04d465c47a1802a008410a8f7f0f421ec424b87310eae080c3dd4f7f80ca018c0308b211efb319c09a8cbe8f43019403180610f4137ee15d82030a2e3b442da8dfa8f630054010821500ca018c030872f0ea61ec410187a195fe04f462b479d8f421ebc256879c8f43125c24d87a095c7019c031806115ba2b445718ad51ef7151c7bcc2390e693dde1df87349eeb16f42e84f71959e))) (q (ReplayFast.packedGroup 6 0x145c2ca4b4b8ac212ea5a4c5eb142d2bf618b8f1295eb19947894ae5841a150a571c1b101990ef61de846294ab17b44f04a2594aa124c5124add8bd2278256dc5e914192b2e24f848b13692b262f58930958b07bc1538274946716e42f144a1893e12842458a32958717a44984ac18362074a000c29700012abe1ce8f388a9f06b42a7435f853a0d7a04bc03d012d2aae1218f62955306a473344838886120a266c4470999095614e8254856f036c15b46f588321bd2379c05f0de505c60de8170954306cc0924a9781ea3d5a52ec0d91dd122260708eec8bf706dc2fd461181a21842311c1bd0c4518c615486308fbf06f474847d9854e368a3eac3fd07f611343e8c38708e51f1e2a380028f7f0204041833a8f6b081c142416982d21cb23d9c1e7045d1bae75082071d521baa3d7c1070d491eb62dc87a9896617423cec3551c551e56015801904291e2e0f382328eef1684185400581c20292001c003000919360f0864c8ebb014408b475787423b8a1c0c3811df2325a3a9c5b30b5616c454b414b82962ac23a0c32312391cbe1d0839f1111188e07e86228e5b113426b4727837a046238ac529006118f61c28e1887e707bc6e541e599ca09040f240e381c601ea171c1b301be383a157c3751d120dba0edc52b07e615c2069c0d303b61f5410187d883b707fc10087de81a71f1c3e882070f910306027809e81672b1c09d8bd080c7124424b8037893a297200ac5471ea5003e06280b300ca018c00780d3002a0abc38a83d7006e0f546338c8103b62dfc63680d10482030421f84031916151c1718c61012e18f47aa40c180c60abc00a80d3001e1c541eb80c11912143c38fc14118a5030626e85130e2a0f5c03183d5190201946338c6d0482076c5bf80c101660b8c630827f03a20d4438f471580c601840328adf15a60f4c56d8ad517a61c54570847705c62b4411c872e8e2b018c0308adf0a1e1a5e0a28ace8c7707743ca4015802a0abe71682ae82e3134c0b84631867e370a1c1c20f0a850e060c0817b171d0056007812f001e04cc03080d3001e040406080b3025a2be400a81d90a1e11d45aa847d0f52041c3a942df8b321684187401581a601840078101025a2be403080c1016600545a9878b0a1e2d5423e81d103160e0c57442af801e018415782df025e04cc59e42df855e034c031806115ae0f5c63a42af801e04041c08f6c802b008c00a840d0a023b041da41db8166005456440d383b6034c007806700c60e040a4812f1909076e00781db02022b9406941e5847a33c20edc0d30282003a069c00f00c2019c0318add01a604cc5a740d380c21c9a02bc59d08e5003e00780d30c76031406980b3087e0b7c0ed81e500ce0194031806100ae2af459c8b1715ae2cdc20f81ad08fa0dec7c38f311652151c1e386890c622a9c2078b3b0f5e0abc1458b2681a7003c71680d28c6301fc14a80d50c25034e06982df001e01842888af081a718c416f81db03ca019c03081a30d2e2af459c8b37083e0dec39680d30e2a2a9a069c06100ae01fc0698f870c251cb603080671672018c56b847d083e1a241e3854716811c563ae87ae8d2f38b4007463185be003c03280611c5a2c5a16fc2df001e019c03186310a221a5c716813518e51a5e0338e2d199118c600786310c760b7c033878b199118c616f800f038a18ec7b4409784fe025a16fc631086e0b7a318c3d503b6003c318863b8b9e12f2318c06318e21e2c5cd42df801e38b41ea81db001e0314059806318e210fc09a8511198d076e011801503b60edc16f86310aba01bc7bb872e8c63003c00a802303b601841da846b0c620b7a0edc00f0c7610dc0ed4411826a2d720edc06105be0e640f28063082211f40ed8ab08823079416f839903b6018420f8063156210442068413035a2b1454c806100ca2ae402b8acb15763bac70a8696882301fc0428a9908222b12318c1e500c62ac423e877687cf062c0e842df801e0f9c31d806700c214440318ac305be2f321f3c00f0c76019c0318bcd00c22b0c3c582de877b1abc33282d48707136426187ac870314443c5421f843e2ce41ec8d68843f0f5c1e98b3680d72b1c61d83d51865003e0f284dd00c6003c035821f07ae0e043ab8bd08703079410f847d001e01ac1eb838107060ef4611438189ba01943ab8c16843f0794007806b09ba019c032821f0eae304a10fc1e5001e01ac26e806700c6087c3ab8bcc843f0794007806b09ba019c10f87571841087e007824103ca01ac26e838100ce1d5c61d406b80ce018c5e9806b187632141f38f8080d72f4c0618063003e005401083d503b60f9c31880d90e2a0904035875d021e1ebc1a7826d0e5a087c629472d88fa04d43a08b9d04f6330238ac06500c63df2318cbc519850ef6120872e870311e4397400f870207941de879d00ce018c0308b31169e2b7c20f81ad08fa1c5403080651642018c56f8067169e015c1f38b570e5a2be43d980db0abe003c3da43bd83ca0e041c1c4dd0ead0e060f2806700c601845618ab1158e11f41e98ac117a601840328ab900ce2b0c0118015086e0edc565855d0a8e1eca0f2c1e507060ef41c083d707aa018c1f3863119a604d4640476983c21bfa318c1e507060ef41c083d700ca018c010863118da319c37d824118c21d743d78b7f04fe1c7a10fc0630f5e) (q (ReplayFast.packedGroup 6 0x31404685e506ce0da421d80cc904b17b44fe48238bda2a42404c33d147a20244a48825069e208a412c34f10652086083845c903f148c5c74809867a28f45268949067a0f8c1a7834d0ac2202240ec3130599202640f851901a614d436b86ad101217ac4104809904a20744048445149f127c1cf845a949b25241a78e8891fb23f4355845a9293252419e8b49147b109421b83fc92930d3419e8949129f0e0c6414949948e0d345268109147a17ac21b8bd3184a23ac28c820712920b4c4a782bb0b7a258a51eca47069a293421b8bd311ea081c51e839f1385293652384371591291e19e842507f928f60848e531dc528b60838e0f0dad21161018844867b206419e493d82d60da471484d6905b0aec2da85f4903317942ef859910310cf619e882d1279283e370851b0af62f1249ec33d069a0f8c56e892113c623944ed89df040e3bf4367855f0dc63b7c4ee462d85760b3219ec33d086e18b249cc5c3061518b6660834d0c5a0d3c3fe8bdb0fae24e43ed460f8c1e1fea49cc20710020f8c77e86cf0dc6200c402855f1dbe1ffa410c5190abe14d441086cf0dc63b7a316c33d0c5a10dc5a447af97ee0b4a316c34d067a18b449c8519127a1ebc10384370212252416982bb12da17ac4b147af866636ac47388d9088616c45ea87ae927b1464084893d040e234c2de8f19129f0b5416983110b261744244845d182214d24a4c5191e3124f61998dab0bd610dc4754939941a17ac21b89fc91a710dc612462d8c5a24b2354c5a1069518b61f18929158618b42af892e8c5b14642ea85690dce1aa448e8b53124517567338930867b0d342ea8ee9067a18b44ef8c1313b623944ae82070576234c33082cd062621da469c5191ded18b61a68ee912420cf61a685d5069e0cf43168801069e304c4698be91005234e3fe87d70fe628f43f3462d869e1f6a19ec5d51e860d341f188d3067a273c4788a09141e0e8410380910a2e102479b8538867b0d342ea88d30212304c1f1862d067a24e41d088fd0cc21aac230859308860b4c10388e692732fa44e848fd8daa3c1a19ec3e30baa304c1a688d30c5a0cf4505462d82123d0c47e851912720e84316809111b22bf478b8f069273256c4718afd040e3c6247ec10912ca23b44e58a07057616b457e80910a36196c33185f50c563be2469cf4307c6357449c88d31292253c1d080910a2e2a5240cc34109ad0cf621285b914660fec1c98395067a168a3abc4091e6e3c1a2eac34f0baa1fd42ea882d0baa1d5c534881912791d5e2ea8757105b158456e47578baa24843ab8819869e0d344728425138a276c1fd8091040e00bc00e8393014e085c26b8ba9068217645d147578baa0f8c1a68921148e23f45318091040e28b41ce8ddb1dc51a7610382bb062e3ca22eac34f0d3a20041a68ee9069a0d3c34e87db0fae0f8c3f988190ffa146410383a1084a1d5c1fd86cf005e00741c386e3042e34242ea856890331fcc668882d084a081c1d083fb0eae00bc00e83870dae085c6828d090d5a2064221847708b528f610382bb062e3b0c3ab4a1f85760c5c166469d8d3a287c2b08e04943f0d3434e892d021205e41f18a1f11e2024450483a10c59287e1a688e3149a287c528483f8726399234ec34d1dd23ad441f869d07c604240bc8a3d012237dc316839b137528f64e58a1f840e33941a6842507f600bc00e8393022e085c26b8c0906821764600483f8d3a0f8c1a68eb5021205e4672883f012237dc316839b147920fe5278207084a0fec017801d070e045c10b8c03073e287a351c203107d1a761a68eb511c604240bc869d11da0e84672842507f600741c98387022e135c61a83410bb230ba34ec34d11e918b608484090d3a1a8c354862d08c23be6755844102b2135a6fbc207074237da77bc6d50a693bb62f488f49d6b0d3475a8ee999aa0e0e017801d07053b7e28d857b0ad13ad61a68d5d87c624a428c891f0742232c0488a958812357434e48238bd6208a40fc82d0bd6207a547ca950bd62a3a1c1c395070e0e0a754c1e91d430ed42a14e91809a0282747c5ed0ff53a265ed88029ca71b5c36c86650d5a394c1694beb97d61ffa733c57b1255394e2c984609c2303840504e0f8d5a118a6fbc7571bb73cdc2044dcb872a14ba6e1c3131109368e50a85ed1401357634d853299cb11540b684d699b3080c7684cd5884a0fea57ac10915e933461c6842b07f533062b08c24992f17ac3cd4c95881a1094236844f089a1002643c08d1b3a11b42378387021600c2641c42508011f460468031021e1f42640c1c70ff931fe046846d08de0e1c7294a6d89c629b2638c01d070e31aa636c3ad1d6931ae2398c3f81de043a61ece8f0a2530de4fd8c338bd227e256ecadd13c5295652a89d8984b3094618c5ed0bd22812612ca190bd6280a611cac3125d30864978c1f8bda249a60dc02d003a045260cc01d0429305618b8964859f040416740c5804603142004c1386ca17042f34c118d5a1b5a605c5bf0ab52fe6382865d0d4e0b3c5fbc59308b92fce2e78af097d708741744be98b72177a5edc5e910092f5615d8f1e97a728342f589fc86770cec6ed8e22979f27645e6c5eb13c52f161df854897370af478f46d38da61b9c2b64b8f83d2150a564cac9124d2d4e1cf8dc88187030c0184b49969228022cac2bd0b66) (ReplayFast.packedGroup 6 0x30945188f8f0f4a0d3c7a68ced143128c67c78a310bb13e3e2ec8f6f8bd212c44e14f4d8a3e3ea42db8ec11d96014c0c683a90e5a13cc7bb8ea304ce15ca140c253050117662ae85d88e63185c5788f6f157917661a787310bb20d3c2f48ced91e638146118a111326221428d857b04a63e347a6856a8bb317641a787319432284c7c785a91e9117661a785e90a3e23cc61189c11422264c67685af1c46198432d86e10d623f042eb85d913de0efc3984fc19c46196c3358e4504a215ca7d9c91f073624726c5c3a91a87113c2394cf38bb633d2676c92f03fe22125dacd8b1b012eb669f8ce904fe2eb25d8c08d1f652e9e5d38d43176a09f46794ba7974e09e413f8bb0974f2e9c13d8cec9f7f13647dec4290a09362e6c585db1b193e3e498888711ea07fc7c74fbb8a0a13627dcc38307f5304605a8c109f6f33f45de827f1aa93ed60f482729f533ae47d484251d7102ce059814702622b7a73bc0b71ced3a760dd837294df00ac74e4a4994de29245404fb3870e00c27d8c3871f5f10941fc4fad87fe14841c3854297a3006c0178ea08e3f1c7c5fa8ac7026a2f427d5c51f0ae53ea61c183f88e3f3e9c38f8ade9f4f04b40978af89f4b0aa413a4fa387260fe27d0c4730b3216842288d9d03ce3e7e1858307037e04927cecb3d1aaa09046964e53816a394a7cdc2ab04613e66191832510913e5e1fb8eb89f2b359c6bd85db1af936de22a81671b6e3e4e5ea84da9b6f135426b83fb02ce36da0b2c16509ad3e462e18f7b0b453e3e4988e231329285e4ca8253142d3dfe7bf88589ec73ae41394aab9ec62c145558ce080c7018c4904f8d83fe388a7c5c30b1f1303e42d14f87816e02d41ba4f7b85863e1a389c04f0e253dae7b585e91eb13d8e7bd8f629f0f0b140184f81885210fa7bfc35710d13df64c9835712d53d1e6968cfd047a2cf22eac5d51259333e7a3892698ef31dc6678b3e9ef7091c11c8b169ef33c7c5184f779b3a00c4085846e9edb16841834f6b94323da61918930894b270c25289e2984f2cd46138141198928862518a209ec7346c5558b289ebf17142d14f59925e0c7c4424f5794c62122078c0f101e6168a7aac1b506e9255615e82bb12a93d4e19883049e8f280c190887c9e730cc45d44a7f8b5229fa40cc81909430c8c2504f299e52124625384909e53275424d89b29e3f12a47944491892226d252bc45307f528c678f849113dd28a651484a5091e28c2514ca290932295a794c9b30932275278fca59093628aa77cc73505993bde05b80b506ed3b0e103820310853ad66748d010ace33ea1c2c3850799399e5828c5d026a32d2524c3e514911e9600787a49ccb111422189e485a3041c1684e538172141a3b6c39d1e451c561b385e08873003c3b64431887210c4066469f8d3e0b32293c5270e29383e26e85e490332064497467b8cf617fa6fbc5890a692fde5fb865a908b081c422469f9e2e3b8a203c69f080d17e62fc86ce849f01bc1274539888214e234ec2030d39376e34786d6908b211446b4dcb8a2e1be26e1c6510db136ae16786f89b53197430d4d5d803600ac08a46c1885a13fa2b4c6c10ad13426017845699070f9420346cb840e18b2009c6cb002531c62dc86b498d716e425b86b4986b16cc22186f6944312b424b8a20945f129c2488a2e985f02e42824c11819210fa604c4dd17d1300e07c812698030d546eb43fd885a0ff25fbcdd5098d207615d81ff10392f5621683fa94eb0e6c6e44a3b8b3617823a0c01b005e0ed2250c31d122509963a089c080c70c8443b4021804207e413280cc806f00dc25084af00c6296201bc03714ea28ea01bc03714a529d624784a5145d20661918818947728ec2468a74978b31d459e813519992ea60928304974710b45f44b49897a11b2164c2c7059200c2536c52303f1298e18a831f10b1253e2d685ab12bd20666e1896a8d7f320c20a46b5864e174232fc0cb09fd12061c383fa859f11042c982cf08e50cf60ff82cc82d307ac10740c589021ad435f40238046031419e4023867a197c2268ce502d210dc0114183838e060a32fc819067a113426b865f068228cc5a448199b46197e19e865f01891f462708a6c818b03141a784250fa2100232fc33d089a135c32f816918e2335232fc65f0abe0cf40b4865f089a135c2b0834519ca253c2d18a63075a2062531c44d0b9611b24a7cdcb0036103463548198b96043c76046a3840e1a8a32fc819147a197a3e8c393003a00b401787d08cbf3084612865f0b32177a32fc8190cbe0cf4612834d129e27e41f18c13141614641998a0312d636a415d82070a721afc6cc89ee907b00b400e810e8a53170c29485a282af01bc0ab465f8cbe206451e8c20845716742cc822a8d3b081c41e422b8456156a32fc819147a197c28c8c2518260d342f688eb0d3a258a32fc819069a197a34dc4e714e1197e51e894f104914e632f869b05a6298c29c4b8f8202061a57ec44d08da3b04564c387152b014c1db4a6993a6024447a481994d220644694a69867a11340b48ce5004710941fd802f004600743e84a638732040423946cd9e320b522a5c6e70d9a152a523c44d10670154404c05108e50cf65238809067a28f42128833179d294616085bd0b45207e40f826e949b0b041a54949840e080c41b4809867a202452384251067)))) (q (q (ReplayFast.packedGroup 6 0x6fc5b482a503722d6c04080af0d8e389c36481c116e6176c2118ffd0aca2dcc5ad819b019212f425d85090e5a13b42618b6f08020e1c6a144238a8a151c1e78b6c81d7412402c81b3036206dc0da8b5916b62dcc5b4842316c219d415285db0102066c064861301d619e423e858516da15141e75049884210745b68db516dd108e09a8b5d00b6108c33ac0d916c9108e0da8b69054a06dc5b985db084606c45ad80810336031c05786130cea19e42c28545046a226c16b835f16c5411e0058b63078e151444d504585ae08ba1c9c573072540fe2a082149de308bc0158126823f038c09b8b5c801b15141538b6316ca2dd402d82911de21b242c280098196031c2e985db16e61414287850b207e2d72003c1ab00b60b8400386831bfe18e40068224800f001c004811e90730a3c13c82471071410e5ac82fd16d13e2607b8f88a08304d481a503f82722dc281ec017016201da81dc3d70a162dc2304c1a1052e182281cc083053a1a0a81bc24b16c93b661c58ed89efb06b40d48f7d16b140d60958b58856b159c14981df04f2386c32a82b4a06710b41c9476981061da2818c23904822d7c70f8a9889031034240502f835e069c5b984d316b53df676b8b5a8563151c1bd8421078d072e15881a103953dc619f83511b99314e06684290bbd2f764128a0a8caf195c5ee4c4d989a2be4666813b18a531367b8813d02a6313250ccf7d143140b628b854c978704f40a4814f17852dee05a807696ef2ddc13e827916f52dde5bb827b18b540ae4f08803021224ba2b4c4470ad140a62118608a04f014c08b502583663872406c80d020e1f823f2c107020a1f92646c87d038e1f2a281c503191a0332811c0fb02dd2b3e118830e8e6321244a4887e8c2f3bfc43941438c2e1cc40a18ab502622b3a810c01b005e0ee27ddc4370f093c3e221848f08b92f66222810508b90e061c08bd88f2732943c947c18bda17a43e04cc5802e009c10a456987ca15a42624c8d817e02ec04680891f752f5e662813518dd2e4e7878bd697232e44646817f17c92e1e0bf8b928c8b19147114aa597162e1a551c08701162a7e5519021153e09e4552502184f609f4581501f811602241b28a4c96470234045857696272c4c2b38b22a03b080c58346818de61a045544b018e6e1c84129872295472a8c580827f16494006017802d0595396e016845315cb136c80084d4928f022c0468e5a922b0ec457249058bda2452468c5e913e122d6428894704022342351c6a3120a07fc45a45918b220b3280dc4131d35296e0e18512895f12bc52d5019838613fa80bc20306260aec79550158ab6405417bc2f70b4540561558602a0270db409243938726133c200501181e200c27c5c307061606fc7c58124a01f136c39384d49c13006c704500d875611b27b6c42d1d2d028e0f38e748087010c05145f9888a14641d0853307ca17e2781c05308d9374e6e384431ba5324e2238f02992314942b946579926195c0bf8c909927060432b4b83830205ec5c14bf58b323db23e3c4210f8d2f9e21383ce97c7164c2424b9981ce144a5c4cb8902fe05ec5cc4b89971206046494b87970e2db24a5c94b16c12f8600e807697b32dc45f1817d17e92e5e5ef817d17dd2e1e5f8817d17c1252e5ec817d17cd195e5cb817b170d18ce45f8855040e210a317c1ff0402252a302c6330c09072e0e5862f0cad05468068151027204dc59e4151a01a2b5c0a88adea01b053c0a6813518e91d1e806814f0e8d40368078ad498c340340a78c60a01f04e4598500d961a04e4568500b80520eda804c0f1021d3796779826c893312642d583210b92379419e4c45885a3c42574cef31b992b365668ae9026a3112803c5510b4540161db802d021d2b360a781391599400e07c812a890310942404d33803234ca800c1bd02dd3dce0e081288287050c0e286171ee61cc25c2c08301022e12699c02d076d315e096813716cd19f662e82d918ad0b6e16d8d2905c2359216dc2dd05b634ca303c67d0c0d07be0f782a7045d3ffe11a80c702511bfe00580110dfd3ff621185869ff70fd426d4ff989e2135a7fbc0ed024d3fd60df81289fe7256c18b891e9fe3015410b4fef885a0fe2274c4e9015d3fb621285709fd70fdc26a4205840a388a7f4c05517613f9e4438931062625b2700c1b10112039c7004fe5836205ba2fec0590bf93f8e0f882328e43022c043828f0e413f860728061038639427efc08b054e03320fbc27104da07dc2b84dfd835a37f27eec6a70d15318609a8c609fb70b846b34fd99faa38927ebcf131fab3c147674fd38a4a3a9a71ac15b1c693f4615e85f49f9f2c5c2a38b3880af015c2a1435f834e0d7a04bc0d5012d2a860768aa086b706841ad4e138a8e3bac70982229f9b3d24712411180a637140884fcb820638927e4c6d10a753f1e1df8d749f8b04247124fc380a60ed27e0c4f50bbd3766222810508ba37646f44fa9816630b459e812f18e93e3e027805303311f662b987d90ab51c3e6aa8cfd177a1c3c6964f6b810e023420a4f598112023426d40dd8b32166c07f40a381ba028a000c0d50001030e05e80c29e9b167c2cb83088f3f1274258879e8bb30d442ec4ced889a11441b94bd180a6045253fc52317a11d4e3a98a7e94633e647ac47a5863a21622eccf6b0aba309421b85d90912) (q (ReplayFast.packedGroup 6 0x2e01580f516c2058c155904501ea2d840b182ab00ba2d640d6815f16da11f40048b5b01fa03ec08f80e9005637f430c8689015237fc041808500162d8c5b783c70692151456282370ade0bfc2d140a9805602a42a2823082c72da40af8b6d01d201745ac81631bfa1864344861501ea2d840d6847d00b6047c0578dff2072411a0b1c0f516c22d9482682d700ba2d640d6802b0466003411740f596ca006407a81c882b3151c81880aa81eb413402e8b59035a057c5b6847d023e090405580dd8a8e2dd2055c6870dfe0f1a004c00916e9004607280e701e900260048b6100ba2d640d2808102be2db408f8547084200445b2904d0156037454c82e104aa2da2008c15f16da00245b0854700ba2d64074801f004a03ac0088159019e02a406682e1085210945b48b7316de36e4340415980ba2d640048b6101ba0b845b4815f16da10840d2811f0102016c71386c90022151c07580ff86ee174c2c240dd82be2db4210805d16b2069408f808100122d842a3851c8023057c5b6842100122d842a3805d02b203745ac81a50102016c08f80e905ae0b1418580ff062211040548e270c2637fc37e8df90d1211fc8188225002207740f183c50c82093a054c15f16da01745ac80e9003e009407580cf019a10a42128b730a9e2dba004c0af0012058c01583eb054e0aac5b18b6916ca02a412d43eb8012414a1adc4290a1613fa0b1c15f16da05762108b74801300ac00482ab045e0bbc5b3805d16b204ec62b904a801302bc5b2805d16b215145b48b750aa2058c02d815f16da10840d2811f0102389c33b80090056096c5b1815d066609b413b815f16da108402e8b59034a020402d811f0cb105760af8b6d00ba2d6404081a501d2047c6ff847b16e211f45b9805b1c72187c1ad815d16ba05e472a425b82be2db402e8b5901020694074811f1bfe11ec5b8847d16e6016c71c861f1ce20cd40bc835b1caa2d72004c2a716c600241af416382be2db45ba842100ba2d640d2808100b6047c074802d005603ac16b8b65209a08bc0f78e391c4e032c5b1861f0d920cd40b184c10ae610045b785671552161c7458b7284ab0aa45b28b63209a09043b441c980ea2a620d4d04916e906765b48edb16c5057e2138e6281eb104454c40e39bfe02a616b823280bb2dd45b280f516b601740548b6105562da41538b63066a038c54c802b01ee03e40af834b10d1057e1258b6705e608cc2aa900681c7017405b8e7a815340c405440aba09a151c31d8e1f16bd02a6016886f209a02a407a8b5b0102047c02e80cb005a03ac1e48b6d0a8e26ac37e40a980ba032c07a8b5b01f203dc08f802d01d602a40ce81a716ba2da407182ab16ea2a645b28b6104820f2c5b687c707ae38745b8405d81f203dc016805d03522dd40af8025003e03ac02e80cd019e02ac5b4855916c203d45ad811f0a8e10840738b5d033a020437e82d71fe906a61e58b6c82bf156412d8b6080bb15645b0825b015e01745b184170ab22d8407a8b5b023e109c2148b6d16ea2dcc2a381a90ed102be0578675153102be0718b5d01b62d9202ec0f516b601740d481c880bb105c0558b690ab22d8402e80f516b6020408f8e270d922dd4057842b16da151c0af82138aca160a0afc02b067e09d2057c0f516b6020408f84170ab22d8402e80af0c4203a40158b6f02be09d41998aa9039310a45b9415f96de2dd420b8081023e017430986991c4e1b242b28eb902be130c5b9842f16da151c2c1415f882e00b400c83ed07d60df420183b716d502ae07a8b5b034e15645b0811f01d2007c012802b01d62dd410980cf019a109c214842516da2dcc5b785470bb6130c05586ed0d2a3ff437a85651eb62d8a055c42916e610945b784c301561884363815f09da05e428481c90aa62d72109cb75042603d45ad8081023e069c2ac8b6100ba095471386c91bf200b43248b730c9a151c1e68b6c8c9b176c2ac8b61023e00ac0758ffd0aca3d6c5b1864d13570b5c094464984aa00b47428b6d1ee615645b0854701ea2d6c040811f034e0b5c28ec6fd04b740c45b24255884210745b683bb16dd084e07582130b8604a2109c54516ea03d45ad81a706aa15645b0805d010203e407b811f01d200b400c802b0b46149428e8f5b16c60d2c0f083350c92095412d82770ace2dbc6df80af0ed218840b1821309822d7c6d9820116e6179c2ed89aa9b7f00b4437c4211c322db2324c081023e03a43248e1b0c4238e40b18421083a13045b68dbf16dd156607a8b5b010203e407b811f20b20b5c18182fd05e6168c5b48b67034e15645b6805f20a614945ba9057158a10845b1833510de389c33b8e5890df2b145b18019003e009407580cf019a01dc2128a9916de40dc2b3886e8ab3416407b80f90606168c01585590461047e08f8b74a0a700ac118411fa0a60a44015822f054a2da482982fd05de2d645b3813b023e2a6282cc02b045d415e16280f505fa41561a683f30695414e5b0829516c941460758124884704945ac422b858608ac29440eb884603ac5ba504f881a3042826c0db01b2412e5ae80e31531108e2118a989de304d45ac4d43837a178a211c0b500f503ae0758b711dc2053c0d98b5c81d7108c0758b5c8847031c09a814d16b22d9c2118b6105e63bc2211c0c9209204d45ac814d16ce173c06b819b00b2) (ReplayFast.packedGroup 6 0x1fd2127c83d0a5e373c00d810e845f0af477c42298a3e016c0058f3b009a0a2401c42258b7e3f020ecc16f02ea06f426a41c98392076444e422380a6306c1dc4221811e2ddc62c827f18d1084e047827b1759079e74383c883c70aac73941df816e39e20ecc88b03920e6c44841c98e5e222a0d6c27f04f633720d5c80d020a040c49d41a982120ef20d2c1bf05560dba0d0c41b1db9067e05880bb03ad06760258e108143037c02580a082ab040c18a81551b523c4a0b3ce870799058e10186cc82bf13cc0b240eb840603ac16a415d8b7e16e42b1415987ea15d20a8c15102b22bbc11e8cba82b3091c11c8aec82a332cc57582411961052e1a48622823f13f407fc1c31e4903f61d6847281eb16ac4f240eb9e2e14da074c2031e55038e25484ae81bb06f436040cf837a0dca007cfa9001e033c5e4814915ad033e09e8133157902ce63b80b318aa04ec57d40b3829a04dc57040ad8b32168418440ab9dbe146c2a540a996aa2d5c2ed8b4680e30f942038c9280cf0544626406582121e8c231405d893a172202dc3f50aed00e6070809e803f026c1d684148023167c2cb8306801f02cc09f815302950026621817d16f9001e2078ec7003a3352001c00916b200440018b6d00b6003c5b78b7500062db421380eb00ce001c01c8edb16c6159c00f8b6103522d9414a8701153209047344007801e2dbc042800316da109c0d4806716ca007c5b082950e022a64120904d01d601743b48007033901760018b6d00b715145f3400783522d9400f8b61052a1c0454c8241209a001c07580cf0df900e65b4842701d606bc0d08b7316ba39742878f250a09003e0018db516d9000e00380eb000602b40074003800e03ac02d82d7206a00e43808a9916ca007c5b08241052a0374826800301d606b40cf8b7316ba40ec0ec405b80721c0454c8b65209a007c5b08295048203745ba800307aa2dac111863f0cf2016c7098b6f0426120202dc00701d6046c2114039800e03ac007c12516ea00e42a2870115322d9400f8b6116b204ec14a8241209a03ac3e3842102b20f5c007876908fa2dc45b18b730a1610a42828edb1e4900e65ac8b65003e2d8414a8701153209048268b750a8e10840ac878d023a1bf200fc01f1c922db200fc039054e2d8c04182ab16d22dd41488b65209a1c0454c80590842007c02d8b6f09020e1c20685010aca3eac1db902f00aa389c5af864b03bd016e01c82a716c62dd400f8b65209a016c15a8b5e80b7079c02d401f8e022a645b583d500ca00e41538b6316ca007c3c5883916bd007e3808a9916d60f540328b7516ca01745ae8873048e092c5af8b67003e173c28884bc80cb00e45ba8421054e2d8c04182ab16d20a445b2904d0e022a642a28551045202a45b780ab16d600ec1bd83d500ca01c2055cc91090102a65ba8b6301061c0454c83e30ace0dfc2bc8065112a0f545b5805b16be0a3c13c884080cb1514210904d0e022a6402c800701d6091c5af805b16d60f541e28e15024a1a0c0d58b5880b7015481f403980ca2d948268701153201640758e0316de021402d8b6d007210641bf824704962d7c5b38b751dde38dc3d982f305da0bd414c85450aa22da45ac85a303561a0c70a83c50de60f5c1ea8b7316e22dac81d85cf1539016e03280eb084e03340148557079900e603280eb07c600e45b984291fbe03345b18b750ace15d439b40398e022a6401c83d716e21c0454c800701d638740544039883202145b2904d0e022a645ba8299015617c42fe85450072016a067c2d705c240d2057c1f1046102ae7be81ad035e410a054cb5d208201760a68b6705e63bc202dceef16bd007e5b88299209a0f5c00f8b6120621f1a00fc78b05e63b82006c3bb079a0e442b8400b8a3e150a004d051000f057c5b6815d16ea2d940af8b6d001a2d842a3800b16e6001c054805b00ba2d6408f801f004a40c4055819f1d322d72003c05b001a2d840af8b6d00ba2d6408f8009015e2dd42a3800716d20aa45b28b632062183431f86891dd60ac45b7850116d500265ba80af00122d6c0058b7309a62dbc260805b001a2d840af8b6d00ba2d6408f8547000e39345b4856705522d8a02dc0af02be2db402e8b5908f62dc40058b7300122d6c00f802500b6067c5ae8e990a1a02dc0658daf02ce2b0202dc00d16c2057c5b680e916d2016c1548b6516c62dd404181e10a8e40c4110405b80b6038c5ba405b80ba2d640068b61019e0b5c0748b6902be2db402d811f01d6184c33c80dd01fe2dd2074c05d16b200345b082e1019f2dd4067800d16c2057c5b6811f0a8e1474071c15f16da00345b0854700162dcc0048b5b005a007c01280eb010602143c68b6316de10b42698401019a394c2b78c0a819f00345b0800b16e600245ad815f16da00b407580cb019e020c0428b6316de134c2008b750a0e15bc2a38c0b0f19033e5b2800d16c201745ac805b023e1a0c31c8b7502be2db408f85472062088a006c0e300ba2d640678b65209a0aac5b481ab0019038e0058b73019e0a9c5b18b750106047c5b2904d00ba2d6402d82ab16d206ac309869901ea389c33b80cb01d200ac07580e30356141c2e9811d06b903d60048b5b02be2db426084d30dea2dba067c00916b603f40168019003e0094015822f046215447c840a9803e009407580cf1ca1))) (q (q (ReplayFast.packedGroup 6 0xf164dd8981085611142638423137226d424589b110e61fc448e83a10212080c1e2442b93661bcc1a88981137610ac47089b5137e157c2218253180215da215c44513021bcc56089bb13720d44571855f136224744da89bd15960e8415e84430b66145c37b4423887232941fa815915c610ac12f843b08451bce379843712352b8e1fa8159156607dc2cb89348de71bcc4d94a399b6a156a4ccc5e50bbe16642cb85c109ae3b542b948939d5e2ac2379c91b088a13c47a189bb16b626c2263c4f115622b8c2f285990b8215cc76a8ff888ff1fc448e81091d9e26d2222c9b3088a224c4c089b713721bcc3f844459332131c1a88437130226ec4db891d11c2081c2af82bd08fe128c222447f9472145c23f48219e2e3bfa222c445020e186630c882096bb0f8c74b49999126246a4cbc275126b0aa42f0491b938223f62f689b8912710dc26347d99b6a1f6214fc29f1df9131e26389b0853f0a7c36c47dd88723a8a2fcc2a903ee165457444c7936623f44dd84c7136e17e44df44c7874216e45af85e117d20d5455682510552246c3ee86cf098e19ac72289328fbb0e847c2853b1126080c49a44c7888a09445f484dd0d9e375433584c5098e39141f1815b03ee0d443ee491b932e26642228f850dae1ab4230810712352ab62ba8aad0ae523f64d889b713762d744d98445074227044df8f1f11f92d764d98b5d16bf16fc2928e971e4a36942ca901496bb26ec5adc3a1138226f425489b48bf330242fc4b59805634222cac599112a177a23fc10708fd15de4c0891d137a16544da405b8aee166402d457787ea147c2bb83471ff52c0e084829b00052bee134857484530ec47a88472814f029c799804d0015016e21c834f128e147c114805b075e09ac1a1888a95df10e44378feb00612b8e2cb8ab095c314f42d14ac18b722ac255fc4391cad2ac627885de955b14ac7f74aa989e2144a54fc8951b6a405233ec0ed02490a9e7c4812480c30a9c030867d18bd2a7615e87a0953335d46968a918a8e35f20a8cc0d157608f45fe413982a21d1c0a7813918c208e45694a5395de312c09e8cc2949708f46314221953e2e9c09e8220948b13041fc461f8c3e31f23a6c74d19f11a4e5958693166128be11f8b02944733e4670874d8a8e340221cc74d087128862928c0a9437091c59049ab8c3e31ea49fc44d1b3d140e219843b0a05095e28b8256927b041478748b586ca1782447c5ed111d208e2f488228d471a8c45a417b82f62e4a49dc5671aa5235e0448ae282f72e440c0817b17010a7e328828084f309e45d042938526358414f8d4085270a4c14c8d4a913b01fc0428b8c912b133c2168fa28ce73674239461f8c3e11f423c8d828c3f361423d8d8686bf069c1af83350ce6187c0b04891888e275a0b8c02d02e1222e2d1886f88aa114c018485792ca282c18d887e908b1784283475d81e61d7214dc75d204e150a12bc6d50d1a1b8429b83dd047a15320f0c1e10536095a41cc52d04c215ca408c13d197d203650d8a45073e292a3fac517040614da34dc69b15211f9671e85c88f7b008c758406185ba338a022c061008a40423d9c84510ae080410188d68af314ac1fb85788f47188c393846e8eef11dc23c8c788ed33db427f43db891a37247ee83da8ea7145c7a0473787ea3a5a397c36b1e491c1e0f3855a8dff40342ce8ebc8dfb124c22384df0d711be61a888028c7f145c31f46f5910a1b360e3831f0d991bce0e384a31bb11bb649287db02b62462366c1031c4a36a40abc4ad02ad17de101887c812f025c70385f68d93005c80546c782061fc2360ccfd1aaa08e46964699957e04f45e5469582722ac2344c087051d1a1e44d828e8c9b0d3432646818fca2044081893e8cf30094087467784a2324233ac513036619622a9c0ad0556154a32ccb9903a2144a326ceb7051d192e2cf83a28c93408c6e8816e8c870af4074463f840611fa31dc39f00c90a86494831f10fd0a76150829d1a2d152e2a58a008c7305f42aa44639b363eaa1e2c4631e0a0f1230ccf0505a518561cd80648c0f0fc472d45a7836e3a0a17ec02b0c0d00060d38000834b0bf40d241918b8e169a050c1910141184e03f8b8482ef06e40bb460d81c2406a010c2c70041181e00c8db68bfb04cc7d345a78b4e1d4a2f8c4fb127914a6161852881bf037c74d40dd89a603722f3c0511bb91646087811300a63b2a2c2c02d024e0bec1818e868b0703543de455983763b6a2abc4d31b65155606a87068aa716643bb45518b2e167c0b34527821a042c293454f855608d2254c517091e12a22a5c1c7100114766ed8d9689f313e42ef44a98952371a286c2bf05cd03e6259812501da03e42374123a006048c23744af8ac20eca254cf010d5507b60f6853f1ce911fe29a8f17078910be5eb8b34885713ec26c84d5037638a2211c0cd09f2136426a8e8d0b32167460985e71daa15e220cc5c1060e404c1854417944228bc511849b14a510460c981d4880f11ac111422184422ddc5bc43ed94de1d721f5d0011d0d0f1e10e811d05d1055608e8154878b0af416943a386120c2c15580ae872332f46328135162d0dfe0ea814286bb190c1264349857e1be201fc03f0746181c04a42ed840e0ad6368865d0b2214d2158ce570aed0a9e6708cf505c2317212dc13502722ab212ac103020e) (ReplayFast.packedGroup 6 0x24aa0d7c5ad09421724382865d129206bc2d684a10b921c1432e89490afa1a9c167850d04aa3c4a286c7db127a2482167c5ad0942172438286d11e0e0e6428c865d129215f43eb87030cce171c1a68975184624642868f27059d25d632e82bb1b55252625085ad0b921c14368865d06a21f5e3eb887f11da207449447d79dfa18fe4a487310402232a276c9c507ca275a242c2531315112e2f489d285cf3c4c08187d6835f24a418a87fc802704741738485090e112c22381af002613b2167c9750b921c2434687050da20b3c1cc8f07137627a46c98a06859f25d42e487050cba2ddc28c863f0afa0b3c49583150ffd0b3e38486e10e060b3c571891c96ef281c5bb89288c7f25d42e487050cba171c28c83510c7e312c49586cb11dd312e38486e10e060b3c4918ae3877e2b8c2a44b778a360b3a2bec923062a1fda1e0c51b0afa0f042a44ae38d62199c2ea811d05ce121c1aa8e0e859f1c1432e8703059e20b2547cc8113f922761c7846c878b0d8c1e24393885a0e4a411c823151d0c5618a8f148b4f039c2d342fd805a0bf2304c0811139058e1908162815715ec0554021804e008206dc0db0c11072e06d81ca8f8f0a8c3e34a698bd229a21fdc59908fd046657183fb019204645bb4c478b460e2c2348fc297c717a4252458380fe160a173c11d17c60b9a448c89113a9310e1b38f24987b031c27f47d198de04f459a469b8fa21a6a5c3c16b09b52e0e01184d89297252c5c18b87191d30be27b85e492eb16a44ba4a17942e23d22aac03d0aa930562f4896c982702445d04b81857e2e024bac5ab0b5a25d2606cae31d8130260708e908f5f2ac43d74bf7982a24a25ebc0ed1c7d197e063865e91470cc44514bcb8b5616a44f54bc98bda23aa5d8c36b1c552e462cb859f0b3a0e8c0768125018e06fc5c84b9b818e3a92534ca6917b50486090830a9727226c2b94b918a4608c40084b8d9e6a08c2542c43b08660332383c5c106da1c1a056c0ad015d1a6e34d8a8496ef1cb42168ae296d30fe4017826c83ef07dc2ba4ae3889a403a427c69d109d2b0605a8c2e947311342d14a3586c20d8c0664a3388a611541fd8fe509b110ae160842a937f17a44434617884e185a4dcc505037a136a4dbc59d0a4e11ba215c42b20a9109e781846e83cf109c0f349b183860332470cb771c491b9e160836518260c3c27b8a97024a0d2c0158f5a8c33110c08486188da71bcc2d1463f892e270229cc02d1fc9128e1fb8570892f17a40aa89c288731204758427394723a5a132cef304e50556132843902aa0d946eb43c5858207040de9055061d055621c82650b720f1435a84b3069e25640aa87f088730f141328539092e18fc4dd84a30b7211342db85e1171a2b8c1b58ae906a615cc2ba859f0a5a2bf411885cf083200640858d330871125e1328539092e26ec31f86d30947260448e8873094626fc15e831f1e551b4e2dc8ca50bc22fa41b6836b16d114e624b89bb0c7e0f1413285b90da624cc29c891d10e6256480b89be8a732b8c29c46d39376125c4dc8959136a26dc48e89bd0da621ca29cc5df0bc20dbc05b8f80892f26ec31f83c504ca16e42598ac117d2157c6d38311130210dc24b86e7136a24744de89b1137e238425182bd0b6614e224bc4970bc126e67a18b711e4918fe13283511376157c31f8980926713ec51981bb0e5918fe48e89bd10e61b1c31f4155936a24740aa89b8911b13fc2ef46e7911a24cc3218a348da7111c6fd453984a6146478483e50dce14e43694b8d8b7e1f6629287d91d2d2e0612986d28ed30aec3d0411f9e86047c3b44265970226ec1328b8d069a27044da88e1123a12742d5820702063d2416a4b8d938209945c089b5130224745c2c49d0b56040c7e64b8192362e043f889bb06a22e141a78981136a247447086cb040e196c333850d06aa3c945c64b85863a27025c0c7f1069e25644dd83510b822e045c28f2513020994470891d040e2e3615e87a113792e161aa898104ca238448e82bd040e388c32d866b066e094c4df4b81898e10dc2fcc5e10bbe125e2fc8aac82ab071c24b815496ef056c5fb4b75890611ba5b9c44d1d823fe42788c3c96e3070c32f836e96df06cc0944b6d98c22db465c813d188d2db66308aea8f5f3a741b9870789ee178a339c2c90b45128e4a4891c88ff16742d08706878b26cc1e2847f137626e433984a3123a0d3c2af87f1137a042443982031da21b5c36c86ad0cca1eba5b5c33f15592da627f80b916c519ce23f891a887310e433948d78872235a281c4390a05222e21c888a90df10e443745e78872179a293c4390a4d156621c8558856310e41584b6788723b625b2c4391fd12d8e21c8c5296c310e47c84b5f88723aca5adc4391c012b2e21c8bb094af10e47d046f788723dda218c43908611bce21c8f7a859310e41644617887231fa2bbc439190d12a621c8f3c891710e476d41cf8872073a066c439019900c621c8030890710e46ce444584c6111223fc9b5088626ec23f83c51e520d3c3f8810508ba1aac36a834d0abe238430b89bc88ff0f144dd89c1069e1fc421b89b1074226d425489bd1e863c9426e836509062562222caad0bbd10ae54b8308878b26cc4dd89810856111437983c5158226e42af89b5088626fc4de85190b6611fc5cd891c884713c47fc8a5709b1)) (q (ReplayFast.packedGroup 6 0x97c145c2b1070e3ae2139c1810026002c1a6827309120a2c5b9849485170ea4339801284e70604009834d05162be4139428b8026060428f8b271d72171c58f8329103225d42b984c713320a2c06e8b9c98c306f40664b278026002c1d48181069a19ce7d5825f05632c9c75c41818aba004c0058c530026002c4ba85c710320ca44a381810ce629fc6e28c6118f226fc1a982b100922aaa63cc4c7006d31664ba85c710320ca463746738302004c28f800b0b8e251c1d483b118c219cc00984c7092906062e3801310320ca40058c5914fe04446e2818118c226fc40c83290016251c1a982b1009212ec62742b185622b2c437834709b531be4df8c699bda2aaa0c0cf3312ea313426384b5030131662e380130016147c4a383a9076231643398c6098c733346278c8c8ce711341a985c50ce531860098c5f989a002a62cc01300163ccc28f8b1f12ea171c40c83290ae631342638353068e2e7625e8b9c98af11947af4c55955626fa629c40d1d71313e59e8cfd048e3552626c5011d71312e0d788848f8f021c18e8ba70e411e663c287988c6f32343e341e19c9e18dc0f04b2d8fa6227c0488842963b079458e8239165931062df8b12973b07546968ccd177a35f46ba8cad02fa151c3ff42738a3e16fc139444584c62e742224bf393a228541f289f897e33bcc4cb4bef8bbe40642f04beb96fe004a5efc01312d5217e2f6885e83e708cc0f781f30ae52f660098884972f031c136418183aa2ef46968c2d199a32340c087e7043a1ffa5bfcc911e863c9412f8b7e96e3037c1474935926a2cca2a4c3bf0a91299652c8a65077e28aa599cb330bc114ae5f48b711bad0ede2ce852b076e11ca2f1c5c1061238fc2f14b8997122e5c0014b9d8b2e15ca5bfc4f706dd2dde10c85e0920712fc01b871e80e301c44814b438ae615d429583f882e705cc0dd8d42966739cc2ef4b3199b62d5c09a8c8a965f171c2f48c371c0a0f944e94b2980520ee47b542b180620fdc15844a38ace022c55f84a300612c9e7f783f90bca03241574af98b7e3d0c0f185e094bb27dc4ee8bd90ffd1f1e57c8cc319b632fc66b8cd314ba0f543e34af395e6200a592ca41143a0f9451b415f82be033258fc3bb0ae108de06582369627149413947d187761f44589481390260efc4134b1b8366048a42ccb1f1636216258fcd7f16860f5c6c0413f827e144409b4b1b87b20f4c5a249c39e4221bc26b442f95e210bc66345498a2e152476685348fa314ac2b8435793e2257c1ab898682a7270c2f489c0827f054c09f87d095e7071c501415398f62d1c09d8d66827f04fc0a98ad8885f0f54664414d8b7612f209bc42f15e6053409b8ad895e7313c09d8af296270f441dd80cb03ed2a2601683f715c921665a383d51b0520b67198a88847f08fc42c8f2d049620b2571c5410ac5252e4a58a9a8c5b18b44634a81954a2a6c1ea8b8900062a040be8bde95730eec75c4a8197de0f545f84a29956e08e455c425b96fe096c5ce4a1f825e310250dc3fd0bbd275e2918542929705ec11e894a92eb07bc7d549119c4224424b4c055076d1c962588724827b25a4696813d18c925a60a9813b18cd24ee58e83d316351ec66488fab0ac518066da8eb88acf15cc2ba808d157d0c7618e87b10c022c3218ecd211436339a121c5e9112d08fe121823f04820c72121c2431a7e24ec6ab42438486159a478cf9d11e208fc1218b3091e32c841258d2085bb23c459042d992d20b647ed8c7485b30b7416c8c7a92d33b4c69a49539aa2353c1ea8b28929328a45408a67091a2902478cd3907aa34ea448c24b0492090c66f4567965e2ccc2b38b2490b334546918d1e905b2c4c58f47af89120f641eb8d5b048e3412392c49b115d1c0e21485128dc339745f4462d913e0f94459458f9ada2cf41ea8d748afb0e6c1ed450d97e62be224ec49d138d11862e08ab088931134167838709b5108e7dc842309aa16643d743c78e06146c7e843c18b1e118218ecb3b1682159c59342e98dc21532173ce6511210b3e2268f930e59004e00982bf896212744da4013802625a415f831d0b5a1724382865d0026200418a892c857f0c742d685c90e0a1974009888306a223c440e892c840b080c316401380260afc16787e710b20c9446c8913040a040c0ff82d50cca157438589670b521722167c2bf00261284102885911b2244c0ff855d12ce0d3c2d487e512a5081642c8913040a259215fc01306a2244c42c83250fce040c1a68953129e3f32102c2031dfa1b6436a86650e1207f6166858d0b9106be2f6887c8027004c0d782bf0b5a0c742e487050cba07f4102891d0b5a172438486e10e0a19742be855d1256146c1e042bf863a16b42e487030cce1c1432e82e703fa16b41a689190afa0afc08e82e90aba0b3a173c1fd0aba199c173857c878308741df854c85cf0aec18a811d17d5081640e82e683fb212418a87ca8027171c0d7850d069e0d442ec85d30aba14242d684a10b921c0c33387050cba004c0fe8919124624ac15f83c683fb0aec40e88e7078e23ba009c5ad0b921c0c35886670e121b84382865d0e4a1ca44248869106e22044398879143e07f4102851b105a0efc1e08449002524f6086810b16bd1f5e73b82348a1b0d441a785ad09421724382865d0b8e17b461088eb10fa3e344c542cf843a) (ReplayFast.packedGroup 6 0xaec3d089cd042217a437389d283f3247c0b1c4a1002617a40b1811d03f60c842f68211093a07e44b182bb0f421a9c4ff41f98026084437381fb10720cac10a805100aa11cc2b482bb0f4227740fc89ea8ad325740fc895e893b004c60a879f05763f4c3d08a128643004c2f4811d0b8e24c44898c21098e08443ca832910921a9c222892b0f161bb40ba8f1a82c71f6c19187db0bd204740fd87e7100a0aec3d087ff1d1e004c3738210823b00540b189cb02c60054494811d064200540b189e90ffa17a450685c1170a22d44c6411d802a058c3fe892913d22fdc08e88ed170a1272195c59d0b29047600a81630ffa2fdc13b80910b8e1ff40028965125227a41958103023a000c7fb8b7c893b0d344c64321864221fa247c4e70ad1058e7cc81630fe6247c24e89c7091e040c2d588e31f9a0d344c1458b8b821c1c652858a844b0804142416382c608941e38163002a17a45618bdb069a23d439184bf82061eea0b1c66d097e1d0400a8163057a3cac10187cb0e463c1c36c86651f95058e28c87eb0206058c4344741900226445c289ec8cdb08942e387510bd219b225fc565044a00542e387410bd21e4c33682030f3e1da425f479f8bd226543b4c723045d12fe2e085650f2617b425f898a8e83159411285ed0f2626fc2e08bb10bc2177c1b687dd10f919b649884ef1841162e5d8858a844b1284112866d0896256c009891f04060aec3d086a713991b9e7e98b7e844b089433680150dce080c10286610daa14ec391c39d092d1b9e00980150b8e2b0c2b186a7992207bc62042258cda004c00a85c70bd225b41948913040617b44b18959073a158c1128cf68cdb1e9443a85c7065200542f488870bda21f433685e30ac519b63e58731106e001460945e3869a2faa281c39d045d123e103832302060bb416a87050cc2172436a8df688330e74513440988de109c802846c87271134544420586260812173c59d07250ae621b850285633c8457740ab8b5e02aa151c2531de90a2e28d856883f3123c15841af8b8e158a0d2cb0507aa33e2053c2030ed100562ae8f99014e0d4414580a7035e00542a187850c01005615c8015014e0a8c0d7834f176209c42e38331076201d41d482a30516029c1a780150b821e1437984bd0dee14f401581f9188e178c0d2800e835f0a2c053834f0b8e00dc2e385ed18422f240d789ff131607fc2d487e48573029c15180150a3e17045d88fab0bc215c42ef8365112a0d446f242a38b8e3094145c28b002a1c1c2e08bb105461e7c2c542a38812029c14580150b8e0b9c2c387050cda0a8c5d8834f0e0e37b419884ef004e009411884191e722aac15c83550e462c0419b46918e0e162a173c01505161c1c2e085c717623f042c58017005202c47508f4505cd162e3ee85de8b0f2f2c2e4442b954238fc28944098016161c145c421014f3e64053849505160054053840884c30efc5e040a7802a029c14582610b8e1c1c15183b108560d4c1988ded09de022c0128b71021e04940a144ef8b8212fe7e087071762117621e80cc88572ec42e083650dce0cc42154261802a0a2c2e080a7128e002c28f83b107521bcc2d18a3909063eac13582610bf1116e2f689c88813171c2f68c211d1e27fc08185a91f9a262c1e3c3651c550a2e7b785c7184a17a414581910b921c1432e899512623f2c402428b814e17a400a85c70546274c145834d03221724382869107320f1c5978a6908110f1e14580a7075233541d88015058216dc22682cf078e1ef45c3834716be00c427781f9044e10f435d42a386620a8a224c4bd1d950f1e0b6844885cf0cc42c5428b814e171c19889bf00160ec403a8fab11362aaa053cf991e3e0054053867305160d3422d85c714aa11845e589df130a277449082e7078e1722145c5c7002a029c339834d0515116e78f845d0b56110c2e487050d4e116a145c00b17620a2c26384be8ce72f8c339470f88863f42276c5e913c5117649182b10fed029e2e38a310b8e029c01b845c814f171c7bc80a7002a19cc5e585c108c23f042e48fad0e0a1a9c52e82e70226116c1e789d51366277c49084ed04aa0efc61c46738b8e308c56e82b117b511766108e8f0562295222dc45b08ba3ecc08487f107361fca25fc1d5001637b41988a31006e12fc631464b912a15c22cac5950ae104460658dea814f029c1a9801506ca002c28f85c706622e4c5188c6e814f00542e3800b1b8a0444053851f06622e4c5188305175206cc0dc84bb1ef20e043874611877e18160f28b1d161518062ce893d08e5162e2ce864a88ff30347608ecb070e0462231c2091d7d09962e183f304e20994065847e8547150c5c88056802b118c00a82a3120a0c8442f42a3802a118c18b831b0545118e00a8463035d005600a85c70026002c2ec8587898e3132231c5c700260ca4005897518d110862e385d8856304242c58bf90b91089611285bf1d2e2ac478842a38bda2142139c51b1b75082641e8118802b004c00a8c530015060610486050c210056009800b18b2005413980130b8e31e4158401583020d34009851f002a180457c8c0a802b004c139800b0e82118c28f8b1f1b8a0ac42e985650b8e131c2518329103212d40248cfd1a5a35d46be8c4f03ba108400a82a30a8e39ac2c342b18302004c7d58263002606040058fab0026))))) (q (q (q (ReplayFast.packedGroup 6 0x158421683fd1f72134c27d84f1051a00245d88eef1e710026792878b0256004c40c832910821be470f870d0bde2704797842f05c2002211dcbd50bc908ae51f8a430af629020f7c3250e6224a40ff88ec839f1ffc0e389fe821b08ec555401f821a004c2e18351064a0d3c2e3810d002604c4298821106620994674801f0bda2f242428da2803f04340098531003e07bc10885c706620d3c132822b0bd237b469986c9026233a450b8bb11e863f0471f81cf028508ae00981310a6211cc75f8cf70b420ffc75a8497073a273a0f7c10d002604c429881790b8e0d441a7818d032e064c108833100f209941928b0519d22e8464c8cb5026a31740af8cf5000233ba0afc1bf0cf905361a78270803f04342e3801f089a16dc636801302be2d8421b814c803f007c0afc59d0a2a3eec4db852708e60e641a88489021a004c09885330db21b5433287090b9216342d58325059a248a00fc5c7003e10dc0a6878518da2d84190414d874a2d2200fc44f0b42043421b81e70866100400f814d090602ec27f8f430f8105361158320821b0d3c08685c306a21f62086c52516463a5c64885310b8e07bc190855b094215dc165846b021a00bc1338ef3029a10f421a815f1f5d04360868075021632440f78577065214945918e970a6200c410a838d14423fdc5a4834f1ee22aac402813e859714c41908e970942149464881ef0aee11cc6998e09059616fc565804916ca171c19481ef18a90b2e2d1834f059515de2cc8b128ab72bf46d2855b0b32109c2368e090aed1c7e59d8b3f09862b9a34dc71f0d3629f20f4c84f10a207a41a78e7704d9213e1088851109e38340f485d90a7e0d3c2a486311fda09b461e85e490a310dc70681e9042217641a786311bde3d8c7da85e5098e3fba427c34f1f6921065f3886712fa25bc4bb83bf065220642b1835110821e2c6a88d291c3e090459c484192de25dc194881910ce15744be83bf17ce157467c880d1a5208cc3f8882d8c1a1b4a406c2391aa1202610088668f8b14440a1436f816e02d41b7477796b207aa38fc69b10591a5e093812900322dea34ac7770d2a1a5c11c8b1d08f62b4a34bcb0b08f62b4234ac1e5048e090468e45fd8e3e2f0c34a85fd0d2d1a565e1869515691dde3e2847b18b6292c56a461f8eee187a09cc139063920167bf888683c7375c0f18be890031ebc3e283d316551fce41f8cd48d331a147c04637863a18da099c699029204cc56c47f183de0a3a271c4e310fd1f1658e8cf08f77153c6eb458f879e0f3405c8be0843f087c2c747a997762a9c1ea8bb880bf016402f8b388f3b30ac55e83d518511da672e85de834b069467b47258b321da2127c24f0b45107e694841f1a5d1ac6046808b0e7208fc3e24261912e23144578b2d0e4a0982098c6b10261018e03189e08e572e241c083d315491b4e291820b0a8511c62ce891509050a8641e8470826304c4150445f8b8214f422f46b18ac228c21c7ce5d07760f341c784d48c7f16f43d446018b8217847d585df1d720db41b28ae9085a133e26784fe82d3113452381688a93147c559449f893e28921c9c53d0c01092e226851f14720e4c11486f2842f085c7f8880884930924125445f876211941d486d287bb170c31f431f8cd61e7472242579b4233b20a3c109114904c65188131028e14c466280b1002e01dc05e80270abe08c411d41478e5604c60a38131062216f42e884b30912157c35887f1073e0c7c49182570a91051e18885bd02621744259855f091221dc4398881073e3e1436b868f0d5a21e422183bf08be051c1ee46b1863e248234ec87b063e249212bcb53077e16cc12b4131826216f418884b70ba114765168f84826304c4298869d02aa20041a68bb106a2157c0ea86e10a3a1fcc18f892300de071c2a483bf0e022bda28ec8490abe2004298815510f2220443485170a3a0af443a86fd10f624cc542469d8baa17ac40045b18b5e16c445545d5910e0c7c4984549863e24aa12bc2570d55138e43b839f10e50b4e49682030f75076e427869d0402233a09dcf9f1be23bbc18480c7024904c6192855f026204ec370853102aa084418f806f124624ac1df8701161504ee400853104221fc418f806f1262248c49585b10a3a15241df891f0baa076c38083cd161504c618885bd0abe1744298821102621b842988155091221e444085b31da20efc36786b117d21c0426e813b161504c618885bd0abe17442448801110e21244398879110216c42718ed1077e1b3c36c86b10cca121c628813105a5200643e831f124d1fce18f87da8fe30c7c48e47bb925a081c42040ad8b7a02b4182424b97fa092c55b47b18bd61a8a124c24504922aea11dc23b112228bc57f423b848a08ec1248b148f4b0a9c6e7812487ff20fc1ff479f840e15223b4c59d0b423e2a3a0c6d11da104ee09d84868a3b0e7428e87528e47123461a404d809a00e220cc61910690e86298880d07421062376c5c1116a17e231fc93901da3e7a192c5310c7d0c8e192832310a51a261b68a848cdb0e7c1ce89c48b2b005c59445698bc2177c0e18a84893b022c344432b86a2058a190c0130a62171c0b18437184a0d3c0ae89350f6106be0178c1882c7058c00986a70a6206ba0b1c5c7184a10dc0b141f9840e1f920b1c53102c6116c0b18ff3002607e408e81fb12b6) (q (ReplayFast.packedGroup 6 0x4c518832902f63bec65a417b8fc620c441587e9202e1f4a0b2ca3b0695011619381428003027c0ac803900460fc42ab81c3149a40cc063834b0b36180c163859f069a0d3c14b81b7038217c4279840f064e00045188fe70abe183c3d8816502f60184022810d110216c442d886510ba21840e98846800308b40698c9919ea33a46778001174108b632b81ef008a399a01cc09f052e00e421d80c702d609c431784d88073027c0ac834d086e2a1401c8c431f7e0d04144822d05590a262af801314620ca428a8eb5142900e6542843705123efc1a2834d013e10dc5428289053a3efc1a7856306820ab415b82331fc6006c22680391cc2105215bc4371f7e0d041a7843b03ae05b415b83090b9e1c042c885fc856f2a5c7df429d8b323ef426a4297802e16dc594427182d61aa45c3424f901225ea124cba711e5027e1a78343013e0fd4011824907ea40cc206843708da3afc224855f0b96093a124c343013e0fd40119033069a0fcc1f883ef0492031c05a81c1036e09bc779801b07960ee403b82970ac614a413842978b9617340334249813e0fd40118249086e3ef4144c15d0e2909c651880130652145408681a5112d09260458a84813f0cfc1a384db089a114c04f8415086e10cc1dc801b0491027e1a6834f068e0cfc21d809f003610dc219824989b616742cc84d9156617847ad80c70a09086617f80ae840300dc61641d38af61e7a0b8c1710c65072e10e8034838b2ec43448e2a837f06841c28ded0c0a0bd45704071870a37b4015852300e211942d182f5110a068430241b9902e0efc40341a193de0efc4e040719e663b042378399189a06845d388f91202243c488807083430fcc1388219018e049416f41618b8e05820cbca631eae0c644894165906e232c18988d882c3058c42b40a990b202a45da83d51b1e176c6c8413d968209046ab40f79f9e2d02079c81115d9038e42682011199036e815824917fe30741238abc81b3284419181ab01c630b2068c2b701b6194a050c9b909f90256260840081271304280403f918a158a01dc53d01e100d642f803b197a00fc58b8035027a06cc6968149012900d601d8cbd0a2207540bc80a1175600fc58b803501a2016403f803b197a34c468d829901b2024c2ff8e1d0b4e066c8148d2e81b309dc13d827f1a2e07a467040d78226043c079846c814300ec65e8195007632f442f8073162e02840e985111a5a04f40a482e3181d02860398b1700b21834693803b197a066c0d881b7036a06cc64e8d2f1a4a3194040812f181e028468d8403081e036414b8d2b06fa106c30581a0812b39f4607406986a2084201dc03b162e00fe42f807a8077071403481410722303c07680f70076049c09283dd01920f3a01dc0f700d207140a78d2d112234bc0a08c0f072203b406b8d2903963274144816102261164235872d1a4e3cbc01d837b021e20f40258bab02fa025401f8d2b08063eba0b0c1bf069e03b403485ef1a4e3cbc09382d717ea0c1c0b285bd097634a41bd803b02f206fc69280c9018e327420f8d2f0346035c02c8459032e2eac0dc8095007e0d440b08d2b08062da2144c069038a214a0e5c069038a2a5c1c840f780d207140a78d2d112234bc0a08c0f072203b406b859b0b3e03dc5d5803505120b5c17c82c1058617bc693833506be34a420f829d116a34bc0d180d702fa072a14ec0c7054d072e69280351a5e01640e5837902c3345c14e816086f301fc13682771a62024c152863486bf2a5c64e817d012a22aa19ac0ed0bde349c01a80691e5e36d470c8a971a5620f464e817901290a2603481c50282303c7fb8390839722fc0dccd2500fe01647368e150d060a5c68d40f780d207140a78d2d11220504607839101ae016407b8ff70372327404081bf1a4a031c02580871a5e068c07682d705820b0c379810f022a0de40bc89c308d6072c68b829d066a05844ce84c31a560e34694841f1e5e0f0a0b0c3350102139419a808102c20d7c31084e88397349413682770512346c08681cb10f6137c43c40f7872203dc09248c58a820432448ccbd11222c5a45fc5ef1a4d22d654b8c9c915736d46954891872205045eb8c0e90bf039407380b5162e32f4429c391028219f460748518b722fa473985e0890b081c242484f9e2e388a425c5cf1abd1f363e681031095211626d87c19eba21ba3c2ca59134601944a14731891621121b4c369185d0f0635683c08d6f1fa408489708cf71a5418e461f8c3e26aa319c4d31fdd02561be8405034219ec04a462f885226c22f7c46b17a116362e78c848aef11941dc455b80363a02299c4c109f9149e0898f950d0230b228ac5150c65128676184a08a2b12843178ec311a9128645f862f1215121e38281fb1e19121678c8e2287ff064c1a9439580120b2e2b0815285930e0c7d7428d841a082c0184267864e16f4198412985920d2a004c00904ce150428f823b0bc216e42e085e5085a166440c8329051a142c28784f708da04a47bc8bc4851b304427f870d089212d401b81291789099e004851f04763eac79285e5085a0eec2a180151e2213c41cc85e10b723c942e08d9b0bca13742d28329021a231444b8867115e099c1df8d9305b61adc2434267912e22bc24988b884cb0c74596825a8477387c6f6854280133c94668823b005a0e1c1ca85430bca) (ReplayFast.packedGroup 6 0xfe2b0855d003a02940098329146210d421b822b0a0e004c508850b018e08d45f3809f0e0200fc10f40a58ac2142c21a855d086e007403885d9014a0d3428380c70386070406d8f531dde08c4416828e81b72f9c5628275050e006c00a8075142205ec04f40a580e210d405280c70a0d029621e84370ac201c42ec80a50a1610d42ae8047003a033431781bd03822f9c1a98a4d0092207c7528ded002a0994508809f0d2a27ba04fc8c71192036c457407189ee2ec43ee40658d6e245a02dc9af14d601944a84047886e1584518850f0a2210f421a80471b5a15042ae8561003a016c0388def079a03ec04f815281f70da42f283651be20d9c19480130d620332038c0471b5a016c288856106a607340c9833114de0494007405b869a01c400e8a3d19aa0d4429c805a80e30d34023850f0a2236b42a0855d0ac207ec00e835117ce03ec2ef85e5112617041aa83290026087c03840fb8aba2f9c02385111b5a15042b08331043e0b2a06fc7610e321dfc19c8750808f158402340db8a3615ec61b848f13a102a62d785b3150501ae290854280b7143c21a8437170628cc26b405599e633fa023c5110a1e1c04023834f0bb20d441ff83310bbe17045b7800e808f10dc00a87010a1e10d421e855d003a077c0e888d7036a06cc2f28331008e001406f834d0a863d3450c813e808f077c28785110662011c07d8049846a226c526404786a60f3c1478ac5021a0c1445788c91efe187a00ec43700b6012400e8055148e15840238051003212ec2898e3f0bf90156024805b003a291c28f80550ac2036c2ec804700a215747f683cf0a22143c7d58eb90c620e547bc80a90d0201aa00ec51f00b600747f683f91d7104a64078817101606e42be40db80923eac75c86310011012602d851f0a86013c02980490ac2157400a8a1100362e4c09c80191fda0f3c6268fab0252036c26385d881b7036c0b58347172e05ba094c51f0a863ae47d5843d00b60ec40278053009215842ae80151422006c5c981391fda0f3c28784a90bca17640be80db04d204a20bec1df04d905ee33d89ee827304e402d820d0a3e150c027828f04be00542b086f9146201241cc8351122a1574508801d1f860d3400d8b8d00323fb41e78eb90252144c244878502d63b9c1ca83bf0c0a0f6c452416b929600445524129946214445ad81288273016c106851f0a86013c147825f128e1f742798c4c82533de4451405b80ea016a016ca1d11ee201c0488a2b005a2c0c49b4071900e266c49b8339146d016e02d850b00e103ee086888481b71f4c0dc860480e3147c7f68fab1d72036c7d58071050e38ea038c05b0a3e3e5c750872d152e3eac1a38543089a15842ae801514223fb475c843d025217942ec889b00e20ac407d8c57060a06fc44240718a3e150c235801514223eac44d848903ea20e462b8071060904a62ac86310a863ec41c3872d0769016e02d851f1fda251c09c8b991f5605ac46b81291f2e135c3968ea910dd05ae75c805b1e6a0b2479a8fab04d23e5c79f83b502d504e6287805b8ac2144c75c805b0012176409c405b8386016a09cc55d1f56226c75c843d1112144c2b0851f1fda0f3c4a3812907ee13cc0668f3502d615041da80151d82098433e813882d7147c71d854282533ae47d5851f01b731341fc8543050e0e0a04fc331043d016e28f8fed1f5610f4245404d802a150c5088817101e0e640dc8dd2805b00640168a6f1d4100e605b80b51509004650888af077e225a000c34d00020d3c108805b0072008c008403980020d341a78211007200462a08010807310dc000834d0422016c6f7808d07de155c819853f0aba158401c82c10b46170456085051736008201cca3100261e2c5ec83291422072c5ef4021946a2932008c04d08290006000805b00020d3c008802102da1574009856114220ca45188bd917be087401a82330072006c03a4039865208cc2918ebd0536036a010c0010022004c2ae8b830ac228c41948a11004200e42ce85970a423f8c7428035013e221201cc55d00262e0c2b08a11065228c475e8543074e0ebc7428039013e00d46cd82350a9e02f4094409f847a1d3201cc39910ce231c44b8855114a146c15d8723115d00860008011170615841948a31069e00e42fd8020807315740098561142211341d5870109b636d44eb823301ed0086000801100260d3c2ae8a3106522844010838f013e00040088329146200e411d409f95e22b9c5538b3902fa06e201cc55d00260d342ce85971fc610dc01b84b51f6e1b044214021800215740098a11069a00041a785f30aba0e3c0d08b38802300e40008433087600847b58543146a39fc00840218582000424083a7075e00847ac84db068e05b453680308043000424083a7075e05ac21d8433086e0d342cc859d09a20f140108fbd013e2ec4137416b9e42339426c84d500620d1c7ae4039800215741a6889b0072027c0b580890ac22a145d888d2813f1364526836503860d8415c403991360e0c0118557206629341b082188003027c0ac834f00720fc40118557206600040e9817b0582293417f8361200e08620bdc023206608b42fd840f02f508b6116859b0b76153c1a5422d8abe3f8a0e9c34d03dd06de3d988c1121a07fc4a640018002027c0ac803900460fbc14b8437150a0ab41b3850482f7))) (q (q (ReplayFast.packedGroup 6 0xb7449d83d907ae34da0dac1b51b2236341ea8b56836b06d46c483d7169906d61e983d916a106a61e683cf005e08da0d3cadf16aa11f45a741a3803a158a0d0c34d04ea0a3a007c331001d06460ff88fe830738944c5417f8e02039c2fe415182a228a4123824117f503ce0798c4882fb32e4575814917c905ee11c8b0882df16e4446416d9ab61a4a0b5c027002e083a0b0c517040a080c78c40d781ae11d20afc5cf19f103ae084820305aa03ac1e0866282a7080c7e4413f8f9a041408387c8821f014c41e810f00762a5209dcbb10d6904e6098816082530e242bb40fb8f161fc2076c45b13a1037e076842a81b7022c3e340d589ee1f7205fc51f076d02ae151865a8153040c0c1409f8d32177a02fc897048622640aa801d111d01061038519057a094c711833b0d3e198432d80410c9e1ba433587b5050215ac2b68e4501aa05fc20282a5083a069c70b405b84a604c4712831f0cb5015e1ce82030e6a0812026c2030e81008e2788ab10b3213545f4802300ae013455484bb098e10dc3ea405789e21094449404d89e2266421b804d156213c42cc84d5107a3352026cab10b3206347fc402388c2131c278804d036a2ac42cc84d51ff2008c1b783e6809b13c42f2404784aa1f6a01fc24f11b500b675e80148043102c79b8752803b011c01080bf0ac2007455480570975007605f8021086e0074016834d007e11fc285805f08c500b621a8021005a007421b80bf1f72135426d850b007e11fc760842702da043a01fc5610aba02ac508803f086e02fc00e8e891462027c1a689d10152013456e839b13de29d424686ab141e016a04fca31110a274456e8c23073623cc0ff89ef091a06a2026ca67129224b430a89ac807f02ac2b089c0805b15740558561142202fc0108437089a00b40948806805b00842ae80ab0ac21684023859903ce00fc2ce8453089a10dc0168ea10a86013c6f68053017e05ac3ef84bb0a2500b6010844d017e10dc3ae8c090042158422684bb0a82168402380210b32079c226845308aa16742ae80ab0ac2284405f84370a261f7c70f809f051a00b45408128807f168402380210b32079c226845308aa16742ae80ab0ac2284405f8437087a10d406d851309e61f7c35d80bd01be00140268541053600fc016404d886e02fc2ae859d00421154229844d086a10f402380db0a2613cc35d80bd01be00143ef84dd0ac202ac50880a91d42150c0298f790702013206fc28d0d0e18342a140db804211345a540bf817e15842ec40bf8042007421b82fd06a20d3c2788435084502ae010801d00261184210801d0b8e00840558a310026118433940ab886e00540108a47089a00740558473107a0824087816d059d02ae21b85410029017e010801d0871015e0108437003a13c43de8eb10902118a010c021008e144c2b084bb0aba15843808021008e00745f38a3d01f6015c5188331006a35cc02f8cc9167235dc6a88085083609040688d65028230ac0af8f6680af1c042ae8021008e2f9c07d8513003a28f42b084371136054c14985d900ae119c235819d02f604c41988bbb1ae6017c6648d771a8a35446b4841b03463a5202bc561008e00842ae81530bb21c0407d8513086e007473f8057002a15043c5813b08e5015e6c58be70156036c02b853d076211940a180df060605ea055ca11043615047778c0908e6031c6cf8aa5106220d405f80aa81f7158419880470042157409c81530ac204fc2898489086e03ec0c8801503f61e2c09885c90e0a197409d8473020205ba09dc5990b42114409d40fb8ac2157407d417b8b8a3f8a0a9c5df0bca17042a74139827e00840238513003a28f42ae85610e0210dc09c832f02a605ec508801102fa119c0d085e5146218c401a823f043a25fa0d0c55d0ac214fc2ec85c51b82168a0bec0470ac20cbc38084731806050a0bdc139003a004a0a9c015021a004209cc55d0ac210dc09c81530ac214fc0be822882a704fc2b0815302f6009c0128bc708e605f6198872482f7054c29f81fb026204fc01080470a26122400e8a3d0aba2f9c2b087011cfe295c01a872502020e5c3798f8b0b4a17040bd8a110022270407b824112a505ee2e487050cba05be16a8c2282a715742b08701086e00540088331021904fe2ae8561086e150409cc01501f7068450840df8b461bcc7f140bf9062206c1f2880a813f021c3d38a810e3900fe39581288043142c2b0802109ee10dc00e81c3008e15740e080b5018e00fc26e80df002a004c2f485411c163bbc59882df08da1292010ce4b017e00842b0855d1cba00fc023801d087a142c038801310820ca440c809f142235e401a821d002100862b08021007e137421b801d0aba037e5088a1513f227bc14589d0804310dc00e85c701be17647298015002602fc21a8e4b06a6031c0de8ea50041037e00e8013017e01c201fc03f017f02fc05d85070aba005c01384dd086e011c00e856101b607ec107834d06a228c407d80131c560d5406f40fb805202fc1e4808701121f0c3dc87b70f4e1d6437c876b088e0efc5c588e081b702f40138231005202fc1e480b1002e01dc00a87c30f6e1ce430887a6814b0bcc2fe403f8a1615742b0843d086e00741fe8047146202941948013142200fc27b8be7013e00d42a38bf31ae5027e2ae8233003600ac03b812b00cd) (ReplayFast.packedGroup 6 0x136c7588ed70bba1f5c1948a311422031401a80d900220efc10e896e81b331cc16d896a8107002477485bf0b2e17042dc859917ce0ca45188013003a08ec04185411691020e0418cfb1ae62cec00882471aa5020e5088a49164a18b41df8cf91672091c6a8407f92962a9454d838107ae21ca004c07f003a03641d58601189a3eac75c80091daa0aa439680831ce5036603f8eb907063eac28f89470a863fb40f48e3b00a2291c1fc835301fa09a42cc856880ff3eac28f80d90a8607a41f6807e81b33ae41c181fd00ff2d2c00e86010ac20ca47d5855d1b3628c401a8eb907760364508803700fd03662b0801d053a00dc06c429d853a0a8c2a4801481b33eac2ae801d0c02366c75c83bb0b8e3e6419480351aea35f42a380d88547317c14ec1e91f550a6e473834d130d03462f680d10262279c2d58293892a1722068c13101a22ec415f85c90b0e16ac7a1877b01a903462f489f100bb16ac02e400380060342146c0031be90a2e1018872851314c424b42839952329c1ea8ae685030eb424140c3818608c213fc74714a509f64df888484eb0bc42fe427189ea1cc2136c0c5142109964a88a83083229aa12ac01d1849090e27084e712e505564fd85eb13e501c6492815500e2076c0b782431da21b64332869d0d9625820aac5d302aa0954130c49b13c909562e981550abe01c40ed816f0dc214c4108826104aa342a130c0710a62174c108813103b605542af816f0dc2173c67c8255877e2792121c07111d105be2af89f681ff03fc7a140718b7201c42f081c317d101c60388433086e05ba038c2430a620c9c5f4869900e2093e0458087198a0a3a122cf8117d1090e6d38dd717d2070c1ad42418b9e2d3a11ccb391c3e203467c422d832e0b420a9c06f07c2054c345415593f608b40aa8561146d061e2f687050cba061a11bc9f5003a17b44f9422d82aa007447e422b84220d3c08e42258bc6016a10dc01d0979084e10e804d04060d72107c27b04fe33aa100cbad042609f467741fd881a3f0a0e3c4b90401051e0a387d2831722bc3e988a502123f64767895715ea1aba0c3c92712aa086a0a3c14710a90616508897b10ce245c4ab81778406213c66c414b9faa0b52062c977128606f445740a988523182041cfab1d720cfc004408182260754579820e80ff2a446ba40038296020438b80a9003a1e1c3a780030eb605dc03f80830f6a39043654003800603140c2858b015106163a780a9003a1e1c04087170f2208b40bbc3510e79052e00181310eb60c6c39440a982ee000a040c0030102020c3a7814b030a02a419d875f078e0312054c74f01521e0c00e878704061ca20c2c1790006058c3c3801d02ef17b43c1414b800604c418b875a818b17a43cd40a98bda000e0bb800302061d3a001c0a90f061e5c39480030e7a00742af87870f1a08946e18efe81531ca40bb80030e7a020403f8083030e189c314861d0c9e02a4142824502ae1dba054c0030e7a01fc0418282810b137c6cc84470b660efc24980c48007000c38b80a90efa0214040807f0f061de426f8447038e0612042c797031616e40548003010202140fe87ad069a177c18884dd02961b14264871b0eaa1d9c081822a82970d34338814a83fb020404281fd0c4a375433582371d3e132c22387aa846f02a43aa87bf069a1d9a0fec003010201fc38b874f1d561dca0c5c79b01521df40408085069a052c3bc866f0d861332054c0a9069a1d7a0bbc0030e2d02a60bb84c1000602040fe87170e9e1efc337862b015105de2e98c970f2e000c040807f0e2e1e0c1a6875f0e9e1efc337862b1d561dcc5c78ec882971d7c3df874e80071e5c11b834f000504b62078ec6819f109420780e1087d000e0018c970f05000e5f48dd700060d4411c80cf0c26001c11c83510006033c0418081194615cc04080830a4a14b43c683bb193e151c7cd8c9a819f2e8c2dc8dd70386133c57440038b720d440018be91bae052c57440038472063c03f808317d2134c0bb80cf16f203bc0c58003025a2e5211cc3510472063c6eb83510b720204042808319422ddc15481f68473375c2dc807f010a020c5d7860915d20aa40dd814b055d08de1a8874f04720d3c11b834f032e1dcc127824104861d9424d8762849f020404287430e761efc115866f02021b0c764846f0e8a166475684cd09ba177c3a542438482157c1a787630eca020403f878d17ce0efc5e0818f195d090604080830676081c0ff801d0e6508e6259834f0ee608de3a78197020e08ac3af422580fe020c112422d80fe020c375422b9d761efa0fec77d0f36008c3c1405b82c601041a88bc8808330c42f689270b8e333c29880410642258c36580ed0cc21b5443e876d02a9010649382070b8e333c0fe85c11d1e01042f083c706aa262c71182bd0cb61e8433589ff0cee0cda020c7810f06249c1a78a011316010402d41fd84ee14c40bc8163026217b449386a305da1c1415f81310b9207f42c48f18802f005c33c41978262065a0c1c183124d08a61a881d484370b344934219924e071c3ed420fa0562fb2104c019005638ba102c9271c46262a0fac2311dde275a0e5c7df084e30fc237419180de126c5634157838e055a0a8cded00f211d20a2c31d028a0542071c19101c625020c8c203032106fe3ca8e30837b087418980348373)) (q (ReplayFast.packedGroup 6 0x3540a581470026034438286d10b8e3bf461085ed0bed051e0a3814b02c3004c008800e8297039406a882502963e6402d80d502c60344382865d078e17b44ec898b040a3f1410187ce8297035460f414781aa209202dc0d5028e016c00980e51049051e1a880d5001e03665e480411049035606c8023003a051c06887090dd20d4406a8437203e1e4c3b087890e7e1dc4784877e828f171c00986a7034504660b1896481fb1cbc383843081b3007406a8437198a047206ac0d51762019434840d58046019400985e11f8232942ef84f701aa10dc55680b70915020624c887e80cb16e42df81a300bf170402f805b0b722f7402f85c101ca004a02fc05f00c901ae194803480cb16e4610405f80ca017c07285b90b7e28442e08971114a08742d2801114ce23ec28d881d0cc22994174405f80ca16e42df8a1101b217042d2859901020394008806b057603f445c88af1086231c02f88710886146c5c086fd0d720f8c45984dd09a903f610e80fd134626d448081ff00de05aa07ec2bb088603f446f89ad04e6207207ec443043a03f447b890f077e146c1a486dd0a9903f622181971f1a196c7e8851b142901ae433897700d6255a072c011001101ae0cb897f0022146c46d806b0cb63e32040c34f0b720202032c5b901b2019453080e5069a16e42e0897b057629ec28a8619069e20aa072c5b9032e29ec7b289a880cb16e40328a31057616e42df8a110a2e170407288b9115e229407e818b10e201ac32d82cd06a23b0a07ec5b9114a22bc45c834f028e3f5a072c5b90b7e058450840658b7216fc2e0886712f225dc0cb820300ca0d3c0c2406592e201940a540d98b7200da062cbad040209e45d940998d460812035c5b30e1d00461a6801d0ac2004451881fb00d6026400980d10e0a1974062406b86a202642b0855d142201ac0088a310a8207ec00e8c211b46200c28d89ef0b6603644c58205057a196c2fa8443088e27642318a8681b3246c37a8992813f124c6f1409980220a1c7d5406b813200742b08011146207ec03580d10e0a19741a680c481330d342b0892f0ac2264c2b0806b06a2004451885410a7e082c10681fb003a0af4711865b1baa280c2f5801d1406200c4f786ef1c6a27e430384491ed61bcc13285c1111501ae1a6806b013200742ae801103f615845188967131e24ac4de89ff0b5a12ac3f2409980220d340358561146200740fd85a9030e0a4a035c55d0ac200443c58a310652005401a403d922e087442a4011869a004200ac249110900462b08255001701ac0088561002a036437f801d00d600dc1948a3108061574298827701f62ef401e80e504ee14c400a84030ac228c4035832901b21bfc00e80370aba03ec5de803d00fa03f4369800b0b2e265c147403d99fa00d40ee803d167a3d1c0c040118ac2005406c86ff003a00dc1948a3106a2157404c8073013e031c0648235079e3d1c6ba88730022087c6298012813f0ca45188b3d03ae33340898141038d01ae00a849d038900561a88247002a38ac11c4015803a1584612824d0ac2091c00e836503fa01ac00a891a80d717044a38eb9049631142ef4015848e0d942e0824d00d6007400a8119013d00562ae8561002a284437c89ef077e07f4126806b079a091c00e826d053a02240cf429d8762117c5ba419f810e067c552426d83fa14f412385c1049a00741618a39013d07f60fe824d803a158400a8080848f158419782468493284410e896a848f00742ae87d70ac200545088841032e00d411dc21d110908e600e8cc0844b0d44041416b832e191412640a7872600b2031c87700c6276c2b080a714a9018e4908203032e05ac4ae806313ba145c29a86d91d8a24820b5c0a714aa029c4ec8bcd00c605ac4ee40a790ee00744ed80a704062482053c22513c2029c4ae80d10e0a1b4400e89db00c63b444ee40a7832e00744ed806313ba029c490422590ee26cc037801d13b6018c4ee819713aa3ca42d983bf1242080c11d8239070a0f342c781af086e089211cc2390e02090211dc24d205a1b6c32042258cda2c220bbc70501a1018e2af89e102ee00744ed877500c623942768f251e8603541b5822480c7157c4f08177003a276c03189210bd20bb44f1870501a21a9c009417792422f3c2ae8f2513b605dc0988365130a157c4f080d10e0a1974711820310ed05de2ae89db00b6157c4f0416b90ee24840cb8dd706ca05dc4c2404d8b6a01343348c0102d3065c1724043865209b2007c56100862ec400e8083006e15740b4823b02d6086c05c843b001d05ae013816b0462036a11dd03d02d2039410dcbb10b822d8a0b4c36d1c5503f6705807d0a8503162f682048087007404184b8801f007421f8083003a158425a80b5008629bc70f8e31024a003a040ca3106620202021c0b7010600742b08037096a15740048a7f002a08c413780c501fa010c12440fd806e12d418e40c590e62294457889f002215f2035c3a900d5020e0628083003a03f40b4809e81fb03f40fec561003a150c2ce8b4881fb03142b083b101b23b1c2ae8be715c614f400e823b002a284407e889b11e61bbc5d340fd802a246c4f783bf0c0a221206cc561043503162b083ab010600745a48433003a11345f74083803a16642dc808307562d22041c5bf17ce00242e080130b72166400e8ee90106) (ReplayFast.packedGroup 6 0x7c2b140138026171c09b401f8aba007c04080d10582170c00987d9023a10dc2ae804081a3034408f85c30aba004c11587d881a3004c29285c30b46034438286bd086e035451c80d900b611040b040d5886e004c29285c30b46110406887050d7a157400f80d51d2e1cdc1f180fd00b5047e08f8437023b004c6488351050e047208fc0130aba007c2e3811f033d05865ae84c4823f14942e185a30882034438286bd003e28e402d8e97023e0f8c07ec69b098903662ae801f09ba177c34d40138b8e004c612801d0026007c56d4013803e058406c835100260344382865d1f320d3c49481ef1c46263206cc161002617045d880d90e0e3f0421b811d198a117206cc1610083209400fc01f008204c41954041803e0cac02080fd01b2047207ec0d10e0a1b4407e81fb030e14ea09cc8330429046675f805a81fb01042258041003e247c1a8811901fa260a08cc01f0a620d4408c40fd8082058c08e848701a1010619080d10e0a010407e81fb056903f62e3833101b21c0421b84bd03aa1bbc63140418b8e308402083210b8e162c61140d986a2007a020c32101a21c14368892d1e0e0e647b585310b8e2b0c60f80fd0ac500b626a805a80531cb402d401f838e007c776802d027204c41768ac3003f070c01686d101aa03642db801f010e00a421b86bf00820e64783874881b304e429884ef01b1007e09c8131005a14c406c801f11c60bb448f41c38a62036421b8139026200b40e181d7004617042fc41398a6204e20ebcac305da3bb2016c5310e0a034409c401f8386171c37281d701aa008c00f8a3100b600b45e5844703b62464465892b1e12145c49683490dda244a0edc1c305da237447782bd1b95075e32e81c3158617a47768f691e3a26520e3c35303870d3c29881191dda058c2e38a3101a21c141768c22833f0354411417b8ac22a2a0b7c49b028d054e0a3839902a6126c02e416d8b96173c063855f015e043209dc06f028d040e09d8b08819b35bc6b584c3194d022e0b78c711bae2fa41b5808b0e0e158421b86c90fb9022e0a387010206369c2dc83270e0e2ec42af8fc10dc210f46eb808b019904ee68283d71a0d036e58583d31619022e0b680270116021c33f80db02761c8455183d707b2083c5df41039c1a040c0b785610f2a2fa46eb81c3004636c42dc819f035e049421b89690f2a06bc0e3805108ea115c1a8817a838f08543bb835101ad05ee236817a833f387c081c1030b720a3c21e85df004613dc138417b822617f20bbc48b1bad040e081816f8b72142c2ef413b83720c7430288010f5e0f4c0bd4103893a2fa427a84f701c203342dc813a814f005c218810e80bb065c016c879005a157c4f58923014e01744f4820319b21b643328e230535029e016855f04ee01744f489eb124621e40f78eff0db21994711810305a901762b0802d93de05bc016817713d100b601680d10e0a197402e81970ef6248c0b780a703f6388c1a7898682ef171c15f892313de01740cb801f06a20d3c5e588e703f2261a081c98702060d3c3fb416f81aa234202ec5c714621fdc2f485ed13e2279c00e892300ba0464081895f130e379c068414b8cfa04942288472805b04e401680d5047100b609c80130aba147c0168ab90a82171c00e8f991c3e051c19684bd043d04e60a38081129e058c2e38351146212c419085c90e0a1b4432e814b073a04e20a5c95b123e1b2c4714139864a14ea040c96512520aec0a3813911da02044f4413992ca0d4402e413781ca0952038c805026d016e02d856113ea21ec0a3806f032e01c44b0805b124a084c0b74071924a051c02d887b029627cc25680710272018a038c147029627cc256807102ee21ec0a3806f13ee016c4f283bf0b9e06460a88b4f03170f341c2889c829721ec0a3806f02ee27dc02d814b096605444f2849b077e2f9c5a7414b80b621ec0a3892500c6129c09c407190f6051c037817713ee2494098805b00e227cc31f806313ca041c1df814b183601e41e68b3880e3142403841778abe016a07ac4ad028d016e07a89f9186627ec02d822513ea27e40c580f506a2065c474892512c20bb40bb418b8316064407a8c3313f627e402d801f13ed064607a8c3313f627e416b8013069e0d440cb85450fa2062c19085f90b2e0cbc2b98d9b03d200d43a680f506a2076a0c5c0f5186627ec4fc805b044a27d20c3c39d028d055e1cf814681eb051c0ab89f9046e12c407a87f9124a040c0cb816301a23f3438282ed13120d34474415782ae1fe20c2ce3f0ce9055e0c2818704c2156c3bf8157124a065c0a8887b00de2cf4133818b08da035c0288b0d040607fc4fa847111d1062e2ad810f0df60eac586820313e9061e0c289250206055c4f28151032221ea0c2c113124a040c0ab818500de06042538062830b15844928197114222c4253822d0c76076c1a6886c83031c045634157924a01c424484b300c621ec09cc1390ac227d20aac1030406055c1f4861a80e306042b089f500e205520c0c9f30bda27e2005c00b0105052e3808abc8273080c1164119878e046402ec2d702c61ff4494831505ae058c09c89e90cca1c2c02e4147829626f40a38561137624741458ed10db219940cb8e2305aa26041a786c68297157c0a3405580aa34020a3c9c112360a2400e89ba81ab171c06a814b1b46)))) (q (q (ReplayFast.packedGroup 6 0x21c01987bb064e288a00acfe1034a173c0da810301b606e42a383d91a15002e019800700160d9c043803f00d601140fa8014807f002c0358087041600cc02285410a9e28c41c280fd1445005651880150069002e2f2800b006600fc2dc85cf0d6900fe01983288017026c02d8033000e0044043801f015203942f0800b02ca375c2cc859700be09ac1058571042e0f8c21684ff0382051c0098517017a00fc0308963010a07f205ec927010a07e2054c09b002200cc003801f0bc2166c02f85b90696415432f80831d4a09bc01586df03de01840eb403f802600fc10382bb038e1bf408e409b8112007c32f8685015101160198561065100ce0088e2b06ca0d4a010c39d01220082008c08717ce011405e85df194a026c0e28033003e178434c83c7018a02fc80780110ade0bda019c59d0c950046022809b078e02f42ef80bf0e4e03141438ca5038a007c2f08699028e2ec431780e108521c340b981311072004413b900f159215bc07885a309460bac019810d05063cc421787a912a60a6431c40bf808a02f42f08ca50136177c21481c5003e1c340b980bf0ae222542d1830105d6050a05fc0c5008a026c65281c5003e02f42ef85e10d3210a43868bb10c5e05cc1e380870b3a167c2b78ae509b6006474980bf015e007c18589030b9e05fa062c045013632940e2801f017a177c2f08699028e2ec431780e108521c340b983c7026200440438573051e15d42bc859d03f63bbc4b4817103da11cc5408563018a1fbc3f08827074208ba062c3b3028e04c406285cf04e9031607b842f02821e72022c045017b170404d4045808a026e1a68006808b00440358045069a021c3b4801f03aa051c0988011013612b405e821900fa037449540bd828e007c043801102621da404d84ad03aa031406a80e9151e02f44d240e990d2051c09881550fd503563f6886b02aa267a062c4ad03aa0af406a807d018a03761df805c818b0af406288130d9a22ea062c0e91101026e0ea892713160af404d80d5018a29c407488a681ab2a3c0748c8c813722dc321817a808b0d340988011010e007c06a892d028e01143b481d50a96026c5498a73018b126c05ec3bf00f9026e06a84ad013601f41df89a1115a1b3440a409b91860554417407d9992173c66b4045934e22f454686cd105100267c18062800f002400f80070a5500f6646835103dd001e0048dd7007a00242b08297001210ec05e8353010e03fc0768561003e2fa442881e305220844003804520661f0431184150b4e3e3a022cbe70b4e13ec1a9809b1dae03747a7841500fa011204dc1470332136c2408711042205e40cb83270f52031408681a50aaa254a003c18f000e026c42240bd823e00241a885b9010e03fc0768561003e1eec5f4885109f602f40b0828f013a103c3e08649108905862dc8c6b089a05760f58138823f007c0048e7710a103fe07680090b722ddc4cb825d10a103b600485b90bbe13ec2f084f901da0dbc0bb40ed801216e40ac85e1007b007c1b782448017021c0f94009810e007c004854f0f16178402f800b02b900260438009065228c401a820b041e0812004c03d001201ae0438562807b021c10580ed007a065c03540ed810e082c06a851b01fe020c009820d1e3203b207fc01f18960194043820b023e03fc0b0411f83ae021c10585b5103a196c333816906aa178207fc329037903f6008808704160ca45188035007a03640ff81bd02c103b60768229023d03b60cb90171c46058a043c0870b7e3c947a180ed1d2e149454f40ed810e157407e855f1e86007c7c080e1028e0d345188013085216fc07681fb051e2fc456283fa81db03b4610850303d103f600f80fd01fd067e6758ba504f633c207fce47010e3c947a1801f01fe05ce73b8fe081ff157c0f78211003e28c4582814700de312a07ec55f0f31021e2ae80ff08663d0c00f8087150a16542db84fe810f157c07f84331e4a10ec2458c9101aa157400980870b7e2ec438a8a31065205cc70580c5051e03f441b8643033d05ce2af8bb11e4a0ca451882ab017a03fc219843b0916157404385bf02e6084c14783fb035e08242f3821e82e70844062810d106d021e79280ff003e021c2af8073038a2a1420782ab05523a5c19480d5047e312a011c3bf028d007e21b808b03ba022c011801f01a9008e2b281730046016c045801d0026051c1ce81ef1dc61b5c3508c8282e7008c02d808b01aa0f94201801d00260d44100834d0346286c2f081730426051c1ce875714620cc411241a3811616fc0d1401f88060074009822d0b161b9c00f820b0b2e08ac2b8422d8806008c11685df0bc22dac2fc422d803a004c2cb85bf0ae2082c115c3e3155e051a00fc023088a162c5998fc1003d08a65188e22844b332c655421f9be6050a109c22906a210f473740138026282a107c013047500560098014807b004c01e40438026010a01fc013007d083600984a08417004c508420580262102100c0130df107f6009897683f3004c4a141e98026264a0eec01313a1076e009892e83af004c4b541c78026241a0e1c01311e5067e00988de82c7004c4ab41618026236a09bc0131005047e0098870823b004c48040fd8026235206cc013110903560098a1481a302440a3839d00410206226805a80830b042d1401f84be2d0a009c0130b8e) (q (ReplayFast.packedGroup 6 0x221c5f380d101d210cc20680a11af6047c01640e98e022f9c068814702aa035c0af87d71cee02fc6088a9902460ddc16c886281af23c43c58008814b0b041ba404d809a2ce402b8d68809b013402f8b3680730c2c18282c11ea9001e0038038804f00ac013801b157e09ac2b94039810a408405c802f010e0f440738039000210f41a7802b0036045c07080a501d2183a052c0e70072021c0428001087a0d3c06b81470056006c08b834d042202dc1a381151eba029411a411580720d3c05c802f010e0f440429021069a000421e80d701c207c41088417009d035e05c80b502aa099c2828ef7032e105c293403982ee001c0008f8702aa051c00d802b022a039c052801b005e009c3798155016a00ac7a54007800e009c01c400781ce02d4015801b010a001c06b812506a208440f78b6c82ef039c05a802b02560c9c033417580ba05ce26f84e7140900ee111803b17a1002e44385eb10f9001e005800682db05b400341718482001a0b4c84b000d05962c6800682c718fc00341619eea001a056c0ad000d03e607c800682bf369c003415b94a2001a0acc5cb000d05562de8006829b16ec00341478ba2001a09bc4b3000d030e0f880c2823f139c27088a680cb12440ab8064823b0d3c1b840ab810202ac0414103909a22a4103883a81ff17bc20380070b9600ea03ec0070912173c03e850d00c2331a07ec491168d03d60b780f514ed03c6003808b0b9e33fa06ec70101b903b65f380e48067027401940e997122a940308a9a81cb33e467b80611609037609d8abc81b70ecc6b78b3f02760722066c4250129027604e80cc81b32b5c59c80f708f627aa06acb351ace017c02b8d65070a358a05fc4af000d02a60c481d4813b1c7c03080be811b001c2af83ce81173434688805f0e022c3a044c0a916d9021e2af8006810b15840034051800e157c0088051003616742cc81d5000240242fe8a9708ea183402e816f0702183a028c34d000e166400881d500021ad4241859d010a01442fe8c11054d0146028804b0d0e39dc60883750cfa0b7a042c01109061674140809d082a11d464a8051172601be027816f00b9013e0ea8636802310dc008401d82b62b346f44011869a0074003808b0966157c2b084091c1234cc2cc85a10102120c5b386b5009e061434382df1f0e39bc008401d800e0d34259847501ae11b4150855b01be067402885990b3a0204037855f0d6a1a1c2b8828f1f4a0b7a009c0890119001e00e800703b602145188013086e0362042c085069e07a2042ca31010e00041a680d50026308c0ee808503d103660ee8085830e0004009827d010a08ba043c1c301aa07740098187010e004a06ac437000d034659e8d6d00c235d2062c0c71bbd004652d8014801f0044010800f006102fe6bb8ca9098635ca047c08f185102f66b180611ac902ae54a846c815303d4351409f87160a8204dc00117a502360468020802b144c38180448023004400a802081332b5c63a805f18e502465a08d7100c235e2047cabd00c230aa043c1db097e04da042c0130406308a041c08108dd01be2128a4480db079402f831c803b0074003406b87be051a032c3e1028d01861ea814680bf0f5c0a3405b80da051a02bc3d9028d01361e98146808b1304283404389820dca01fc4c102e900de26b805a8067136402d402189b6016a00ac3f700b50046229805a801f115402d400b8ac23822004c197189d001e0008c24800b151c673400180020d3c0008351000e04c400281e903b6021c10581c3001e004c28b8484800b00041a881470b7215840008087003e084400281311762002c0f7801100420d541b68033194a177c0fb87d1043600dc4c6892913fa388c32d86630cd61ab4722825105ce02bc00a8a230732173c342815915fa127c0044037800a002c008856103de04c401b803f153a21a201fc005001600440988561003e00fc04c882111d500fe01b85b9003e021c0008561000a2ec40058011004200cc2ef81f707c6137465281ef0262051c557803f038a238a01fc2ed1dfe1acc36c8665067a388c2c9809f130d00de00f8087000215840028bb100160044010803303ee0f8c6528147155e071448f403386aa07bc0988211029a00cc76886cf0db21b8c3288665013200dc48c88cb125a094c785829f19d20a14177808f035a1b842a3819e806f07bc76886d90cca1b5c35681310422051c71182cd10d2164c52786e100c6261c256806f077e057c0c84033931a24a44768a09057a02ac71140219c560012008c005001604c42b0808703de24ac3c78a07131e08bc0c381c51399002e1a78000800b00041a780068003021c0088033000e002c000803f0042011401b85610f76084450381ef0ffa25944768091043a00145cf4037828e065c01980070022021c00f820b0ac60ca404180650e2a08d40218769096a00dc7e34045804200cc003800b000207742b089ca804300fc01980070016000404385310ac6008448f89cd009a256a010c147007e00cc0088087008a1f6c46580211255011602b896711b200843f3403f807e00cc003800b0002004406c856110fe20dc3e580d110e900fe04388808017021c01f8881007e021c495801f010e002c2b0803f140e051c0cb89ff02aa1ffa01fc1970016158400881ef001616e42ef80871cba002c00885610422) (ReplayFast.packedGroup 6 0x16c039883904ee15ec0b7802f0ba6019c159828d0caa066c08d84eb1c36011c6c78259152e04940228d49004a00642b7800e80e73a9c434406b804605bc5a7402b805615ec03585d70e0202144418211125a04ec80e813b042224b4017890900f207fc0a88a7902de2c32035c57b110602142eb802b00e615ec496802f027601ac5a380410266028c5838203141101ce03a807b00e6387c00d80b7034101ae09d802f00d61c0403e806280d715140c58151168a151c58c402b805e15ec2a2888300d60234048834d134204ec0b7802a812300bc2bd803d110602340a885450316021449682110276023c16981ff1211023e57f8547161501e609d802f14be2424248810703fe301c03c8b0c811b02144968a0900c6055c2488a2d0fe901ae042857b110624b401785af141204ec28b820302d6010c2a386610cb61b543468fd10a6e11041cc846d1e5201aa03ec13b01f901de16b803080e30aa47aa4069832e03c2004c1710011019e0b4800880ab065c0c1404d832e03aa023c1650011010e0cb8e2280830bcc004403d85de002201cc267001100de1788008806b021401a8437082100d62348193081100ce110883680630c9c004402f9c5a0022016cb0b08ee11ec5878e3f15a100ae01181908017065c089804700c6002c13b802b092202140f784e3077900ae089804700c6002c0ff819705aa198c35680630d4a0172005c009109204ec2488e2d03010026000800b026200240158163010a021c01a802d0072010c04781131aba306c0df850b086e10d41a880ed006606340db802f01b629142ed8037009a3e6c0184039805602140058163005a010401e402d810e0f3c1e68551005a161401c403d801200ac005803d010e00d404281630262144421b807d0392050459b403d801600ac0048087006a055401e8a970086015444d82fb02ce142c21b8435005e20fc3f98a450ae6167401b4055801604c40158087006a02140b1810d035e08441e68351017e06aa021c02b0016058c021403d820200ac0048511007900b6005808702aa0f3c016816680870214020c437076500f60438035028500e60058155006201040648111054e0c12019c00b02620242015c087005500c6392800a805b0b04016402f801604c4019402d8016032c08880ac8057002c0aa8009096e00ac0178465005a02ec0638c11015e0e941d680310de60482016c02d005e002425b8465006a14c42038e1d1f7a050c54b8ee500123874203800b02aa2a5c09287a5004a34cc2ba8a850826097c134819906a500be00484b70072052c0058131006a00245f38039096e409403e802f005a14c40aa815d01ca05b401e4039805e002c0aa83a3058200e40628de1015900e60058131006a055401783a3058200245f384b7005a14c401c8119006e0574054818d1e9e01f40b68c8c807300bc005800917ce04c401a84b7005a055402180af007205d463b4043801604c40aa83a305820b1429880c7008602740ae80cf01ca0c94343864d060900be015800b00122f9c01a84b70b3a113c22880810e4a14cc1188b9300aa154a015c00b00122f9c0988035096e055400d802b005e0b0c7cf81f11136089c23280810ace14cc02a80ad00ce033404e406780160d0412b4055801604c454b8125013a032404a40358016055403d8075016e02d400d8019046204947cf80a5060900b6042809a8017002c0048697032e40947b98087010a00047fb8ff5024e3ffc3ca810d110e01540e98805184d002e043802d0002002c033808500d200b438080350fae043201ac06708060d441a7808504221c040cb8009006a08cc00d802b005e056406183cd025207bc0724035800202141088701032e00d41b88067021a20146a68cf5052a025c5db819500e1019e38080870012019c0cb802d03aa021403b855b107a11ac3788233079a01f40768035191a073c11e80f680ef00b41bf4067832e00b4023806702260372033c11303aa04fc6468bec805b002409b802d02261c043e24047808e0414031402d8e020d3c016404d817a2cd2016c02d0012065c09b801f0a161444026806706ae04ec0a180b315ae306c23e8e191671019e00f837100122cd46b180611aca38640ac83ea809b0024288814301fe0022016c02d0012007c288834f00e100b600f811c8013065c01680090a1e1c040b08f7300cd002603b819701d22f9c0b0800900ba008c0428701086e084402683b31c12144c58d82330cf62202004c05d032e03a45f38d771aea051c2cc8161001211e42738c731dae00da03bc161032e1c04074807702be2f9c0268085028e00b42cc8437076638241a6813906e2043440280d480ef01dc0b08087035201cc1a8860d032e013203bc16101d203ea026c04d01a10026074815f1426057c44385d501ae026406580b702be17544438085011a051c0168155086e08cc3c58e09003601dc0268008813302640af88870baa035e01a821d02be051c0aa896c817f00d409e80f70a8e3d8204cc161046900b638080d702be021404381470b3205545f3804d022a1f5c73b80bf18223824699803506ee109c7de812b042a2b2c06a802d0132036408682e100be221c1218d76822b035c0438be7009a051c2cc815f08661034050802d00ba05cc59f805f1aed035e06b80e9829a051a06bc14702aa16640af870101ae))) (q (q (ReplayFast.packedGroup 5 0x19ec03689eb000a023c5884003806205542d081e70052039c015800303a202ec008835280070d4401881550b42079c014802b039a03e40138e5f010e11440178701010a08440c98475003627ac002802d0006221c4a28153141900b65888d0f00be344a00dc0850e02006c0db816f09ce322450f81a68037021410887010116006c273813b110d00ae0138e5f0016075402e8173010a0d4410886a300d100a601881550b42079c0178701005202141a9824f00a100a6228802f06a2003c71f802f010a08440f7870116d9003e0428211004e002c289805d0d4605bc0b98d10801b00bc013803102aa2a5c00785a108a200343118ced03ce00fc28980c70376017416f8173010a021c1a88eef03de01a2007c02f08da11bc049800e804f00c4040802f0032020c0098021031a1e8a00dc02d1619004e040802f084e11b40098155070e10343798ae101550066040802f084e009c041400b805e14240a8801900360204041846d084e002c013c029031a30fa00dc5090a6617ac443813b02ea2d5200cc5090bd603d2007c0ef031a0762006c1b119d9002e2148fbd209e0282004c03100071514015800f000600340428211005e05bc00280090292053c02b805f180a341465b803504450026007802b000602140b780050a8a00341088701005e023c01e8041160e2db42ed85a7161d001607181028007003c01580030e020214108802f02762c342a2800d00d6038a001c02b0e02003c0178545000a0034001806b0012006c2a3835500162c82001c05b000a003c04282110e0200e4017857b000600ec01e8037004e151c0308c671a7204d409780f30032305a013c211004d000e015800f010a0844017857f0bb6000c013c1ef1a15000e1aa8059005e15142a38023001634f42d38d21000632fa005c02711362e4c2ba8a4d069e167430b800b10750016007802b0af615fc2c085d30bae15143e88701005e006c09d8004803700245a38547007a2c82002c5450fa202141088701005e016402d803b007a00dc00d80051a15006e0238dcd05523adc038801b03ee066c13f812d0b06096a023c0470a8e019c3238d48808f34843238d18807700bc2a28d831a06151c6ac8d350c8e226c6a34019806a00ea007c02b001e16042bf857b00ee01743808277005e1514011816f001a01ac02c813b00b6011c00c8d3a808f00bc01e8d8300ce0d641464019866609dc01785d303c2352412f8067051a066c1ac83751b05003e0158701107209dc01780770af6151402e802302de0034035813b001e032c1188d3b03c235241318868801f15142c0857f00560174011802f0e02003403580590276) (ReplayFast.packedGroup 4 0x1bdc00a4013805e0014008800d016a00e4237859d054e17f2008c02f010e062a006c003069e000c01882c1007200342ad8011010e39bc0e881df03662b3a008c00d0062001401780110082037c6de830d00a6012c03740118022004c006855b001e00542ce845108d2120c49f8e430096005e0188003058200140178085010e0d34044804f007a2e4c82a4015806200047de80190ab600e400182c1005e027c007815b08da14f40878093010e2a1457d852e802700c4000802f0cb200540e5808100260082008c00d0ab6000c01882c10072031c1b1830f010e08c2006c005005e003400881b1152e17f2008c003006200341b180c7058200e40088087036601241874011805e11d40018031001a0d346ca80c108de114400280110082061403f808501a605f40a28c8c8023000c0188363018e0b0401c830f010e0122006c02f08de114400281250019003e0018005005e009405880bb069e049400b800d83a217f2005c01f005e00e400180b7016a02e45cc8045010211b41a780a6800b00bc0a840038002009c380800b005e0034001846f084e04040028351002e36f4008898b00aa198c315801d0ff50016017800308da18f42378035004e00c438081550e2636541a9810b010a021c00785330852011471f8437018e38246f282310066)) (q (ReplayFast.packedGroup 3 0xc03181570002001c440804d0ffd00160008087140d000600083510006018c002800b000e02143fe81090226124409d802f0301001600580088003002c0028001010a2832004c08510fd001604281ef000a08440048491005e344a005c00300c6001c0ab84910a39001e00380851251001e001884900c6055c00383250a761b5c347813b00c9001e043892b005e000c03184910a8a0d4402e87db0226008c0828be718750016031800380220034073802f0022003405a80030026002c33e800508da0d3c070859d08a224fc7218016800b00c4008800d0026002c05a802f000a001c0078003058200e423480530716) (ReplayFast.packedGroup 1 0x10a021c00280090006000400380050016080c031834f131e010c33086d502ae3c8c1a888ee8017021c00088808013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24638 : (runProg 6 (evenMask 217) (s24638,get4 s24638 0) p24638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h32 h64 h76 h84 h90 h94 h96 h100 h104 h107 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s24638 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4987 u32 32) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R (R Z5634 u32 32) u96 96),Z877,Z877⟩,⟨Z1923,Z7086,Z1923,Z1923⟩,Z3373⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5122 u32 32) u84 84) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5812 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2210,Z7268,Z2210,Z2210⟩,Z3644⟩,⟨⟨Z440,(R Z5283 u107 107),Z440,Z440⟩,⟨Z1386,Z6794,Z1386,Z1386⟩,⟨(R Z2450 u107 107),(R Z7530 u119 119),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3854⟩,⟨⟨Z663,(R (R (R Z5509 u32 32) u96 96) u100 100),Z663,Z663⟩,⟨(R u1 Z1674 1),Z6918,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2843,Z7772,Z2843,Z2843⟩,(R (R Z4441 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5037,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R (R Z5663 u100 100) u107 107),Z940,Z940⟩,⟨(R u7 Z1996 7),(R Z7121 u88 88),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3446⟩,⟨⟨Z295,(R Z5149 u84 84),Z295,Z295⟩,⟨(R u7 Z1146 7),Z6718,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z7337,Z2254,Z2254⟩,Z3677⟩,⟨⟨Z531,(R (R (R Z5342 u32 32) u90 90) u96 96),Z531,Z531⟩,⟨Z1409,Z6814,Z1409,Z1409⟩,⟨(R u121 Z2541 121),(R Z7584 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5555 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1729,Z6949,Z1729,Z1729⟩,(R u121 Z2963 121),(R Z4486 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5069 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5703 u100 100),Z976,Z976⟩,⟨Z2083,Z7167,Z2083,Z2083⟩,Z3508⟩,⟨⟨(R u71 Z327 71),(R Z5182 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1274 121),Z6740,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,Z7430,Z2295,Z2295⟩,Z3738⟩,⟨⟨(R u12 Z557 12),(R (R Z5384 u90 90) u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u94 Z1476 94),(R Z6847 u119 119),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u116 Z2602 116),(R Z7636 u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4218 u107 107)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5596 u32 32) u96 96) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1782,Z7018,Z1782,Z1782⟩,(R u121 Z3057 121),Z4672⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5096 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,Z5777,Z1056,Z1056⟩,⟨(R (R Z2161 u46 46) u58 58),Z7211,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3568⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5235 u32 32) u96 96) u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1358,Z6761,Z1358,Z1358⟩,⟨Z2404,Z7491,Z2404,Z2404⟩,Z3789⟩,⟨⟨Z623,(R (R Z5435 u32 32) u96 96),Z623,Z623⟩,⟨Z1590,Z6888,Z1590,Z1590⟩,⟨(R u120 (R u116 Z2703 116) 120),(R (R Z7717 u88 88) u119 119),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),(R (R Z5615 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1844 u40 40) u52 52),Z7061,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z4947 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5001 u100 100),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z887,(R (R Z5639 u32 32) u96 96),Z887,Z887⟩,⟨(R (R Z1949 u46 46) u54 54),Z7092,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3382⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5127 u84 84) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1108,Z5827,Z1108,Z1108⟩,⟨Z2242,Z7287,Z2242,Z2242⟩,Z3651⟩,⟨⟨Z459,Z5299,Z459,Z459⟩,⟨Z1390,Z6798,Z1390,Z1390⟩,⟨Z2454,Z7543,Z2454,Z2454⟩,Z3862⟩,⟨⟨Z679,(R (R Z5513 u32 32) u96 96),Z679,Z679⟩,⟨(R u65 Z1694 65),Z6924,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2939 57),(R Z7802 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5043,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,(R Z5668 u100 100),Z956,Z956⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7129,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3455⟩,⟨⟨(R u7 Z304 7),(R (R Z5159 u84 84) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),Z6723,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2258 12),Z7355,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3710⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5346 u32 32) u90 90) u96 96),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z6829 u88 88),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2548 121),Z7590,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z720 7),Z5575,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z6956,Z1746,Z1746⟩,(R u57 Z3020 57),(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z984,(R Z5723 u107 107),Z984,Z984⟩,⟨(R u57 Z2097 57),Z7189,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3522⟩,⟨⟨(R u71 Z331 71),(R Z5192 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1280 121),Z6745,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7446,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3756⟩,⟨⟨(R u12 Z561 12),(R Z5404 u90 90),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1487,Z6859,Z1487,Z1487⟩,⟨(R Z2634 u52 52),Z7669,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z4240⟩,⟨⟨Z773,(R (R Z5601 u32 32) u96 96),Z773,Z773⟩,⟨(R (R Z1813 u100 100) u107 107),Z7043,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R (R Z3095 u52 52) u58 58),(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5102 u32 32) u84 84) u96 96),Z141,Z141⟩,⟨Z1064,Z5785,Z1064,Z1064⟩,⟨Z2171,(R Z7227 u88 88),Z2171,Z2171⟩,Z3574⟩,⟨⟨Z387,(R (R Z5239 u32 32) u96 96),Z387,Z387⟩,⟨Z1365,Z6775,Z1365,Z1365⟩,⟨Z2418,Z7502,Z2418,Z2418⟩,Z3806⟩,⟨⟨Z635,(R (R Z5439 u32 32) u96 96),Z635,Z635⟩,⟨Z1595,Z6892,Z1595,Z1595⟩,⟨(R (R Z2740 u54 54) u61 61),Z7741,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4394⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5619 u32 32) u96 96) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z7070,Z1894,Z1894⟩,(R u64 (R u62 Z3265 62) 64),Z4964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5020,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5645 u32 32) u96 96),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1957,Z7099,Z1957,Z1957⟩,Z3388⟩,⟨⟨Z267,(R (R Z5132 u84 84) u100 100),Z267,Z267⟩,⟨Z1129,Z5842,Z1129,Z1129⟩,⟨(R u12 Z2246 12),Z7297,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3661⟩,⟨⟨(R Z488 u76 76),Z5312,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1394,(R Z6805 u119 119),Z1394,Z1394⟩,⟨(R u104 Z2498 104),Z7561,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3875⟩,⟨⟨Z689,(R (R Z5517 u32 32) u96 96),Z689,Z689⟩,⟨(R u65 Z1701 65),Z6932,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2946 57),(R Z7829 u119 119),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4455 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5052,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R (R Z5676 u100 100) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2058 104),Z7146,(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3489⟩,⟨⟨(R u71 Z318 71),(R Z5166 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1203 u32 32),Z6731,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u12 Z2262 12),Z7398,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3716⟩,⟨⟨(R u12 Z549 12),(R (R (R Z5351 u32 32) u90 90) u96 96),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R Z6835 u88 88),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u96 96)⟩,⟨Z2560,(R Z7596 u119 119),Z2560,Z2560⟩,(R Z4162 u84 84)⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5587 u32 32) u96 96) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1758,Z6978,Z1758,Z1758⟩,(R u57 Z3030 57),(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5081 u84 84) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5749,Z1023,Z1023⟩,⟨(R u121 Z2119 121),Z7195,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3534⟩,⟨⟨(R u7 Z335 7),(R Z5201 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u58 58),Z6750,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2334,Z7461,Z2334,Z2334⟩,Z3776⟩,⟨⟨(R u12 Z565 12),(R Z5417 u90 90),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z6868 u119 119),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u116 Z2643 116),(R Z7690 u88 88),(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R (R (R Z4264 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R (R Z5606 u32 32) u96 96),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R Z1817 u107 107),Z7049,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3120 u122 122) u128 128),(R Z4915 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z5113 u84 84),Z164,Z164⟩,⟨Z1073,(R Z5796 u107 107),Z1073,Z1073⟩,⟨(R Z2186 u122 122),Z7249,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3596⟩,⟨⟨(R u65 Z421 65),(R (R Z5243 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1373,Z6783,Z1373,Z1373⟩,⟨Z2430,(R Z7515 u88 88),Z2430,Z2430⟩,Z3824⟩,⟨⟨Z647,Z5471,Z647,Z647⟩,⟨(R Z1601 u96 96),Z6897,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7747 u119 119),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5624 u32 32) u96 96) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,Z7075,Z1902,Z1902⟩,Z3322,(R (R (R Z4979 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5028 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5652 u32 32) u96 96),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z7106 u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3430⟩,⟨⟨Z289,(R (R Z5137 u84 84) u100 100),Z289,Z289⟩,⟨(R u7 Z1139 7),Z6713,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,Z7310,Z2250,Z2250⟩,Z3670⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5327 u32 32) u90 90) u96 96),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u12 Z1402 12),Z6809,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u57 Z2512 57),Z7574,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨(R Z700 u110 110),(R Z5527 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1712,Z6938,Z1712,Z1712⟩,(R u121 Z2956 121),(R (R Z4464 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5061 u84 84) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R Z5688 u100 100),Z971,Z971⟩,⟨(R u104 Z2071 104),Z7152,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3501⟩,⟨⟨(R u71 Z322 71),(R Z5176 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z6735,Z1235,Z1235⟩,⟨(R (R Z2291 u76 76) u107 107),Z7407,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3722⟩,⟨⟨(R u12 Z553 12),(R Z5369 u90 90),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6841,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7608,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5591 u32 32) u96 96) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),Z6993,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u121 Z3045 121),Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5089 u32 32) u84 84) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z5759 u107 107),Z1047,Z1047⟩,⟨Z2136,Z7203,Z2136,Z2136⟩,Z3550⟩,⟨⟨(R u7 Z340 7),(R (R Z5209 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1346,Z6755,Z1346,Z1346⟩,⟨(R (R Z2345 u110 110) u125 125),Z7471,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3783⟩,⟨⟨Z599,(R (R (R Z5431 u32 32) u96 96) u100 100),Z599,Z599⟩,⟨Z1569,Z6884,Z1569,Z1569⟩,⟨Z2655,(R Z7701 u88 88),Z2655,Z2655⟩,(R Z4308 u90 90)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R (R Z5610 u32 32) u96 96),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1833,Z7055,Z1833,Z1833⟩,(R u64 Z3221 64),Z4931⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R (R Z5118 u32 32) u84 84) u96 96) u107 107),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1077,(R Z5803 u107 107),Z1077,Z1077⟩,⟨Z2196,Z7258,Z2196,Z2196⟩,Z3613⟩,⟨⟨(R u65 Z428 65),Z5266,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z6789,Z1379,Z1379⟩,⟨Z2441,Z7524,Z2441,Z2441⟩,Z3835⟩,⟨⟨Z652,Z5492,Z652,Z652⟩,⟨Z1659,Z6905,Z1659,Z1659⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7753 u119 119),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,(R (R (R Z4435 u32 32) u96 96) u107 107)⟩,⟨⟨Z859,(R (R Z5630 u32 32) u96 96),Z859,Z859⟩,⟨Z1919,(R Z7081 u119 119),Z1919,Z1919⟩,Z3341,(R (R Z4983 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4989 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R (R Z5636 u32 32) u96 96),Z879,Z879⟩,⟨Z1924,Z7087,Z1924,Z1924⟩,Z3376⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5123 u32 32) u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5816 u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2212,Z7269,Z2212,Z2212⟩,Z3645⟩,⟨⟨(R u12 Z452 12),Z5290,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1387,(R Z6795 u88 88),Z1387,Z1387⟩,⟨Z2451,Z7535,Z2451,Z2451⟩,Z3858⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5510 u32 32) u96 96),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1675 1),Z6919,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2848 u56 56),Z7778,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4443 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5038,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,(R Z5665 u100 100),Z942,Z942⟩,⟨(R u7 Z1997 7),(R Z7124 u88 88),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3447⟩,⟨⟨Z296,(R Z5151 u84 84),Z296,Z296⟩,⟨(R u7 Z1148 7),Z6719,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2255 12),(R Z7342 u119 119),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3679⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u12 Z1410 12),(R Z6817 u119 119),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R u121 Z2542 121),(R (R Z7587 u88 88) u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4136 u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z5557 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1734,Z6950,Z1734,Z1734⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5071 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z978,(R Z5707 u100 100),Z978,Z978⟩,⟨(R u57 Z2086 57),Z7178,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3509⟩,⟨⟨(R u71 Z328 71),(R Z5183 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),Z6741,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z7440 u88 88),Z2310,Z2310⟩,Z3739⟩,⟨⟨(R u12 Z558 12),(R (R Z5388 u90 90) u107 107),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u94 Z1478 94),Z6848,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7639 u88 88),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,(R Z4219 u107 107)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1787,Z7038,Z1787,Z1787⟩,(R u121 Z3059 121),Z4704⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5097 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1058,Z5778,Z1058,Z1058⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z7216 u88 88),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3569⟩,⟨⟨(R u71 Z365 71),(R (R Z5236 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1361,(R Z6763 u119 119),Z1361,Z1361⟩,⟨Z2407,Z7492,Z2407,Z2407⟩,Z3801⟩,⟨⟨Z625,(R (R Z5436 u32 32) u96 96),Z625,Z625⟩,⟨Z1591,Z6889,Z1591,Z1591⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7733,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4375 u100 100)⟩,⟨⟨(R u1 Z825 1),(R (R Z5616 u32 32) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z7064,Z1871,Z1871⟩,(R (R Z3260 u125 125) u128 128),(R Z4950 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5010,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,(R (R Z5641 u32 32) u96 96),Z897,Z897⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z7095,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3384⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5128 u84 84) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u94 Z1110 94),Z5838,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2243,(R Z7289 u119 119),Z2243,Z2243⟩,Z3653⟩,⟨⟨Z473,Z5301,Z473,Z473⟩,⟨Z1391,Z6799,Z1391,Z1391⟩,⟨(R u104 Z2485 104),Z7548,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3864⟩,⟨⟨(R u94 Z681 94),(R (R Z5514 u32 32) u96 96),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u65 Z1695 65),Z6925,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2940 57),Z7812,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5045,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z5670 u100 100),Z958,Z958⟩,⟨(R u71 Z2016 71),Z7130,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3456⟩,⟨⟨(R u7 Z306 7),(R (R Z5160 u84 84) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1172 71),Z6724,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,Z7356,Z2259,Z2259⟩,Z3712⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5347 u32 32) u90 90) u96 96),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6831 u88 88),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u121 Z2550 121),Z7591,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R (R (R Z4140 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z722 7),Z5576,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1755,Z6961,Z1755,Z1755⟩,(R u57 Z3021 57),(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5078 u84 84) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z987,Z5738,Z987,Z987⟩,⟨(R u57 Z2099 57),(R Z7191 u88 88),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3524⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1282 u90 90),(R Z6747 u119 119),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7447,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3757⟩,⟨⟨(R u12 Z562 12),(R Z5406 u90 90),(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R Z1499 u125 125),Z6860,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2635 u52 52),(R Z7672 u119 119),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4251⟩,⟨⟨(R Z782 u32 32),(R (R Z5602 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1814 u100 100),Z7044,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u116 Z3105 116),(R (R (R Z4908 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z5106 u84 84) u107 107),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1067,Z5788,Z1067,Z1067⟩,⟨Z2177,Z7234,Z2177,Z2177⟩,Z3589⟩,⟨⟨(R u1 Z398 1),(R (R Z5240 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,Z6779,Z1368,Z1368⟩,⟨Z2420,Z7505,Z2420,Z2420⟩,Z3809⟩,⟨⟨Z641,(R (R Z5441 u32 32) u96 96),Z641,Z641⟩,⟨Z1597,Z6893,Z1597,Z1597⟩,⟨(R (R Z2741 u54 54) u61 61),Z7742,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4416⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,(R Z7071 u88 88),Z1895,Z1895⟩,(R u64 (R u62 Z3267 62) 64),(R (R Z4966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5023 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R (R Z5646 u32 32) u96 96),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1963 104),Z7100,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3390⟩,⟨⟨Z268,(R (R Z5133 u84 84) u100 100),Z268,Z268⟩,⟨(R u7 Z1132 7),Z5843,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2247,Z7299,Z2247,Z2247⟩,Z3663⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5314 u32 32) u90 90) u96 96),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1396,Z6806,Z1396,Z1396⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7563 u119 119),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3881⟩,⟨⟨(R u94 Z690 94),(R (R Z5519 u32 32) u96 96),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u65 Z1703 65),Z6933,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u57 Z2947 57),(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨Z35,Z5053,Z35,Z35⟩,⟨(R Z967 u84 84),(R (R Z5678 u100 100) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z7148,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3495⟩,⟨⟨(R u71 Z319 71),(R Z5170 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u56 56),Z6732,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2280,(R Z7400 u88 88),Z2280,Z2280⟩,Z3718⟩,⟨⟨(R u12 Z550 12),(R (R Z5355 u90 90) u100 100),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1447,(R (R Z6838 u88 88) u119 119),Z1447,Z1447⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7598,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5588 u32 32) u96 96) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1759 u100 100),(R Z6982 u88 88),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R u57 Z3032 57),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5083 u84 84) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z5754 u107 107),Z1032,Z1032⟩,⟨(R u121 Z2126 121),Z7198,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3545⟩,⟨⟨(R u7 Z336 7),(R Z5204 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6751,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2336,Z7464,Z2336,Z2336⟩,Z3778⟩,⟨⟨(R u12 Z566 12),(R (R Z5418 u32 32) u96 96),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R (R u94 (R Z1547 u90 90) 94) u96 96),Z6870,(R (R u94 (R Z1547 u90 90) 94) u96 96),(R (R u94 (R Z1547 u90 90) 94) u96 96)⟩,⟨(R u116 Z2647 116),(R Z7691 u88 88),(R u116 Z2647 116),(R u116 Z2647 116)⟩,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R Z806 u76 76),(R (R Z5607 u32 32) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1820,Z7050,Z1820,Z1820⟩,Z3211,(R Z4919 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1074,(R Z5798 u107 107),Z1074,Z1074⟩,⟨(R (R Z2187 u110 110) u122 122),Z7250,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3608⟩,⟨⟨(R u65 Z422 65),(R (R Z5245 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1375,Z6784,Z1375,Z1375⟩,⟨Z2431,(R Z7518 u88 88),Z2431,Z2431⟩,Z3825⟩,⟨⟨Z649,(R Z5474 u107 107),Z649,Z649⟩,⟨(R Z1602 u96 96),Z6898,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z7748,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u65 Z853 65),(R (R Z5625 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1903,Z7076,Z1903,Z1903⟩,Z3326,(R (R Z4980 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5034,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5658 u100 100),Z917,Z917⟩,⟨(R u7 Z1992 7),Z7110,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3433⟩,⟨⟨Z291,(R Z5138 u84 84),Z291,Z291⟩,⟨(R u7 Z1141 7),Z6715,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2251 12),Z7320,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3672⟩,⟨⟨(R u12 Z500 12),(R (R Z5328 u90 90) u100 100),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1403,Z6810,Z1403,Z1403⟩,⟨(R u57 Z2518 57),(R Z7578 u88 88),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4091⟩,⟨⟨Z705,(R Z5530 u100 100),Z705,Z705⟩,⟨Z1723,Z6939,Z1723,Z1723⟩,(R u121 Z2957 121),(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5064 u84 84) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,(R Z5691 u100 100),Z972,Z972⟩,⟨(R u120 (R u104 Z2072 104) 120),Z7154,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3503⟩,⟨⟨(R u71 Z324 71),(R Z5178 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),(R Z6737 u88 88),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z7412 u88 88),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,Z3733⟩,⟨⟨(R u12 Z554 12),(R Z5377 u90 90),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6842,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7614,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4199⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5592 u32 32) u96 96) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1764 u100 100),Z6994,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u121 Z3046 121),Z4650⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5090 u84 84) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z5769,Z1049,Z1049⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7204 u88 88),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3563⟩,⟨⟨(R u7 Z342 7),Z5220,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1347,Z6756,Z1347,Z1347⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7485 u119 119),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3784⟩,⟨⟨Z609,(R (R Z5432 u32 32) u96 96),Z609,Z609⟩,⟨(R Z1574 u32 32),Z6885,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2665 u119 119),(R Z7705 u88 88),(R Z2665 u119 119),(R Z2665 u119 119)⟩,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R (R Z5611 u32 32) u96 96),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z7057 u88 88),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,Z3231,(R (R (R Z4939 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z5119 u32 32) u84 84) u96 96),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1079,(R Z5805 u107 107),Z1079,Z1079⟩,⟨Z2198,Z7261,Z2198,Z2198⟩,Z3620⟩,⟨⟨(R u65 Z430 65),Z5275,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,Z6790,Z1381,Z1381⟩,⟨Z2443,Z7525,Z2443,Z2443⟩,Z3837⟩,⟨⟨Z653,Z5497,Z653,Z653⟩,⟨(R u1 Z1663 1),(R Z6906 u88 88),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2836,Z7763,Z2836,Z2836⟩,(R (R (R Z4436 u32 32) u96 96) u107 107)⟩,⟨⟨Z864,(R (R Z5631 u32 32) u96 96),Z864,Z864⟩,⟨Z1920,Z7082,Z1920,Z1920⟩,Z3351,(R (R Z4984 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4990 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z881,(R (R Z5637 u32 32) u96 96),Z881,Z881⟩,⟨Z1931,Z7088,Z1931,Z1931⟩,Z3378⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5817,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2213,Z7274,Z2213,Z2213⟩,Z3647⟩,⟨⟨(R u12 Z453 12),Z5292,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1388,Z6796,Z1388,Z1388⟩,⟨(R Z2452 u107 107),Z7539,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3859⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5511 u32 32) u96 96),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z6920,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2850 u56 56),Z7779,(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4444 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5041,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z943,(R Z5666 u100 100),Z943,Z943⟩,⟨(R u104 (R u71 Z2007 71) 104),(R (R Z7127 u88 88) u119 119),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3451⟩,⟨⟨Z297,(R Z5155 u84 84),Z297,Z297⟩,⟨(R u7 Z1149 7),(R Z6720 u88 88),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,Z7353,Z2256,Z2256⟩,Z3707⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5344 u32 32) u90 90) u96 96),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u12 Z1414 12),(R Z6818 u88 88),(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u121 Z2544 121),Z7588,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z716 7),Z5572,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,Z6952,Z1743,Z1743⟩,Z3018,(R Z4506 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5072 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z981,Z5712,Z981,Z981⟩,⟨(R u57 Z2089 57),Z7184,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3512⟩,⟨⟨(R u71 Z329 71),(R Z5185 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z6742,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7444,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3741⟩,⟨⟨(R u12 Z559 12),(R (R Z5389 u90 90) u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u94 Z1479 94),Z6849,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2613,Z7645,Z2613,Z2613⟩,Z4223⟩,⟨⟨Z758,(R (R Z5598 u32 32) u96 96),Z758,Z758⟩,⟨Z1788,Z7040,Z1788,Z1788⟩,(R Z3069 u107 107),Z4716⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5098 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,Z5781,Z1060,Z1060⟩,⟨Z2164,Z7217,Z2164,Z2164⟩,Z3570⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5237 u32 32) u96 96),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1363,Z6764,Z1363,Z1363⟩,⟨Z2412,Z7494,Z2412,Z2412⟩,Z3803⟩,⟨⟨Z629,(R (R Z5437 u32 32) u96 96),Z629,Z629⟩,⟨Z1592,(R Z6890 u88 88),Z1592,Z1592⟩,⟨Z2719,Z7734,Z2719,Z2719⟩,(R Z4387 u107 107)⟩,⟨⟨(R u1 Z827 1),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1879,Z7068,Z1879,Z1879⟩,(R (R (R Z3261 u119 119) u125 125) u128 128),(R Z4951 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5016,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R (R Z5642 u32 32) u96 96),Z909,Z909⟩,⟨(R u104 Z1951 104),(R Z7096 u88 88),(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3385⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5130 u84 84) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1119 94),Z5839,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2244,Z7293,Z2244,Z2244⟩,Z3656⟩,⟨⟨Z484,Z5302,Z484,Z484⟩,⟨Z1392,Z6802,Z1392,Z1392⟩,⟨Z2487,Z7549,Z2487,Z2487⟩,Z3866⟩,⟨⟨(R u94 Z684 94),(R (R Z5515 u32 32) u96 96),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u65 Z1698 65),Z6926,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2941 57),(R Z7814 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5046,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R Z5671 u100 100),Z961,Z961⟩,⟨(R u71 Z2018 71),Z7133,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3458⟩,⟨⟨(R u7 Z315 7),(R (R Z5161 u84 84) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1177 u88 88) u119 119),Z6727,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R u12 Z2260 12),Z7358,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3713⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5348 u32 32) u90 90) u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6832 u88 88),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2551 121),Z7593,(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u7 Z723 7),Z5582,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1756,Z6972,Z1756,Z1756⟩,(R u57 Z3022 57),(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z994 u52 52),Z5739,(R Z994 u52 52),(R Z994 u52 52)⟩,⟨(R u121 Z2115 121),Z7192,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3525⟩,⟨⟨(R u71 Z333 71),(R (R Z5199 u90 90) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6748,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2321 u61 61),Z7449,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3763⟩,⟨⟨(R u12 Z563 12),(R Z5407 u90 90),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z6862 u119 119),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R Z2637 u52 52),(R Z7688 u88 88),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨Z788,(R (R Z5603 u32 32) u96 96),Z788,Z788⟩,⟨(R (R Z1815 u100 100) u107 107),Z7046,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,(R u116 Z3106 116),(R Z4911 u84 84)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5107 u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1070,(R Z5790 u107 107),Z1070,Z1070⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7244 u88 88),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3591⟩,⟨⟨(R u65 Z415 65),(R (R Z5241 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,Z6780,Z1369,Z1369⟩,⟨Z2425,Z7508,Z2425,Z2425⟩,Z3822⟩,⟨⟨Z644,(R (R Z5442 u32 32) u96 96),Z644,Z644⟩,⟨Z1598,Z6894,Z1598,Z1598⟩,⟨(R (R Z2744 u54 54) u61 61),Z7744,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z4422 u32 32) u96 96) u100 100)⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5621 u32 32) u96 96) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z7072,Z1897,Z1897⟩,(R u64 (R u62 Z3276 62) 64),(R Z4970 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5025 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5648 u32 32) u96 96),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7101,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3425⟩,⟨⟨Z269,(R (R Z5134 u84 84) u100 100),Z269,Z269⟩,⟨(R u7 Z1135 7),Z5862,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,Z7300,Z2248,Z2248⟩,Z3666⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5320 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u12 Z1397 12),(R Z6807 u88 88),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2507,(R Z7567 u88 88),Z2507,Z2507⟩,(R Z3939 u107 107)⟩,⟨⟨(R u94 Z692 94),(R (R Z5520 u32 32) u96 96),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1704 65),Z6934,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5056,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z5683 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z7149,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3498⟩,⟨⟨(R u71 Z320 71),(R Z5172 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6733,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2289 u100 100) u107 107),Z7401,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3719⟩,⟨⟨(R u12 Z551 12),(R (R Z5358 u90 90) u100 100),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1461,Z6839,Z1461,Z1461⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7601,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u71 Z739 71),(R (R (R (R Z5589 u32 32) u96 96) u100 100) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1760 u100 100),(R Z6988 u88 88),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z3033 57),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5086 u84 84) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1044,(R Z5755 u107 107),Z1044,Z1044⟩,⟨(R u121 Z2128 121),Z7199,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3546⟩,⟨⟨(R u7 Z337 7),(R Z5206 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6753 u88 88),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2342 u110 110) u125 125),Z7465,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3780⟩,⟨⟨(R u12 Z569 12),Z5424,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1553,Z6878,Z1553,Z1553⟩,⟨(R u116 Z2648 116),(R Z7693 u88 88),(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4283 u90 90)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R (R (R Z5608 u32 32) u96 96) u107 107),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1822,(R Z7052 u119 119),Z1822,Z1822⟩,(R u64 Z3219 64),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z5116 u32 32) u84 84) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R Z5800 u107 107),Z1075,Z1075⟩,⟨(R (R Z2188 u110 110) u122 122),Z7253,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3610⟩,⟨⟨(R u65 Z424 65),(R (R Z5246 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1376,Z6785,Z1376,Z1376⟩,⟨Z2435,Z7522,Z2435,Z2435⟩,Z3830⟩,⟨⟨Z650,(R Z5476 u107 107),Z650,Z650⟩,⟨(R Z1603 u96 96),(R Z6900 u119 119),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z7750,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,(R (R Z4432 u32 32) u96 96)⟩,⟨⟨(R u65 Z854 65),(R (R Z5626 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1905,Z7078,Z1905,Z1905⟩,Z3327,(R (R Z4981 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5035,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z926,(R Z5661 u100 100),Z926,Z926⟩,⟨(R u7 Z1993 7),(R Z7118 u88 88),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3434⟩,⟨⟨Z292,(R Z5142 u84 84),Z292,Z292⟩,⟨(R u7 Z1143 7),Z6716,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2252 12),Z7322,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3674⟩,⟨⟨(R u12 Z503 12),(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u12 Z1404 12),Z6811,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u121 Z2535 121),(R Z7581 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4116⟩,⟨⟨(R u7 Z707 7),(R Z5551 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1724,Z6942,Z1724,Z1724⟩,(R u121 Z2961 121),(R (R Z4478 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5065 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z5697 u100 100),Z973,Z973⟩,⟨(R u120 (R u104 Z2076 104) 120),Z7155,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3505⟩,⟨⟨(R u71 Z325 71),(R Z5179 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z6738,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z7413,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3735⟩,⟨⟨(R u12 Z555 12),(R Z5378 u90 90),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u94 Z1474 94),Z6844,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u116 Z2589 116),Z7627,(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5593 u32 32) u96 96) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1771,Z6997,Z1771,Z1771⟩,(R u121 Z3048 121),Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5093 u84 84) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1050,Z5772,Z1050,Z1050⟩,⟨(R (R Z2159 u46 46) u58 58),Z7205,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3564⟩,⟨⟨(R u71 Z361 71),(R (R Z5222 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1349,Z6757,Z1349,Z1349⟩,⟨Z2401,Z7489,Z2401,Z2401⟩,Z3786⟩,⟨⟨Z620,(R (R Z5433 u32 32) u96 96),Z620,Z620⟩,⟨(R Z1578 u32 32),Z6886,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7708 u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z4350⟩,⟨⟨(R u1 Z814 1),(R (R Z5612 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1842 u52 52),Z7058,(R Z1842 u52 52),(R Z1842 u52 52)⟩,Z3256,(R (R Z4940 u90 90) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z5120 u32 32) u84 84) u96 96),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1082,(R Z5806 u107 107),Z1082,Z1082⟩,⟨Z2207,Z7262,Z2207,Z2207⟩,Z3641⟩,⟨⟨(R u65 Z431 65),Z5276,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,(R Z6792 u119 119),Z1384,Z1384⟩,⟨(R Z2448 u107 107),Z7527,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3840⟩,⟨⟨Z654,Z5501,Z654,Z654⟩,⟨(R u1 Z1666 1),Z6907,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2837,(R Z7765 u119 119),Z2837,Z2837⟩,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨Z869,(R (R Z5632 u32 32) u96 96),Z869,Z869⟩,⟨Z1921,(R Z7084 u88 88),Z1921,Z1921⟩,Z3353,(R (R Z4985 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5000 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R (R Z5638 u32 32) u96 96),Z882,Z882⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z7091,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3380⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5126 u32 32) u84 84) u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u94 Z1107 94),Z5821,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2214,Z7275,Z2214,Z2214⟩,Z3649⟩,⟨⟨(R u12 Z456 12),Z5296,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1389,Z6797,Z1389,Z1389⟩,⟨(R Z2453 u107 107),Z7542,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3861⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5512 u32 32) u96 96) u107 107),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6922,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2851,Z7791,Z2851,Z2851⟩,(R (R Z4447 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5042,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z954,(R Z5667 u100 100),Z954,Z954⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7128,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3454⟩,⟨⟨Z298,(R (R Z5158 u84 84) u107 107),Z298,Z298⟩,⟨(R u71 Z1167 71),Z6721,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2257 12),Z7354,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3708⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z5345 u32 32) u90 90) u96 96),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),Z6819,(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2547 121),Z7589,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R (R Z4138 u32 32) u84 84) u96 96)⟩,⟨⟨(R u7 Z719 7),Z5573,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,Z6955,Z1744,Z1744⟩,(R u57 Z3019 57),(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5073 u84 84) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,Z5716,Z982,Z982⟩,⟨(R u57 Z2095 57),Z7188,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3519⟩,⟨⟨(R u71 Z330 71),(R Z5188 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1279 121),Z6744,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7445,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3754⟩,⟨⟨(R u12 Z560 12),(R Z5397 u90 90),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u94 Z1481 94),Z6852,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2632,Z7656,Z2632,Z2632⟩,Z4238⟩,⟨⟨(R u12 Z771 12),(R (R (R Z5599 u32 32) u96 96) u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1791,Z7041,Z1791,Z1791⟩,Z3071,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5100 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1062,Z5784,Z1062,Z1062⟩,⟨Z2166,Z7223,Z2166,Z2166⟩,Z3572⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1364,Z6769,Z1364,Z1364⟩,⟨Z2413,Z7497,Z2413,Z2413⟩,Z3805⟩,⟨⟨Z632,(R (R Z5438 u32 32) u96 96),Z632,Z632⟩,⟨Z1594,Z6891,Z1594,Z1594⟩,⟨Z2735,Z7737,Z2735,Z2735⟩,Z4391⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z7069,Z1893,Z1893⟩,(R (R Z3263 u119 119) u125 125),(R (R Z4953 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5019,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5643 u32 32) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1954 104),Z7097,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3386⟩,⟨⟨Z247,(R (R Z5131 u84 84) u100 100),Z247,Z247⟩,⟨(R (R Z1125 u88 88) u118 118),Z5841,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2245,Z7294,Z2245,Z2245⟩,Z3658⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5308,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1393,Z6803,Z1393,Z1393⟩,⟨(R u104 Z2489 104),(R Z7551 u119 119),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3868⟩,⟨⟨(R u94 Z686 94),(R (R Z5516 u32 32) u96 96),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u65 Z1700 65),Z6928,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2945 57),Z7827,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5047,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),(R (R Z5673 u100 100) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2021 71),Z7137,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3472⟩,⟨⟨(R u7 Z317 7),(R (R Z5163 u84 84) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1194,(R Z6730 u119 119),Z1194,Z1194⟩,⟨(R u12 Z2261 12),Z7379,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3715⟩,⟨⟨(R u12 Z548 12),(R (R (R Z5350 u32 32) u90 90) u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z6833 u88 88),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨Z2556,Z7594,Z2556,Z2556⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u7 Z725 7),Z5586,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1757,Z6976,Z1757,Z1757⟩,(R u57 Z3029 57),(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5080 u84 84) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z996 u52 52),Z5742,(R Z996 u52 52),(R Z996 u52 52)⟩,⟨(R u121 Z2117 121),Z7193,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3531⟩,⟨⟨Z334,(R Z5200 u90 90),Z334,Z334⟩,⟨(R (R Z1311 u30 30) u58 58),Z6749,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2332,Z7450,Z2332,Z2332⟩,Z3775⟩,⟨⟨(R u12 Z564 12),(R Z5408 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6865,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨(R u116 Z2642 116),(R Z7689 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R (R Z4263 u32 32) u90 90) u96 96)⟩,⟨⟨Z799,(R (R Z5604 u32 32) u96 96),Z799,Z799⟩,⟨(R (R Z1816 u100 100) u107 107),Z7047,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u116 Z3117 116),(R Z4914 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5111 u84 84),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1072,(R Z5794 u107 107),Z1072,Z1072⟩,⟨(R (R Z2185 u110 110) u122 122),Z7248,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3595⟩,⟨⟨(R u65 Z418 65),(R (R Z5242 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1372,(R Z6782 u88 88),Z1372,Z1372⟩,⟨Z2429,(R Z7512 u88 88),Z2429,Z2429⟩,Z3823⟩,⟨⟨Z646,(R Z5452 u100 100),Z646,Z646⟩,⟨(R Z1600 u96 96),Z6895,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2764,Z7745,Z2764,Z2764⟩,(R (R (R Z4423 u32 32) u96 96) u100 100)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5623 u32 32) u96 96) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,Z7074,Z1899,Z1899⟩,Z3318,Z4974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5027 u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u90 90),(R (R Z5649 u32 32) u96 96),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,Z7103,Z1977,Z1977⟩,Z3427⟩,⟨⟨Z270,(R (R Z5136 u84 84) u100 100),Z270,Z270⟩,⟨(R u7 Z1137 7),Z5868,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2249 12),Z7303,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3668⟩,⟨⟨(R Z491 u90 90),(R Z5325 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1398,Z6808,Z1398,Z1398⟩,⟨(R u57 Z2509 57),Z7568,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u94 Z695 94),(R Z5524 u100 100),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1706,Z6936,Z1706,Z1706⟩,(R u121 Z2955 121),(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R Z5685 u100 100),Z969,Z969⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z7151 u119 119),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3500⟩,⟨⟨(R u71 Z321 71),(R Z5173 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1207 u32 32) u56 56),Z6734,(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z7404,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3721⟩,⟨⟨(R u12 Z552 12),(R (R Z5361 u90 90) u100 100),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6840,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7605,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,(R Z4176 u84 84)⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5590 u32 32) u96 96) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1761 u100 100),Z6992,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u57 Z3034 57),(R Z4616 u107 107)⟩⟩,⟨⟨⟨Z88,(R (R Z5087 u84 84) u90 90),Z88,Z88⟩,⟨Z1046,(R Z5757 u107 107),Z1046,Z1046⟩,⟨(R Z2131 u107 107),Z7202,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3548⟩,⟨⟨(R u7 Z339 7),(R Z5207 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,Z6754,Z1341,Z1341⟩,⟨(R (R Z2344 u110 110) u125 125),Z7470,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3782⟩,⟨⟨(R u12 Z572 12),Z5429,(R u12 Z572 12),(R u12 Z572 12)⟩,⟨Z1566,(R Z6880 u119 119),Z1566,Z1566⟩,⟨(R u116 Z2649 116),(R (R Z7696 u88 88) u119 119),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4286 u90 90)⟩,⟨⟨(R Z808 u96 96),(R (R Z5609 u32 32) u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1827,Z7054,Z1827,Z1827⟩,(R u64 Z3220 64),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5117 u32 32) u84 84) u96 96),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1076,(R Z5801 u107 107),Z1076,Z1076⟩,⟨Z2194,Z7254,Z2194,Z2194⟩,Z3611⟩,⟨⟨(R u65 Z427 65),(R Z5256 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z6786,Z1378,Z1378⟩,⟨Z2437,Z7523,Z2437,Z2437⟩,Z3833⟩,⟨⟨Z651,(R Z5479 u107 107),Z651,Z651⟩,⟨(R Z1604 u96 96),Z6903,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7751,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,(R (R (R Z4434 u32 32) u96 96) u107 107)⟩,⟨⟨(R u65 Z856 65),(R (R Z5627 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1914,Z7079,Z1914,Z1914⟩,Z3328,(R (R (R Z4982 u32 32) u96 96) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5036,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R Z5662 u100 100),Z938,Z938⟩,⟨(R u7 Z1995 7),(R Z7120 u88 88),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3443⟩,⟨⟨Z294,(R Z5146 u84 84),Z294,Z294⟩,⟨(R u7 Z1145 7),Z6717,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,Z7336,Z2253,Z2253⟩,Z3675⟩,⟨⟨Z519,(R (R (R Z5341 u32 32) u90 90) u96 96),Z519,Z519⟩,⟨(R u12 Z1408 12),Z6812,(R u12 Z1408 12),(R u12 Z1408 12)⟩,⟨(R u121 Z2538 121),(R Z7582 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4122 u84 84)⟩,⟨⟨(R u7 Z710 7),(R Z5553 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1726,Z6946,Z1726,Z1726⟩,(R u121 Z2962 121),(R (R Z4480 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5066 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z975,(R Z5700 u100 100),Z975,Z975⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z7162 u119 119),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3506⟩,⟨⟨(R u71 Z326 71),(R Z5181 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),Z6739,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7419,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3737⟩,⟨⟨(R u12 Z556 12),(R Z5381 u90 90),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u94 Z1475 94),Z6845,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u116 Z2590 116),(R Z7633 u88 88),(R u116 Z2590 116),(R u116 Z2590 116)⟩,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5594 u32 32) u96 96) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1773,Z7009,Z1773,Z1773⟩,(R u121 Z3055 121),Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5095 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,Z5775,Z1053,Z1053⟩,⟨(R Z2160 u58 58),Z7206,(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3566⟩,⟨⟨(R u71 Z362 71),Z5233,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1355,Z6760,Z1355,Z1355⟩,⟨Z2402,(R Z7490 u88 88),Z2402,Z2402⟩,Z3787⟩,⟨⟨Z621,(R (R (R Z5434 u32 32) u96 96) u107 107),Z621,Z621⟩,⟨Z1579,Z6887,Z1579,Z1579⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7714 u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),(R (R Z5613 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1843 u40 40) u52 52),Z7060,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,(R (R (R Z3258 u119 119) u125 125) u128 128),(R Z4946 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5121 u32 32) u84 84) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5810 u107 107),Z1088,Z1088⟩,⟨Z2209,Z7265,Z2209,Z2209⟩,Z3642⟩,⟨⟨Z436,(R Z5279 u107 107),Z436,Z436⟩,⟨Z1385,Z6793,Z1385,Z1385⟩,⟨(R Z2449 u107 107),Z7528,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3841⟩,⟨⟨Z657,Z5504,Z657,Z657⟩,⟨(R u1 Z1672 1),Z6913,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2842,Z7769,Z2842,Z2842⟩,(R (R Z4440 u32 32) u96 96)⟩,⟨⟨Z875,(R (R Z5633 u32 32) u96 96),Z875,Z875⟩,⟨Z1922,Z7085,Z1922,Z1922⟩,Z3372,(R (R Z4986 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24638 ok24638)
