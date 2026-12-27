import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s24743 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94562295382060) (lf 57349) (lf 57349)) (node (lf 29139809902627) (lf 1103472078994309146) (lf 29139809902627) (lf 29139809902627)) (lf 1712209) (lf 3211529)) (node (node (lf 1138699) (lf 128649974513716) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 1103496271069052996) (lf 4228243495) (lf 4228243495)) (lf 66526963769429) (lf 3227973)) (node (node (lf 1543675923) (lf 981896874993221696) (lf 1543675923) (lf 1543675923)) (lf 104465551409306) (lf 15101272273) (lf 3449251)) (node (node (lf 1302683) (lf 1008926170144309338) (lf 1302683) (lf 1302683)) (lf 14564253833) (lf 1941681) (lf 128652189450304))) (node (node (node (lf 1335429) (lf 819749698234925100) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1103512761327796256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1843409) (lf 3178773)) (node (node (lf 112711552868493) (lf 116555078336564) (lf 112711552868493) (lf 112711552868493)) (node (lf 91880723694654925561987088) (lf 5903624713299868942348) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 190221619118106) (lf 3211601)) (node (node (lf 1243039680132456452) (lf 117654455763008) (lf 1243039680132456452) (lf 1243039680132456452)) (lf 4362592289) (lf 1603336999258325028) (lf 94561490010119)) (node (node (lf 120957017735308) (lf 1103489669972656136) (lf 120957017735308) (lf 120957017735308)) (lf 99740291179273090748661770) (lf 2023603) (lf 1053959967663112203))) (node (node (node (lf 4630585349) (lf 7896161321232462676012) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 1103490771497566246) (lf 129204227498147) (lf 129204227498147)) (lf 14698569923) (lf 3326235)) (node (node (lf 1433739) (lf 1053965465221333044) (lf 1433739) (lf 1433739)) (node (lf 1466515) (lf 936849886958714892) (lf 1466515) (lf 1466515)) (lf 1810645) (lf 3391835)) (node (node (lf 14429905047) (lf 8053882944) (lf 14429905047) (lf 14429905047)) (lf 8338874188302428700867) (lf 1071986469458690218) (lf 117653515960331)) (node (node (lf 1302683) (lf 1103492968776024076) (lf 1302683) (lf 1302683)) (lf 42336231399437) (lf 17114783959) (lf 94564711235624))) (node (node (node (lf 73735) (lf 100059853537332) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 1103492971191943216) (lf 130303739125901) (lf 130303739125901)) (lf 48934106488855) (lf 3309867)) (node (node (lf 5435957257) (lf 1008906378532094006) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 891813892429758502) (lf 105015642742935) (lf 105015642742935)) (lf 17114521807) (lf 3391851)) (node (node (lf 14563844233) (lf 9371909876321398472788) (lf 14563844233) (lf 14563844233)) (lf 1630279) (lf 110621361574202983892762670) (lf 112155286831111)) (node (node (lf 15100813457) (lf 1103500665894404116) (lf 15100813457) (lf 15100813457)) (lf 1695823) (lf 140204310388927) (lf 123151745286184)))) (node (node (node (node (lf 548869) (lf 981879282806980652) (lf 548869) (lf 548869)) (node (lf 55528894341157) (lf 1103486372645683226) (lf 55528894341157) (lf 55528894341157)) (lf 1513262256791060496) (lf 3326217)) (node (node (lf 614411) (lf 963882476215304244) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1103500669249847366) (lf 11879702695) (lf 11879702695)) (lf 14564384981) (lf 3211591)) (node (node (lf 10134659219) (lf 112158239719488) (lf 10134659219) (lf 10134659219)) (lf 1564735) (lf 1013430876934635680) (lf 3219847)) (node (node (lf 14698143899) (lf 128650914381926) (lf 14698143899) (lf 14698143899)) (lf 14027366537) (lf 974947) (lf 981896874993221643))) (node (node (node (lf 1335431) (lf 981879282807078956) (lf 1335431) (lf 1335431)) (node (lf 100067236438150) (lf 134702523777060) (lf 100067236438150) (lf 100067236438150)) (lf 1728595) (lf 3326229)) (node (node (lf 7527046280383705464964) (lf 1008923970718318644) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 6493920523659648335884) (lf 11879702701) (lf 11879702701)) (lf 14698569931) (lf 3342673)) (node (node (lf 1745045) (lf 1144031961552699456) (lf 1745045) (lf 1745045)) (lf 4765294659) (lf 1925227) (lf 918828887084204043)) (node (node (lf 2214846491) (lf 1103500665089097736) (lf 2214846491) (lf 2214846491)) (lf 120410282221763) (lf 1108019663920054450) (lf 1053962166686400523))) (node (node (node (lf 4630683653) (lf 9371900847131911159852) (lf 4630683653) (lf 4630683653)) (node (lf 15771984035) (lf 1103512761730449446) (lf 15771984035) (lf 15771984035)) (lf 48933972254741) (lf 3277089)) (node (node (lf 1695879) (lf 128649974808628) (lf 1695879) (lf 1695879)) (node (lf 1499191) (lf 828753601236353050) (lf 1499191) (lf 1499191)) (lf 17114603739) (lf 3318163)) (node (node (lf 12416376981) (lf 128650914381888) (lf 12416376981) (lf 12416376981)) (lf 55531042086981) (lf 1941739) (lf 123154631229492)) (node (node (lf 1318945) (lf 1103464382010146836) (lf 1318945) (lf 1318945)) (lf 114912724082829) (lf 25233924214) (lf 100059182432296))) (node (node (node (lf 1122439) (lf 1008906378532012084) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907620) (lf 134702926594110) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14564384967) (lf 3309875)) (node (node (lf 9731940489) (lf 1144014369366474806) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 1071957877524906022) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1144037465285902494) (lf 3285391)) (node (node (lf 14564139169) (lf 9371954912317672259668) (lf 14564139169) (lf 14564139169)) (lf 12027736550504854511622) (lf 17114718415) (lf 117657073008704)) (node (node (lf 2886000675) (lf 1103473178237517846) (lf 2886000675) (lf 2886000675)) (lf 5302214727) (lf 3162371) (lf 112158239719464)))) (node (node (node (node (lf 548875) (lf 1053936877918650412) (lf 548875) (lf 548875)) (node (lf 11074289796) (lf 1103473178908606496) (lf 11074289796) (lf 11074289796)) (lf 1712335) (lf 3260685)) (node (node (lf 1663115) (lf 112157031759924) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1103500669920936016) (lf 12819226795) (lf 12819226795)) (lf 1777879) (lf 3342663)) (node (node (lf 12013756563) (lf 1008922871206674496) (lf 12013756563) (lf 12013756563)) (lf 12819292335) (lf 7181492323) (lf 3408255)) (node (node (lf 14832378011) (lf 1103466580228128776) (lf 14832378011) (lf 14832378011)) (lf 1777873) (lf 679987) (lf 963886874261880843))) (node (node (node (lf 1335443) (lf 1053936877918748716) (lf 1335443) (lf 1335443)) (node (lf 26940786663433) (lf 1103492970386636836) (lf 26940786663433) (lf 26940786663433)) (lf 6107586579) (lf 3277079)) (node (node (lf 647215) (lf 117655797940276) (lf 647215) (lf 647215)) (node (lf 3691421747) (lf 7305577262904345001996) (lf 3691421747) (lf 3691421747)) (lf 15101305051) (lf 3473749)) (node (node (lf 10256632915856606773254) (lf 119854821228608) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 13624713411) (lf 1630361895557480490) (lf 9060220980)) (node (node (lf 4228112411) (lf 1103469879031496716) (lf 4228112411) (lf 4228112411)) (lf 8043708269824413548682) (lf 8121147495) (lf 128649974808587))) (node (node (node (lf 13221568645) (lf 981879283478380588) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 1103492970789290026) (lf 26941055131661) (lf 26941055131661)) (lf 117112149942421) (lf 3211559)) (node (node (lf 7600842271574581133446) (lf 139646433280052) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101717107957911) (lf 828759099465662500) (lf 101717107957911) (lf 101717107957911)) (lf 15101255839) (lf 3514795)) (node (node (lf 14563942551) (lf 9371900864724097204300) (lf 14563942551) (lf 14563942551)) (lf 13758931139) (lf 1941677) (lf 128651921014836)) (node (node (lf 10625756967207516225552) (lf 1103475377126588436) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 130305886871693) (lf 2007261) (lf 117653515960360))) (node (node (node (lf 1122313) (lf 1144014369366392884) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 134704134553680) (lf 1433647) (lf 1433647)) (lf 16577650887) (lf 3408183)) (node (node (lf 10805715081) (lf 918834386387435574) (lf 10805715081) (lf 10805715081)) (node (lf 12819259563) (lf 936859785516154954) (lf 12819259563) (lf 12819259563)) (lf 1843297) (lf 3359091)) (node (node (lf 972878685320429716) (lf 8634058128869695373398) (lf 972878685320429716) (lf 972878685320429716)) (lf 963883583311200390) (lf 1144045712696787118) (lf 123154362794048)) (node (node (lf 15235063971) (lf 1103486372377247766) (lf 15235063971) (lf 15235063971)) (lf 1712335) (lf 3260675) (lf 1008923970718318632)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7527091331768779194412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 1103489671583268896) (lf 56628540153895) (lf 56628540153895)) (lf 14027432081) (lf 3244303)) (node (node (lf 81000834017446539126980612) (lf 963886874261880884) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 828753600028393480) (lf 16040583343) (lf 16040583343)) (lf 1843417) (lf 3342667)) (node (node (lf 46732801122323) (lf 116556286296128) (lf 46732801122323) (lf 46732801122323)) (lf 17114325151) (lf 128658095751330) (lf 100059182333963)) (node (node (lf 14832377997) (lf 1103475376321282056) (lf 14832377997) (lf 14832377997)) (lf 1663051) (lf 2007251) (lf 1053958868151468043))) (node (node (node (lf 1089541) (lf 8043699245025388494892) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 1103475378334548006) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14295916691) (lf 3195163)) (node (node (lf 1302673) (lf 119854821228596) (lf 1302673) (lf 1302673)) (node (lf 11289650596080848748562) (lf 8781316788803793485836) (lf 11289650596080848748562) (lf 11289650596080848748562)) (lf 15101305045) (lf 3227993)) (node (node (lf 84023517546408279781031942) (lf 123153356161088) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 14161600707) (lf 131407411962059) (lf 116553870114823)) (node (node (lf 12819112095) (lf 1103478675124649996) (lf 12819112095) (lf 12819112095)) (lf 8634058124478159274122) (lf 8523800663) (lf 819749693805658152))) (node (node (node (lf 11074183301) (lf 94566053871660) (lf 11074183301) (lf 11074183301)) (node (lf 3288702989) (lf 134702523875376) (lf 3288702989) (lf 3288702989)) (lf 9003002018649834291348) (lf 3326247)) (node (node (lf 3288473613) (lf 918834384642506806) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669479) (lf 828755801064947750) (lf 135802102669479) (lf 135802102669479)) (lf 17114554583) (lf 3457381)) (node (node (lf 10805747849) (lf 963886875201421396) (lf 10805747849) (lf 10805747849)) (lf 13758931077) (lf 61030076833839) (lf 9329115188)) (node (node (lf 15100813471) (lf 1103489670777962516) (lf 15100813471) (lf 15100813471)) (lf 8707854109071898132676) (lf 210015244697710) (lf 100062269456424))) (node (node (node (lf 1188972292462395396) (lf 119852807749684) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7449485359) (lf 1103496270666399806) (lf 7449485359) (lf 7449485359)) (lf 1777753) (lf 3350935)) (node (node (lf 14027071633) (lf 1008906380142968886) (lf 14027071633) (lf 14027071633)) (lf 12752142506) (lf 1585320401054597152) (lf 3252619)) (node (node (lf 1269787) (lf 9371954913417183887446) (lf 1269787) (lf 1269787)) (lf 14564335815) (lf 1958097) (lf 9328951360)) (node (node (lf 12013887651) (lf 1103496267982045206) (lf 12013887651) (lf 12013887651)) (lf 16040714443) (lf 3350935) (lf 8053882920))))) (node (node (node (node (node (lf 90117) (lf 918828887084269612) (lf 90117) (lf 90117)) (node (lf 29140078370853) (lf 1103473178505953306) (lf 29140078370853) (lf 29140078370853)) (lf 12396644407632502292496) (lf 3227913)) (node (node (lf 106507) (lf 8053588020) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 1103500669115629636) (lf 7449468967) (lf 7449468967)) (lf 1549291054346977364) (lf 3260741)) (node (node (lf 1812111379) (lf 1008918473160097856) (lf 1812111379) (lf 1812111379)) (lf 532533) (lf 15101272225) (lf 3473785)) (node (node (lf 1269907) (lf 8634085152666482901082) (lf 1269907) (lf 1269907)) (lf 1630345) (lf 15906513073) (lf 9060679744))) (node (node (node (lf 1597573) (lf 918828887084367916) (lf 1597573) (lf 1597573)) (node (lf 819750800901554310) (lf 1103473179177041956) (lf 819750800901554310) (lf 819750800901554310)) (lf 15101206673) (lf 3195157)) (node (node (lf 11610988677) (lf 1053958868151468084) (lf 11610988677) (lf 11610988677)) (node (lf 11215841098488869093392) (lf 6051198665889813790732) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1558295504352788506) (lf 3244369)) (node (node (lf 1220755) (lf 117654589980736) (lf 1220755) (lf 1220755)) (lf 35738356162593) (lf 195719848296484) (lf 94567060111404)) (node (node (lf 120956615032972) (lf 1103490769484300296) (lf 120956615032972) (lf 120956615032972)) (lf 99740291233317385788735498) (lf 1859795) (lf 117656804851798))) (node (node (node (lf 1409392645) (lf 8043735273822407524396) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 1103492970520854566) (lf 15772000427) (lf 15772000427)) (lf 14698569875) (lf 3178785)) (node (node (lf 1695883) (lf 123153356161076) (lf 1695883) (lf 1695883)) (node (lf 3557187621) (lf 828753600833699860) (lf 3557187621) (lf 3557187621)) (lf 1810637) (lf 3440987)) (node (node (lf 7896026205551422750854) (lf 139646433263680) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1613893) (lf 1071986469458493610) (lf 117657073008692)) (node (node (lf 12819095703) (lf 1103496267310956556) (lf 12819095703) (lf 12819095703)) (lf 44535388872717) (lf 17114783927) (lf 1053936877918584872))) (node (node (node (lf 188423) (lf 918834384642424884) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 1103496269726875696) (lf 97318390243469) (lf 97318390243469)) (lf 47834326425623) (lf 3326251)) (node (node (lf 3288604689) (lf 100062269538358) (lf 3288604689) (lf 3288604689)) (node (lf 135802505322647) (lf 909828290939273254) (lf 135802505322647) (lf 135802505322647)) (lf 17114521759) (lf 3441003)) (node (node (lf 14564139157) (lf 8634058127770183745620) (lf 14564139157) (lf 14564139157)) (lf 12027664488512300269574) (lf 17114718443) (lf 116557292929088)) (node (node (lf 1335331) (lf 1103512760522489876) (lf 1335331) (lf 1335331)) (lf 5436465227) (lf 17114783935) (lf 6711410728)))) (node (node (node (node (lf 155655) (lf 1008900880973856812) (lf 155655) (lf 155655)) (node (lf 88253503491431971867082756) (lf 1103492969715548186) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 123709085573325) (lf 3178765)) (node (node (lf 1155211) (lf 981896874993221684) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 1103496271471706186) (lf 12819243183) (lf 12819243183)) (lf 14564384981) (lf 3227975)) (node (node (lf 10403111059) (lf 1144026463994478656) (lf 10403111059) (lf 10403111059)) (lf 69823350956087) (lf 1859683) (lf 3416479)) (node (node (lf 14698111123) (lf 1103458883646619656) (lf 14698111123) (lf 14698111123)) (lf 1777861) (lf 974931) (lf 1053954470104891403))) (node (node (node (lf 1204363) (lf 1008900880973955116) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 1103486373316771876) (lf 819750800901554310) (lf 819750800901554310)) (lf 5839167571) (lf 3162391)) (node (node (lf 253969) (lf 117654455762996) (lf 253969) (lf 253969)) (node (lf 11879686289) (lf 828743704692031500) (lf 11879686289) (lf 11879686289)) (lf 14698569883) (lf 3375445)) (node (node (lf 14295408773) (lf 1008926169741606976) (lf 14295408773) (lf 14295408773)) (lf 5033730115) (lf 61030076604459) (lf 954857688062918700)) (node (node (lf 2214846487) (lf 1103512759717183496) (lf 2214846487) (lf 2214846487)) (lf 129206375243971) (lf 2007253) (lf 1144034160575987723))) (node (node (node (lf 4630814725) (lf 8043744281021662281772) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 1103478677137915946) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1531272257522516036) (lf 3326241)) (node (node (lf 1433759) (lf 8053882932) (lf 1433759) (lf 1433759)) (node (lf 34638307581975) (lf 828753601639006240) (lf 34638307581975) (lf 34638307581975)) (lf 15101288607) (lf 3408225)) (node (node (lf 14563860629) (lf 139646433427520) (lf 14563860629) (lf 14563860629)) (lf 55531042021381) (lf 15906726093) (lf 9060515892)) (node (node (lf 53330676293649) (lf 1103469879568367636) (lf 53330676293649) (lf 53330676293649)) (lf 121509793849541) (lf 206716307161176) (lf 4295393320))) (node (node (node (lf 1237127) (lf 100062269456436) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 134703329247300) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 14564384919) (lf 3391797)) (node (node (lf 10805715085) (lf 7822338321638029361206) (lf 10805715085) (lf 10805715085)) (node (lf 9076626847213796245654) (lf 909834889216999492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1144037465285836958) (lf 3309935)) (node (node (lf 14564139145) (lf 1053958868151599188) (lf 14564139145) (lf 14564139145)) (lf 98531217821735768159698950) (lf 17114718383) (lf 119852807749643)) (node (node (lf 11208532131) (lf 1103475377260806166) (lf 11208532131) (lf 11208532131)) (lf 7449731147) (lf 3187075) (lf 963886874261880872)))) (node (node (node (node (lf 286739) (lf 94566053478444) (lf 286739) (lf 286739)) (node (lf 11544076420) (lf 1103475377931894816) (lf 11544076420) (lf 11544076420)) (lf 15101206735) (lf 3326221)) (node (node (lf 1155085) (lf 1053954470104891444) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1103512765085892696) (lf 16040452267) (lf 16040452267)) (lf 15101272277) (lf 3162443)) (node (node (lf 14161240211) (lf 116554944118848) (lf 14161240211) (lf 14161240211)) (lf 12819292319) (lf 6913024035) (lf 3441023)) (node (node (lf 10403094669) (lf 1103469878763061256) (lf 10403094669) (lf 10403094669)) (lf 1712265) (lf 1666396739890462770) (lf 963886877818667092))) (node (node (node (lf 1597587) (lf 94566053576748) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 1103496268921569316) (lf 26940786647049) (lf 26940786647049)) (lf 14430150867) (lf 3293463)) (node (node (lf 81605370723245044590002182) (lf 1144031961552699444) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3557187619) (lf 7453151215494289850380) (lf 3557187619) (lf 3557187619)) (lf 14832853205) (lf 3490133)) (node (node (lf 10256777031044682629126) (lf 1144034160575987776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 14161584323) (lf 13355938164155175485482) (lf 4295393291)) (node (node (lf 4228112407) (lf 1103472078054785036) (lf 4228112407) (lf 4228112407)) (lf 8634004080183119200394) (lf 8121147479) (lf 139646433263627))) (node (node (node (lf 10000375941) (lf 8634058105779951190060) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 1103496269324222506) (lf 24741897609229) (lf 24741897609229)) (lf 9003002018649834406084) (lf 3227943)) (node (node (lf 1187857) (lf 128650914381876) (lf 1187857) (lf 1187857)) (node (lf 105015777091751) (lf 7674638258362913259556) (lf 105015777091751) (lf 105015777091751)) (lf 17114603727) (lf 3375461)) (node (node (lf 12416376969) (lf 963882477154910284) (lf 12416376969) (lf 12416376969)) (lf 14295802051) (lf 15906480301) (lf 128652189450292)) (node (node (lf 10625756967207516225552) (lf 1103478675661520916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 114912724033677) (lf 1941725) (lf 6711312424))) (node (node (node (lf 9740061023700435124228) (lf 112155286831156) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719403) (lf 134704671424600) (lf 3288719403) (lf 3288719403)) (lf 14430036119) (lf 3162431)) (node (node (lf 11879456905) (lf 918834387595395126) (lf 11879456905) (lf 11879456905)) (lf 12819259547) (lf 53332287299617) (lf 3391859)) (node (node (lf 972878684649324680) (lf 981902374564741206) (lf 972878684649324680) (lf 972878684649324680)) (lf 14027382981) (lf 1958125) (lf 123151745286155)) (node (node (lf 11476983971) (lf 1103489670912180246) (lf 11476983971) (lf 11476983971)) (lf 16040730831) (lf 3285391) (lf 117654455762984)))) (node (node (node (node (lf 1106053) (lf 7822239236948668891180) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 1103490771094913056) (lf 56628540203047) (lf 56628540203047)) (lf 15101206733) (lf 3260687)) (node (node (lf 112709673787525) (lf 981901273039798324) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 828759097586614280) (lf 1450033) (lf 1450033)) (lf 1794139) (lf 3391821)) (node (node (lf 1243022085866012676) (lf 1144030862041055296) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 140200551833775) (lf 195719848542276) (lf 9060220968)) (node (node (lf 14832279693) (lf 1103478674856214536) (lf 14832279693) (lf 14832279693)) (lf 50033081294923) (lf 2007219) (lf 116557293224020))) (node (node (node (lf 872488965) (lf 8265060173910305767468) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 1103478676869480486) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 14698602707) (lf 3244315)) (node (node (lf 1433745) (lf 1144034160575987764) (lf 1433745) (lf 1433745)) (node (lf 1499315) (lf 828753600296828940) (lf 1499315) (lf 1499315)) (lf 15101305037) (lf 3277145)) (node (node (lf 12282159251) (lf 1144037459110920256) (lf 12282159251) (lf 12282159251)) (lf 15235342531) (lf 131407411962027) (lf 116557292929076)) (node (node (lf 1319071) (lf 134702523580428) (lf 1319071) (lf 1319071)) (lf 1679437) (lf 8523800631) (lf 94562295316520))) (node (node (node (lf 13221666949) (lf 1144008871808630828) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 1103486374122078256) (lf 97318390292645) (lf 97318390292645)) (lf 1761367) (lf 3162411)) (node (node (lf 5435957261) (lf 954863182198341686) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669463) (lf 828759099599880230) (lf 135802102669463) (lf 135802102669463)) (lf 14698602655) (lf 3506533)) (node (node (lf 12416458901) (lf 963886875335639124) (lf 12416458901) (lf 12416458901)) (lf 14295801989) (lf 69826438291503) (lf 918834384642424839)) (node (node (lf 1319057) (lf 1103490770289606676) (lf 1319057) (lf 1319057)) (lf 8707854109071898132620) (lf 1720444884563640382) (lf 112155286831144))) (node (node (node (lf 1188972292932182022) (lf 123151745286196) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 3154468903) (lf 1103500668712976446) (lf 3154468903) (lf 3154468903)) (lf 53332287348821) (lf 3408193)) (node (node (lf 14027202705) (lf 1144014369366933558) (lf 14027202705) (lf 14027202705)) (lf 12752142490) (lf 15101305049) (lf 3375481)) (node (node (lf 1270031589404983306) (lf 117654590095446) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 1712327) (lf 1958065) (lf 9060532288)) (node (node (lf 15235113123) (lf 1103500666028621846) (lf 15235113123) (lf 15235113123)) (lf 1695943) (lf 3514795) (lf 139646433263656))))) (node (node (node (node (node (lf 155653) (lf 954857684640104492) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 1103475377529241626) (lf 55528357437477) (lf 55528357437477)) (lf 1513254010252525584) (lf 3260681)) (node (node (lf 221195) (lf 139646432968756) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 1103512763743715396) (lf 7449600047) (lf 7449600047)) (lf 1549304248486510676) (lf 3342661)) (node (node (lf 1812127763) (lf 112156897542208) (lf 1812127763) (lf 1812127763)) (lf 532525) (lf 15101206689) (lf 3506553)) (node (node (lf 14698111123) (lf 1053962166686482522) (lf 14698111123) (lf 14698111123)) (lf 14564335813) (lf 1712305) (lf 8053587979))) (node (node (node (lf 1138823) (lf 954857684640202796) (lf 1138823) (lf 1138823)) (node (lf 95668720124038) (lf 1103475378200330276) (lf 95668720124038) (lf 95668720124038)) (lf 1712273) (lf 3227925)) (node (node (lf 13758472325) (lf 116556286296116) (lf 13758472325) (lf 13758472325)) (node (lf 11215908654132681342992) (lf 6124985642184786214924) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14832853195) (lf 3260753)) (node (node (lf 14295408787) (lf 1053959967663112256) (lf 14295408787) (lf 14295408787)) (lf 1441187619047604256) (lf 61029808136231) (lf 94561490010123)) (node (node (lf 120957017686156) (lf 1103492968507588616) (lf 120957017686156) (lf 120957017686156)) (lf 120410416455883) (lf 1859763) (lf 117657073287254))) (node (node (node (lf 2483134469) (lf 8634031084182186917932) (lf 2483134469) (lf 2483134469)) (node (lf 11745452195) (lf 1103496269055787046) (lf 11745452195) (lf 11745452195)) (lf 8043744303020015894674) (lf 3211553)) (node (node (lf 1302663) (lf 1144037459110920244) (lf 1302663) (lf 1302663)) (node (lf 3557072917) (lf 7674755343157132083220) (lf 3557072917) (lf 3557072917)) (lf 15101288663) (lf 3473755)) (node (node (lf 10805764245) (lf 8053899328) (lf 10805764245) (lf 10805764245)) (lf 55530505150531) (lf 1062978719843958954) (lf 119852807651339)) (node (node (lf 1302679) (lf 1103500665357533196) (lf 1302679) (lf 1302679)) (lf 1495237412451287052) (lf 16577650871) (lf 94566053412904))) (node (node (node (lf 319495) (lf 954863182198259764) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 1103500667773452336) (lf 130304007577741) (lf 130304007577741)) (lf 65426780905495) (lf 3244337)) (node (node (lf 5436088337) (lf 1053942375476887606) (lf 5436088337) (lf 5436088337)) (node (lf 135801968320663) (lf 936849888703545382) (lf 135801968320663) (lf 135801968320663)) (lf 1144037465285902542) (lf 3457387)) (node (node (lf 12416458889) (lf 981901275053113428) (lf 12416458889) (lf 12416458889)) (lf 12027736546106338197510) (lf 16040943823) (lf 116553870213131)) (node (node (lf 2617548835) (lf 1103469879702585366) (lf 2617548835) (lf 2617548835)) (lf 5436465223) (lf 17114718399) (lf 8053588008)))) (node (node (node (node (lf 155659) (lf 94564711301164) (lf 155659) (lf 155659)) (node (lf 94569074278532) (lf 1103500666297057306) (lf 94569074278532) (lf 94569074278532)) (lf 14027448525) (lf 3195149)) (node (node (lf 1269899) (lf 1008918473160097844) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 1103500669518282826) (lf 16040468655) (lf 16040468655)) (lf 15101272279) (lf 3260743)) (node (node (lf 12013723795) (lf 963886874261880896) (lf 12013723795) (lf 12013723795)) (lf 11732417495893667069982) (lf 6913040483) (lf 3359103)) (node (node (lf 10805797013) (lf 1103463281693196296) (lf 10805797013) (lf 10805797013)) (lf 14564237449) (lf 811091) (lf 963886874261880839))) (node (node (node (lf 1335435) (lf 94564711399468) (lf 1335435) (lf 1335435)) (node (lf 26940786663461) (lf 1103489671851704356) (lf 26940786663461) (lf 26940786663461)) (lf 6107603027) (lf 3211543)) (node (node (lf 647185) (lf 117654589980724) (lf 647185) (lf 647185)) (node (lf 97318457409680) (lf 7010429357724455305228) (lf 97318457409680) (lf 97318457409680)) (lf 14698504347) (lf 3391829)) (node (node (lf 1237015) (lf 119853479051328) (lf 1237015) (lf 1237015)) (lf 5033746499) (lf 1630363545429098570) (lf 954857684640038923)) (node (node (lf 4228128799) (lf 1103463281961631756) (lf 4228128799) (lf 4228128799)) (lf 129207314784459) (lf 2023543) (lf 1053965465221333003))) (node (node (node (lf 9463472261) (lf 8634040091381441675308) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 134702523826218) (lf 1417261) (lf 1417261)) (lf 1531272257522515988) (lf 3195173)) (node (node (lf 1695903) (lf 139646433263668) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 7674593220167616217120) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101255887) (lf 3440993)) (node (node (lf 10805764233) (lf 954875277900152908) (lf 10805764233) (lf 10805764233)) (lf 11953868503918561476612) (lf 15906726061) (lf 9060532276)) (node (node (lf 1297071879269629968) (lf 1103472078591655956) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 112713566560397) (lf 25233924184) (lf 112155286732840))) (node (node (node (lf 1368199) (lf 1053942375476805684) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 134703463465030) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14430134471) (lf 3473717)) (node (node (lf 11879456909) (lf 8043699250522946633782) (lf 11879456909) (lf 11879456909)) (node (lf 9076653868811560468630) (lf 936856486981271620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1144037465017401502) (lf 3342703)) (node (node (lf 828750302433935496) (lf 116556286427220) (lf 828750302433935496) (lf 828750302433935496)) (lf 14430036163) (lf 140203773485263) (lf 119856096297024)) (node (node (lf 11476967587) (lf 1103478675795738646) (lf 11476967587) (lf 11476967587)) (lf 7449731143) (lf 3195139) (lf 1008922871206674472)))) (node (node (node (node (lf 548883) (lf 1144008871808237612) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 134702523744288) (lf 1368103) (lf 1368103)) (lf 15101206733) (lf 3162383)) (node (node (lf 9887652990688889487364) (lf 112158239719476) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226791) (lf 5460866824533992112136) (lf 12819226791) (lf 12819226791)) (lf 15101272277) (lf 3195211)) (node (node (lf 7748434236364146507923) (lf 116555078336576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114325175) (lf 15772442819) (lf 3506559)) (node (node (lf 14832328845) (lf 1103472077786349576) (lf 14832328845) (lf 14832328845)) (lf 1777801) (lf 2023669) (lf 1008922873824018516))) (node (node (node (lf 1597603) (lf 1144008871808335916) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 1103500666968145956) (lf 1400875) (lf 1400875)) (lf 14698586323) (lf 3326231)) (node (node (lf 1187979) (lf 119853479051316) (lf 1187979) (lf 1187979)) (node (lf 3691405347) (lf 7674512144379207122956) (lf 3691405347) (lf 3691405347)) (lf 14832853197) (lf 3424599)) (node (node (lf 10256777044238822162438) (lf 123152013983808) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 15235326147) (lf 131407546245323) (lf 9328656436)) (node (node (lf 10805829787) (lf 1103473177566429196) (lf 10805829787) (lf 10805829787)) (lf 8634058124478226456714) (lf 8121147447) (lf 1144042956669141003))) (node (node (node (lf 11074117765) (lf 1008900881376870444) (lf 11074117765) (lf 11074117765)) (node (lf 3288703013) (lf 1103500667370799146) (lf 3288703013) (lf 3288703013)) (lf 9003002018649834406036) (lf 3260711)) (node (node (lf 1140957193) (lf 1144042956669141044) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091735) (lf 891813892295540772) (lf 105015777091735) (lf 105015777091735)) (lf 17114603679) (lf 3391845)) (node (node (lf 14563860617) (lf 8634058123372137234508) (lf 14563860617) (lf 14563860617)) (lf 117111747289283) (lf 1957999) (lf 9060679732)) (node (node (lf 1319071) (lf 134702523645972) (lf 1319071) (lf 1319071)) (lf 130306155323533) (lf 16376496348) (lf 8053489704))) (node (node (node (lf 1188959098322862084) (lf 116553870213172) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719399) (lf 134706147819630) (lf 3288719399) (lf 3288719399)) (lf 16577650839) (lf 3244351)) (node (node (lf 14026940553) (lf 954863184614424630) (lf 14026940553) (lf 14026940553)) (lf 12819194011) (lf 193520556769360) (lf 3424627)) (node (node (lf 972878685320429704) (lf 1008923970986836054) (lf 972878685320429704) (lf 972878685320429704)) (lf 1630405) (lf 16040960209) (lf 9060515904)) (node (node (lf 12013854883) (lf 1103490770423824406) (lf 12013854883) (lf 12013854883)) (lf 13893198023) (lf 3318163) (lf 117655797940264)))) (node (node (node (node (lf 1138821) (lf 8043600165833586163756) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 1103496268653133856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 123709085556881) (lf 3293455)) (node (node (lf 11611021453) (lf 1008922871206674484) (lf 11611021453) (lf 11611021453)) (node (lf 35737416622121) (lf 5534689831825006821388) (lf 35737416622121) (lf 35737416622121)) (lf 190221619183690) (lf 3457357)) (node (node (lf 1243039678052057092) (lf 981902372551442496) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 140200551833759) (lf 195719848542244) (lf 4295294987)) (node (node (lf 87971266199692) (lf 134702523547656) (lf 87971266199692) (lf 87971266199692)) (lf 58829979623499) (lf 2023651) (lf 1144030862041055243))) (node (node (node (lf 1409359877) (lf 918828890037256236) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 134702523793446) (lf 11745468587) (lf 11745468587)) (lf 14430134467) (lf 3277083)) (node (node (lf 1695889) (lf 123152013983796) (lf 1695889) (lf 1695889)) (node (lf 12282388627) (lf 882806691430170636) (lf 12282388627) (lf 12282388627)) (lf 1843421) (lf 3342681)) (node (node (lf 14429642899) (lf 6845923392) (lf 14429642899) (lf 14429642899)) (lf 14161633475) (lf 131407411765419) (lf 116553870114827)) (node (node (lf 10671579287) (lf 1103489670241091596) (lf 10671579287) (lf 10671579287)) (lf 44535388921925) (lf 7986798679) (lf 954857684640038952))) (node (node (node (lf 13221798021) (lf 1053936878858616876) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 1103489672657010736) (lf 97318390292621) (lf 97318390292621)) (lf 48934106587207) (lf 3195179)) (node (node (lf 2214731785) (lf 963870381587300406) (lf 2214731785) (lf 2214731785)) (node (lf 105015642841239) (lf 855785095410728998) (lf 105015642841239) (lf 105015642841239)) (lf 17114554575) (lf 3408231)) (node (node (lf 14563942549) (lf 8634040113371674230868) (lf 14563942549) (lf 14563942549)) (lf 117111747289221) (lf 13503516619794991923246) (lf 918834384642424843)) (node (node (lf 1843361) (lf 1103492969312894996) (lf 1843361) (lf 1843361)) (lf 8707854107422429315212) (lf 210015244697662) (lf 116553870213160))) (node (node (node (lf 1122437) (lf 6711410740) (lf 1122437) (lf 1122437)) (node (lf 4228243499) (lf 1103490773510832196) (lf 4228243499) (lf 4228243499)) (lf 66526426882133) (lf 3506497)) (node (node (lf 7674638256168252833928) (lf 954875276826345536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12752076954) (lf 15101305041) (lf 3408249)) (node (node (lf 1270064574955216906) (lf 1053959967663226966) (lf 1270064574955216906) (lf 1270064574955216906)) (lf 14027382921) (lf 16040730801) (lf 6845628427)) (node (node (lf 8338730055520019054755) (lf 1103512760656707606) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16040714439) (lf 3383707) (lf 128650914381864))))) (node (node (node (node (node (lf 286725) (lf 963864884029063212) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 134702523695130) (lf 55528894308389) (lf 55528894308389)) (lf 1513262256791076880) (lf 3293449)) (node (node (lf 352267) (lf 954875276826345524) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1103496271203270726) (lf 11879702699) (lf 11879702699)) (lf 123709622509781) (lf 3162439)) (node (node (lf 3422773267) (lf 1053954470104891456) (lf 3422773267) (lf 3422773267)) (lf 434221) (lf 123709622460577) (lf 3187075)) (node (node (lf 1794203) (lf 123153356193888) (lf 1794203) (lf 1794203)) (lf 1712325) (lf 130857723101360) (lf 139646432968715))) (node (node (node (lf 1204359) (lf 963864884029161516) (lf 1204359) (lf 1204359)) (node (lf 100066766635142) (lf 1103478676735262756) (lf 100066766635142) (lf 100066766635142)) (lf 15101206673) (lf 3277077)) (node (node (lf 13758734477) (lf 1144030862041055284) (lf 13758734477) (lf 13758734477)) (node (lf 11215908654132681310224) (lf 6272559594774731063308) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 121510733373595) (lf 3293521)) (node (node (lf 1220741) (lf 117655797940288) (lf 1220741) (lf 1220741)) (lf 1597507) (lf 13208400242012121219110) (lf 94562295316491)) (node (node (lf 1302559) (lf 1103496267042521096) (lf 1302559) (lf 1302559)) (lf 129206509478091) (lf 1728691) (lf 119853479051275))) (node (node (node (lf 4630618117) (lf 954857687056285740) (lf 4630618117) (lf 4630618117)) (node (lf 15772016811) (lf 1103500667102363686) (lf 15772016811) (lf 15772016811)) (lf 48933972369477) (lf 3244321)) (node (node (lf 1433735) (lf 6845923380) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 828753600967917590) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15101288655) (lf 3490139)) (node (node (lf 10134659209) (lf 139646433280064) (lf 10134659209) (lf 10134659209)) (lf 55531042021443) (lf 1071985919098699946) (lf 123154362794036)) (node (node (lf 1564831) (lf 1103512759985618956) (lf 1564831) (lf 1564831)) (lf 114912724082885) (lf 206716307161176) (lf 1144008871808172072))) (node (node (node (lf 581639) (lf 963870381587218484) (lf 581639) (lf 581639)) (node (lf 130303739076749) (lf 1103512762401538096) (lf 130303739076749) (lf 130303739076749)) (lf 12618104419557713788950) (lf 3309873)) (node (node (lf 5436219409) (lf 100063611715638) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 972878685722574886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1008926177661403294) (lf 3506539)) (node (node (lf 14563942537) (lf 1008922871475208276) (lf 14563942537) (lf 14563942537)) (lf 12027736550504384708614) (lf 16040943791) (lf 117656804573248)) (node (node (lf 2885984291) (lf 1103472078725873686) (lf 2885984291) (lf 2885984291)) (lf 7449747535) (lf 140204243271870) (lf 954875276826345512)))) (node (node (node (node (lf 286731) (lf 94564845518892) (lf 286731) (lf 286731)) (node (lf 11544076450) (lf 1103472079396962336) (lf 11544076450) (lf 11544076450)) (lf 15101206735) (lf 3244301)) (node (node (lf 1400971) (lf 112156897542196) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 1103512764146368586) (lf 11745452199) (lf 11745452199)) (lf 15101272279) (lf 3293511)) (node (node (lf 14161207443) (lf 981901273039798336) (lf 14161207443) (lf 14161207443)) (lf 96114251527134608588390430) (lf 7181475939) (lf 3383707)) (node (node (lf 10805797005) (lf 1103464381204840456) (lf 10805797005) (lf 10805797005)) (lf 1613961) (lf 811059) (lf 963886877550231636))) (node (node (node (lf 1597579) (lf 94564845617196) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 1103490771363348516) (lf 22542605918217) (lf 22542605918217)) (lf 6107619411) (lf 3227927)) (node (node (lf 647199) (lf 1053959967663112244) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 7231790286609372577804) (lf 1466419) (lf 1466419)) (lf 990912328639266970) (lf 3424597)) (node (node (lf 47832447049751) (lf 1053962166686400576) (lf 47832447049751) (lf 47832447049751)) (lf 13356277955) (lf 1630363545429098538) (lf 981879282806915083)) (node (node (lf 2080595991) (lf 1103464381473275916) (lf 2080595991) (lf 2080595991)) (lf 129207314768067) (lf 8523817079) (lf 123154362990688))) (node (node (node (lf 11074084997) (lf 963864886311043116) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 1103489672254357546) (lf 26941055131685) (lf 26941055131685)) (lf 1531270608053633044) (lf 3162407)) (node (node (lf 1695919) (lf 8053899316) (lf 1695919) (lf 1695919)) (node (lf 101717107957927) (lf 828753601907441700) (lf 101717107957927) (lf 101717107957927)) (lf 17114603735) (lf 3490145)) (node (node (lf 12416458903) (lf 954875279242330188) (lf 12416458903) (lf 12416458903)) (lf 11953940565910645915652) (lf 1941709) (lf 6845530123)) (node (node (lf 1297089471455674384) (lf 1103473178103300116) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 121509793849485) (lf 2007277) (lf 116553870114856))) (node (node (node (lf 1630343) (lf 100063611633716) (lf 1630343) (lf 1630343)) (node (lf 1062946280693858444) (lf 134703731900490) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14430134423) (lf 3506485)) (node (node (lf 14026940557) (lf 8265060179407863906358) (lf 14026940557) (lf 14026940557)) (node (lf 1515702) (lf 1071964475802632260) (lf 1515702) (lf 1515702)) (lf 1144034166482518174) (lf 3482023)) (node (node (lf 972865490509791368) (lf 981902373356781654) (lf 972865490509791368) (lf 972865490509791368)) (lf 14430101703) (lf 140203773485231) (lf 123151745286151)) (node (node (lf 12013838499) (lf 134702523662358) (lf 12013838499) (lf 12013838499)) (lf 14027448523) (lf 3227907) (lf 116556286296104)))) (node (node (node (node (lf 548899) (lf 819749694476828716) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 1103486373048336416) (lf 56628003282983) (lf 56628003282983)) (lf 1712333) (lf 3211535)) (node (node (lf 9887797105876965343236) (lf 1144026463994478644) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16040452263) (lf 828752500516749320) (lf 16040452263) (lf 16040452263)) (lf 1777877) (lf 3244363)) (node (node (lf 1220629) (lf 1053958868151468096) (lf 1220629) (lf 1220629)) (lf 17114325167) (lf 15772442787) (lf 9060024331)) (node (node (lf 10805747853) (lf 1103473177297993736) (lf 10805747853) (lf 10805747853)) (lf 972891882010476680) (lf 2007267) (lf 116557561512020))) (node (node (node (lf 7158066364012550996100) (lf 7822338316140471222316) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994466657705893576714) (lf 1103512761596231716) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14295916739) (lf 3162395)) (node (node (lf 1187975) (lf 1053962166686400564) (lf 1187975) (lf 1187975)) (node (lf 3691405331) (lf 7969660049559096819724) (lf 3691405331) (lf 3691405331)) (lf 1810651) (lf 3178841)) (node (node (lf 10256777044239291965446) (lf 1053965465221333056) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 13624729795) (lf 131407546245291) (lf 112155286732807)) (node (node (lf 10805829783) (lf 1103475376589717516) (lf 10805829783) (lf 10805829783)) (lf 8634058123378647646346) (lf 8523800679) (lf 94561490010152))) (node (node (node (lf 13221601413) (lf 1008900882584829996) (lf 13221601413) (lf 13221601413)) (node (lf 26941055082509) (lf 1103512761998884906) (lf 26941055082509) (lf 26941055082509)) (lf 9003002017000365523092) (lf 3309863)) (node (node (lf 2214731789) (lf 139646433427508) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 1071957877390688292) (lf 101717107859607) (lf 101717107859607)) (lf 14698602703) (lf 3424613)) (node (node (lf 14564139159) (lf 8265105231896812109908) (lf 14564139159) (lf 14564139159)) (lf 14295867589) (lf 69826438324327) (lf 8053489675)) (node (node (lf 15100813471) (lf 1103486372243030036) (lf 15100813471) (lf 15100813471)) (lf 130305886822541) (lf 2089087) (lf 139646432870440))) (node (node (node (lf 9740061023700435124228) (lf 117653516058676) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228259887) (lf 1103492972131467326) (lf 4228259887) (lf 4228259887)) (lf 9076770979996205891734) (lf 3309887)) (node (node (lf 11879587985) (lf 963870383869182006) (lf 11879587985) (lf 11879587985)) (lf 12013887643) (lf 193520556769312) (lf 3506547)) (node (node (lf 972878685320413320) (lf 1008923972329013334) (lf 972878685320413320) (lf 972878685320413320)) (lf 13356277897) (lf 16040960177) (lf 6711410699)) (node (node (lf 15235080355) (lf 1103492969447112726) (lf 15235080355) (lf 15235080355)) (lf 1695947) (lf 3326211) (lf 123153356161064)))) (node (node (node (node (lf 1204357) (lf 819749696892747820) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 1103500666699710496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14027432081) (lf 3326223)) (node (node (lf 13758505101) (lf 116554944118836) (lf 13758505101) (lf 13758505101)) (node (lf 35737416605737) (lf 5682263784414951669772) (lf 35737416605737) (lf 35737416605737)) (lf 190221619183642) (lf 3178833)) (node (node (lf 10182981059645083369476) (lf 1008923970718318656) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1144019320927797406) (lf 1603336999258325028) (lf 9328967720)) (node (node (lf 120957017735316) (lf 1103486371437723656) (lf 120957017735316) (lf 120957017735316)) (lf 99739700883462732043010058) (lf 2023635) (lf 1008923973335646294))) (node (node (node (lf 2483101701) (lf 9371864818334892130348) (lf 2483101701) (lf 2483101701)) (node (lf 11611234467) (lf 1103489671985922086) (lf 11611234467) (lf 11611234467)) (lf 14430134419) (lf 3293467)) (node (node (lf 1302667) (lf 123152148201524) (lf 1302667) (lf 1302667)) (node (lf 1466531) (lf 909828289194442764) (lf 1466531) (lf 1466531)) (lf 14832804045) (lf 3359067)) (node (node (lf 12282224791) (lf 128649974808640) (lf 12282224791) (lf 12282224791)) (lf 15235375299) (lf 1071986469458690250) (lf 117656804573236)) (node (node (lf 12819095707) (lf 1103490769752735756) (lf 12819095707) (lf 12819095707)) (lf 44535388921869) (lf 7986798647) (lf 981879282806915112))) (node (node (node (lf 7231862348606289805445) (lf 9371999926323713490988) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 1103490772168654896) (lf 95119232770189) (lf 95119232770189)) (lf 65426915254343) (lf 3244331)) (node (node (lf 3288473609) (lf 981884780365217846) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 882806693175001126) (lf 100617327796375) (lf 100617327796375)) (lf 17114554527) (lf 3457383)) (node (node (lf 12416360585) (lf 963886876543598676) (lf 12416360585) (lf 12416360585)) (lf 954875284410613892) (lf 13503584176538181550126) (lf 963870384875814966)) (node (node (lf 15100813457) (lf 1103496267847827476) (lf 15100813457) (lf 15100813457)) (lf 8707854109071898083468) (lf 17114783983) (lf 117653516058664))) (node (node (node (lf 1187977) (lf 6845628468) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 1103492972534120516) (lf 7449468971) (lf 7449468971)) (lf 66526963769431) (lf 3195205)) (node (node (lf 1204243) (lf 963882476215304256) (lf 1204243) (lf 1204243)) (lf 11946770586) (lf 15101304993) (lf 3424633)) (node (node (lf 10404368998033136959498) (lf 117655798054998) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1777863) (lf 1941713) (lf 128649974513675)) (node (node (lf 1351717) (lf 1103469879971020826) (lf 1351717) (lf 1351717)) (lf 1958095) (lf 3178761) (lf 819749693805723692))))))
set_option maxRecDepth 524288 in
private def p24743 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a6e385869a8bdf1be42f746b98df21ae2312c6f90c491b463838bb28bd31c1c2f446938e0e1a4a367c6d10d9d1b1e36886c68d671b4435946df8dde1b9236cc6ef0dbd1a76377869c8d931bbc36c45f78e1e17da33cc6790dd91af633c86bc8d5319e435446858cf21a1215cc6c905711aee36486ea8cff1ba435d46498dd219222f6c7090bd919a6384867e8c9b1c2432645938dee164a2fbc6f10b250ae633482b8803317dc00c45f18be200622f7c5ef003117b62f680188bd317a400c4b8181ba01845c04c0b836209f41864b5580ca2d525b7c10500c62dba59dc4c1167530260d48c08965b023c59643b181220ec2054c08b01510ece04883b2876f02441db422b80da08aa113c06d044d08a603682288497023c12544558b5611520a1c06b028511662d5845888a716ac22944578b56115a57ac06d15e92e065c0807298130214081817a980f145401b4c0584ee038c19182a0961714145854637820a06bc04285ff0e0e18dc0bd437180de0dc2601c1bb09dd300627584ed17ff10ec2574bfd8a9a09aa33bc6c90ced1a6633c869897f71c1c31b4bf98106036412b804501292fde080813097eb00cc1af4bf3811a07045f04bf1840e2c025f7c1eb17db0a5c112c06d04492fae01a835e97d307ac1084be7852615c230dc4f103a502ce30d80b297cb123c2844be3893214225f0c0fb17bf0fc406846278dd2189a5eec32303992f6e0438b5a97b31a1c2ff45eb80c202242f58bc28dbb1bcc36e4bd7865a2eda5aac27b16a92f5634486958e121a525e9c08f050e03421dac09107692de615580d08d1701845e9461981662de409946158166185430c87070df217fc3458bd380ea00241b143b981220ee25e8c06d051203425ddc06117752f3e2788406979b0fc427746578596195a5e5c2cb16b52f2601d8098978f0bb40a782e6978b180c32f4bc387c601841968364978301841b24bbf8d3e10125dec41f01a12eee00480748c3f187c0594bb980c204ca5dbc52b07452ed630186a2976718540594bb18426087a379c70b0de6164a5d7c061045e00fc03946658c0619925d6cb7100f52d8e06e823104ea195e0308b7f0d92195c10e8013000e2d8a5bfc0610c0e18cc5bf4b6781662d9c0e94bab849a0ab25d4c62f0c75198636486608d031be43404ba783da09aa348c6790d212e9602a825f041b07b410646178c2e02ca5b5c0b316d605ea582c0b308062c1430a4ba381da0ab25c0cb810399088e0f582229743018406a809500ea2e7e301860e96a301b45a84b9d885a112a11bc087046d2e6e35486790c252e66076826305592d4e0598b5300e917ee2fd86b296a30a245a84b27964e13da5cbc7110d831c2c3604b9589ee2c9c2e546ff8e021bfa30ec61d01651ab638586ac9727106c2c34b918b721772386c70f0e1a2d12311c6230e1218025c7c3f301a12e361ff84ea8cb71c1c32d4b8b860620d25c4c50108ed2e1e0f485250441194e37c86529703191c301c6f90c052d6e03180b316f204e2306c7090c1919762c98b5b0da5193e384865c8bf301945c045f5835202cc04b86150e0e182a2f5c691016617e430f40778c9e195c2f585f50bfe1a3c03b4b778c3202ca03bcb7700ed2e1637c868a9707195c364868e970307a410f4b7f80e6001409842a5854a02ca5bec09107de03425bdcb79016517ce2f980b28c5f1be43174b798c5e1be430c45f38be6186a152c61d054a199e2fa866696ef00241b2462b8e0e18aa5bac063007e03745b9c07316e302cc5a9cb530bfd088e14a806d05a6088a31ec6e90c7918c610389748be717cc318813096bf2d7c3274b6f835e04c25b6c7070c9d18e638486388d0f1c1c3434b6b8c721c2430b4b698c86073a5b3cb530c852d9605c82ac8cab18c4374865496c704c40398b618c562d7e38385fe96bb1c243114b5b8e1e1bc2588c09116212d662fa865696af1c44370c70b0dc1084e32b80b30bea1872107c20f0042084a5aac1e904392d4e383861496a307ac1114b4f8b5e17f42ed4b4d88020f6257dc5af15f52d2e2d785c883ef07d40fb85a89693113435985cb0bf717ec38245fd8bfa1c325a3c09f07bd2d162d785dc8cd71c2c33545fd8bfa1bec2e54b438b5e172a5a0c1f1006d2cfe2dd85dc9677076c59d4b3d83922cee094819e967310bc24f448b8b5610cc24584c10252115259bc82d101b0c0c4064b35885a113237ac6f50b251abe38086ae8d571aac35fc70f0d7d2cce07b82ac96630bec17e82bf04952cbe261809f03be0682596c28f04952cae2a584b5075a0f62594c5c709ea2c9e37f87010d992c96215844a964707bc0f682fe96430bec17f808f03da0a441254b1f88e611b408a44fd866e13f258ec09107ea0cdc1dc4b1b87f6071423984e68ce71c1c33940018012001400083e508c20d8c0998b198d1a2c5e3748630962b071423a84e50b86050a589c0c3019200da0f8c1ef03e216a2588c3f707712c3e1ff80d0961b12ec1ed4b0b87e22c260dd84e6960f12ec1ef4b058e0e1a7a27ec09107ea0ec2274c4fd0ba90f1e0488331078d139627480cd09c90f1e1e383ef07612c0e26185d49603172428e8aff8dfa1b5638586d495fb0e74251440f881e108c0684afb8b92176c57cc6fb15ef1c3c38644398b6a172a21bc437087200da57ac1f3051e08aa579c42f0939) (q (ReplayFast.packedGroup 6 0x41409c4d75895a13f26b9c27b044135c62d48d6f87f214e419f83b29adb1b7c3624d6b98fe2c326b4c06d044a00b40684d678dfa1b5428d4d65886617142d44d638a1e146a6b0c1b919e5357e2e981a1033e014c0544cbf8a1e32fc2964d5d8aa6029c1354bf5803e2fd265bc495196d356e56c8ae30a562ba26acc1ff0a3930fe2a48c3e9aaf0d242c9c5931aab1acc2254d53873a2bca2edc5550bb51b3636684f69aa3022c00e808f005a3512249c49308a5353e2da8b009a9b022c04684c10252068a654c4b9090e32a26a5c50f0a3935261ce85309a8f174c0d04d45842209b26a1c55104d535061368d3f803a00b41084c3f8122023c61f4d3d812202345ff4d3b807601d45cf86ea9a73022c04684bd1a6f07740d04d358dca1c4a699c5630b0d34c61478d2f83e60892696cb61026134ae1448d2683f7015c05441f983f207ec2d44d298b5207ec17f4d2783d60892692c3e9065a0dac5eacbd50745348e28184ec9a430fac196852506d5347e292836895a7037c0708ad29a3b03b412e80a89a3716dc2ed4d1981ee345e0dc80d09a2b03dc689c1bb01a11c3638686fa9a2310b424f4d0f95fe1722686c50f0a41342e67980d1011a0bfa684c3bf077a2aba683cc6906c534165cb849e8a8f151c2a583b09a0703e40758ab49a0300ec1df809699ff19e43314cfd835e05ee082817a99f70a2c1564bb580ea2ed42024c1f983e183a67cc2c905dd33de06f807499eb07a4295823a982b012460a4cf3811e0a440684cf18a961502677c0e100e933b614a822a99d7189408e46238892188c03a4ce98202041454f46238c4604721eac3d50aa202a2626cc4d00e9339e2f6860099cb00f403a461980c618625e2cbc5046d338e02e821099c3017401b4cdf84e6079c127823899bb06f4085814296f706ac5bd813699b70c2411a82f899b303b40544cd785760be266ac04d0151334e286851c99a310ac23d844c999710ac6654ccf88f633365c884f70d9e1c52665c47b172211343578712999312e42ea4cc78972114a1e2c34307893316148831e9987131c1d94cc18a92175265fc51b197b1b5c3714cbb8a9a175265cc0ef01511a7634e83c4996f12cc21a8454996b1bf45a14cb38d5a1b5428d858d089532c61a483c4995f10d422b4cad896a029c0c381a2995710842844ca988661152653c5c502820ba2652c24305fd328e2cd85d499430c2417d46cb8d9613d264fc6fd0b951b3636586cd0d5a1bfc226858b0b9513e6240844d0896045c1a181a507be072420084f896f30aa45bc4c9d8b2a175264dc56b01a1075e0ef81d701a132660948454992f090c2a0477d84860be23a7c74f06061df264ac1ed0495324e0448087191532462f182fa991f2ce4646c6c30dfe172a645c50f0a61322621684a2990f01943478b8516b22ddc007821e990b02241f586d09907022c07580d0990312d425746dd8dba149a63fc3b507720cc45834c7d80b2084263dc60d0d1131e61b28c7797b201ca255c3fb036a11b425581df09cd31d60dd80f917bd31ce021806301ae025437a862b0c150c3613b8323061931c613b83230c3a19dc1864c6f81b20f04023809898db12f40d24c6b80820d94634cbd900e9319e2a983dc98cb17042f34c25812a30940e74c6383660b2c0984c6181b6011c1e18098980f145c6034c5f8b56175262ec08b03450cee26085d486730cec19c85a896d7021c13e8b6a978310cc229426584ca2f0262dc28b16653166216849c96472c8c1084c57962e181403a4b5f83ca2ebc5af821c98ab0fec1b841cd839a314e60f864698a300ec1e18075189f2e7c04b4c4d8c121aa42034b5387ce2d4a625c03b00e931260028074988f152c2a24c4587861012621c5e509d92da63158b689883152461fc5630a85160e2c185d4987b00fc03a4c3b8a9e175261cc31f186f0aec17f4c358aa209b2619c28b038e2f82618c54f160530be0e38b0e985b13cc2014c2b86520d8a614c56501a1309e0848142984b18343224b0f85322c3a611c5490a8930865fd817e983f180c03a4c1d8786025a60dc4f3039d306609986550441305e09985f1962e17c22bfc57f0ba9304e0728c12977f1b445df4c1588920472609c4f318231b445b44c0f82662ea65d4817e981b189c2f84bf7865e0dc25ebc49b02fd2f265ac860700f52f061ea80a89773010c04a4bb78bca0a6418f46bf8d7e12725d9c60300f52ec607783d301511bde01d86f6866b0cd401b4ba1833217525c3c335066616a21ebc05504ce0f5c0544b8380e62d845b74b758c0601ca5b1cb8306c92c560328bb08beb035c2fa470f81ce10122f5c3e90bd501de03380768e1706ac5ba470981c2100a383c089176d1c060448bd68df3019c5c346f781062e8237ac1ab17ed1bc60d58bb88ddf06ac5b146ed87ca2f02375c08317911ba60358b1480e70184039407980c201e203ac06100e901ee030807a82f702140bd421d80ca087204cc083013108e6043823882ff02140bf436780ce0d9a1b2c06706c902560418094874302241d0436380ce0d8a1b5c06706d50da6033836882fb02140be422180ca088210fc065043d04e603181388267018c099413580c604d209bc063026d04c60318130873f02241cf40978106025a11dc08704750e8e04483a28dcb1c0437a46b58e021ad236bc7010dad) (ReplayFast.packedGroup 6 0x3b2e14985e69d930aec18a85c31d5e0bb2763c4c10252125c22c4ec582f22bf2761c0cb038e2cc2760c307060620aa71dce3b01a13afe08b8ebd8392067a75dc2bb062a0bea75cc2bb062a0be2650cca1172139761818e5c9d6f04a422c4eb586162e42759ce8711053ac610482070f893abe59682f886bb12fc052835d07bd3ab617f82fb0522092a417c307105d359615d8d649d57169417c47d7840a1f5a754caff0b8d3a9e15d831105f13a9624b84549cc71b0c38984a11c5738ac5a24b578aae398c5ab8d1a9d4710bc4204ea18a1e2fc43ee4e9f86863a6a74ec2bb06013a6e6878d629bf311fc6fc4d559cc62d5c2ec46db9aaa1b6a4b9c42b12e53a6610482070f752d1e2618b46832b0654136487f8606208a407c87f060a203a737ce6f10213a5e4298307116d217e46a830710bd3a5625e85d49cff0fbc73f4e8b86063a2a749c23505fd3a461848cd69017202c43d45d98aae16dc2ec4db1856236c2747c34919653a36216850f0b5e316436186c50d8e1b9436f8715055e322c66d8b449cd30d2473486b108953a2e18388329d130c0c18388289d0f0c14409480b860a202a742c879060a202241ace8506060c1c41a4e85902a0c144424e83860624e2740c343082e31e273fc41b076939f611a8c8a8f8f081c3e34e7b860a21ca73cc2091cef143473ac5b1160139ce4198307110539c6183882c9cdf0c144404e6d9a1638ee04f8e3a9cd72cb46fe4e698d92358a733c5b10b9139964228307114525d623e848112e9398e28885570a5939861818e5f860e209272ec3071061396e18288109c6738cc3894e598b6624a270ec3ef1c39395e1f783b2964b0d245924e319c62235272ac33707ea0eca729c5a705f5394615d831305f1393e066831e9c9b1b8c36b8d628d971b043654e4b885a39260538e3e9c8f0c0c4964e4582f206824a0c3031281390e15882c69c830c0c4894933860624ca498c303126138fe24084f90b9938f60dc82fa9c77076c0d044f989861bf438286ad0d9e13e271cc0f9034138de36387150bb136be28885b11b5d38d635986da9c2b38543894e338dfe2d0a718c30b10d938be37e85c89c5b1bf42e64e2b861205e417d4e29855e0bea713c037058210fc2d446ab885a3224355844a9c4b32cc37e4e2395ee3822710c2ef02d9387e01182109c3b0fe42c3470d8e1a172a70dc5990ba9386602e83de9c2f17f45c84af995f210e270ac6ff16952dee0318b7a9c270d641ef4e11890211ec4584e0f85de29ca612c0d718492dae0d88b6a823f012408f4e0d81c2379a5b4c0dd16d135162e78d448d1703843454d7b810635ea6eac0dd039d1c3e1f3870e8bd703842f54b0f81162c3a04cc54d1ba9011602280989b8701946e14d658b5635921eac0ef07a9347e1f68d1e983b036c60e4d1985163462691c1bb1a45314606d8c509c1709f411b470787d61c1a380c3e90e011be613f86f8892712e42494df183ea37c26f1c05d1bc50e7e1f1839e9bc307046f04dc18086370263cc4c318f138261858b3e976f071c5db426581de099237ac0630de91bae06a86ea9c0f0ed41d984350662115a702c5110a61380e29280069c030ffc14980d09bff0c0c18387268f4302243d08af30f5137f615d82e68a3b081c28e4dfb8b6637e66468af2891312242294df7840a334a6fac2890451047e224811e9be700c400f82108c2b185400180111a0d37c616782269bdf07ac11345478a8e15026f6c0df000d3016194836680ef093c6024007800e01da6f5c3ff038e17942754d7383d235ca686c3491a1937a62e2847305d52c3e03480e9161d379e27984069bcb0794140821c9bc7096c106439f86560ef41cf4b2d83e62cb25b4c1af16d22dba6f0c3f7095a13aa6efc54b0a2a0eac29f4ddd8aa20ab26edc4bd1b690b7e048806b05ca0b7c0fb85a9067e00da6eccdd9122211f449c4dd988f611fc48c4dd783d608aa6eac24304d1359e2ce85970b4607dc3cfc28904491e562d8850d1ace17223c7c79f0f2a11fc3c7479f890211f43cf4daf9b5e17226c2c5251b09374e26181a49ba3140424d84e69b9f06ac07186189b9b0f2c2ea4dcb80d605ca6e4c1b31b51371e25a83da9b8b14040b7401b80de006c0148211145d370e04381e90bd9370606b80969b7f17141764c3b897630ea6dec2cb0ddd026612b80989b7716cc2e545fb8bf6112a6dcc1e9162917e613d85f896bf08bc5af4db78e1a2d2a6dac5510ba936ce0c38d869b17170c6c54db18b8e36be2fb86fa9b5b1a345c28b1716ee003409945f5810a17d26d5c6950ca136a614086569b4f00ec5b94da58b5e17626d1c3ad0a7d31e62a980a707bd001e00b800718f136860e4816c9b3f0eec1af4d9d8bfe1a1c1b14c7b98f6025a5d7cbaf0bfe086c368465d85621972635c32918d5366e39882070ee93666181873a9b2f19941514d9381920314037806b09da364c275465d8a1a334c2df865c9b2b19a41a647678ece0c0c39f4d93887611da6c8c4b7030e067a6c7c25b0559363625b85d49b1701b4035831505760bb2568c231045e2b42345c6050d1a1a2a186c1ad06192d865b081369b1309d458a407780ee087a6c3c2bb05f53616141821e96eb2dd43514d83817a02ec2f285709b030f346bfc331076135f62e185e69af709e406c8b769af307dc1154d77835e))) (q (ReplayFast.packedGroup 6 0xbec0bc8c8c8b7316bc386446790ea1aac43984c3196a0ae643a842d0d5a1b045ce844a820f1efc75985fd020e3aec650817915fe201a083c2c90a1e20d42d78ee1191e10bc2dc8b9102f21c443898ead0de61ad40f1810708ce0ae431f8cfc99430c1479645fd8f7e3acc2fe86af1095323e18482fb02f22bfa425c4c1100e1ffc21c8aff0e0a05e43678b3d09ed1abe771830510ee37e41ce83571cf517f63df849b1d661f1c7788e8d0d5639ec261854f056e0e64771830510ee1abc2fe817919412076421881d109610ac5904b3f9c662e42429c47f1c2222623dfc7bf1cb63c540c3843b096e0bec75684af09b6135c1888029006a39b41d947bf9d66323c66685af1a7a2cfc66588530a1e1efa69ecccd191e3a24759818705f60c241838d3d108311fc24088409a7b16bc1818e17104d33367348c8e8f7f2fc43df4ccb860e323e6478d3d1d0a175c7598187096e0bec1848ccb100e201423f8ccd1d7e3c6a665c18705f60c2425b83051dc2332c43a4e5b9ce6396c2eb8ec31d1130360c38c0c9ce7396c2eb8ec31d09396e72d8e731c5a3a22739ce5b1cd31f1c59f8e889cb734f47428e2d830e13646064d3d8f8e323e59f8e84926324c445c4b3f830e2cfa606c4db19892cfe17d85ab086a3c7c2f1c5e31a512bfe23f8c8e95f30d0c763485f873a398a3ebc82510362be470447c79d661b2c59f885f09021f5c3e38afe8faf120418387d715fd2e761a18b96967f1b2c59f4b978a9e105c1ec839909392cfe48d830510912ce615885bb0dc9031e25b81870d96169c2d082bb1e3e12bc69e84d709b62cc406380bb1e3a0ecc72a80231dea02a40d0815d1e412cde20b88318a9e0f7a390cd11172e2cfa365c6cb166e1b2c182872090230c0c4354721860e21f2365c80b0d9613647798eb31c5a1c84408830309023be41a5481189022024408842d1cd22ce43ff472189020c5415b8303069720c441488170a1e10b459042b78902202440887250e421ffc216850f0b6a10e437e86ad0de62e7422682b5056e0d1c1a58c0c9c5b3bcc75986cb1cb60c1418384d909023c942168e7316733aec0bc8b391c5939ce44084d909023c9421688611cd316d428785c70dfa1bcc7148b389cb70c141838ef31d660c5443085b51102120478282050f9539361828f249c771aac4114c8d991a34426a7c2090a1e353a6d8c3051cbd2d367268f2295ff2bfc2e64b398d82127a590c5b51b611b2e40586cb06063bcc3658b21169a120471d8ebb02f2173437e86c11dc22ce47424e3b9cb63b8c5a68481060a20243ff8807087237e475786fd0e0a0e7408b86c10d9e3c4459c84f709863af25a6c303090239bc0c38ebb1dc6143c18287ff100e10e421586fd0df617dc35682af089638ec1a48e7a96431b2c7458e868d9739a47798e7309023ca4795848110022204771887710f237e41cc839d10e6130c618854f0b361abc0bc8b2105de1f2c1028a288d5f1b2c5a686ae9e5b200444088770f9616cc1028f049cd33bcc73981871d7612047348f2b860e209c41888170b6610ac2878db09cd3061c75d88811dc621dc287842b0b8e39a437e8e7b0de60abc71d4f29862a170c75d85e7030215a42734e3b830e38ea782c5c715ff2bfc6a545fb869217ea757c4810b961bf43568cd1089a10b47824d0d9c6a343235fc6bf0da5341615d8eaf1bf916e62dc842f1a0a177276cc0311db13b060528dd290173b044054f1d896e061c1d48f1c886310c415b86f2902b1f1c18387d68f8f1f1c40a4f2788f62c92665cccf1d7e332a66dcb91064213da38ac3071cde3b84287839d0b7210bc57986c30d8a1b1c37286df0e2a0abc2988cdb172138a60bc8e289e4b0c1c43c494392860c0c4664f238a1e14ba790c14508ed3c7678e82be9a5334a47564f1f896e061c2578eed1dd53c7609380a503453c6e40a8ccb100d3b0e0c387311d8633121abc3571d8d38ee26184dd0e623ab417f82fb00520a4418c8e3a9e330fdc2734f179ada14b2222c035088939c62278e351ac51abe3578d10901b2034738887c8d630c0c40446ab873a0d245ce86ab0d6205e436f8e7d05fd3c567448e849e2739747374e5f9cbe21d2406c30510193c461818e7a9e1f208c183887286730ce41b84f0d90a20c14496469d8d3a1b12785ccb918ea0682784c0bd09d9323e2d98c8e969b0d0c5a6443d887a0db41a04f0787de0ed2782c91d060a212a357c6c30d5e2e72781c05703453c0616982f8998b0bfc66282fa96630c7c5984eff87ee0eca77ec7030db2149a75ec1791d793bee15b82b5181b303408d4ef982823b222f7c1e70bde197c11b4ef782f2067262cc39d18b13bd60cf81a301d602a26dfc1411b7d2bf62168afc9d673a2c7594ef39cc23bc2468c5b111a13bc64028eef860a21d2776c0bf1d853bae1fb84ec804b02340128edc9dd30afc17c4731811a00b475647238e460c143984b3b898204a459d81fb03451b2e3658b389dcf0fdc1da4ee5860a1ffa73dce7b10053b8e2da85b310cd3b864038edf860a21da3dbc7cb060a1eda76ec2fb05fa023c15f4edb811a023c17e4ed983063ab276bc0bd09cd39ae18a85c31d920be40a78e6a857f0afc160803698bb023462e4ed583b60694074816e9da70a045af4ed18b963b3e2da85b311b93b3609484c103463ab459d80210151) (q (ReplayFast.packedGroup 6 0x10dc09280369a0b0c0c4524cfd806e060c76e4c678ace319c2c34cd58ace1502666c1870341330e046808f05fd2d3e0488b4e991f071c17d4c8d87e213b25d8c0cf1761319e143828d0a8130761818ee496cb032c5b24bb1817a0ab25cbc04718392e2e2bd8540969f0cc401b4b3b820204ca598c52b04712cbe19e83b08573169c2d282b895a302e45cb42e785ce055c1764a9b852a089254bc18f032605da4b9c2990ae1259617682ee827b04f408a46e58dca25cc4b2486d8a4a31aa092c86d024a060c08a8151033d25e60d58618903b207454b8ad1159d237e126883491a3015c5d84879817602f42b8481d90f22072459c303116521e6119822d153121b62608437006e049422a4853827e05ba425c303112d21262d382e6903b2b6c5688a9a8c2b019c30a481b83b6344a404c4c318cd20162e48b4b11a11f5e18587208f7f38546d247bd91321cc6181890c8d97027413546b186162d3a355c9010606222a2f1c54d1d2915d635888288a5b122c459434b818e0d0625e87be855f0abc06384bd0682169c3558c9886830d0435582af0b56031c618852d0aea0d2c2f145758d560abc24585ab186215d21a0c6ab018e0d04157434b8b56031c25e8ca9086617141a54575818e07742ba46ab855e125406344c7846a131a2fec187095d0d2e1a58d288bc7077406384bd0a12323c20984ee8a5b031c21a81871d5a00d42964575818e12f40948ecd08b2069466e8ed503f514b625e8cc3095d131e1cc853088a302ec05c831e868312f42d585d5068211442cf8c9888a30be439880c7097a257c2f3824b09a615d401487d6868316ac0638c31097a0d042d382f31676114a1a0c0c7097a16ac1a084550bc60d2e0c68caa86830d0406384bd099e0c5418c8ed9028616ac618845103ba05bc76a8cd503490d0606384bd1d6d0ae61a082be856f143c29642af9e263bcc28782b70576166c1578eb318620ae41a583030a1e0d2c73d8349060a20243ff842d0b6a164a1a5c4c7060e0d2a263c87910c221cc21685b51aad0ae606384bd0b36175461884c916610ade78986cb1d660adc15c86ab098e1ac441a85af0bf91aae18282b98d960adc26380c7097a0ae43df87bc85733acc36582b7098e3c943558f0f018e12f441a85af0b960c1c15c86fc8f7b38ec41442b78a1e1b2c7598e5f060a212415b8804898f061c59784c68e570a2c18f46cb9d661cac3658f128e470c0c43646cb90962e2c3658731018e143c3de881b0d560c1439184cf19191c8e39180c69037143c06383051012133c40e47bd90961b2c3de834b10011ef64258b8b0d961cc43de86ab018e0c1c391ce7b0e46206a3dec8791a9e237a395ce650d96212c75980c70a1e36c442188050f7a133c395484b9716031c39884bd1d92170c18a8d8b12be34140ee884a903730c42a7859512be25e23dec83710360e7421c86fd0d821b846458235099e0bfc3de8ec48e571cac5c587bd1642206c2e18852999710b4215891c998b12646554b318576169c06384bd030e12bc2658091166202ec0ee8d5e996b0c0c4534b2d891a32aa263ccb5198a031c25e81871d5a008477a82fb05fe0a44596803500521cc40ee84c71e1614241d9814b02c612bc2cf82ea996b132c0634ca188261422647c1811dd92cbe0638187165e00a47564b2f830e0bec17f8b2f098e132c6794b9d8d2a1a825cbc0bd09dd2e4639880c7030e3ab45978029098e03425c5c31903020bea425c40f109525e620d84d301a2027c6b5495f862e15ac2f34853818e1cc425e8ec91d720c547358d7d05263414205884b82ae1422420c1dd0a11201e2158d568faf075c28447bf83ba10545f147bd885a3a8a38ac59518611b96216842f12bd107618b8ecb05f1102e20e840b01a11b2e26480c68d5f130422a446788fe2562063c80d1016031c72e80c71cdd0ade2d78bf10f79031e357848b018d041e1f3827f0165031e08386af018e3acc15d86cb056e119c5c586e509023982372c30306961f5a233c307056f041c35780c71d660aec23382b71009119e08386af018e1b2c75982af1c9a119c28788350b5e0c1443a842d1d1a1b942c9839d0d860d0c3df8e7a818f122c06346af92f23acc287810705761abc7448307191a11fc5c846af8e2a25e4759810705761abc404880708fe212a357c71512f23acc08382bb0d5e393238ac71512f23acc287810705763a24183884119191c5636589791d66143c08382bb055e214c7788835056e393438a8e7b09863b8c726842d0dca164c3618b9c92f3041c06385a7030e3c7c26e84b7095e04a4260845703460f34703484d9bb2247a422c47d12f11f1e0c382fa8f7f130c5cb410790163acc0838c8f08fe12043df8307109a122c42247bf9d66323c24081070f7e143c3e385af17e20c1c650848b0f7932862eb849b09c91f1e7598c8f08fe041c3e3830709162e42647cc8f1cba041a647c1071d66323c28785af17e21eee18183070f75323e3e3848b020e1efc759850f060e323441a8ebb02f22bfc5c84c8d972210bc5908303102d2e4618188268e2722bc24588a28e1b10b435ac6fd0df61b0457b8e2b093d041e759810708fe120435a88070916201235aceb3020e1ad4245847f1dc11ad6759810708cf120477741079cde041c24587bf1d661f1c2d78467060a20142fec5b90612) (ReplayFast.packedGroup 6 0x3344203840514de1e941dd83f71dfe13b463385631a2a161a20ec019029e05344ce803d036e16ac20e81431be628a42f8844914d63c3c1c38bf514da29c41dd83e50ec703845da441d998600640a7814d133a00f44b681171afe1d8c53880e10242107453547638032053c0a6899d1afe3b2c09080df0b0a2962090c019029e05344ce803d08f2188c03a81030c02281c5ae8a9702421d8c4dd4d7f8032053c0a6899d007a25b408b84491afd3b2e1c38a6a9aff053c535841d070e29c220ec14f029a267403580e100ea17fc239868714da334453783f71afe10724b6c1dd0031255e4b682070fdd1e460b9838f14d500667658ef112ae11e408b801902de1e440a08f239c2222a23c8c479022e00643c84ef188f2045c00c817705de045c23c801902de05044ab8ef109023c8618189269de3045c23c801902de050477846318c621fc2778cef11d9711e42e88caa950f08c4701495792ae25662d587bc92af11e408b801902de05043c8c2ef02ed1af606e80748033006422486bd071e0e4c5358a8102a627cc6b581ab0f1b18bc3238c1a8d7b0e3c50c401988f216542cc80190be21e3450a81530d791e36790801917b213cc3c68153072629c23c6c5f108f216542cc86bd870611da2f8c5ab0fd62564103889880333c8400c85f11452054c4f38d6b0c6a1af41c9848309e628ca2f8c04f0422078c1c98383071e17c40a98a6b14e229b427983e5090630ac34386b68be311e42ca85ab0b3211dc3c6879112ae13cc5408a8713f2012419481010be23b2a00cca15141e054c1c9804f13ca287410880630202078c0f68a13010e0e0c50d838f14320124719832900313c8623c85d1072614225ecc5ab12ce1fb4103889c89a32f6466844cd89a206ec0ef84cd01a13c7e1e6835e9aff0fdc1e68d7e883b107440d4c7b81b633441df8c7a883b17440d185950b3610746f04f1b99a20c9c198836307ca2a2a6bfc5d10b560cc46bf835f095a3c0a78ac37513413c460d98b3a9e1f0dd45354f0b91523bc6181891e99ab03846834a7d805e3bc2527c5970b9e33524c4c5cf0b2e15045278a3f14fe29f4542852b0a4a2622268cef70ba21424268840e9df3045c2e88c5c9987166c6614ef78b2a1664035806f08ed3bc62e885ab0b9e007404883db06bd3bbe2e8842303c214223d2c5ab0f4a12043c9479b80921e6a776c5d10b32030c6a784e69dcb0274137433b8b560cea6bcc2951af10cf619e84a907713b666598c9e9abf0ffc6af4c8f8382323a63ec1eb18f90a86757823305413b562e2814108ed34f60268d3c9d9b015465c4ca98b5e3a6a35fc42d0a1e0d2428d839d0d7d212665484b9090e016c22944578982115a244c4330911167e2cf88489c070fb47014ecb88c235aa764c3ed03ca0ca45b1486b865207a41f68b628f8b1fe43ea82090f89207e101820511951ffe3ff886b0406207a3ffc207040a1ffa757c03f1d5d3b1601d80949d8704140994c5f8972317a75fc3f7095a35fa75ec3f71afd3ade0d581cc854319941504eaf846601ca752c32d07d20d92751cc5303a53a3608781429d171a143094c1b81ca306a744cdf302853a1e1fa833706e139fe6438365162b004400b8b149ce70cc477f4e6f8aa209a2640c3ad190139b614b82289cd705040ba4e6981be365c0394e6587c6101259fc47f167d34d669a85dc9cc30fdc1d84e5f9c3a159429f4e5d80ba2d3a6f6c2751bd9396e36a86ad0a460b142274e53848e08f406340198d22006271dc06116e534a601e810301ba05fc69480749be337c41b88339006a0b641134e3387ca11846154bdf81ea01a40e38bde9c43023c14780d099a30fa41968362981b040c0d4817e8c4700f4311479b865211241a6478f8ac61502064c0df00e5031606480c509d91d9e06e86f5007a315a3b1c3070ded1d360c38e528e771d1c3b3879b0902167c3a5873b09161d8a3a5c47919321e3a39dc7470ece1e6c24083030e9a1cec3a58ec68f371d9c2d0859f01920314668879b0f4613ac2e28c0c8f3711e43cd4cd18ece11e42cf85c10f461e6e64c879a8ecf1d9c3c183030ea932462d081871921072e1f381cb177d1d9e06480c50ece116c71987470b5a172c38286cf0ece1bf4356859f1c7633446fc873a99a301ac0348cd11c4213da71dc3030ece1d1c2d6859f1c7637e43b14e3b8b961bf4356806b00d233445ca8e21822e38823b3c5a10192031471d87670b8230342754e218392388271dc0c9018a1714719c5c309d938ae1f681e516c5385e1cc853e9933130464c4e158a7a0eca703cdb5018d37e626081291d49073606e81cc8e970d0c3ca874a972b12045ca4dd985761df26d8c6d50dc2334c79181ff0ee308d413447478e8e0c0c3b84c978f5e090c75547af8a9a325a3cdc45b0f1e1e6c23d87ae98ff0ed42a78e7f18fd1a2e1f2868a9013029c40445fd896e17f2587c1c7161d011606c80449773035c5dc4baf80ca2eba2f9c0630be531c60d68c709b5b018c6d64b638a4a2d8c6c24d6b83562cea683c04100e9326e3458b170de200540028d0691cb3a5406347238e4623925c7c0f9171d15a62b48c9a9abf0a3468a4d57822e3bda6a7c08d012212ba060c59f0b420452012c08d011e02fc0608c39004904f615f80370246060c21f813c9a7b03a40544d298c721802092c2bf0982)))) (q (q (ReplayFast.packedGroup 6 0x31844dd82ef136a0b244d6884102d2055c4d886f5135d21064da89ad0ba2271400c88410c6126d617782c90ba2058c0a4815b138a26bc28489b10c6206ac09b441d88c2006200dcf1b01c210745f5825b1a8a34fc60f82a90aa22e2c69d89b5137a341c30486a9080a0f841f2801b1a2926d62a8841d17d6096c6a28f1b171634ec070805d042207ac4da857b138e0f9c1ba8405137e1a8c2928b850c062eec3764d3b8b560eec69d8d9f80ba0d7a69dc3bb01c226f468386090d5215ec7784b8b9e36100420e8beb04b635142e885970aa209346cf83df1a760efc1e18a7f17163bfa69dc0e11a75367e07085ab00ba367a790c0d51a753c6e20e8f0b98c216144e14beb883a31844d9441d97d61074785826304ba1544053857b06ea28b451285970a8228dc72a83e714620cac78f4beb8af610741318a2f07ca3c2c12e8a25183e0aa451b8f211e1e28c4295832d17d60eec6e1cf1b08092fae5f5818f032e089450089cd144600f408180751b861802787c0570b563c3a790c26304ba289451b841d145e0f94785808b183e0aa451683291e3e28c4790806d10da288a790c3f71a293c7e1de8e650a563c6e350869507411076131829b08393c2e131829b01c2107260fc2a9183e037406a8a0f173226c260fcc1f0b0a16ac154824d1e1628cc5408b9904b601744e18d451b3f367c69d4f0b983e09347858f1b1e3e1bdc4de4f1f80ba08440f5802904b616ac6a2835f0776174412681a10dee26dc4da8f1f0d46194c4dd857b06ea0bbc4e389bf05921be278fc40507c207046a04f1b8dee26ca785cc1f0b56098c51680571e163c3e1988f1e9e17307c1318a2d04ba28940438a0f00c217442cc8a3107c63c3c03a8005007a27340c98a01095e2dac0d48a2b198a3c2c30f827f1bd628da785c3e31e153c3e1f186091e171aa4706838b1469307e2c282a9049a0d0c0208c1f1e16098c51980750c061a8c7878f179cca28c2787c263146609742a883f71e1e31e42cb8b8b07693c3e24d84ad140206a403a8d290bfe18144e68bfb0c92306c0bf8a35020a052c4f34f0b8b0a01041a185d10aa20f7c63089c31366096c6a280750c121aa477883ff1cca27041d884ad034139961de8e649de3165c4e3854107ce3bfc20283bd1381318612686f6983f01045078a1d173226c460f8c609dbb27245dc89ae97d716ac0108bea9a830aac2a88b7917a6022c6a04ecb8b0a2872715c29b0af617c44fe83e71c1935fe07080dd143a05a45384c4d81c231325ecca2913aa255e3188018823f047c31889e708c228ba318c5ab0c62255c23d847f1149255e3188d7f17b118c63188bd908fa261c10387f68c6316ac23d847f12ad047e00c811f139a277c4e584f30c6125ee2ca859908ee28a45358a7514e627bc5368a3d065211842928e2b115a081c4bd4ea98b0a269a71ec2ef133935fe23e88c297372e6c2024d519a6234ac1364d45806a008c6a24c5d81c230f46838a2c988718646d6801506c530de17f81bf05f130d62d2853b05fd030e06180d08f971f2c74c87e2894b0f2c2528ebc97eb12f40ee8cc497cb15446a84a5b8122023c61149ed885611f4226496d8116023c61a495d873a3c5c24e40c3818602fc048808d1801256e13e85f292b3022c0478d42929f13b43f3c4b1095d1ef6047808d186d1e965c283648f473aa46b147938aa62c0a3c8c03703163b723a5c2f70b511cc62e88be486df0d246b141198232229209ac3a70a7d04661a488948033046423c81170b2a1664090801902e61e441c1844908ee256208cc96d08f2166477b874b0f450066090801908f2045c2ca8599023204d40dd847706de1ef209ac96d0b56047c398896d0f26047e2d58134823325b42d58119023e04d67918898823f046400c8165024211e42ca85cf0b3206ec23b836f06ea0dec3d28587131e26840808449023e1f9c310899f0c563c4208cc12108f216542cc8119026a0dbc23b4135826a1e4e790896d09023c2a09ac5ab0e61046600c859b0232296c0da8e3c823300640b2812106f60e1c08c862d0c6a2c5c5ae86910c0a04d40808793182a26823c9c03d00ea02b406f8a5f1856297209ac98f13da00f467b4119870e253c00c81650242165c2d585cf026a04644c789ed0fd61e4c118881b13d20bbc14a8297051e15046be89fd12b625742ab896094b7253c090896d0b9e161c1778c4317e904d6080813492a312b45844119889204644f9813599f204d24a7c01902ca048423c85950b9e16640dd847706ea0dec2c387a51e2a263c224804902021f9c4cf8f110c5a2d7408e47e7934e17442d585cf06120a642f28c8313160f7c1e1894f1b6e25423d2c479024216642ca84770b9e0dec2c38375003206ec01e896500ea17fc3158a5b05de0b245fa82d30532320c3d285cf0ba20f7c2d589f913d227cc4d7823108920f0c3f34bf58b2a166c1768bb59a620be252dc9ed02023c4409a8a5b05922eda4b2c0e101be298a3dec5d101ee31742ca859b1a322f444b247a5820204d22f8c9f90b0a27b220eca330b0a289a090c019029e05344ce841d02821e941c38a6b089217c40908a2901aa037c10789bb04c629623d2c5ab12da10740a08019029e05344ce803d036e01ac53880e100ea17fc30486870d521e9422487bc8f4b29c42cb85cf14d63c3c5368f1b07ca) (q (ReplayFast.packedGroup 6 0x6c03e82c905de38f40348107028e05844f78e0f0356161453880e509e6306c32586a90cc6101c2048a6d07c20f8c1dd8d4114de13f419b84db06e1041e2c2807d05920bbc4ea824d020e26ec5dc86110c92006c71e81c90ba229c408f89ef02aa383c284812117b2306c22d81a71d11047e5dc86130d52184432480d705de06ac60d8e0f07020e345368a6b07ca3112083c07d05920bbc4ea801b1c7a07242e88263145233144ab83951c1d01f60e4801b049a041c08f82131c7a263c03e816d131a0b4c63986f5133e262c316825d04c6193c4cc8853132901f600d8213023e263c2c289a71c7a01f4083806d0b2a166c15582a90aa2058c174864d1aa20894209803507c212441b8464d8b2a166c08f801b042638f403e816305d2263c2c289a7020e01b415589a307ca104c3268106882706ac072808b04ba064c4cc8991010e04142f9827f185e26aa109c39500f9047e03e801b02aa104a03ec58503921744284811f0426041c477814714e601f45f48bd891df072408f81070b3605c4326825d03260bfa326c5511aa1084e0e4821302e9047e08381c90036154417782d705a6047c4c7816f133e31f44ca8d51049a09744cc819303ce26bc4c8411f8b0a057c08382ef05ae19344e481ab13c207244ef811f08b61e3409b464d82be041c17782d305ae0724126884113f6193453d86f504ba098c3168a55146a193c429c1e71c1521060af82ef05ae006422d8585023f1744284807d17d20e0c08f420b87fa2fb401a8370820f006c08389970416291c51e815f02a6273c4f4801908c20e0c520420b82d628f2083c01b020e082c109841382ae2672109c06b003638f409f8d4107c2072412689a9042610444d380e509e6101c4ce86a1029218344c68bb912ae262c13189948417041c0a3815313aa0724083814702aa084c0a982a9041629ca109c06b0ba2142420981c51a81082e0e485d112ae28a45cc81a4820f093408388410416084c0b589ef18e605840b589d4842705ac4dd420b9082082c083824d10a616144778213136226fc4fa8c7313b526c607286630d461a84317860d1dba25ee0d58461026d23be0af89bb13de29b453881ab09e6000461248538b2a166c707864d02be0baa420c20b020e006c2ca859b049a38f44c789a313160bac0d580d718e626340b189a908c204dc31a86a91d52198e1f28de68417041c032801b049a082c1c1898f131606ac04180d718e626340b189a90b0a269c279857b13560a0c1f38b0507863c52326c9c513f631cc4f042139386277c63989f88417072400d85d10b2a166c2a8824d05d638f44dd89ef18e627540b08a73198a0df41bb8a7107be29ac27983c311dd041e131825d0392006c2c2857b020e1934109820b132919362bd8263003616542cd82eb1c7a0e541c7838312f5084e0e4810704ba15ec331858504c6006c109820b871e0e0c1054213839217444c78999134e193404380e507ce058c5bd89bd1351082e33181c90ba216542cc8cc5041619341ca8477023e084a326c98f1332269c4c681ab010e03941f385f1820217ca109c06514aa2a2454889fb010e1be41f280e50356084a105c15f02c60e5a083c57b0b0a098c00d85d10b2a16644d58383072a0e3c6628477152625ec0af811e8037006c420825d04160bbc16485f105a60b5432680dd0b0a15ec0838b5f0cc709ec1418a56820f03740308a3913d2198c5228a49010e06ac58b81068cc727a437a8b6f139e064c501464d84160bbc2f882d30c9a0b24420825d0036284c508827b16be038476545f18c9a082c33181570be227940b189cb0202285c0d9885305de0b242c2857b143a35fc51083e712b517c642980870416198c0ab801b007e018414d80dd136227c40d6827d0af617c45a989fc9363037400d885303ce082c3318163108209340d589b113ae09f404380610b0a15ec4ef89e307ce185c5bb864f0c0608e4683852b13b23c3c4ee49b181ba006c10582ef059200fc62b86f490a7082c177866302ae058c32682c91082097400d803f13d6274450986f501ba315a331c64d04160bbc164884104ba006c0388853136205bc0c98663140a27ac52a8a1316d213cc2c28a528cc72104038820b0c9a006c12e82ef10a626c40b78193059209340f38663142e27944d789fe8cc72104038820b0c9a006c12e82ef10a626c40b781930592198c4f88a0914f62da4279858514f1198e00d81e7108201c4105864d02de064c17782c9049a198c4fd8a0d135f26bc5b746638036079c12689b51c16198c3548e2a936b06b4105864d05de0b2400d85d1136a3754323862f026e16144dec5090c6126d60d6801b03ce082c17782c9049a13c431889af026d26c6164814905ae272c4e889d7139e037413e8b5e90a7193410582ef0592210412e801b00e2174408b816f10a601ac16b8d41136232844ab49b1943e295452380dd04f62d7a4adc08712b526be316864f1c151936326884084172104105864d84ba166c0c782fe8417285406e801b1082097452681e700c2082c1178a3d0b0a15ec0368a7114ea0f9c32685ff1879193613f8087049a196c3688239034e14ac6a083f714dd082e50a80dd0036210412e8a4d03ce00fc12680730c02193410589af0326281c0d48303170126be16289d49083006c01f8f0b0802038403a85ff0c56) (ReplayFast.packedGroup 6 0xa455281a71b52037c180c585155107d60148aa500ca069c5b98085153e06f40df8657155907ce07180df03872a844e58a94836b070c0df89dd153900a60e28028819b2c5c302807a80532eec01489c312f500a60668a9d039200a40b740cd954206e40da81f503e60c02014ca95019a03741bc8ab9177607ac0f98aa3154e00fc03985ff0c0e18ac3338029155a01dc5dc4029834e06fc0148ce902650de654a8379170600fc5bd8aa2970703345cc80dd034e2e0c039800d1a592e0e03080cd034e03745cc8b8316e62a7c14281bf155925ee4e5817117160b3c169897b03e62eea4bdc1c1060103364bd8a9d0c9a03324bdc97b01992f3e0e38aac92f7032c11482c913962a841ca838f07060e4c55b8aaf15622ad44bd8b191c6503360668bc9838a2a72066c1c7037603345504bbb819608925dcc57b15510de61f683e715620de455a4b9985922e2e0658228819b032c06682c90451033654a80dd155a033406589ad16f62a8c1198aa9155615ec55c8b8b156208940fb8df09717069c14283ed03822a7c6748b81810a17ca5bdc0cb1a4d2dd67578aa296d32bd40438aa6867b12a42a3833c937b270c54a402983e62a9c0f58aa308b600d4016802907fa2ac42308ab707fe30bc2f281c70e16348c4de80fc87fb0ff41b84b638386050a5a9c277050a2aa455c80fb07e62f4258ec46102622adc0d5816915412b1619583a095270c8c0e94a878366018c1658a8716ee2d6c329801304412a1e006800f183129e614a86a715491956138828905162a9455681e90596088432a8d7694eb187433b82c906190b860d581ad153a0b84556470b81e62a5407b8aa101f62ad406980bb0e162a9453a88ef044929d606980f3152a03ec55a80f715421c2c55280bb14f22ac453a822494f303dc55080f3152a06ac043806101f62ad406980bd0172326c61e845b0bfe182430186d10d52286c13f8aad157217945e784ec94eb034c0798a9501f62ad407b8aa10e162a9401a80bd135a07dc1b848ef935a0f8c1f28ab3156207dc743470b810e06ac13d822f16be1c2c6d482c907ce23bc556423784e608da537c37b1569253e0e385e50a7a253c2774a5380d203cc0684a4d835a09dc3684a1b810e09f45bb413f827e055450d8a21829e2aaa0aac157155504fe0aa813e937b0fcc2f2850109d904fe0a68a21156a04fc556837d15620fb44de8299157128860a083e507c62ac47438ab2943705041f089ad02ee0b6c16882d5155a04fc55a83e513c904fe5508141027e01ac55b8a1b016a02ec07d80f515522a540bb832305ae2a9411887e50fbe11fc20787e0943704fc03582c90c9a2a540bb82d7154a286c50ec37b1561286e05680b107c20fa41f68ab3157202440688293051a2a9c55481e90462285e5e4821c94272aac16b8aa494232e1c6704a0d80da26b47578073154600e40f58041006e2e1c5574a0583662aac16b8a9c8ab315645028aa88ab3039419683e300d203cc1c78d090ab206b40d581a9155a2a7454f8155011a2adc6178c2d15721a8c5c28cd106ca116c2928cdd05c22a922acc38f155e039419683e30ab20d945c286a31cc915661c78d09138a0394196806707c6022461686a10d3e1a5436883a10ab228262bd8ab8940b28140d5864d15392816501806701120f8c07286d10d3e270c07283e3156e30b41c78d08940709c41398275154e34bc55249ff955208cc07382791a620a8c4fec24f154d27e60788d03152a08cc4fac03f094d27c61f38ab8894f038403943b385260fe429e83b3076a00d42538db5049527ae127822d054527a616b8aaa847309fc11c8cff0ab9279619c8ab093c70b4c55549dd96de2a7a4ebc0871b71274655382f5153d272e0b28aaa939308c454a89b18d4e0e4c55a46a7850614941f680e7137e2a54555816b02ca2adc55086630d461a9c5c286bb06ca1574193832d0a522acc1fb89b10765271e29283ed170a194c1b280171b09271655b89c382d62aaa4dfc0e705062a1a4dec3e907ca2acc55a809117bd26d62568b1c8caf195c54e49b18392374a4d7c9ad0ba9267e4298aaa933b34c4553499184662a8a429c6f5035206b454f8aad19ba11bc23a89ad10a635e4552485399ba11cc17a8aa71562054c54a845b10a623be5db8ab890a7214c68f800918d1214e1f6852503d2021c141806b00ca26b45b18365045e1a3c5c2869115462d6430486f9059221045bb814f18d601d45508aaf007206a40d68a9f155a02340858cdd08ea11bc0f882f3170e00da420c0dd0deb053c550464d82a62aaa20ec52506520fb41b54237849e08da209c0d10ad20fc42c342e9926a120448941f788da11c40fb421397da07d461b415b93360c8c4cf412189860f62083c107158a0f0455a410787860ef4559407d81c22dd4732401b803601f408389930426056c0b4814f131a26a44c7801908c2268c03781208427006c4ce810780fa084c1778a15020e059c707410784260bbc03e8a15029a27bc08389d500d200642308a6d024306ec0904213820e01a403e85950b36084c0b2816b02a6272c50f89e51082006423082ed1436071c090421380fa2854109816714e5084e08389d500fa28540348019029a01f450a85950b3627bc1748461037229b4090c3fb1a81047e51a89e7145e10744e6410780fa057c0ac8a1480fb))) (q (q (ReplayFast.packedGroup 6 0x2ad46e8817e857b009c0158029057a02cc54e824b154a18fc1658aad034e2ac41f681af0a760214031861d0d761e7c29280290abf0c7c2eb855e8c7f069c31f8ab08f3f069c55883ed01662a740d780850a7603fc16485f3076f009c0158029057b034c0da83b701a1092e018824b03e61e7c554424b82f20af4018824b0c790af60d38ab101662a74013802b006200a41f083ed07ca2ae455a8297171e2f8411580d1057a03d408a8a95088610fc1878ad08f4b1794568463f87da18f60598a9d010a06bc07f853b0be51786145829115522a9c0f9823113ad15860598a9d004e00ac0148560834f069c5374561986603ec5568bd105962a920d3c0b3153a10040da8383152a069c05781af153e0dd45578d070c121aa420283bb1aea041a28cc041036a01f42028ab3077635d20d3c03307f60dc40598383152a06d422d8a9d01fe069c09941c383e6070a14fcb5b04970b24113410f8c7e19dc330863b0ca607a41658e0b043a0a7c60540b38166043c55c828d15520a5c552824b05322ab40f9853b1556054c54a814f00f62a8430383230cce0a9a125c2311385043e28c80b3021e2aa41448aa500ca042c54f824b010a14ec58f86170c9a2aac4208a948a33042c54f80b3021e2aa41438aa705122a940f4824b019e14ec07f80330c9e18e411d817f0a5214ac24d83b91565043e0878aa500622aac16b8226821f043c11889c9152a0b8e1c18ab0821f043c1f383ed143a2ad2087c1f3049601940858a9f010a14ec5bb80b3019e00cc08789c71561092e05980cf0176042c54f853b0066009c01580ab035206c45508aad185e272c68c829515722a545548aa50462043c7018ab0816700cc12580b31562043e23983708167043c55c80b30056009c014824b01a2034c4ce8aa502162a7c29d852507da0b8c55081a91cfd0b8e06982d59396380c54a410f8216043c08689ad0a320b5461a85a885ab0b5401489dd155a0b8c18f451985aa092c4ee897315590b564ee85e5155902ce01580270052092c06880d313ba2ab44ce8aa500ca042c54f80850a7602cc558837506f60e0c5578ab5152a01041188aab15520b5468c8451154206a435e85ff0da217944f840b38056009c014824b01a2034c4ee8aad133a2a94032810b153e021429d80ff0066146455c852513920fb45548a531a3203ec54a8aa1156a06a455580b30c3a17ac16a863d0d762acc228817f0bae126c2b08529077114664ce8aa50496277455689ad16b22a9c28c85710af615e429e8aa9156a2acc1188a95139615645504519821a043c01980310bc21e9428c85a896b3042c0868e9290a70b54555424b82160434429824b05fd2cc61fb8ab290a706d41dbc3f11569092e4ee8aad04962aac1b2c2d510a5092e1f0899d154a01940858a9f010a14ec4d680b30c3a2ddc31e86bb170a0ffc55c8b3107ea2ac4292836506522abc12585290ab9092e07f80330062092c0bf849b076e154c6e6436587c20d92598c10b153e021429d83e1133a2a9403283ff15722ddc5c28ab307f62ac4292832d06c90fce013802b0052034c0da80d107e62ad258fc10d02160fb41f58ab115662c7c74349dd82160c2408682fa933b27a4018822a8a7714ec138894f8062089229dc271004e00ac0188029154a09d413d8aa9154e267429d8b79049514ee552827b154e0a0455682f5006600ac013801f057e26741418ab9006200a44d6853b129e10fc71384750229253e2f2894f088613ba4cecaa5050621b61ff8ab88f4b178429d85a88e171c2c4d681f68e1700d462a46f58a562a9a187c5d7154206ac16480d3016a2aa414b802900e203f455582d3155a2d4c191830f0cea180c6938b74881306cc03181b5081218d42ff86030c5604dc098845b001a0ff455c820b15620f9450d899c8c6b06d403a4409807e34ac55143fd87ce0a145bb437980ca2a9c04385ff0da22aac19ecaad03662a740d686f4860308c406442df85ea2a9a02fcaaf15620ca41f28067012206d401483f70af62ae41808aa100be01a40798a5317a22f4c1458aa5154e2ab429281ad0f4a286a02fc09107ee15ec55c8ab1155e00a44d68a9506f214945528d2b05122f446b38aa300be34c46fa8225154e00c401a870b067a0b7c54e437987ca06d4635430195620f9455781b50052272c07b8a9517a221b4552422184fe2cc210dcd311549085e6d68362819b2d646b9402986022ad40da89dd156200a455281c5038e070454e8aad153e0b2c0668a9516de069e58b8605038503364ee8ab1042e00a45528301156a03340e38aad038a2a740dd8aa1038233a44ee8ab107c62acc19b83e7157206d42798c630c6a1aa420483bb09fa136c1fe40cd979e0c0455a81b5019a2f240148aa500ca0c0455a81b50436069c1408b770ca60b2c11080130be5086e0428378842f0e0455b41f58c06341a0e1cd0716f506d607080e5038503364ee8ab1019a0e0c54a40cd83ea00a455282810436085c55680cd036907d64ee8ab103ea2dee1ba8aae83eb00a45528065034e010468381f50bfe086431586d1010a003454f8131037a2a724eecbc906022ad41f28029154a069c0dd8aa101ca071c0e08aad153e33a414082cb1701270e3268a9492f70b2c6f2430186020e4c54a4301979e0c045e4437983822a7a180c029154a0de4118830086f3) (ReplayFast.packedGroup 6 0x6cc03182c905b20b3c09b845b08c22792031c0d30176018c1158af511de2a9c68180771541061605d8d2715460b4c1158af503c608dc5534139846207cc5d9412f955e0104118807d1566182435485ff0c5608c4743837508b62abc2398a9d025e04dc67c8aaa825f02bc0d78519153d04b654e81b30cad044e1f6827903e6044c5538087025a2a944e48e02825b2adc1118def155a0b5c54e84610366310a089c27903e6044c69889c91549045601f827903e6380c0398aa50bfe01b432d802904f2337c7018aa71c422a92089ce030435043e0d68a92819b01ec54a406380c22bd46eb8aa71546021c13e803f16e500ae5508a950056018c2be8aa8805702cc014802b01830a345f040b381222acc1f48a1c80c701b40598aa480572a8454a8aa900560f8401480d101662a9403180cd061e103c1648aa1152a00ac05783e1005213b427580c108b6126c6748a9f175204da066caad06462a5401580ad0162375c55182a115ea27f2060c3e1005226b406684ec80c72a8454a80b3154a0f84014802b135a179406084ed00c603366f08ab307d22ac40fb822480c700a46748063153d03060968dc481671bbc6de82c90c79018e2f280af07c213b46f5845b09362ea4378402b852e0a645528dbd1559009e4d68033034e2ac40608a9f0222044c01383e107da0fa41f28ab915662ad425683b9076214e42d485df082a3782013c02701662a82013c027019a0edc4e58a9500561a44304807a8057069c558810f1572018c2b983ff01822a7c0198cd106c62acc19484ad07622abc1e589ae804f043c55c829f154a009c01580b31542272c6af8a9504622aa2059c0cd021e2ae408a83b700c602cc54e853b01fe25e2087c0cd076e018c0608a9f034e2ac40598a9d0a7603fc013802b005204bc5548bf3156a043c55081ab19362a5452983f71566022430c410f821e0334013812f1552018c14f8aa50a76069c55885250056272c68a8a9507ee2ec468f822f15661a3c55186bb04b61bd42ae410f819a069c558829f154a14941db806301662a7429d810f03560b54550412f834e2ac414f8aa50a4a03341db806301662a7429d80270056272408781ab1542272c63a8a95137e2ad2066c063053e2a940d38ab101662a7429d812f019a061455c8525150e2ab4145829115522a9c4e48a790bf22ad432c86911a42107455983c7155d03360678063053e2a940d38ab101662a7407f80ab036a07cc55a8aa90ac20a34143813915722a9c319852501990616031829f154a02cc54e853b01fe0a641498aad154e06cc1658bda825f018c14f8aa501822a7c0598a9d0a7603fc2568ab3011204bc0c28ab905322ab40d98bca830b04bc0608a9f095a2acc24d8063053e2a940d38ab101662a7429d8525150e3494556852b05222a9a097c0cf00c602cc54e80ff015606d40f98ab515521584146828702722ae4553862d0d2a0fca031c29f154a069c55880b3153a00a422d8461156e018c0da81f3076e2ad455480cf0a021584146828709ce2ae455385251ae636ac1f94063834e2ac40598a9d08c22adc22d829f154a030454f80ff004e00ac03181ab036604bc5508aad1396140c15e8a9504962ae45598525065a061463a8ab50dda1a3458b8b1d1555061628180cf030a2c22031c29f154a069c55885e1155a018c145829105322aa45538ab9010e07a429289c91b11018e031811506d62ae2031c0b3153a0a7c552843f0592178455681a71562118455b80630a7600a45bb861f0c0619e430d8bb70abe2ae230dc21900f626f221fc0b3153a14ec07f843e8bc302cc54e829f154a14ec07f82cb087f10fc55c81150be510fe0598a9d0a7603fc2f9836b834e2ac414f8aa50a4a1d3a14fc94f051e2a9c14b8ab9010e14ec1448aa903e602cc54e8063052a2ab40d9861f0d320fcc3688643019e03fc018802906d62a84191829f0366116c30d84e687e7030454f81a71562126c256870115650dae4a7828f154e021c29d8289155207cc0598a9d00c60a5455681b30c3e1a6414b8ab9019e030454f81a715620dac22d8461156e140c1258b091566126c380436b929e0a2455481f301662a7414a8aad03660a3c55380870a7603fc018829e857b0ffc2f28d2284970fdc4a8411581822a7c019808701122a9c55983f90a7a062c1dc410f990e2c541b540c1857a2ae40d38ab101820f942bc8ab481830af455c810f155a179401583f315520304013802903e6178406880b3153a06bc042817900c614ec07f8033003e185c31c82bf02fe045424d843f15a1043e1f98aa904962a940598a9d0596043a1f9c2bd1572092c55280b3153a06bc04281a7156214ec07f8027005600a414683f30bc2034407d8ab507ca17cc16482cb0c7b2edc55645e1857a21b2087c0c103e6092c552863d034e2ac40598a9d004e00ac01483e107ca034455a80f51a062a546de8aa0818307cc15e8ab904962a94059817901822a740d781a7156214ec07f80330052033c14c8293155a2a9c165810f0c7a05fc1f483e509362acc55a83b90ade13bc5c6843f17110af61258aa501662a740d781a7156214ec29283ed057a194455481f3136218fc54a82cb0bc22ab2328c2bd019e069c558824b154a14940598a9d035e03fc014828705162a9c55686550596116c23086f90c7e2adc32881b50c72)) (q (ReplayFast.packedGroup 6 0x2a9413a805f152a08c4003845b00ee17fc3438b6d00f604dc10f801706cd01ee02f807b00dd01de02f8a95155201dc031c00702822aa403780d30176017c54a8aab02ae375c55b8aa30466018c7574007804e00a40a18a13025e044c55880270052050c03780bd00be08540038525026e2ae407e81e1029e13b42f285c31bf9001e0978aa904ea017c54a823102262ac40138029028604fc03780d3000d04be0138029028604bc4298aac825f044c55880270052050c09f82c9025e2a940aa85251411055603780d300be2a541408b5f154603dc55081ad00c231ac5578de305422a9a097c027005227a40a1411382aa009c014814300de02f402f89ad0226340c097413988fe120448641138272044c554413980be009c014814300de02f44d680f7025f05dc16d82d10671044e02f840100de0a6c03dca2101f901de552823103e601ea037c139156a044c558805f152a01bc03b8aa5046207cc03d8375025d07a62398ab083870dd455841918082129a09cc113143904de29281388227044c55a8137027315e455c413780be2a540378077154a09d411881f31c05044e1b0806f00ee2a9413a805f152a08c40f98029137e070c1f28ab902262a9c047829301a201ac54e81370e2e0452089c077154a017c54a806f04ea26fc55c8361038607a40898aad0bca25cc09c85290cbe08ea09bc9ad035e06ac54f8aa10ae606442ea411580c22eb2089c077154a07a404383e500be2a540378275046207cc0308bad00be2a540378077154a09d411881f3142e06cc54e806f03e60b244cf4077822a0a5c55c806f02262ad41478aa7010e0a54556827103e6017c54a8227154601dc09b40b381662ac209bc3e703e6017c54a8def026e07ac01c821080ef01bc0898ab501662ac40fa80768167017c0598a9480ef2abc02f8a9500de2aac0f9811504e20a5c55c828f154e0a5455682271546044c55a83e7019e01841b08329072e37bc03b82d705b22a8454e821b170a0d8c22d85e71a45044e08a828f154e0a5c55c827100de07cc02f8a95044e2a8c555837b0722044c5584227807e08cc12781e7178a01ca0fac05f152a08cc55181eb19c504de5028e3a822b01b4037805f152a00a409b8ab516fa2acc0fa8ab1022a06d611981b483eb04dc5374115826e2ad4036806f00be2a5401483f11c422a9c2bc8ab90a5604540dacd27154504de037829b00be2a540148d27154600fc11984a70c0e199c4ff886d1ad1041e139822680df2aa40fa806f026e2a92037c25b156a2aa40fa806f00520a7c08383e707c62ae4559828d01220342083caa914122aa4083824b154e09ec12d8ab5036a017c54a80610472021c5bb86531ae60b2414f81f500de009c01482a315660244068828b155a0b2c54e847302850a8e1258aa704f6096c55a81b500be2a540308239010e18743308cf484730a7c1258aa703d22aac55481f500de041c01480af067a0a2c068857b055a024455c824d156614ac11c429f95520fec0fa424b80be2a5414f822f1546092c554429f955207d40378029053e0fec5e9429f9556096c55a8aa903ea01bc0838029154e17e4329829f0e3e0fec068429f954e021c0da805f152a0184146828b15722ab419e83fc80fb010403e425b95520dec0fac58503ea2ac4083805f152a00a455a81b507ca096c5598bc3170a1a8c1518aa7011e2f44552857b080a2ae46848283053e378c1178aa28547096c5598ab1156a07d401482a3154a0a246b442a3820e017c54a8bc30d12193c0f4827b0bd615ec5558ab9067a08841458baa8543286c3298d7284b72ac455a8581135a175402f8a9507ca06d408384a518d62aba125c2871b1d07d655881070496174c5d8857b0b0a2ae455a81f51aa22a920fac24d07c2017c54a8283053e08bc551825b154e07a40fa429f80be2a540da8e028497033c6ee89ae83eb08e42958b30820f092c552857b15721494558824b154a15ec55c828306f60dd455783fb005201bc5e98aa700be2a540208ab5036a092c55283e7020e0244068828b06f201d2083cab507ce06d402f8a951566041c195852b074207d434b424b80520a246b485811aa22ec209bc289026d089e12782a2844709e45bb405f85c6017c5548a030c9a2a741c98ab513962a840da89c503ef0f940d5846103ee0044621405f871e0e4c55a89cb15420e0c558855900be2aca0fbc1ab08c2085a0e1cab1154a1a9c43641378e160892059c02907f602cc14481a71ad102ce1fd89ad155202cc1b8845b08e607dc54e81c30bfe18ac09b421b836a0a541478297155a2a9c55c81b3010e0ff209bc227044a0b2414a813703662ab2059c1b5006a0c9c1978337155e2acc1f18d3117da2a9c78f8ab880ef2aac10d8aa905120b8406e82c900da0b5c03b8a9d156a02cc4ad8bf319d102ce07d802907c202cc5e8421b84fa08d404382e101ba0b24030829b043608cc5518a7503d6088c03a806d004e00e40208aaf169e0dd455983e91561088e2ff86730619086e55489e3155a086c0468e9c84370b8416481f3004e0aec18686750cee180c5bf8a0d05ca2a720d3cdf501f62ad40c2caab00ef0b2416b82d3153a102455640638176349c55186070cce17fc32d8185155a01dc54e82d7029e018c0d68aa080ef17fc32d8185155a02ec6938aa30c0e199c31580bd135a) (ReplayFast.packedGroup 6 0xb8445188c9067a234c19d83430692224c20b82de85c316ac26082e0867b07e446088d308fe1204389433b9c4a173219ac42b09f10c3e2a8833a861b1e4c06342e5964e36ea171c4c109110b860fc8e0685bf31e406342db822e32b216cc4351bf10b5615d82f905a334c46df41f983f2234a15ec495193107e60fc88d5099222dc26788af085e16cc78985c90dfa1b0424f8179057a228c2d584b90baa134c26a87510ea634dc04e826101a20c5c17e42bd857a224c0fc88d5099e22bc2d9847d0b961bf4356806311910af60fc88d5099222dc26788af085e16cc25d82bd0b9e16ac45188c908fa172c37e86c1196612741a18399082a0f6215ec4bb0baa154c1a541f99b6e0c245a585d7110238c415d87510ea612f417d82f9030e060c45b80770d6a22bc21681f885471434150c349164a38d428d429f863635f20fcc1f911450a3e041806101aa369a141c5110aae149a13dc4bf08a507e62d585c50866121c6b2884908a607e419a425b852a0be20fec24903f9092e286812c8473152c581423787ca1012113c047069a3a2c04b42238a1616242ed8540804f009c2d18c80843f083c1088551174d08766038c22841b10ac2d98b4883eb08342f281c70342061c6f583ff09de07d410e85e507fe33044b9421d891e3bda0fac5e5041a071c0d0818707fe13bc6f581f5091e108c284421b87ca326a10ac1ab039d083625b84bd1bd507d62f281c705320ffc6178cf3011a30e20f9c5770ba907b602e820c815b120c35b86b90d0e191c1b180af015a073a0f4c6890c020d8c056807483cb13f41cb81c387de0ec20dac1030c45069e25383e51b39064663b8cd0830b0d24738416f8ac631920aac54b1b45053e1d68c40828311fc6fd413f8a2e009a09bc54d048609b2098c5630bcd04be2b38c28825b0d2428d4115926622ea07bc0f70b5e22ec2d789328227154c13740f78b6616c44c084cf12dd03361f783c9076902de04883f71a2502ce0e08f188163151c1dc407b8576017a03bc42f0d6901be0828c0e80c711f4592405f8bfa323c775402b838e13b2014c54d04861512013c3ad188d003e14c8d16801b038c1114007800e0034552827505062824554400d800e02c403780b500be2a540148027155a09dc5a98aa9156a061403d4007800e01bc069805f152a003403b800f0056340c1f3806315722a94096863c801f02cc554805f152a08c40078aa48057017c059806f01fa00340158a1c801f02cc554805f152a003c4c840b3801a00ac558800700de017c07b837f02dd01de006802b156202bc0038a9d00de034c05e805f152a0b2403b8aa501660f8c559833706ea0dc4557845b16c2341a059c007153a01bc02f8a95156a340c07d8aa10dde2aa203bc02b156229bc031c0b30057001c54e806f00be0f941f68ab51a0600ac55c400f83d601bc05d8224801b00340078aa5004f278c03780bb0451003e02f8a95004e2a8c0f2806f01a6003400780770bfe2db410e865b02262aa411b8aa7043e001c54e806305ea2ebc0d78a9e80ef003c03b402782262aa4007800d000e2a74037805f152a018c06681af03562a7c5508d0300ee17fc3048b6d0d52009c55889bf15722edc1648b5505bd009e0378007153a06ac5508d03035e2a7c00780bd016e02d402f8a95004e26b425581150a322aba08ac05d065e00dc0f8847117ed033600780cd00dd044e007800d00c6001c54e806f01ee2a840d580cd81a6017c08a8a94801f00340038a9d00de034c02f8a9500c208c455480fb01ee2ad455081ab00c61b445bb85ff170a341c0078aaf001200142f982190dda070a031c087010a2742007c06f01a6017c03a8a94801b001c54e806f01a6017c54a8061155a06cc0078aa9001a2a941658b5f00c62a8a006c00f15520034556807b80be2a545a88aa3007e01bc0038a9d01f62ad40d980d300c22bd45538a1b0c0618d2007c00d00be2a5400782330462044c55181eb1549003e03780d300be2a540038a9d155a06cc0078da91549003e006805f152a003c01f8aa303d601bc05d822a801f001c54e8aad0366017c54a806100de034c5b9800d155a001c54e806f0176021c001800f154e01ec55181ed022603342ff8b6d025e375c552412f85960872089c06f0176017c54a823104562a92066c06f01a6017c0398a9480f700340038a9d155a017c54a823300f62a94165871880f72da4006caad00f62a94066800d00060b240038a9d036601bc069805f152a34b403a40cd8592001c54e81b300de034c05d805f152a018436885ff025e03340898aa9155e06d40c8412f80de034c02f8a9500c22ad468180fb154231c45544113800e2a740d9805f152a018403780d30da217fc05b80b5004e26b420080cd155203f455582cf05b2044c4fc8aa2822707ac50840cd80be061454a407b8592001c54e8aad036601bc069805f152a01846d48b5f04622a8c554806380c61b442f985ff1891018e0378007153a034c02f8a95010e003455381311bc62c5c55786051a0d001e031806f00be2a54066800703d201ec3438063000e116c68f8a0880f701bc02f8a9500c601ec066c1a7154901ee2ff806f00c603ec55a800708b6034c02f8a9500ee08bc5518aab1a0e2abc6f18aa706ea09ec55883e50c2a0d9419e407780de034c02f80cc80c7001c0f48aa900c6))))) (q (q (q (ReplayFast.packedGroup 6 0x352c03182c51642259c486842f111e243a469c1170b6a256c09c85c70dfa1ab436a884911a6352a4b3c5c70dfa1ab433b89ed11fd256e2da895b1c5d258664f895b9d8e0d0c16c86d50d82358c1ab8905124225466a9892c929f0c0c4088ca910e124ce43b8307104d2186181889c90133074404886091df37d473685868fdb08c43f648d5913a19dc44648bb8f9e19dc3e648019176226216fcd630686143c2da82e310022fc443d887305be21d2400c7dd0cee1f6a102ce990f96081440048d38fbe018e43b887300c621d23efc207058a1f744f687de91933c1428787a3118307fc1a184c691771b84782850f0f463a3c0ff8343111222de26382ae8a37120428d45df81ce177a1b2c0d506c920be072882e8437037410d461d88361872244c2dd091122be1f18f1e9153038c526484584e627aa385cedb0e15133624684cc905f0f946164817846237b2380cedb0e01203e157880c90130c1c40b44c78ce6131c40446db86320c5c36d45f38be624323ddc49903ba12f442247b78f761eda3c1c783105e203a408c81111c5228e45583031241224e720889e911f36440e484f691030d5c16c886d911e354c45a4853926a0c0c45e4849924227b448948458a3233740cf46b18aae1ac2420c26319b1206e434848110c91fc6240847d11510c861908b3e8fdb09d4734479f8f3e120442247478e8e169c64747eb89c615a4632446792ea119a0d2c05500b206923a8c31b0ad635f22f0c5e10ea11e7e4b4847f12c104e609c891f08fa24423c8c41f081a034225cc4b90b5604a40ee84950c3214246da88d103491e3e44888ad1e4e22823c1c303101d1dee2aa8d7c8eeb34c469382688ebf02e405e84ea8eab02e47844411863a0c6c175c411084a03420b4c16902a20baa233c46712cd1d463f5847f0fd90c4618887508ea70c4c17d4751862603423a6c4ed0e8f070425745c584d21714135473f80362d9239dc5af1651003e0f0800e8e3f13045e044bb9c461bea243c48709751c6e20d83668c7f029c26181a082df158c2a4816f026216842ce863f05f512ce18785ab098212ca172c47f05c91c6638c871b077e0ef455e471b95d60f0c55f471995822bc41e08aec8abb04a426081dd092a069428488d10c3101a6034855c86f301a41bc454780d2151a0dfc069037d0876034821c816f01a405b412f80d204ba38bc06916f91c4e0348e5c818301a4060400f80d2003a209c06908251c2e0348790818701a406144cd80d21332380c0691dd115a603485688df301a467e413d80d204f237ac06910350ae603482b8824b01a4092440b80d2102a1dcc06907710afe03482be8de301a46b046ef80d23452376c06919e51b6e0348d0a8d9b01a468c46bb80d22de235cc0691905075e03481d68d6f01a463a46b580d230ba353c0691865034603480d0881f01a4207403780d200da21bc069086d1a66121861e8d2f158c3d782430b4a310405982fe8d1f0ef45944679830e3aea2c5c64d0f5d16262c6812c85870b0c379451b86920b7c2c4858b0db6146a33bce8f193d1976103865c8ceb01a461f85630a9e16542cb801b02620fcc20e8587038e0a445de46738aa6029c1364663855a198607681a08c3f310430f83f2888b00c4222465f80d232040c583ad0a920bd410e8543185e107c04d8dc68cb3090c75580288caf1d342fe46558b4e17f2329c3ff1801194632685a883c7078c673464d80d2301a31fc0b30a7d18ce18b856f0bcd187e28a8e608c3b153c583422d845a265a259ccc1018d125e2598cae818b0f941b1406997ea01a46c580c4841b0e442c34113814e044a062c73b018a12446c9406b815601d2034c2ef00d618cc0348d9880d7125c094861c80d318fc3aa80690e8e126432640698c7e01ac03484810c3e0724328816d0e7e045c106461f8c3e13c432a8d8b0189187e31f861f0ca61cfc32ac4810922187408b86cc8ca7187c31f81c90e7e19460358069092205d230fc48100d601a46dd842b0dfa1ab422681171b42116c30f8b948c9b01ac03481dd02e918fe18186328c7b2b54567852515ad18d6733850d1df918ce3bd87830e361dd46cd8e7680b7016c781462d8a9a328c652461f8b6616d43af461d80d2372a30dc39915e518662608458842f0c5409840119886004410b44a989520fdc597461583d634c46f78a9b19ad17e654d8bb48be710bc487434f889201241a745eb8bce13ba152c3230549178623e84810fe1177e1f384068bb700a41fc87ae8b8b0154108458183c203f22bbc4270b0d15ce2a68517048215022b0c24317f9157e1fc8e148abb023c700455980a20d7a2a3cd5f0bcd14ee043827316ed14e62db85dc8a330bbc0b8450187f20ec225fc27501ce33541188d96897710cc66344ab95ee346a13ec28104fa2b62253c3930b0d12260868b6289070c0c0fc437183520dc2141c5b705050c3611c830c88a706a469441f781ca07da21fc0e50cc510762a48e5e882b0f9461540f789e203da204c0d5189502fe05f8eec880b126477743f38a921e3a036c06d1c41009601780248797022c53e43b981223c72012c01d00490ede2a48c66816712b4059437980b22d021b8c0d7039d0dae0d78ec286cf12ec284436584a23b120dfc1bf19e50d862568b10867b0a4c29e8c9485c30a5411442df8692120476c41f983f2) (q (ReplayFast.packedGroup 6 0xd0c19d46d988322d1a091c1830246067a358cddf19e2092401b4679824e3b0233bc3ad0bf913e62a58cf10a7e394c27c41358a9613ac5c681348ca7130c1d68155030e1d1c329466b806a387a32fc65f0df119961218db5149e166c18f465f84921c022f9c3991cf915be6d2856f093917be1d680290cb2168c32f44ab99a612ac36945e18a36228215bc5b3056d113e1a4844e8bb32314453851b112d07f628b81fc896312c428445c7865622ba03dc67900f516d64d48a65046628d22c4c0290bb60ec2162c6d5058916062d5858089db323c27645818a9a3322162c3490589148e1a485228847108c03f8580842f170c10b456f8aaa385a16ac31505a915b673987e68aa713b464683ff0b0d0496124812483c3070406841d983b20784097417382ee05cc0db81428a6334c4780452d813a38e2293c0b91dad13e61d380d089af15bc2b680d0898f015442044598aa2116225dc7e30fb61f8428d87dc893f15246994497908e213c23d8856892b17843fb87f508f61fba205c40b16190a5614a87ea850708ac6768282891f0d6c24b444d8a82150c28a83b088771e441ec4439825e1502219c43314b5087601b83af043910ce2d18d4e886317642ab8db10e210c7e17c8c37063d0ee61ff84ee868f061c25b8441075e12ba067c0cf1c9d06162168184866b15042a180910c990b7e13a82de85d3035c5b342df81be08c4153c2a70cca01ca003c03d0076001a0e9c0dd03a5044e2d985af0a59018e03181130e450a0e14b85e68227018c08982df0506204440483b90b5e0cd426788e9060621c2141c81105d2133c1418303129e21941a488628507236447485af05050ba617486fd0b920cd676783031dc50ba640886d50d5a0ba41818865068e219a174c8d906de236a16fc11309161252089c11300c60b7c174411386ae044a174c11300c6173437e86e10daa2044063850f05d2358a16fc2df1036120418188da85bf238418188688227044c03182df10220c0c43288690a36218a16fc11300c60c3c60e411380c6236447188e10a36236c24588dd1d9e11fc4b040638226018c78942db8b1a113a089c11300c6120a162c5891cb50ade23e867682272fd403182c50916245c2a887810b6a24dc24085c70dfa1b5415b8907014e13e449f858d085a24bc26d84d70d76356408942c580c624945fa855100c616d449b847f0b8e0adc48380a7061e0cd448b42b780c624dc18789170a3624fa106c08f011609b2031c063041a0b6c031820d056e16d418183b9058a122c2a782df113e22f472588b48773172437e86e10daa0d1213dc43304f50d162878e9b05d323046a542df887617f41dc8e2c856f0adc106806305b70b1406342b780c608342da848b058a0adc2a785c90dfa0b6c49a892d1c96244a16dc6d51d02358a162c48f05890ade26d8be509ae1aec08981ff0b6a172437e86d50cd61ab43708d4b05d221f444982db089908365fa820c8507343c1b782b6841b031c106806309160b7c12683030506221c240888c850716d42e486fd0daa0a0c240836f10a50a0e18185b50b921bf437087391126143c74d8b0100960d142188283113510c626c84bb114d0b7e1068063091616d417485c90a1e1bf436a82b7090204b448142b79d4221d2106c20d018d0a0e1ce8431056d083616f806305de083418182830f9a224435882190922225c2638ae685070c0c2da8677093e231c3e98df504321244573420d85de0c0c24584390e061b64248820d11420a0c57388a7098f08a42e0895e893f25642a8830308721bf436086ad0b6a19dc46386b1119a170427084d909c6257c45a86f508262cd457e809d1aad11664b686bb1dca034216fc0c700c6116416f8935122621f415885b50b8e1c1436786fd0dc21ab4335844d022e223c496842d1b5e24f2226c5510ef2390c2268b3503fe10a42c6892d09b617f426b83990d761dc429842df8b6a171c37e86d505bd11662458062856f324c15b8c8b04fe17ba162c1dd0e3508363e782191141018e03182c5041a0c0c5fa842f8fe2226423f889c868f27b408b87ba841b2fd410682c5085e22ac44f88bd0b6a172437e86ad13da045c21587050d9e1b040638551111e3924436420d858a16d403185c90dfa0c0c4008f0503fe1e8c02583430dc2324c28786fb0d821ab4381880f098e2354106842b0cee0d1c4f685f70e6e3bea106c5510a1e1b642da888705de22ec3c782190a4e15541068d8d1aa6226a106c55114e6006c10642c580c60b1423c85b50b921bf43608129098211641a18e9b06062204451449582521eea162c2c5085e22ac2da85c90dfa1b04440442f8606018a162c5b515f21e8a15ecccb0be5018e03184bd03ba16d42e486fd0daa1b0415e82c5085e067c66e84990a3110be2da85c90dfa1b8435686d5022e21244f6850f1ac6352c1a488ff118224ca162c0630b6a172437e86d50d820af448985b50b921bf436a8d4b0d5a1f7c43a42bd897a077415e8129092a32dc214819f0c3205e41a18d63093e24b2031c95b00c616d409c85c70dfa1b8436a8911126a19dc2878d631a96240c1a181ff116d018e2da895b00c604e406385c70dfa1b8446480a70aa6244c490842b1c7d018e469895b027216d42e387050d9e1bf4360806312422414447895080c716d42e387050d9e1bf435686d50a1e) (ReplayFast.packedGroup 6 0x3cc56d832304ee06b40018abb012a2b94279808305d2108c3b740eb835a000c55d8083021e025457280d300c200ec0e98ae709e61af42ff86050da2192413e837105ee2b22001c09515ca034c07480ed01d62a6456d8acb064606b40e98ae702fa000c2f941d388d21acc570417d89e63a8a087c09515ca096455d81d315be043c0be8a3d07ce0f941f18ae915c22b8c2368471079a35c20bec259157605f4573833d153203ac565809515ca13cc626810f08b6074c56f8259157603ac565833d1532025457280b5147a00f401f8ac3159e07d4570821b158e11d42378378821f05f4573833d1532096455d80eb1596025457284f301da2b6c03080d303ea2b841f2810f15d209e42ef8c4d0d3e000c01e86d1158606a4258c1931591043e04a8ae503ea2b841f28259157605f4573833d153203ac56580ed15b6043c35e80030be612c456e45f380c222a4316410f812a2b9412c8abb02fa2b9c0758acb09e603b456d80d30c0a1924258810f15b912c605e85e50f4a12c401541f581ea074e0be8ae7067a2a6412c8abb01d62b2c04a8ae509e603b456d800d0b26181430486490d52177c2f98ae915c60cdc0fa80af03a60c8c56e85e508a237a462a41ed83da3c8212cc0b5017a02ec3508acb0dde2b6c19e8a9904b21bda3a3ca3d0ba91a8619e8a99007605f4573809515ca13cc35e86010c0a1834324837115921a8456f874707760efc3b846a1867a2a6401d86bd0c021834320c095172e2b9219ec0e915760254572800915be0f0c0be8ae701e22b2c27980d3172e184430986490d52100c0578c1a801300241bb8ae0801303a455d80f1159605f4573809515ca0cf456f800907760efc57183311d7a1cdc24d8ac903521904606817f1586041437546418c821aa421f4009812a2b941f280f1159603a455d817d15ce20bc35186a1170a18346e08ac30a6e00241b184610dd7051c563453781d21d1c55d433d81e22b2c0748abb012a2b941e1882f0d462e143408e330f362b1c0a38ac282fb0e540778abb06fe2b8454c817d0a6e02d405e80bb15961bbc56d84090c02183412c86ea808b2b6c567833d173e011229bc0ef1576025429b8ae482fb2aec54c803b012a2b941f280d308321acc307863b0c8e1a8c6288adf02fa100c1b883bb077e1de656487719d7e2b8a0bec09515ca13c4293849b0e8e0efc57184ad159206a40be474781a6025a359c45b08d6086c56340ef86fe109c006c0e915322b84069804100ea17fc30486030d5202545728687082a116c0758acb01da2b6c1f2806701a639942038ae309e202cc5648085035222a4006853b15ba2ba40778ad88c670dfc57045378786109a0f6c24d04ae094456781ed15b1109e1c58ade8833180c204433d953220744fa8ace83eb025457280d3080d03d61ba8ade81df14f46c1409581a603bc07a8abb153200ec04a807481f30dd4570409588322ba407780f9159602540d681f515b903ee6048ac8812b1804306841915d203d454c80ef157600ec07d8adb01a6109c04a8bf906ca0934567833d15b1109e57186b30bfe1a1c301841915d203d454c806101de2aec04180f9159603ec56d80b907d23344454863308b62b7456c8d830bca14dc21385528e030e44573441981f603d40778abb01f22b2c54c803b0d7a180c0308adb08322b240d48d7b07da1ace1bd8ae08833180430685ff01f62b6c07a8a9900c203bc55d808301f22b2c20c88a915ba0d9417a8ad888330fb41f58ae115c610646ba462d8d3e38322f5c1870c59160e37680690bd507ce6f981f30b061c042c5421d847a09aa0c5c18b04390b6e29086b305b51ce606e8c108b7f16fc2db88fa8e6f12b473046358b6218d22d4cb0f03e90da6615836915de149456f44ab8f8a12ac40f8eb1102512ae3fc881f10b1102e6e3840b0ebd07c62ab84aa800f001c03a41118b5207c408887128e47019c04483e916ed1c6e30982378d5208da1bcc109170e0de2102c2050f9621f4101882c8e2316ac26087090972381a384c5ab09823302381c525102d00a665285a500511be60c38d8d0cc7166c17f439f8be62e741cf42679d9a099c27446538dfa1bec3608af70add18ce06c853a8be70f8c1de87088b7b11cc66e4593808201d466a80dd1599111622281f086730fec19c45898a7a15c22bfc51112b9115e3c883da83ab07ac0ea412b896e061c17f85f317fd016e260812b00b6115a247c12b091d01ee21a807a89f310ac2de859288733a0c461440d928a0c0c46743ab9a0a24621aec8c31c2222921aac2bb062a1df21a9c70d1d090d462d78e5885c3152421c42d99d8e0b646fc83530b4616220eacbed1a56161a0b7c59b1d2904f624f8131038e1e42091c0630986048c0538561003636d2091c063027a106c206841f02de0094091416f82de30c2091c41f0836130c2bc857f0b2e048c0ea84f882df05bc2cd86da827b2fd409e41fd8a960d741aa865e827b018c1d5854b0df2083c01280630c660d4409e865f057e0b840fe463380c6194c27243ab8a96130c24f8c31193a05bc2cb8c5b07e618cc17a86628247130c09143558a960d541d581208e03130c0528e188df3130c0528e128d63060c17f4679875600da33bc139060610ba329c6770b46194a21ec54b0986386c33b41238cf2048c358435187560d4428a843c8677))) (q (ReplayFast.packedGroup 6 0x3a52023c01109e2011c56f8051153201745658071021a2b92038c071159201745658051153202f400840eb870a2b9a05ec08d01aa13c400184090c0218143068649039e06b456e83f1037e1a9c04bcad906ca2b6a038c05d0126004425e8e4480bb0774008405180a201c45728011008e2b7c02e816115ce13c41bb8ae107ca1bac0d5821508c2043c3214071808e01be1c48ade80bb035c0584047808e035406b80511531011e008804715ce0174563816109e22a646288ae50a0e2b2c10a84190c8d017602e804780de2b1c02380eb1592004427884090c0a19241b880bc808f01bc5638343002213c40018a3d037a0634565807115c2011c1dd83c307822b945718717028e2a6420485ff0c0a13a425686870c923c1c0e782470a6a02bc753836908b6309a023c04700a603aa038c18d159602340378ac7008e0044278800300e20eec04b86110c92073c0d68add07f60c442de4071831a2b2c0468047002213c40018071012e182c30886930c92073c05781ad15ba0fec6ba81bf0d6a2b8c6ad8ac480e30f046ba8ae280df01bc2308ae10022011c2788071012e18443248215016307745654071808e0f0c572837d0a0a2a6456586f7060a3ada037c011008e02c4346861100e2025c57083bb07822b8c27e849b1aea2b240d7806e816300442788b170c920dac10a80b1159101c6194804709e228f4719836319a22b9405783ed15c614145748acb042a309432386450c5e18342be836b012e2b6c56483bb04a20ecc56c40538812035462740118022014c55d83930b0a2a6456d80710ded0316217835c80a7014c008405d82962b9a029c05307aa066c3a3401195ca0414573801109e62b2c0a28ac715ca041457380f115be04cc5708461071e017454c401181e22b7c5728109028a2b1c00880f115be041457380c508c203e2062c10902662b8408881af018904ce07880f4822304145738ae50002043c2ff811119de2a62088c159021303c456f838f0211043e343862b06c60054099410995322b9456580e501e22b7c0828ae7021a2aec0c98ac90352306c3248605187a2b3c0848174821b039401d84090c0218143068649012e34041b883bb0ef104260848a9901e22b7c0828ae715ca04a40018a3d03260f5c56481a91836191c322864b0c92180c31c86a90d7a00140bf849b0dd22c6c570868b105e116c1dd8ba5041e111426385c481e304345658159021a2b2c57280f1153104361a1810515ce2b94279810d158e051c54c8397163611cc24d839f1d0e2b8a086c1ab15ca04145738c1b0c8a18e43068b971576064c0bd8ac8820b18cc1c5814b158e05745658ae502c22a641f280e515be010466a832918d617fc30086030c56314455d84b10436118c23281ab00c20394042810516de17b415a85130de61b7433883fd059903c60cb8c51157503ae0a38a9880bb1a2c02e8b1715960dac062c18d159102f60a28aca817333541de832b1b2a180205ac461012b13442044071849a095c1078ace80a30564565404581b62e6c04b400d82a22b1a004c3c3044d000e0048adf021e000c0228acb00e2025457280d3001a2b2402880f301d22b6c55d8d47008e0f0c5cb8b470c22184c32486a90e1e2ba42d48add064609dc3b081d10bea13cc1f28ae7013f0e045704051801a2b240048adf021e000c0228acb00e2025457280d31532164c0208c510bfe18140e68abb17f6192407681cf15b613c4191852715ba126c244817f020a2b1a006c00915be043c0018045159601c42d285a10b4e025457280d3147a0cf454c80610b2631443018abb01da003404f8adb0e9635d456c8ae307c614ea004c05100122a62038c1ad03562b742448ac680a301140388051071605d202ec4610435014608780030172043415d8142808b011456f80b5017a02ec3778adb01721ae455d80f11532025457281ed077e2b8c19886f7021e02d412b8acf00ba0afa022c0bd017602e435c8abb01e22a6404a8c5115c9000e04a8ae508b6000c56f8045153233542ff86050d0e18ac324841515c211a42398ae7158e03141b58add15923c440d98ac300a202c60c68aca80a313cc6ea404580062b7c04a8ae501a603a4078804515762b2c570846908e62b9c56384f30c8218443248214808b000c56f80e91576011c04a8ae50786116c20a86890c1a14da001c09515ca000c008c3e501f1000e22d810f012a2b94001801115ce11a42358ae1158e0e3454c868b162e02c2008c01108f2043c2d085a7016a01440228477065e0afa022c0e91576014422d810f012a2b9405a847315c2051c561804318f62b8c19882be8023000c22d810f012a2b9454c8011159603ac563847315c21a2c3248c1b03520112075c09515ca004456581ab0f1a031622d80b1021d004622d810f017a02e405d86b9157610242ff86870c56004456380b186d601161798ac88023116c08785a5012a2b9405e82dd08e62b840628cd108a22edc1938ae305e21364058400388b6043c2d285a10b4e025457280bd017602d451e8add00062aec0088acb01e21bbc54c8adb04ee03ac0d881b315922b1c2398ae1081217fc34380c519a20c9c571873702220eec02240eb953200ec041810f01a638ec40e81ef19c5004656e845b01a606b40758a9901e62b6c13b817d15ce11a42358ae100222b1a0bec0eb1532) (q (ReplayFast.packedGroup 6 0x15f456d404580c20112009c01515ba0a140d6800915c602240088ac300262a64030803d01ba01165b886bc8027004c56f801515ba0a140218ae706ee2b840338047035a002457180891825004e00a8add050a06b40218ae700122b8c0448011158611240228a990026002c0338ae100a20ef4029c37d15c901460048ae3065600445618049069a1a0c313811c80270024571808900862b9c00a8add035a0a140228a9900260394026c39315c9004e0048ae3011206b4142804515320cac0088ac3089201245bb8617190a1894340864f0c860d341dd83c11576013469e824d0222305456d80131a3a088456c404580c203745b88050802b010c0e4801102ee0e4c0218ae700222b0c57284f3002a2a6401e8c4c802b001c55d804315ce2b94072800915c60044561801515c20e3c56f83bd008a0ef43cd40158006022c35a8ae9038e002457183fb0dda2b642e3801480870e2c1c88adf00122b8c1bf8ae115ca03941de83951532335411b8608801b1d34272400980122aec02e80068013010c1fb805d15ca0034565805315be00240088ac3012e116c234846b15c22b1c1f28c2b163235aa04bc00d159600240088ac3012e2b8427e8d7509360e0456484531531025e0068009002228f404b8a991a7a027c27d819f197612b4773409f812e2a6469e824d009a017457283e500ce003456580e500222b0c0598ac9033e021408181a9096e139c1da81c715ba2dac56c853d1a3a2ba456d82850549025e02e8ae500a62b7c0068acb00222b0c66a85ff17f6025c27880b301f5025e02e8ae500a62b7c66a86050c920f94033800d159603940488003021203441388097159212b439b84ef076a008c19f84d70f5e02a204bc08503521ce202ec39100110036004839100122b943198009001a0f94004805d00a62b7c04b8a9919aa180c07080610006140c05980b7159209c404281af16ed025e0b3800880bb014c56f800900ba17fc66a810480bb116c0298adf00121a1c20a846915c1014e1c58008802b0ddc56f4009802a002455d804387a20f3c3a3401587ee004456180151592040c0048abb15ce000c0218adf00a602a469e8023153230540da83b10c4202ac24d8c2080a7010c56f83f700222b0c00a8ac90206002455d8ae7182a18845fd805d1596066402983b5093605fc05581af0c462b1c037c14d153101760088ac315ce00545648103182a18940ae4053947a32ea021c0091576000c51e81fb094a32ec7394017857e0bfa00ac01515ca2b9c0048abb07ee12b46c08adf00222b0c22480490382000c04880d100862b1c0808c150c4218a432d86870d0a38cc57084fd136a0eec1a680170a5209c4123823b15b1010e0048abb152e002455d818f159612b408583f71b022b7c0e080030122034400a8ae515ce013402183bb07a2014c1b082470cbe1ad419a405380222b0c2248049064e0cdc1a68ae1008b1a04351882e8087002455d804d15ce0054572818f159613cc256810b07ee360456f8011158611240e08091000634f47308d75076a0c9c570858b015a135c22d83b8802b28f4001800915760f2404884ad03821cdc06680230a2a02a42a687af09d2135c5c640098022000c0498009000e005456481c10e2e12b41f78dd3076a091c636861f1bc100560048acb00222b0c0038ae7020606a40ae8625182a01bc56f8645078e18e45eb400995ce02440088ac300122a6406a8409002a2b240da8097000e04cc56f401580122a64573801515c21024302867f0c0219a42ff868700222b0c2568007078e2c2c56f845b08920ca46158c05090a0d3c1f68634802b002454c833700a500261c9800795ca036c0088ac30086027c573800715be11245cb80090c1e0054675400795ca00445618043000e2b8c1df83e30089001e003809f15ce2b940a28acb09e6043402e4145800e0cbc02e80538122004456180430812014c1dd84fd0e6e126c04b8ac8800f027c5738ae501b60044561804301262b841f2804507760efc57180910662051456584a50e6e12a475e8ac908aa126c0b08a99012e001a0b0c3310ab105161f280111586010c02283bf15c60eec279843f0d4a19241b887371591027e0a2809f15ca0044561804307ca058456f83c3008905861c6814595ca2a646288426812f004456181030bfe18045fd860d02fe000c0d88add07ee1bc4366809680df0044561810315ce051460a806f153105760088ac30c7630220a5c28d05322b6c0888adc828b004456181a918362b9406e81b515be0f1c24d84528267126c1e3411181c62f72084c1c503762b1c10a8aca820b059c54c40f981120f8c1de8b0481e30dec572407186fa2b82028c0410d79011e1c48ae48023004427880471576065c0c98acb159206a40288adf00e22b9407281cf0c8e180c66a8a9901e2058457340f18022011c55d8071032e12f423c850880e3014456f80471576065c5658193159206a400884f107262a6402080dd18a6073a028c0471576065c5658193159206a4008805100e202f61c48a9880e313c406e81cf0c8e180c0388c3d159d01c61e98a3d04cd01460238abb032e2b2c0c98ac9035200442788ae501ca073c32586a900a22b841f2840680a3014402ec377153101460238abb032e2b2c0c98ac9035200442788ae501ca073c3238603000628f461e8acf07ae) (ReplayFast.packedGroup 6 0x16cc0088303126e3a7c30c40ab90a611fc45140a9817604f41c580ed0c3902862b480d10bce0a2c2c3409f8606004204dc3070021025e2e98194807b061c01e40959a9607e2047c9411195022e3ee8b4b0dfa1bec36a86c115ee153443a851d000e142c2c6856f121d01e623d8cda80e3296c170406f811e0492035c2cf0a61019e28884f8802322fc43d8011118a230c40286fb15ee019c704886880cf202c2a880111186201437e86e1118a01ac0fc806715f6155440587490576090c3d78ca5117a168c2cb859d1cee07fc136818301461942035c5110aae14bc57d82351d21019e40583091bb1004646185b100ce00242e486fd0daa0044446824b1179004646185b10b921bf436a880b0aa21d243c984c3014e22f400d826f0a1a048c0ff801080cf0c3c40540118ea2170c28f8d4b068607e42b18131027a004418e83a70d750176154821c80ab186c29f405384462c02028c3b9179a161a026c4d50ea2103a024c7ff0f921ee410487d8806320543fd885b04062332013c4ab1451007e00f854f006201242a784b5075a10cc013813f029e150c0c581890ace04bc3c8809b081501260c3866311c900c625a854f00620eb400f84ad0baa166c7568245191e2e42023c98d132a255c4d4401f803e00c62a784b50baa16642fe401f8a9e12d425683a5003e17542cd801b191e0bec17f86ed0142107c023401f87520e9425680910a9e00c400f82c10e16323c17f86ed0d7602846f9826e808f153c135826f106208fc38940438aa2061c25b8db51d76166c00d84dd0f8e1b6c5db852d0b0d00f632a82fe806f0c246db401d885a194a00ace9b03f1004e10c800080231d446be854f063a10ea005c0a304d500264308910800f12dc2f540038b6216fa000c00101ea001c57380111586000c54c803d000200245718449017203c2003c37f0001000e1c1800180162b2c000814d15320044561803d000e000c0048ae315c20cb4033800b1596022451e809519a207a455d869116ba063c3048ac900f2339408180df0bda046c56d820117422b3c02a8264800f002c5658ae50002001c070806e800f0024571800315c23344348860900162b2c000801115863394037400380162b2c0008151002a2a6422d800b1596004401b801f02e60774001859f008d000e00e800b159600040db8003000e2aec572805700262b7a01bc45b002a010c0058acb000206dc00480371d1a050c66e80ff009212dc257404995ce2a640088ac3007a116c0058acb16162b9407080750c022d7408e847b08fa10e201bc00b159600040db845b002a2b840218a9900222b0c01e800915c60cb403380890276011c2cf80031576022c0c78ac90206001c572839701c20ccc03a81e3006d001e646831b0d6d000e0058acb000206dc0048ae315c20cb41f48003000e10241f88b0b191a17fc378849b0bca1a4c6ad83a2808f116c0058acb000206dc0238abb000e2c2c64684b71a9e1d4435b404780221abc0058acb15c22b9c22e845f002a2a64561803d08b60024571832d07d2019c044818f03322b24257810316162b9406280e100ea17fc30086090d0e17a45ae86a91d4a144c159811d0bee11ec23e86d3080604b44c34043801602c200ac00b15960534000cae100162b2c5638015000211840b38ae680030004563800915c62b840218cd0808b0ffc2f2897280870044561800915c60cb41f480030d121a3434a8b1707420dac7888ac915ba023435a82f51ab500565638ae100122b8c0088ac3153200f400a804319a1005654c8001158e2b842308ae700222b0c01e800915c62b841f483910ec62b92009c00915c6335407086090d523992000c01115862b1c0048ae315c20fa40008ae500262b7c1e08abb002a2a6402284610e0101160248c2b00871a343488b170c1201ac59d401580222b0c080800915c60fa40058acb031e059c5648ae7035e118460a810f0c41004e563800115ca2b840098abb017a00245718385016a2b9a009cac700022b940048ae315c20fa40058acb00222b0c51e818f159206bc0098adb07122a6401e80df01d6118403a810f0bfd004e02b8265174100061dd8011158604040048ae315c20cb4033800b1596022400183bf077a2aec56f81fb031e2b240d7801301c2039c54c8adb02ce09741318ae715b22b3c230800103ce305a009c1af15c2002c565800915c6004c317872304e206ec35c83ff15d209e413f8adb04ba2b62009c1af00222b0c570800b15962cec2308ae702ce2a6401e863700e9002e0048ae300160fa41f18ae115ca004c1b98ade8027010c0048ae300160fac5748ae700222b0c0098a99007a1af430286490c0219a405783e100061124195834d07820e6c55d845301162b240e0814b01a1004e0048ae300160fa457083e300a5002e0098ae9002a2b740d6804315ce0024571808900222b0c001800b153200f406e86bd008a181413b827d0c922b6c03480470212070455d84f31592097457281b511a22b7a005c01315d2005456e80430392004400180970016013413e805d00d1002e0218ae700122b8c0088ac30016019c570807115ca0ddc56f8449077a0142038c06700e1025e02181c90022039406b80e315ca2aec56d808b018201760e28170809b005456e804315ce06b40048ae301121b443218c1b0099011e0d680070222)))) (q (q (ReplayFast.packedGroup 6 0x143473a891881ef081c43a4067909e019c42e40f58ea203445d884128027018c00940ab81f617242d980f50b9a005407b80aa81f702ac2e680f5002a17242d9830706060d5441340f786aa3b82055c5c9169616cc05580f585aa17242d88b4b128e0c0c40240f1842e0052014c0290be103b60148dce81d700a45df4083810629ca070c3ff0bca00aa057c349040e02bc2c785910a4238d422740a59c8e22d204fcd0d1e4d022675c82bb062a0b4479440878032276a042c08504a6095c5254085944a0944513408380322752040c28705f101ee1f881e080df0d2434e8afc809b130c2a58d5d0ce6006c0f940379ada3522014c0a500521bf40764029813e03ec01b86c1009a029403780110916001c3a080290e8901be2c0804c806f01ec04180870d8200dc042806f009a02042f74085811202143608c89009a001c3c44087806e021c01b83050e52022404286c119121cbc21e804c8107020c04f8089010a1b0403d8c89009a001c3d34087860a1cb2041c69b01c21b0407a804d006e0c14003872c80f700dc181873c809b021c078804d0f1601ec37e869b010603843cc407b80f6013407f80a4810703c4026878b0112020c34d83c50d8203ac249807a81d701340428089085210d425187a880f7021c078804d0f16029403187ad0a3604043cc85cd09161bf4360807b0f41013604380a519261b8c37f86d70b9a358c23c80150686013438f8102809b02940438c930dc61b5c6b183430dfe173400a8b4b0dce1b1c0428089009a121c26280ea81e3021c0528085011203c464986e30dce1bfc36b86c7169617242e68d6308f200541a1827b020601343ce8c89098a03da081c0a5006e0c0c39e84810021040605280150902122c3cc40ff969601343da4087810e03c62418036810f03c405280870dc61bfc5a587b2810f1d3c04480871c0903c63a780f10dfa1b8405280630112021c3d88511062a1dec29940fb860600da04fc09f006d03d601b806f860601ba078c0a501db17242d8874e809b029402685cc81d71eac644879c81c302240418cb080df0214044873d19121d1201bc0a5006e12f4399806f00c60c1c3938cbb01c2006c3c38421093d038605285d7006e01bc03184bd0cc901be3998037097a02040378549060e1c9c65d816f0b2e006c20e85610efa0274188406f8e6600dc3bb84f1014a0214044877f060e324c39386e30dce0c3c37f86c70eca2d2c644806e806f00dc3bb80e10e6500de01b877f0eee352c65e8c92806f02943bb801700b61c9c15d82170efa00dc3c340e1840e1c72052c0a50ead030634c86750f2502961818784813f0c146ff872481170f2465c406f8ed61e1c2648772802f01bc045801702720294091805b1da21bf404f80c110460adc41240c18d82048c03180c1000e00a448040c18d82018c15b80070052243a04fc017014a022c0918903056e002200bc08b0246018c02d801705b220aa00bc4c1014a022c031805b002e027c4148aff05ca05e459e402995fe00a457940a580de022c031805b104e0294003891c814b01bc045812311fe126c0528139121a0af42fd8ed0814b01bc045812300b6209c16c8062813f018c09182d8802f353400b408b811613042d58cc100c5022e03783030246018c00880a501162224003888b15fe0504014c179073200a2045c3031dc6172437d8af700c6048c28d889910ca001c75a8699114d01be03780c10116122c070809e81c7146c00840e18f2a0d2465a8e670df62bdc1818e0910c9027e245808b0182027c18185e08117122c060806f011624ec28d891a8117018c02d80e101162092070c0c10a362d2c37e82c500210306037812300c6016c060890b1206208c24588fd09022d0c00ec54d000e240400e85a50e190306245809f00de048c02d884b0246038406088eb061636da060c12300c612045a186fd0df61c143608af70d9e0304478875b0eba001c4768da51a221cec27b85390ab606c40e540e1907e206441b80c1861612042dc406f80c6048c037809b89b21a62037c12300b6017c037812300b620ec42a879506860d24171800880df1e0c3ca851b06860b8c779405f90fe200a02dc09b00b6237a00bc48f068e061c037801680b7030424580c1049a13046db830900be0bec2d382bb00b6048c0948ef480bf093406083070022026c01280c700be05e47708aff1d09017e21a8347030e017c02d82be81830304182809b060e093444288751696031c052843d05760d4a060c24d02460c1c052c80b1de6146c73d409b860e026c070824d060a031c0528e7b0a361c2443a40a5860a1cd412685cd0e0a1b3c09183151d723aec124818309ea10040fe80a506763bca052c4c30a9604841ef80a50181038604d8481049a03842458ef281c3026c23f8ede81b7153c5c940bd817a084206bcba704dd03561f1840680270bbc20687190fd2004c47940bd806a153428b8241017903060488678817b15042808544817700fc0d340b989223b5205ac2eb093d02c64ea85d4815f081c1a482c70cda19bc36482da815b1b342a340ab916624a200acbf50029013625e81dd08f214240318d390099005633b8063025202ac0638479015a02bc3a1861919320d0c1ad8437002a08fc75c8112815f11e418189250ed2186464c834306b610dc74d823f1d720d42056c47908fe) (q (ReplayFast.packedGroup 6 0xbc0ad8e3d1b7e2132017c00506fe26a41bd89a7001e264c27985d10a12006c4cd899704ea019407385cf0b0e0dd44d0859b038e01140178deb01c2263c595836d035603e44d28d750063157c17f400f8036173c1bd858707f6165c0078299008a296c37a402f8036173c1bd85870b2e011452d812f08e61014070400f823a38f4002c37b0036173c2c3896506fe0dd4007836d000a2a0c5328a91008200bc51a8125019201f43038a8d0cce00cc0838b1114aa1364080402f803629942e7820f03aa09343f68a46800b003c00d837506fe173c2c38005005e00e4024821f01aa083a017c005001e116c00c801b06ea0dfc4b285cf0b0e01d42ff862b005e083c0ea824d01be00c406a8059043d0356048836d014e02740f28e5509b604ba018c01b13a6277c25f89ce805f0014007836d0036173c2c38555005e00cc58884d9020200c2019c01b0b9e161c2aa85630a7a00c61348031095500be002800f08b600641ba80330ba227344f3836b140235d40c98830800b003c22d801b0b9e161c1ba896500660fec2cb85ab000a2fbc698829701aa01242a282690d4615c43018043095603ca002c01b12ca00bc351860300ea001402440d580360dd42e7858707f6165c2d58bef1a620a5c2a2821304d235a443c8043095628cc78b8a2c805f006c4b2802f041e093400280df01aa006c5318e6514c1037e00d80de800b006400d8039000a010410f8a5d150228fc53f89f313b2065c1f1827501da286206ec01b01ba037e52e87ed147d037600d8965025203563f68a431cca2912017c01b12ca0124089802f025204c408980730c0e199c2ff8b6d0c5627dc5188a4306d621144bd8a0b14a20bd453b402f803601240898a5d147e09d43f6830501bd003e00d837506fe25942e7858700660fec2d58c5504163a1c017866b0092044c03986090d52037424a801b12ca012408980730c121aa42e785870ba213c4655800f0262035454041318036259408980730c121aa40948e65148a28cc12a87ec801f27dc5218dc9001e29da06eca8315223994546403387f6006c2d585cf038a11cc1bd858706fe3154105866b005e00cc0898143059204c40708495023a0372098c121001e0472096c14914d9037e06f82a68253006c531899b00fa2982092c01b0b69039e00d896501ce266a090c5d117c5044e0898121132a08c45114121846608b2089c01b1336289c1178a3a821b16ac085c4ab008600c63df803080d7006c2e781eb00d5021600d8085137226cc12789b6819308cc06440f3803633dc51340e58032274a025c04b14cd02064d089a3132a3b244cb404b8036297452f8a271d9228ea024c0491342012c4ca406b8b8a083a024c041007e28b2014c9fb143e2a445238a7b1512278416580e505020f94014401b821616ac040858500d6010c089801b0af601241568ba3095628dc16480f3141e265451989b307ce043401d8a3509e63132089c01b041d01ae00d808100d60ab420287548103166c14580808217044c1458289021604762ca859b178d020e0a68383072a05644f78a6d14e61184041411b8b56031424a8631040e119c4bf411380362cca086c20f0956009c4ca8a0f02c6055c086410f8b36323a06eca1f148e29ec51a80dd1da502e62cc80b8804f083c013410b8036012639f82ef0b56083c51484ab040a0124021872b00620c2c534406b80d6116c2ca8599072a0e0c23b814702a6020a035c10b00d6006c0874111932e268c29289aa821f083c1778e3d000228a411787b6821701ac00d859b1b7e316c1458cfb1746161439885d1062a33343af406b8036042c248806a82170a2407982ac80d70a2400d822900d6042a086c9e70ece2732085c59b1cd6316c6534037806e3442084c6e301e310b459c40db885a34d2060cdd901520c2409b82231ab102a604e80a31bb20aec1888ca50bb6060c326404d84860132021c04300c602b40548017101902b600380c08087085c02140898d760222021c0ad0152010a044c5510d96104a021c043011102b606380a9820602a4056875109aa134c25e84591bb62f9400d81d701a2069404e821e8153134c25e84c900c6133c2b18131187e1524054844d09aa0bd42c181df0cc215da056c4cf01e2085c40740a98a96158c20d80db09aa028405680a906cd041624c839682072fd402ac05501f60c0c08180550b86005c44f40558212170c0818017020a01540858c911169042e08281030b86005c0848055060632444964055885a170c03185c10b5a172c37e86ad0d82112c429810b0a9217042ce83031156158c02a410b920a24843478af28213040c2e180630b2a08e2081c1050212229408588cb0aa2170c20681030b8222c428682a1112a105c47782ef0001042e2e088b1081a042c44a82a31195042e409840d0faa042c36b8df71195042e36180c70a9e1704458859d0ac6055429f861b117104264a0810b021a1fbc2e087f505620414084840d0a1a16b4403410d881a170432e8c910dc9042e206850d020a170c2e0859511ea23dc150830d11e5042638a87e8820b17042e18105002e119a082c10b020a1704084410b8b820c0c062410981f611ec4934105930e00242e089770856170c47c840d018a19743fb410390de08643ea4101852638742c440ff92460c0c45640fb8fba244c07bc0f7122a) (ReplayFast.packedGroup 6 0x323c068400d800200140a9816b0a310026002800102a60024002800d13c216ac0218555000217442ca85990f7e0e4c1c1850908ee1e7a004c0090009003e0af89e0801b057c000400982d60002002c00500020e3c535839514e60e0c536839314e2006c52c85d10b2a16ac2e78599010628542798009089202c40a3847713de12540fb8461053a247a002c005000217441ca80830a1100161c98001803617442e78005000200340078421091a2cb42c38397008a0f2c0ec400f801a071c007801b0b9e004c2c383f1084a1bb43314013801a071c00785d10b3616641ff85e5008a37ac60083af190200c2006c59b001e0bea000c59b001e0bec0008421017e105c21283f1001e006c2e885970b56173c2cc81c70056104437684e700e2010c2578e57006a0bbc2e280268003003c00d85d10b9e16642c38001095e004a000c01b0b9e161c1ff801f004215ac2f284df00461ae400d800f001a001408e8e3d05de29c452c8a69140e000453689bb04ee06c411883e5051d008e00d80210b9e161c2f2809107fe007c26f856b01a2003400285950b3603f4787839705ce38f41778a6b14b229a40778a1500820c8c16f4021801e006c2e78587000a0034080801f073215542cc8023004232040168503072e0d0c787835904d6087c08980850f8232fc3e1402d8ba23312011c01b0b9e043c2a94021880a007c265801b0b9e161c0028091001e1664097856d0209007e00d85cf0b0e004e1ff85d1002613946018cc48027006c2e78587001e166c2f282fa801f006c2ca85cf011a070400783f7095a004c787802101660144210801e8043004c00784ad0042108420b81c3019a3784011809b0115008600780131e1e12b41fb81c1011a001400d85950b9e0e5c2468de1003f127c05086d91dcd004e00784ad07ee006c2e885cf003e004c13780d70cd637cc1d88713166d007e00784ad07ee070400d85cf01660144210849f18fd004e00784ad07ee02342cb80131bc2108426683b718fd004e2ca81c1011a006c267895f016a031a007c02d0042003c00f800d0026044c024801b12ca01cc30486a901ba09340e085cf0b0e01a40028397005e116c20280c7093e1d52017c00d0226124407f87f50fa239e43f94021803e004c024800d022600b404680050036165c2e78425084201ec2bc82710a7e031c1268e690095004e007801f005a0704006801b0b2a2e94107821f049a00e402c801307e210942108579072206fc2f38c8d08b600843f68a470032273a009cba5000a006c2e78587072e0ffc03480fd0026127c2488d22802700141cb81510036173c2c385d1174a0f742ca800d0b3601141768012803f003c1c385d10b56173c019800d02260d0c0078235003616ac2e783870b0e15541ff801f005e010c5f3401f8036173c1c385870aaa00b40068113000a007c52f8a41145e09d401f8e69049a043200fc01b070e127c29481c1001e173c2c3806905260ffc0168965071617442cb803b0d72011c284801f026900ee006811300ae00ec1968060807700ec01f89b280c30fa403981910bfe116c3498ad109360e8a02bc00d0226006c5308a431462270413a803f04ae39a2023c01b070e127c29481c1001e173c2c3806907160034089802d0ba216ac02b818f06be142419387550ebe116c24d8047151602ec518404787d22f54668402d801e070404680050ba2165c2e789a3134a0fa4196802d0a5214fc09780d3084a269c6e183bf077a262c4d08ba5031e0e2c2848193008d00b60068235003617442d585cf005a0d0c1c385870aaa0ffc5f38043005e044c019c66b174a0f6c6cf402f8ffa2d343fc402d800a00344d285d10b56173c4d0802d022602044d583ff0af22f9c1ec89a700860ef43f4402d800a268c00d899b174a083c4c5821f049a036463783c100b2183c38d898d0d02269c3cd83911351003e2cb859b0b9e1514007804505f1008600d80e514c9003e0e0808d000a003400d85ab0b9e161c1c3842500f6003c021829f131238f41778041004e2964000824d0fd9003e00d85cf0b0e10841f88391001a00142ca8599191a13ac22d84770936003c01680211496295c51c83ed0e05008600d85cf0b0e0e1c006802114fe29845478a43046221aa016c005151204b404340218036173c2c38387001a0cb466886890d221a54304870714ce2a1452480410601003e0068005134626944cc89ab022214ac692400d8b56003c21084170036165c2ca85cf001a00bc021802d05062bd4206802103d60fcc1348cb9010a2084423883d10b2204c24b82b10692019a016c02f001a003c212859509c60a0c016829505d500be0078421084a0fc400285d10b2a166c2cc802f092211dc0e2806d04b6030a017c42107e2166c276400d801e1084212801b0b2e16542e7802f072234c42a0806b04d200cc05f80610196071c2f3800c80c303d46464033800a02e2006c00f082e108421283f1000a17442ca8599044a35a401a81c51cae11dc006402f8af2003e002801b0b56173c2c38bef0aaa2fb44778d3104d2008401a810d132a28cc5138a2f15a62894514806107ca09cc16b82d313ce28ac0d9853b01d6180c1dd835f18b9001600d85ab0b9e00141bd85870aaa003c5f78d31132a09a4085400f800a0dfc4d4837b134e006c2e8859b0b56003c4c9850909e6))) (q (q (ReplayFast.packedGroup 6 0x1544008800104d209b404982a9055608340168041000e002c00a800900320c4c61c817900ca01dc1ce806e802b005400cc1c70e55005618883f70079002e2a88011000209a4136820d005a002c0148319062a0bbc35d84e109ba3b9c1fd8015012e028c0cd814305fe05b41c782b88003004400d800b00320c6418b831500aa00fc2a880150df2050c000821105de0164027816c807f2f9427080888073026c34b4019805a0c240398069000e14340ff85b700320c0c02480fb069214843698af70bb9006628680630a421b4c57b8538802b0b0435840118032004412e824300820bd400580070342067426084b7022e002400a804b030a010a00ac303002a012405780fa80330bd4005863e802308fc00585510022097c1088059007d0046121855104de027403a831900d9002e18481b9001600643958029002213fc15482ab096602b4015800717ca010406884e10606014400a80fb009200e4103809e80230aa4155829b0392015c02380d1064a138433e86cf09a6004425980c509ed00662a88005003206e400582a905561ef406882bb062a0a6c0e4830900ba001c00b8047002201042598325016e010c33d800f199e1b04370804b00a604ac62c8008803306e400582a905561ef406883150612006402ec2bb0f7a1544121812f0ae632942ed80130a8617e40c1859d0c9a013c1f7871307ea05a41cb4019800e0104181801d002a081c0f880688017154400c829100ba39bc005807080ef01ac024401992b206e40ed86f500da033c00c81b903b601b403ac041000e1544034843100e7005c181801c80e3063c591406d92b2154418b841280d70c0c025404189060102003c007011d00ee003803a80d3001c2064067800e12aa032c0070755018e003811880c3001c372405b800e3aca02bc0070eb1014e00388b080a3001c49c404b800e2252024c0071211011e0038882808b001c4374043800e2292020c007129100ce00388e6805f001c419401d800e252a00bc00711ad005600387e4801b1fbc003c00d000e1c240214007802a005c0068243000e0aa418f85a50af61eba003c2430a9a357404c800b000e02f200bc00d0a92003405586fd0d8200543de82bb000e090c0548ca5001239442b081790d7615942a183990941005600a880c801b018c006802b01560aec37d8af7003a005c0048db306122d1200ec0151285005e37f801500ee398c38680170916254c1ce897c802f25ac1ce894c802b0054187802e802b0054031802f0066005a00ac02f003602ac37e86d5003a07fc02080450a4602ac37e86d51a961bec57b802f008e2f9400a80950606241a022c0ab0dfa1b5400e81ff1a9600bc37d8af7008203ec669804706061e5c00a81f8803b2fd4017804112da02ac37f82bb0026011c00e801103f2011428d804910be0022024c2bb01561bf43708db302560c2459f8898808b1c1436786fb15ee1bf4370888710e61c3403c80090256222200ec5af01560c0c07d84bb008a2fc4287801c808f010c023830301f6011448540478086176200ec02f01ee0074483404581561bf416280e2808300b4017c041097a01140178062808b1c4402188350b5e3bcc05586fd0daa01141578f130696143c6b1836f1a9639ec22382c2808b010425e802e80831c4402188351de6005c02d880b018e02ac15d851b0e1a002421e805e807f09ac17a819c8077179c20685550afd00c62a880308073249c490803906ae00ec37e80ab00c6005c16c855c807700e4763834306ae248443b86d5060e358c41382d9124900e6493892110ee1da407d804312520d441838b4b104e1bf437d86d50dc20b1457b88ff02460d1400a892480030004222403580020ce2019c0010bc500c60008d8c805f0004660402d80021e4a015c001186100a60008db4804f0004186402380021752010c0070011007e0c38008803700046ed40198152158200ac54d04860302009c0a9026d002600481151262003638880428013002472388b500130004498800900c6005c25e8cc080133934004800c801f1544053805d09860aec3de845703021d4a004c0a5001224c405586fd0dc21b542d78711068a003c1b786aa801f03ec181889a801b00040048529126202ac37e86d5018e30ec41c885106de1c44421400980123a5c00080091262152474a857500b63c32004c001001213040068cc11309003600080090916154449880ab001a3a5400787050d9e24c44c1801512e20c8427b400d800200242608cc1125d002600089310156376c004876d125a24bc07d892b009a146c00e400980122f940268482801324c405586fd001a003c4aa800903f1003e5f28551126202ac37d8af70b5e090c0548dd904da0c240ff8052801b0c0c45a4009858a258a002ce9500030014000801b0b9e129a002c001000a173c004820f009e08440af801b01ae054c0748d3f02ca18542ca859b0d6a0bb40064009800a00040b580010706003c0048019022e001400085d102ca054c08f8cc50c610026004800f1df2045c00280010036173c51a8393070612ac137826901d205940a98293143e27ec0d586b50eea00a2007c005002600040b5800e8027001400085950b3211e41c9838302ca054c0af812108ee046c4e64009800a00040b28cc30012045c0068005000201fc0a983ff0b2a166c35a82ed052e) (ReplayFast.packedGroup 4 0x1417e82351b0e143c00b8c8b0066042407d400382f200b400a80010032001c00b80030082143c00e86c30d8a1b7c6a4823505f2001418782bb00ca03c401940038002196464b8dd900d20e642aa80031c6e128200ec39d0941006600e80178606001200ac00500270c0c0244009895e0022008c4410011003e2218008801b12dc0044005801a011c00580170aa2000400284b30086004432b8009001e0bf417c817905761f5c022400f8002004432b80090016011c2a880050966010c02080070a1e005c11a800f008a16ec18580db1c521c82007c0010022195c0048551000a12cc0218041000e143c6c3800f02f200dc02540118082002c00b83991aaa01a2006c0570486000432c8c9705fa01341fc8d6f03021aec006809d1a85003652d812e80170034005802b0966016c01880ad000e002402080650d7e01aa006c047001a0c1c017400d801612cc07d8103005601240188001015a0024020842d0075002e1a0800b0096006c183805e8017002c264800900820e7425c84cf00c2127436186d7000e1afc6a58043040e0032005c3bb0016158c26783bb0992085c00881030bce187c18b82f1049208ac01a8069041e019c177863c8023152462f400b89921a62000c30f003600b400580390022002c000855104d2083400980188017)) (q (ReplayFast.packedGroup 2 0x9842d381a100120fdc37a400380060004006801f00320c24003823f04c206840d181b9000a00246008011001e004a002c0050081004e0938b12800f0c24020800d003e0bfc2d38009000b0e645ab806880070084000c003000a090c00082fc800b009c0018019000e01040008005061e00541ce8012802b) (ReplayFast.packedGroup 0 0x16c005801b0002003400f80250046000c17e82fb047a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24743 : (runProg 6 (evenMask 217) (s24743,get4 s24743 0) p24743).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h78 h84 h90 h93 h96 h100 h111 h116 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u100 Z2698 100) 116) 120)
  have u114 := (R u120 (R u116 (R u100 Z2704 100) 116) 120)
  have u124 := (R u120 (R u116 (R u100 Z2709 100) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24743 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5195 u90 90) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z866,Z6238,Z866,Z866⟩,Z2030,Z3352⟩,⟨⟨Z194,(R (R Z5348 u90 90) u96 96),Z194,Z194⟩,⟨(R u7 Z1146 7),Z6610,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2254,Z3635⟩,⟨⟨(R u1 Z389 1),(R Z5600 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R u93 Z1499 93) u125 125),(R u111 Z2485 111),Z3861⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z5818 u115 115),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,(R u100 Z1853 100),(R u120 (R u116 Z2917 116) 120),(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z5220 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,Z6346,Z943,Z943⟩,(R u120 (R u100 Z2073 100) 120),Z3412⟩,⟨⟨Z289,(R (R Z5377 u90 90) u115 115),Z289,Z289⟩,⟨Z1203,Z6886,Z1203,Z1203⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z3690⟩,⟨⟨(R (R Z466 u12 12) u14 14),(R (R Z5619 u96 96) u114 114),(R (R Z466 u12 12) u14 14),(R (R Z466 u12 12) u14 14)⟩,(R u30 Z1609 30),(R (R Z2585 u54 54) u58 58),(R Z4189 u90 90)⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z5998,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,Z1894,(R u121 Z2957 121),Z4607⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5268,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,Z6422,Z1056,Z1056⟩,(R u121 Z2126 121),Z3449⟩,⟨⟨(R u71 Z325 71),(R Z5399 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6996 u28 28),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u126 (R u78 Z2393 78) 126),Z3735⟩,⟨⟨(R u76 Z529 76),(R (R (R Z5641 u96 96) u114 114) u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,Z1706,(R Z2767 u125 125),(R Z4279 u90 90)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),Z6078,(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,Z1931,(R u121 Z3056 121),(R (R Z5067 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5314 u90 90) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,Z6510,Z1112,Z1112⟩,Z2198,Z3524⟩,⟨⟨(R u7 Z341 7),(R Z5436 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,(R Z7590 u28 28),Z1384,Z1384⟩,(R u111 Z2444 111),Z3803⟩,⟨⟨(R u76 Z587 76),Z5760,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1765,Z2851,(R Z4425 u96 96)⟩,⟨⟨(R u76 Z802 76),Z6154,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1977,Z3255,(R (R Z5120 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5200 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z882,Z6258,Z882,Z882⟩,(R (R Z2056 u36 36) u56 56),Z3359⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5364 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z6638,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u100 Z2270 100),Z3644⟩,⟨⟨(R u65 Z415 65),(R (R Z5606 u96 96) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1553,(R Z2506 u128 128),Z3868⟩,⟨⟨(R u93 Z641 93),(R (R Z5864 u115 115) u124 124),(R u93 Z641 93),(R u93 Z641 93)⟩,(R u100 Z1857 100),(R u57 Z2939 57),Z4523⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5239 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z968 u84 84) u115 115),(R Z6362 u28 28),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,Z2083,Z3420⟩,⟨⟨Z296,(R Z5383 u90 90),Z296,Z296⟩,⟨(R u120 Z1212 120),Z6890,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u111 Z2332 111),Z3696⟩,⟨⟨(R u78 (R u76 Z479 76) 78),(R Z5624 u96 96),(R u78 (R u76 Z479 76) 78),(R u78 (R u76 Z479 76) 78)⟩,(R u1 Z1663 1),Z2719,Z4211⟩,⟨⟨(R u7 Z707 7),Z6014,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1902,(R (R u121 Z2964 121) u125 125),Z4635⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5276,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1067 93),Z6446,(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2151,Z3472⟩,⟨⟨(R u71 Z329 71),(R (R Z5404 u90 90) u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1341,(R Z7322 u28 28),Z1341,Z1341⟩,(R u111 Z2430 111),Z3756⟩,⟨⟨(R u76 Z575 76),(R (R Z5648 u96 96) u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1729,(R u126 (R u120 Z2800 120) 126),(R Z4288 u90 90)⟩,⟨⟨Z758,Z6102,Z758,Z758⟩,Z1954,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z5073 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5320 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u94 94),(R Z6534 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u111 Z2220 111),Z3560⟩,⟨⟨(R u71 Z361 71),(R Z5442 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1390,(R Z7596 u28 28),Z1390,Z1390⟩,(R u111 Z2450 111),Z3823⟩,⟨⟨(R u76 Z591 76),Z5773,(R u76 Z591 76),(R u76 Z591 76)⟩,(R Z1790 u36 36),(R u120 Z2859 120),(R Z4436 u96 96)⟩,⟨⟨(R u1 Z823 1),Z6182,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1990 7),Z3317,(R (R Z5146 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5204 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6298,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,(R u120 (R u100 Z2062 100) 120),Z3376⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5368 u90 90) u115 115),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z6674,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u100 (R u76 Z2277 76) 100),Z3651⟩,⟨⟨(R u65 Z430 65),(R Z5610 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u93 Z1590 93),(R u57 Z2518 57),Z3882⟩,⟨⟨(R u78 Z682 78),Z5966,(R u78 Z682 78),(R u78 Z682 78)⟩,(R u116 (R u100 Z1861 100) 116),(R u57 Z2947 57),Z4555⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5243 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z976,Z6378,Z976,Z976⟩,(R u57 Z2102 57),Z3427⟩,⟨⟨(R u7 Z316 7),(R (R Z5388 u90 90) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1239 57),Z6894,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u126 Z2377 126),Z3712⟩,⟨⟨(R Z514 u12 12),(R (R Z5630 u96 96) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u65 Z1692 65),(R (R Z2744 u54 54) u61 61),(R (R Z4262 u90 90) u96 96)⟩,⟨⟨(R u7 Z719 7),Z6042,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1919,(R u57 Z3020 57),(R Z4679 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5286 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,Z6470,Z1079,Z1079⟩,Z2171,Z3500⟩,⟨⟨(R u71 Z333 71),(R (R Z5411 u90 90) u115 115),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1370,(R Z7512 u28 28),Z1370,Z1370⟩,(R u111 Z2434 111),Z3763⟩,⟨⟨(R u76 Z579 76),Z5716,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u100 Z1739 100),(R u126 (R u120 Z2813 120) 126),(R Z4298 u90 90)⟩,⟨⟨(R Z782 u14 14),Z6122,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1960,(R u126 Z3205 126),(R (R Z5079 u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z5326 u90 90),Z141,Z141⟩,⟨Z1129,(R Z6550 u28 28),Z1129,Z1129⟩,(R u111 Z2232 111),Z3574⟩,⟨⟨(R u71 Z365 71),(R Z5459 u115 115),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1484 93),(R Z7754 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2454,Z3833⟩,⟨⟨(R u76 Z595 76),Z5792,(R u76 Z595 76),(R u76 Z595 76)⟩,(R Z1817 u115 115),(R Z2877 u115 115),(R Z4442 u96 96)⟩,⟨⟨(R u65 Z847 65),Z6198,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u111 (R u71 Z2012 71) 111),Z3323,(R Z5158 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5211,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z6318,Z926,Z926⟩,(R u100 Z2069 100),Z3385⟩,⟨⟨Z270,(R Z5373 u90 90),Z270,Z270⟩,⟨(R u71 Z1175 71),(R Z6808 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u100 (R u76 Z2286 76) 100),Z3670⟩,⟨⟨Z450,(R (R Z5615 u96 96) u124 124),Z450,Z450⟩,(R u93 Z1595 93),(R (R Z2556 u114 114) u115 115),(R Z4131 u84 84)⟩,⟨⟨(R u78 Z693 78),Z5982,(R u78 Z693 78),(R u78 Z693 78)⟩,Z1871,(R u121 Z2952 121),Z4575⟩⟩,⟨⟨⟨Z35,Z5260,Z35,Z35⟩,⟨Z1046,Z6402,Z1046,Z1046⟩,(R u121 Z2119 121),Z3443⟩,⟨⟨(R u71 Z320 71),(R (R Z5395 u90 90) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1256 u29 29),Z6900,(R Z1256 u29 29),(R Z1256 u29 29)⟩,(R u126 Z2386 126),Z3727⟩,⟨⟨Z519,(R (R Z5636 u96 96) u124 124),Z519,Z519⟩,(R u65 Z1700 65),Z2757,(R Z4273 u90 90)⟩,⟨⟨(R u71 Z739 71),Z6058,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1923,(R u57 Z3030 57),(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5301 u114 114) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u30 Z1090 30),(R Z6494 u28 28),(R u30 Z1090 30),(R u30 Z1090 30)⟩,Z2188,Z3506⟩,⟨⟨(R u7 Z337 7),(R Z5432 u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1376,(R Z7568 u28 28),Z1376,Z1376⟩,(R u111 Z2439 111),Z3780⟩,⟨⟨(R u76 Z583 76),(R Z5755 u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,(R u100 Z1751 100),Z2838,(R (R Z4308 u90 90) u124 124)⟩,⟨⟨(R u76 Z791 76),Z6138,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1971,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z5096 u84 84) u114 114)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z5344 u90 90) u96 96),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u7 Z1139 7),Z6582,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2242,Z3613⟩,⟨⟨(R u71 Z369 71),(R Z5492 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z2480 u46 46) u64 64),Z3854⟩,⟨⟨Z599,Z5801,Z599,Z599⟩,(R u100 Z1849 100),(R u120 (R u116 Z2910 116) 120),(R (R Z4448 u96 96) u114 114)⟩,⟨⟨(R u65 Z854 65),Z6214,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2019 71),Z3328,(R (R (R Z5181 u84 84) u114 114) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5197 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z875,Z6242,Z875,Z875⟩,(R Z2052 u36 36),Z3353⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z6614,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2264 u12 12) u36 36),Z3637⟩,⟨⟨(R u1 Z392 1),(R Z5601 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u62 (R u30 Z1513 30) 62),(R u111 Z2487 111),Z3862⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z5819,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,(R u116 (R u100 Z1854 100) 116),(R u120 Z2920 120),(R (R Z4462 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z5236 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z6350,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u100 Z2074 100),Z3413⟩,⟨⟨(R u78 Z290 78),(R Z5378 u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1205 u56 56),Z6887,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R (R Z2320 u46 46) u61 61),Z3691⟩,⟨⟨(R u78 (R u76 Z467 76) 78),(R (R Z5620 u96 96) u115 115),(R u78 (R u76 Z467 76) 78),(R u78 (R u76 Z467 76) 78)⟩,Z1614,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4190 u90 90)⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z6002,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,Z1897,(R u121 Z2961 121),(R Z4614 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5269,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1058 93),Z6426,(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u121 Z2128 121),Z3469⟩,⟨⟨(R u71 Z326 71),(R (R Z5401 u90 90) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u30 Z1293 30),(R Z7097 u28 28),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R u126 (R u78 Z2394 78) 126),Z3737⟩,⟨⟨Z545,(R (R Z5642 u96 96) u114 114),Z545,Z545⟩,Z1712,(R Z2769 u125 125),(R Z4280 u90 90)⟩,⟨⟨(R u71 Z748 71),Z6082,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1937,(R u121 Z3057 121),(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5316 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z6514,Z1114,Z1114⟩,Z2204,Z3525⟩,⟨⟨(R u7 Z342 7),(R (R Z5437 u96 96) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1386,(R Z7591 u28 28),Z1386,Z1386⟩,(R u111 Z2446 111),Z3805⟩,⟨⟨(R u76 Z588 76),Z5764,(R u76 Z588 76),(R u76 Z588 76)⟩,(R Z1787 u36 36),(R u120 Z2853 120),(R Z4430 u96 96)⟩,⟨⟨Z811,Z6166,Z811,Z811⟩,(R u7 Z1981 7),(R u111 Z3256 111),(R (R (R Z5121 u84 84) u96 96) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5201 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z885,Z6270,Z885,Z885⟩,Z2058,Z3372⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5365 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z6654,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u76 Z2272 76),Z3645⟩,⟨⟨(R u65 Z424 65),(R Z5607 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1560,Z2507,Z3875⟩,⟨⟨(R u93 Z644 93),Z5954,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u116 (R u100 Z1858 100) 116),(R u57 Z2940 57),Z4539⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5240 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u115 115),Z6366,(R Z969 u115 115),(R Z969 u115 115)⟩,(R u57 Z2086 57),Z3422⟩,⟨⟨(R u7 Z304 7),(R (R Z5384 u90 90) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1224 120),(R Z6891 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u111 Z2334 111),Z3707⟩,⟨⟨(R u78 Z484 78),(R Z5625 u96 96),(R u78 Z484 78),(R u78 Z484 78)⟩,(R u1 Z1666 1),Z2735,Z4214⟩,⟨⟨(R u7 Z710 7),Z6026,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1903,(R u126 (R u121 Z2997 121) 126),Z4647⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5277,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,Z6450,Z1072,Z1072⟩,(R (R Z2157 u46 46) u58 58),Z3475⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1358,(R Z7413 u28 28),Z1358,Z1358⟩,(R u111 Z2431 111),Z3759⟩,⟨⟨(R u76 Z576 76),(R (R Z5652 u96 96) u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1732,(R u126 Z2806 126),(R (R Z4290 u90 90) u114 114)⟩,⟨⟨Z778,Z6110,Z778,Z778⟩,Z1955,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5075 u84 84) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5321 u90 90) u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),(R Z6538 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u111 Z2222 111),Z3564⟩,⟨⟨(R u71 Z362 71),Z5454,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1391,(R Z7742 u28 28),Z1391,Z1391⟩,(R u111 Z2451 111),Z3824⟩,⟨⟨(R u76 Z592 76),(R Z5775 u114 114),(R u76 Z592 76),(R u76 Z592 76)⟩,Z1791,(R u120 Z2860 120),(R Z4439 u96 96)⟩,⟨⟨(R u65 Z840 65),Z6186,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1993 7),Z3318,(R Z5148 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5206 u90 90) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6302,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u120 Z2064 120),Z3380⟩,⟨⟨Z247,(R Z5369 u90 90),Z247,Z247⟩,⟨(R u71 Z1171 71),Z6698,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u100 Z2279 100),Z3661⟩,⟨⟨(R u65 Z431 65),(R (R Z5611 u96 96) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u93 Z1591 93),(R u57 Z2522 57),Z3883⟩,⟨⟨(R u78 Z683 78),Z5970,(R u78 Z683 78),(R u78 Z683 78)⟩,(R u116 (R u100 Z1863 100) 116),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4556⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5245 u96 96) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,Z6382,Z982,Z982⟩,(R u121 Z2112 121),Z3428⟩,⟨⟨(R u7 Z317 7),(R Z5389 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1244 57),Z6895,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2380 126),Z3713⟩,⟨⟨(R Z515 u12 12),(R Z5631 u96 96),(R Z515 u12 12),(R Z515 u12 12)⟩,(R u65 Z1694 65),(R Z2745 u61 61),(R (R Z4263 u90 90) u96 96)⟩,⟨⟨(R u7 Z722 7),Z6046,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1920,(R u57 Z3021 57),(R Z4691 u114 114)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5288,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,Z6474,Z1082,Z1082⟩,Z2183,Z3501⟩,⟨⟨Z334,(R (R Z5413 u90 90) u124 124),Z334,Z334⟩,⟨Z1372,Z7517,Z1372,Z1372⟩,(R u111 Z2435 111),Z3775⟩,⟨⟨(R u76 Z580 76),(R Z5719 u114 114),(R u76 Z580 76),(R u76 Z580 76)⟩,(R u100 Z1740 100),(R u126 Z2818 126),(R Z4300 u90 90)⟩,⟨⟨(R Z783 u12 12),Z6126,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1963,(R u126 Z3207 126),(R (R (R Z5082 u84 84) u90 90) u114 114)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5341 u90 90) u96 96),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1132 7),(R Z6554 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u111 Z2233 111),Z3606⟩,⟨⟨(R u71 Z366 71),(R Z5462 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u93 Z1485 93),Z2472,Z3835⟩,⟨⟨(R u76 Z596 76),(R Z5794 u124 124),(R u76 Z596 76),(R u76 Z596 76)⟩,(R u100 Z1845 100),(R u120 (R u116 Z2905 116) 120),(R Z4443 u96 96)⟩,⟨⟨(R u65 Z849 65),Z6202,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2013 71),Z3324,(R (R Z5159 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5212,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,Z6322,Z935,Z935⟩,(R u120 Z2070 120),Z3386⟩,⟨⟨Z286,(R Z5374 u90 90),Z286,Z286⟩,⟨Z1182,(R Z6829 u28 28),Z1182,Z1182⟩,Z2295,Z3672⟩,⟨⟨(R (R Z461 u12 12) u14 14),(R Z5616 u96 96),(R (R Z461 u12 12) u14 14),(R (R Z461 u12 12) u14 14)⟩,Z1597,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4138 u84 84) u96 96)⟩,⟨⟨(R u78 Z696 78),Z5986,(R u78 Z696 78),(R u78 Z696 78)⟩,Z1873,(R u121 Z2953 121),(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5261,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1049 u29 29),Z6406,(R Z1049 u29 29),(R Z1049 u29 29)⟩,(R u121 Z2121 121),Z3445⟩,⟨⟨(R u71 Z321 71),(R Z5396 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z6961 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u126 Z2388 126),Z3729⟩,⟨⟨(R u76 Z522 76),(R Z5637 u96 96),(R u76 Z522 76),(R u76 Z522 76)⟩,(R u65 Z1701 65),Z2758,(R Z4274 u90 90)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z6062 u28 28),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,Z1924,(R u57 Z3031 57),(R (R Z5060 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5302 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,Z6498,Z1103,Z1103⟩,Z2189,Z3517⟩,⟨⟨(R u7 Z338 7),(R Z5433 u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1377,(R Z7578 u28 28),Z1377,Z1377⟩,(R u111 Z2440 111),Z3782⟩,⟨⟨(R u76 Z584 76),(R Z5756 u115 115),(R u76 Z584 76),(R u76 Z584 76)⟩,(R u100 Z1753 100),Z2843,Z4325⟩,⟨⟨(R u78 (R u76 Z795 76) 78),Z6142,(R u78 (R u76 Z795 76) 78),(R u78 (R u76 Z795 76) 78)⟩,Z1974,(R (R Z3233 u61 61) u64 64),(R (R Z5116 u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z5345 u90 90) u96 96),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u7 Z1141 7),Z6586,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2243,Z3615⟩,⟨⟨(R u71 Z370 71),(R Z5508 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R u93 Z1496 93) u94 94) u125 125),(R u111 Z2481 111),Z3858⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5802 u114 114) u115 115),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,(R u116 (R u100 Z1850 100) 116),(R u120 (R u116 Z2911 116) 120),(R (R Z4450 u96 96) u115 115)⟩,⟨⟨(R u65 Z856 65),Z6218,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u111 (R u71 Z2021 71) 111),Z3337,(R (R Z5182 u84 84) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5198 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,Z6246,Z877,Z877⟩,(R (R Z2053 u36 36) u56 56),Z3355⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5351 u90 90) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z6626,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2266 u12 12) u36 36),Z3641⟩,⟨⟨(R u1 Z398 1),(R (R Z5602 u96 96) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u62 (R u30 Z1515 30) 62),(R u111 Z2489 111),Z3863⟩,⟨⟨(R u78 Z632 78),(R Z5824 u114 114),(R u78 Z632 78),(R u78 Z632 78)⟩,(R u100 Z1855 100),(R u120 (R u116 Z2923 116) 120),(R (R Z4463 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z5237 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z966 u84 84) u115 115),Z6354,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u120 (R u100 Z2075 100) 120),Z3415⟩,⟨⟨(R u78 Z291 78),(R (R Z5380 u90 90) u124 124),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1206 u56 56),Z6888,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u111 Z2323 111),Z3692⟩,⟨⟨(R u78 Z473 78),(R Z5621 u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,(R (R Z1631 u28 28) u64 64),Z2632,(R Z4191 u90 90)⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z6006,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,Z1899,(R u121 Z2962 121),(R Z4616 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5273,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1060 93),Z6430,(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2131,Z3470⟩,⟨⟨(R u71 Z327 71),(R Z5402 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1305 30),Z7158,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R u111 Z2428 111),Z3738⟩,⟨⟨(R u76 Z573 76),(R (R (R Z5645 u96 96) u115 115) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1718,(R Z2770 u125 125),(R Z4283 u90 90)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),Z6086,(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,(R (R Z1949 u46 46) u54 54),(R u121 Z3060 121),(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5317 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1118,Z6518,Z1118,Z1118⟩,Z2209,Z3547⟩,⟨⟨(R u7 Z343 7),(R Z5439 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1387,(R Z7592 u28 28),Z1387,Z1387⟩,(R u111 Z2448 111),Z3806⟩,⟨⟨(R u76 Z589 76),(R Z5766 u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,(R Z1788 u36 36),(R u120 Z2854 120),(R Z4431 u96 96)⟩,⟨⟨(R u1 Z814 1),Z6174,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1984 7),(R u111 Z3257 111),(R (R (R Z5125 u84 84) u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5202 u90 90) u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z6278,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u120 Z2059 120),Z3373⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5366 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z6658,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u100 Z2273 100),Z3647⟩,⟨⟨(R u65 Z427 65),(R Z5608 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,(R Z1574 u29 29),(R u57 Z2509 57),Z3880⟩,⟨⟨(R u78 Z679 78),Z5958,(R u78 Z679 78),(R u78 Z679 78)⟩,(R u100 Z1859 100),(R u57 Z2945 57),Z4553⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5241 u96 96) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z971,Z6370,Z971,Z971⟩,(R u57 Z2089 57),Z3424⟩,⟨⟨(R u7 Z306 7),(R (R Z5385 u90 90) u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6892,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u111 Z2336 111),Z3708⟩,⟨⟨Z493,(R (R Z5626 u96 96) u114 114),Z493,Z493⟩,(R u1 Z1672 1),(R (R Z2740 u54 54) u61 61),Z4215⟩,⟨⟨(R u7 Z713 7),Z6030,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1905,Z3018,Z4659⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5281,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1076,(R Z6454 u28 28),Z1076,Z1076⟩,(R (R Z2159 u46 46) u58 58),Z3489⟩,⟨⟨(R u71 Z331 71),(R (R Z5407 u90 90) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z7418,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u111 Z2432 111),Z3760⟩,⟨⟨(R u76 Z577 76),(R Z5711 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1734 u36 36),(R u126 Z2807 126),(R (R Z4294 u90 90) u115 115)⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z6114,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,Z1957,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5077 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5323 u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),(R Z6542 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u111 Z2226 111),Z3568⟩,⟨⟨(R u71 Z363 71),Z5456,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1393,(R Z7743 u28 28),Z1393,Z1393⟩,(R u111 Z2452 111),Z3825⟩,⟨⟨(R u76 Z593 76),(R (R Z5777 u114 114) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,(R u100 Z1793 100),Z2865,(R Z4440 u96 96)⟩,⟨⟨(R u65 Z843 65),Z6190,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1996 7),Z3319,(R Z5150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5207 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z6310 u28 28),Z917,Z917⟩,(R u100 Z2067 100),Z3382⟩,⟨⟨(R Z268 u14 14),(R (R Z5371 u90 90) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1172 71),Z6713,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u76 Z2281 76),Z3663⟩,⟨⟨Z436,(R (R Z5612 u96 96) u115 115),Z436,Z436⟩,(R u93 Z1592 93),(R u121 Z2550 121),Z3885⟩,⟨⟨(R u78 Z687 78),Z5974,(R u78 Z687 78),(R u78 Z687 78)⟩,(R u116 (R u100 Z1864 100) 116),(R u121 Z2949 121),Z4562⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5246 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z6386,Z1023,Z1023⟩,(R u121 Z2115 121),Z3430⟩,⟨⟨(R u71 Z318 71),(R (R Z5391 u90 90) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1250 57),Z6896,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u126 Z2382 126),Z3719⟩,⟨⟨(R Z517 u12 12),(R (R Z5632 u96 96) u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,(R u65 Z1695 65),Z2748,(R (R Z4264 u90 90) u96 96)⟩,⟨⟨(R u71 Z733 71),Z6050,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1921,(R u57 Z3022 57),Z4719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5293 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1087 30),Z6478,(R u30 Z1087 30),(R u30 Z1087 30)⟩,Z2185,Z3503⟩,⟨⟨(R u7 Z335 7),(R Z5414 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1373,(R Z7524 u28 28),Z1373,Z1373⟩,(R u111 Z2437 111),Z3776⟩,⟨⟨(R u76 Z581 76),Z5728,(R u76 Z581 76),(R u76 Z581 76)⟩,Z1743,Z2825,(R (R Z4306 u90 90) u124 124)⟩,⟨⟨(R u78 (R u76 Z785 76) 78),(R Z6130 u28 28),(R u78 (R u76 Z785 76) 78),(R u78 (R u76 Z785 76) 78)⟩,Z1966,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R (R Z5086 u84 84) u90 90) u124 124)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5342 u90 90) u96 96),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u7 Z1135 7),(R Z6566 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u111 Z2234 111),Z3609⟩,⟨⟨(R u71 Z367 71),(R Z5471 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u93 Z1487 93),(R (R (R Z2475 u46 46) u47 47) u64 64),Z3837⟩,⟨⟨(R u76 Z597 76),(R Z5796 u114 114),(R u76 Z597 76),(R u76 Z597 76)⟩,(R u116 (R u100 Z1847 100) 116),(R u120 Z2907 120),(R (R Z4446 u96 96) u114 114)⟩,⟨⟨(R u65 Z851 65),Z6206,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2016 71),Z3326,(R (R Z5163 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5214,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,Z6330,Z938,Z938⟩,Z2071,Z3388⟩,⟨⟨(R u78 Z287 78),(R Z5375 u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1187,Z6884,Z1187,Z1187⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),Z3675⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z5617 u96 96),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,Z1598,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4139 u84 84) u96 96)⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5990 u28 28),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,Z1879,(R u121 Z2955 121),Z4587⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5266 u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1051 93),(R Z6410 u28 28),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u121 Z2123 121),Z3446⟩,⟨⟨(R u71 Z322 71),(R (R Z5397 u90 90) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1277 121),(R Z6993 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 (R u78 Z2390 78) 126),Z3732⟩,⟨⟨(R u76 Z523 76),(R (R (R Z5638 u96 96) u114 114) u115 115),(R u76 Z523 76),(R u76 Z523 76)⟩,(R u65 Z1703 65),Z2761,(R Z4275 u90 90)⟩,⟨⟨(R u71 Z742 71),Z6070,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1925,(R u57 Z3032 57),(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5308 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,Z6502,Z1105,Z1105⟩,Z2191,Z3519⟩,⟨⟨(R u7 Z339 7),(R Z5434 u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1379,(R Z7588 u28 28),Z1379,Z1379⟩,(R u111 Z2441 111),Z3786⟩,⟨⟨(R u76 Z585 76),Z5757,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1756,(R Z2848 u56 56),Z4327⟩,⟨⟨(R u78 (R u76 Z797 76) 78),Z6146,(R u78 (R u76 Z797 76) 78),(R u78 (R u76 Z797 76) 78)⟩,Z1975,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z5117 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R (R (R Z5346 u90 90) u96 96) u114 114),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u7 Z1143 7),Z6602,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2245,Z3618⟩,⟨⟨Z386,(R Z5598 u96 96),Z386,Z386⟩,(R (R (R u93 Z1497 93) u94 94) u125 125),(R u111 Z2482 111),Z3859⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z5803 u114 114),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,(R u100 Z1851 100),(R u120 Z2914 120),(R (R Z4451 u96 96) u115 115)⟩,⟨⟨Z859,Z6230,Z859,Z859⟩,(R u71 Z2022 71),Z3341,(R (R Z5188 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5199 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z879,(R Z6254 u28 28),Z879,Z879⟩,(R (R Z2055 u36 36) u56 56),Z3357⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5363 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z6634,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2269,Z3642⟩,⟨⟨(R u1 Z404 1),(R Z5604 u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u62 (R u30 Z1518 30) 62),Z2498,Z3866⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R (R Z5841 u114 114) u124 124),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,(R u116 (R u100 Z1856 100) 116),(R (R u120 Z2928 120) u128 128),(R Z4467 u96 96)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5238 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z967 u84 84) u115 115),Z6358,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u120 Z2076 120),Z3417⟩,⟨⟨(R u78 Z293 78),(R Z5381 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1207 u56 56),Z6889,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2330,Z3694⟩,⟨⟨(R u78 (R u76 Z477 76) 78),(R (R Z5623 u96 96) u124 124),(R u78 (R u76 Z477 76) 78),(R u78 (R u76 Z477 76) 78)⟩,Z1659,(R Z2635 u52 52),(R Z4203 u96 96)⟩,⟨⟨Z705,Z6010,Z705,Z705⟩,Z1900,(R u121 Z2963 121),(R Z4627 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5275 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1064 93),Z6434,(R u93 Z1064 93),(R u93 Z1064 93)⟩,Z2138,Z3471⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5403 u90 90) u114 114) u115 115),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z7217 u28 28),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u111 Z2429 111),Z3739⟩,⟨⟨(R u76 Z574 76),(R (R Z5646 u96 96) u115 115),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1720,(R Z2771 u125 125),(R Z4286 u90 90)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),Z6098,(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,Z1951,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5318 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1121,Z6530,Z1121,Z1121⟩,(R Z2212 u47 47),Z3550⟩,⟨⟨(R u7 Z344 7),(R (R Z5441 u96 96) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1389,(R Z7593 u28 28),Z1389,Z1389⟩,(R u111 Z2449 111),Z3808⟩,⟨⟨(R u76 Z590 76),(R Z5768 u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,(R Z1789 u36 36),(R u120 Z2855 120),(R Z4434 u96 96)⟩,⟨⟨(R u1 Z817 1),Z6178,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1987 7),(R (R Z3259 u125 125) u128 128),(R Z5138 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5203 u90 90) u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z6294,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R u100 Z2061 100),Z3375⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5367 u90 90) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z6670,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u76 Z2275 76),Z3649⟩,⟨⟨(R u65 Z428 65),(R Z5609 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1578,(R u57 Z2512 57),Z3881⟩,⟨⟨(R u78 Z680 78),Z5962,(R u78 Z680 78),(R u78 Z680 78)⟩,(R u116 (R u100 Z1860 100) 116),(R u57 Z2946 57),Z4554⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5242 u96 96) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z973,Z6374,Z973,Z973⟩,(R u57 Z2095 57),Z3425⟩,⟨⟨(R u7 Z315 7),(R Z5386 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z6893,Z1235,Z1235⟩,(R Z2346 u125 125),Z3710⟩,⟨⟨Z512,(R Z5628 u96 96),Z512,Z512⟩,(R u65 Z1689 65),(R (R Z2741 u54 54) u61 61),Z4223⟩,⟨⟨(R u7 Z716 7),Z6034,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1914,(R u57 Z3019 57),(R Z4666 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5283 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,Z6462,Z1077,Z1077⟩,(R (R Z2161 u46 46) u58 58),Z3498⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1369,(R Z7491 u28 28),Z1369,Z1369⟩,(R u111 Z2433 111),Z3762⟩,⟨⟨(R u76 Z578 76),(R Z5715 u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,(R Z1736 u36 36),(R u126 (R u120 Z2812 120) 126),(R (R Z4295 u90 90) u115 115)⟩,⟨⟨(R (R Z780 u12 12) u14 14),Z6118,(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,Z1959,(R u126 Z3204 126),(R (R Z5078 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5325 u90 90) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1128 u94 94),(R Z6546 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u111 Z2228 111),Z3569⟩,⟨⟨(R u71 Z364 71),Z5457,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R Z7747 u28 28),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,(R u111 Z2453 111),Z3830⟩,⟨⟨(R u76 Z594 76),(R Z5791 u115 115),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u100 Z1796 100),Z2866,(R Z4441 u96 96)⟩,⟨⟨(R u65 Z845 65),(R Z6194 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2007 71),Z3321,(R (R Z5155 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5209 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z6314,Z924,Z924⟩,(R u120 (R u100 Z2068 100) 120),Z3384⟩,⟨⟨(R Z269 u14 14),(R Z5372 u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1174 71),(R Z6796 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u100 (R u76 Z2283 76) 100),Z3665⟩,⟨⟨Z440,(R Z5613 u96 96),Z440,Z440⟩,(R u93 Z1594 93),(R u121 Z2551 121),(R Z3903 u84 84)⟩,⟨⟨(R u78 Z689 78),Z5978,(R u78 Z689 78),(R u78 Z689 78)⟩,(R u100 Z1866 100),(R u121 Z2951 121),(R Z4572 u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5258,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1044 u29 29),Z6398,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u121 Z2117 121),Z3441⟩,⟨⟨(R u71 Z319 71),(R Z5393 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1251 57),Z6897,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u126 (R u78 Z2384 78) 126),Z3725⟩,⟨⟨(R Z518 u12 12),(R Z5634 u96 96),(R Z518 u12 12),(R Z518 u12 12)⟩,(R u65 Z1698 65),Z2749,(R Z4269 u90 90)⟩,⟨⟨(R u71 Z736 71),Z6054,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1922,(R u57 Z3029 57),(R (R Z5057 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5296 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1088,Z6490,Z1088,Z1088⟩,Z2187,Z3505⟩,⟨⟨(R u7 Z336 7),(R (R Z5417 u90 90) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1375,(R Z7530 u28 28),Z1375,Z1375⟩,(R u111 Z2438 111),Z3778⟩,⟨⟨(R u76 Z582 76),Z5754,(R u76 Z582 76),(R u76 Z582 76)⟩,(R u100 Z1749 100),Z2836,(R (R Z4307 u90 90) u124 124)⟩,⟨⟨(R u78 Z788 78),Z6134,(R u78 Z788 78),(R u78 Z788 78)⟩,Z1969,Z3211,(R (R Z5087 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z5343 u90 90) u96 96),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1137 7),Z6578,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2239,Z3611⟩,⟨⟨(R u71 Z368 71),(R Z5479 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u93 Z1490 93),(R (R (R Z2477 u46 46) u47 47) u64 64),Z3840⟩,⟨⟨(R u76 Z598 76),(R Z5800 u124 124),(R u76 Z598 76),(R u76 Z598 76)⟩,(R u100 Z1848 100),(R u120 Z2908 120),(R (R Z4447 u96 96) u114 114)⟩,⟨⟨(R u65 Z853 65),Z6210,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u111 (R u71 Z2018 71) 111),Z3327,(R (R Z5176 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5216 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,Z6334,Z940,Z940⟩,(R u120 Z2072 120),Z3390⟩,⟨⟨(R u78 Z288 78),(R (R Z5376 u90 90) u114 114),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1193,Z6885,Z1193,Z1193⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),Z3689⟩,⟨⟨(R Z464 u12 12),(R Z5618 u96 96),(R Z464 u12 12),(R Z464 u12 12)⟩,(R Z1604 u96 96),(R (R Z2584 u52 52) u58 58),(R (R Z4172 u84 84) u115 115)⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5994,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,Z1893,(R u121 Z2956 121),Z4594⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5267,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1054 93),Z6418,(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u121 Z2125 121),Z3447⟩,⟨⟨(R u71 Z324 71),(R (R Z5398 u90 90) u115 115),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z6995 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u126 Z2391 126),Z3733⟩,⟨⟨(R u76 Z525 76),(R (R Z5639 u96 96) u114 114),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u65 Z1704 65),(R Z2766 u125 125),(R Z4278 u90 90)⟩,⟨⟨(R u71 Z745 71),Z6074,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1928,(R u57 Z3033 57),(R Z5065 u84 84)⟩⟩,⟨⟨⟨Z87,Z5309,Z87,Z87⟩,⟨Z1108,Z6506,Z1108,Z1108⟩,Z2197,Z3521⟩,⟨⟨(R u7 Z340 7),(R Z5435 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R Z7589 u28 28),Z1381,Z1381⟩,(R u111 Z2443 111),Z3789⟩,⟨⟨(R u76 Z586 76),(R Z5759 u124 124),(R u76 Z586 76),(R u76 Z586 76)⟩,(R Z1763 u114 114),(R Z2850 u56 56),Z4334⟩,⟨⟨(R u78 Z799 78),Z6150,(R u78 Z799 78),(R u78 Z799 78)⟩,Z1976,(R u111 Z3254 111),(R (R Z5118 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R (R Z5347 u90 90) u96 96) u115 115),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u7 Z1145 7),Z6606,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2248,Z3633⟩,⟨⟨Z387,(R Z5599 u96 96),Z387,Z387⟩,(R (R (R u93 Z1498 93) u94 94) u125 125),(R u111 Z2484 111),Z3860⟩,⟨⟨(R Z625 u29 29),(R (R Z5805 u114 114) u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,(R u116 (R u100 Z1852 100) 116),(R u120 (R u116 Z2916 116) 120),(R Z4455 u96 96)⟩,⟨⟨Z864,Z6234,Z864,Z864⟩,(R u111 (R u71 Z2023 71) 111),Z3351,(R Z5193 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24743 ok24743)
