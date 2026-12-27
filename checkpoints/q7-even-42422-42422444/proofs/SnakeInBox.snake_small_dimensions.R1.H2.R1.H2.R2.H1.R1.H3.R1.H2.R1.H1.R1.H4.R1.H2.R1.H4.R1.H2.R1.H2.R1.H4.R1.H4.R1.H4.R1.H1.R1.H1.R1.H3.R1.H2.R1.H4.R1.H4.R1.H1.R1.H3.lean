import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s23263 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9060679752) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 1035927977907241014) (lf 12013854883) (lf 12013854883)) (node (lf 15503843527) (lf 7674737328758622568468) (lf 15503843527) (lf 15503843527)) (lf 17114783927)) (node (node (lf 221195) (lf 9371756723147742019612) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 139646433427528) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632502292496) (lf 999906876395864132) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3326231)) (node (node (lf 14027071633) (lf 864785691555921964) (lf 14027071633) (lf 14027071633)) (node (lf 12282388627) (lf 1144039658134372452) (lf 12282388627) (lf 12282388627)) (lf 1859683) (lf 3440987)) (node (node (lf 1279039888305635348) (lf 981883680853688372) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11732696719070564040734) (lf 828753600028393480) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 876621) (lf 94567060275244))) (node (node (node (lf 1597573) (lf 8053686283) (lf 1597573) (lf 1597573)) (node (lf 15369281669) (lf 1053947873035124800) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 936836690403262496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 69826438225983)) (node (node (lf 702640716170477700) (lf 1026906483658915868) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3288719399) (lf 139646433230924) (lf 3288719399) (lf 3288719399)) (lf 1728663) (lf 3309863)) (node (node (lf 46732801122323) (lf 94564443062316) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578646) (lf 134699302060040) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8634112179769926238370) (lf 3309929)) (node (node (lf 8117414157133615890572) (lf 98964100350004) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9371810785588483047582) (lf 882780300735184904) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040943823) (lf 98965106786356))) (node (node (node (lf 4630585349) (lf 125353654517856) (lf 4630585349) (lf 4630585349)) (node (lf 15503646887) (lf 1026926276210622528) (lf 15503646887) (lf 15503646887)) (node (lf 5167996941) (lf 7674737338654227218470) (lf 5167996941) (lf 5167996941)) (lf 3187075)) (node (node (lf 1302673) (lf 981870488727535644) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 139646433230932) (lf 12819226791) (lf 12819226791)) (lf 1558297154224275530) (lf 3424567)) (node (node (lf 12282159251) (lf 1026915279752134700) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 134702523793446) (lf 12953526455) (lf 12953526455)) (lf 131407143526567) (lf 3408249)) (node (node (lf 10671579287) (lf 100061195862070) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 7231790286609372577804) (lf 4765294659) (lf 4765294659)) (lf 15973613744) (lf 100060658843655))) (node (node (node (lf 188423) (lf 128652189565034) (lf 188423) (lf 188423)) (node (lf 101166882275464) (lf 128649974677576) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027448523) (lf 936857586492899398) (lf 14027448523) (lf 14027448523)) (lf 3326217)) (node (node (lf 3288473613) (lf 8043591158634331406380) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 9371972930014716657754) (lf 12953460909) (lf 12953460909)) (lf 14832844956) (lf 3342663)) (node (node (lf 1269787) (lf 9371765743541136310324) (lf 1269787) (lf 1269787)) (node (lf 1581245) (lf 134703462809670) (lf 1581245) (lf 1581245)) (lf 1621353597059760200) (lf 9060286475)) (node (node (lf 10625756967207516225552) (lf 1053942375477051446) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55530505183301) (lf 7305676342096147333132) (lf 55530505183301) (lf 55530505183301)) (lf 2023603) (lf 1026926274868150283)))) (node (node (node (node (lf 548869) (lf 9328820300) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1144014369366933558) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 7305766419586253045782) (lf 40136939708425) (lf 40136939708425)) (lf 206716307161192)) (node (node (lf 1269899) (lf 819740900531290140) (lf 1269899) (lf 1269899)) (node (lf 3020201997) (lf 126450682986572) (lf 3020201997) (lf 3020201997)) (node (lf 6107603027) (lf 1071971067906293840) (lf 6107603027) (lf 6107603027)) (lf 3375389)) (node (node (lf 1543675923) (lf 8633941012189639344172) (lf 1543675923) (lf 1543675923)) (node (lf 169328347856932) (lf 1103463281693196296) (lf 169328347856932) (lf 169328347856932)) (lf 7181459523) (lf 3244383)) (node (node (lf 88521223397525) (lf 1053941275965358132) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114341567) (lf 855785093397463048) (lf 17114341567) (lf 17114341567)) (lf 630829) (lf 94563637493771))) (node (node (node (lf 1597575) (lf 125351037141003) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 1026926274868314176) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314800843) (lf 828755801064947750) (lf 129207314800843) (lf 129207314800843)) (lf 1720444884026638398)) (node (node (lf 253969) (lf 85767544733724) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 1144039658134208588) (lf 4228243499) (lf 4228243499)) (lf 2023623) (lf 3244331)) (node (node (lf 10537312389) (lf 94566053675052) (lf 10537312389) (lf 10537312389)) (node (lf 135802505339063) (lf 134699570495500) (lf 135802505339063) (lf 135802505339063)) (lf 13134550210374361710628) (lf 3539307)) (node (node (lf 4228128799) (lf 9371972909123995729972) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028256) (lf 8781541966586139164680) (lf 175926223028256) (lf 175926223028256)) (lf 16040911023) (lf 1026919677798285319))) (node (node (node (lf 2483200005) (lf 1035953265466703883) (lf 2483200005) (lf 2483200005)) (node (lf 12416508069) (lf 1053947873974894656) (lf 12416508069) (lf 12416508069)) (node (lf 12248998395249496195084) (lf 7305766433879904206896) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3260675)) (node (node (lf 1433739) (lf 8486529180390187106332) (lf 1433739) (lf 1433739)) (node (lf 35737416622125) (lf 1144039658134208596) (lf 35737416622125) (lf 35737416622125)) (lf 122610379350171) (lf 3350935)) (node (node (lf 10805764233) (lf 1026915281094344748) (lf 10805764233) (lf 10805764233)) (node (lf 1515701) (lf 134702926594110) (lf 1515701) (lf 1515701)) (lf 131407143297191) (lf 3506553)) (node (node (lf 14966579351) (lf 100063611781174) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8191020978444014092300) (lf 13624713411) (lf 13624713411)) (lf 974931) (lf 981884780365135883))) (node (node (node (lf 1237127) (lf 774704902646890524) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 1035947767908483144) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 111063023288394) (lf 13893198023) (lf 13893198023)) (lf 3326221)) (node (node (lf 5435957257) (lf 8633886968994110799916) (lf 5435957257) (lf 5435957257)) (node (lf 1450129) (lf 1035953265466703968) (lf 1450129) (lf 1450129)) (lf 69825498701855) (lf 3178833)) (node (node (lf 10671595675) (lf 8043645206227906461748) (lf 10671595675) (lf 10671595675)) (node (lf 12953559221) (lf 5460866824533992112136) (lf 12953559221) (lf 12953559221)) (lf 61030076604459) (lf 864776894657298443)) (node (node (lf 10805813393) (lf 8412697182392592056374) (lf 10805813393) (lf 10805813393)) (node (lf 15302435010) (lf 909828289194442764) (lf 15302435010) (lf 15302435010)) (lf 1108019663920054450) (lf 1144019866924613643)))) (node (node (node (node (lf 286739) (lf 6443073547) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 1026926274868215872) (lf 15369281699) (lf 15369281699)) (node (lf 57729796874309) (lf 828753601236353050) (lf 57729796874309) (lf 57729796874309)) (lf 2105589)) (node (node (lf 80999653353768227677749252) (lf 819740902141902876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390243469) (lf 1026940568519524428) (lf 97318390243469) (lf 97318390243469)) (lf 14698569923) (lf 3522845)) (node (node (lf 12013707411) (lf 94563637723180) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759972) (lf 1103473177297993736) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 15772459235) (lf 3408225)) (node (node (lf 121506572230805) (lf 1053941275965423668) (lf 121506572230805) (lf 121506572230805)) (node (lf 140200686117023) (lf 101164197412872) (lf 140200686117023) (lf 140200686117023)) (lf 69826438291535) (lf 1026915282369413164))) (node (node (node (lf 1335443) (lf 139646433132551) (lf 1335443) (lf 1335443)) (node (lf 10846928735012479320070) (lf 1144019866924777536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1053962173398212746) (lf 882806693175001126) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 140203773386943)) (node (node (lf 647179) (lf 1035913683047907356) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 128650914381900) (lf 7449600047) (lf 7449600047)) (lf 14967005335) (lf 3244337)) (node (node (lf 810733704834072708) (lf 1026915279752036396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968320663) (lf 134700241584150) (lf 135801968320663) (lf 135801968320663)) (lf 1099004218327990436) (lf 3309935)) (node (node (lf 6375596059) (lf 1053941276905127988) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 5682263784414951669772) (lf 106115691389105) (lf 106115691389105)) (lf 140203773485231) (lf 1053941277911760948))) (node (node (node (lf 13221568645) (lf 125353654681700) (lf 13221568645) (lf 13221568645)) (node (lf 12416589989) (lf 6443073608) (lf 12416589989) (lf 12416589989)) (node (lf 6376005711) (lf 882809992917844030) (lf 6376005711) (lf 6376005711)) (lf 3514795)) (node (node (lf 1695879) (lf 8634112140179386712092) (lf 1695879) (lf 1695879)) (node (lf 1369129474381430800) (lf 128650914381908) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 122610245066907) (lf 3506497)) (node (node (lf 12416458901) (lf 1053936878858616876) (lf 12416458901) (lf 12416458901)) (node (lf 12819259547) (lf 134705074077790) (lf 12819259547) (lf 12819259547)) (lf 1071983720075411622) (lf 3416479)) (node (node (lf 35736342749213) (lf 100062001201206) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161600707) (lf 6272586616372495335436) (lf 14161600707) (lf 14161600707)) (lf 679987) (lf 100064887242806))) (node (node (node (lf 1188959098322862084) (lf 8486276978811053899804) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 129204227498147) (lf 1053967664244621384) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040714439) (lf 7674737351848366751806) (lf 16040714439) (lf 16040714439)) (lf 3260687)) (node (node (lf 9731940489) (lf 819749695282135084) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 1144040757645852768) (lf 3557187619) (lf 3557187619)) (lf 14967070879) (lf 3342673)) (node (node (lf 14698143899) (lf 8633941016587685855284) (lf 14698143899) (lf 14698143899)) (node (lf 12685058205) (lf 7305577260705321746440) (lf 12685058205) (lf 12685058205)) (lf 131407411765419) (lf 1026906483658555399)) (node (node (lf 864779649745649808) (lf 1026920777310273590) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125357547602052) (lf 7674737324360576057356) (lf 125357547602052) (lf 125357547602052)) (lf 8523817079) (lf 119855827861576)))) (node (node (node (node (lf 1106053) (lf 126450682920971) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 981890277923455040) (lf 11611185285) (lf 11611185285)) (node (lf 12101532530700077023300) (lf 882806692772347936) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 2007229)) (node (node (lf 95117487743109) (lf 8412580074508629049372) (lf 95117487743109) (lf 95117487743109)) (node (lf 846771849111306380) (lf 125351037239372) (lf 846771849111306380) (lf 846771849111306380)) (lf 1531270608053633044) (lf 3326241)) (node (node (lf 12013756563) (lf 94566053642284) (lf 12013756563) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 1103489669972656136) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 15504007363) (lf 3228003)) (node (node (lf 8117288054694580748428) (lf 981883682867068980) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 17114325167) (lf 8191210127429340741640) (lf 17114325167) (lf 17114325167)) (lf 13503584176538449985582) (lf 94566053412875))) (node (node (node (lf 1089541) (lf 1053962166686400523) (lf 1089541) (lf 1089541)) (node (lf 12282290339) (lf 1035933474257371200) (lf 12282290339) (lf 12282290339)) (node (lf 5436448843) (lf 999900283486847014) (lf 5436448843) (lf 5436448843)) (lf 1153061708313116862)) (node (node (lf 647215) (lf 1053928081825890332) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1053962166686400596) (lf 16040468655) (lf 16040468655)) (lf 16577716375) (lf 3424565)) (node (node (lf 1237139) (lf 8412697176895033917484) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 1103489671583268896) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 61029942616103) (lf 3391859)) (node (node (lf 10805829787) (lf 8043645207327418089526) (lf 10805829787) (lf 10805829787)) (node (lf 9445602264933595545760) (lf 6272559594774731063308) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040730801) (lf 1144013269854748683))) (node (node (node (lf 11074183301) (lf 126451891093515) (lf 11074183301) (lf 11074183301)) (node (lf 828759099600830600) (lf 8053686344) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 7449731147) (lf 936856486981271620) (lf 7449731147) (lf 7449731147)) (lf 3211529)) (node (node (lf 7600842271574581133446) (lf 9371999917527620468764) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460909) (lf 119854821277786) (lf 12953460909) (lf 12953460909)) (lf 999920078253801626) (lf 3211591)) (node (node (lf 1319049) (lf 8043600170231632674868) (lf 1319049) (lf 1319049)) (node (lf 104466222563482) (lf 1103496271069052996) (lf 104466222563482) (lf 104466222563482)) (lf 57731273498697) (lf 3441023)) (node (node (lf 53330676293661) (lf 100063611813942) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 7305658327697637818380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2007251) (lf 105558753935371))) (node (node (node (lf 1122437) (lf 810733699934355484) (lf 1122437) (lf 1122437)) (node (lf 8633859947400709554314) (lf 126451891093576) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750395977) (lf 999903577860980798) (lf 53331750395977) (lf 53331750395977)) (lf 3211543)) (node (node (lf 10805715081) (lf 8633895976193365557292) (lf 10805715081) (lf 10805715081)) (node (lf 12148170915) (lf 1035953266674679908) (lf 12148170915) (lf 12148170915)) (lf 53332689952801) (lf 3490133)) (node (node (lf 18143888236565) (lf 1035926877187407924) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956079) (lf 675614717875765256) (lf 69823350956079) (lf 69823350956079)) (lf 130857655943338) (lf 85771236081692)) (node (node (lf 2886000675) (lf 8634103147273783115830) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106405347334) (lf 1071933684510949388) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 8523800631) (lf 125351037042699))))) (node (node (node (node (node (lf 90117) (lf 9329115208) (lf 90117) (lf 90117)) (node (lf 15235080355) (lf 9371981917422762115126) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177349128326) (lf 891794097059708948) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023655)) (node (node (lf 352267) (lf 819740898920677404) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 119852807913548) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 936857581124190278) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3195163)) (node (node (lf 14027202705) (lf 864785692092792876) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 1053968764695822438) (lf 1466531) (lf 1466531)) (lf 6913040483) (lf 3473755)) (node (node (lf 1279039888305635340) (lf 98962489573428) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12953575607) (lf 7305658325498614562824) (lf 12953575607) (lf 12953575607)) (lf 876589) (lf 94567060308012))) (node (node (node (lf 1138823) (lf 139646433067019) (lf 1138823) (lf 1138823)) (node (lf 99517413499013) (lf 105561169952832) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 999887085186564128) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 1720444884563640414)) (node (node (lf 774698310208405636) (lf 1035913683047874588) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228259887) (lf 1035953265466703948) (lf 4228259887) (lf 4228259887)) (lf 1827015) (lf 3326247)) (node (node (lf 46732801187861) (lf 1026915279751970860) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512780695877238806) (lf 1103463281961631756) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1876069) (lf 3391851)) (node (node (lf 1302559) (lf 8486529193584326639668) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 7674737322161552801800) (lf 1581121) (lf 1581121)) (lf 16040943791) (lf 98961147199499))) (node (node (node (lf 1409392645) (lf 128649974775819) (lf 1409392645) (lf 1409392645)) (node (lf 127005875364007) (lf 9371972915721065496640) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 7305703380186586021930) (lf 44535388872717) (lf 44535388872717)) (lf 3195139)) (node (node (lf 1433745) (lf 1026906483659112476) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 1035953265466703956) (lf 16040452263) (lf 16040452263)) (lf 1558297154224275482) (lf 3522871)) (node (node (lf 12282224791) (lf 1053936877919010860) (lf 12282224791) (lf 12282224791)) (node (lf 12953526455) (lf 1103489671985922086) (lf 12953526455) (lf 12953526455)) (lf 127008828350631) (lf 3424633)) (node (node (lf 12819095707) (lf 981884780365283382) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 7305577262904345001996) (lf 5033730115) (lf 5033730115)) (lf 140753461969072) (lf 100060658843659))) (node (node (node (lf 319495) (lf 1144042956669141003) (lf 319495) (lf 319495)) (node (lf 101166882259080) (lf 8053751880) (lf 101166882259080) (lf 101166882259080)) (node (lf 14027448519) (lf 108864000032838) (lf 14027448519) (lf 14027448519)) (lf 3178765)) (node (node (lf 5435957261) (lf 810742497369554988) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 1035947769116541018) (lf 11879686289) (lf 11879686289)) (lf 1826911) (lf 3457353)) (node (node (lf 10404098780955983101962) (lf 864790089333997620) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1548469) (lf 134704133898320) (lf 1548469) (lf 1548469)) (lf 1925227) (lf 9060319243)) (node (node (lf 10805829789) (lf 100063611879478) (lf 10805829789) (lf 10805829789)) (node (lf 55531042054213) (lf 765688909446594572) (lf 55531042054213) (lf 55531042054213)) (lf 1859795) (lf 1053947873035026443)))) (node (node (node (node (lf 155659) (lf 119852807847943) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 105558217130048) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 7674737329858134196246) (lf 57729796874311) (lf 57729796874311)) (lf 206716307161192)) (node (node (lf 1400971) (lf 8412535038512355262492) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 128649974677580) (lf 97318390292645) (lf 97318390292645)) (lf 1794259) (lf 3391773)) (node (node (lf 1812111379) (lf 864785694508711980) (lf 1812111379) (lf 1812111379)) (node (lf 169328347856916) (lf 1103464381204840456) (lf 169328347856916) (lf 169328347856916)) (lf 7181459491) (lf 3277151)) (node (node (lf 88521223397517) (lf 98964100186164) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372703) (lf 882806691161735176) (lf 106115691372703) (lf 106115691372703)) (lf 1957999) (lf 981879282806915083))) (node (node (node (lf 1204363) (lf 126450682986507) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1035933474257272896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129207314768067) (lf 828759099599880230) (lf 129207314768067) (lf 129207314768067)) (lf 141304358887615)) (node (node (lf 385041) (lf 981870486714155036) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 1053968763756265548) (lf 7449468971) (lf 7449468971)) (lf 1630359) (lf 3309867)) (node (node (lf 12147990677) (lf 1144008871808434220) (lf 12147990677) (lf 12147990677)) (node (lf 101717107859607) (lf 1103489670777962516) (lf 101717107859607) (lf 101717107859607)) (lf 125909316706469) (lf 3162479)) (node (node (lf 6375612447) (lf 8634112153373526245428) (lf 6375612447) (lf 6375612447)) (node (lf 1441187619047604256) (lf 936823496263729160) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 17114718415) (lf 1026919677798285323))) (node (node (node (lf 4630683653) (lf 1053967664244621323) (lf 4630683653) (lf 4630683653)) (node (lf 12416589991) (lf 9371999937318829768768) (lf 12416589991) (lf 12416589991)) (node (lf 1695823) (lf 8191210149419573297200) (lf 1695823) (lf 1695823)) (lf 3318163)) (node (node (lf 1695883) (lf 8634103132980131954716) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 1053968763756265556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 121510733439179) (lf 3375425)) (node (node (lf 1319063) (lf 9371972904725949218860) (lf 1319063) (lf 1319063)) (node (lf 1581241) (lf 134703329247300) (lf 1581241) (lf 1581241)) (lf 135805189808295) (lf 3539321)) (node (node (lf 14966841503) (lf 1144014369366540342) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 666609717644263436) (lf 14161584323) (lf 14161584323)) (lf 974899) (lf 100062001020939))) (node (node (node (lf 1368199) (lf 774704902915325980) (lf 1368199) (lf 1368199)) (node (lf 10994736874783047434250) (lf 125351037239368) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14966972619) (lf 114361558171728) (lf 14966972619) (lf 14966972619)) (lf 3162383)) (node (node (lf 3288604689) (lf 810742498980167724) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 1053967664244621408) (lf 12953460881) (lf 12953460881)) (lf 12913153249393756454942) (lf 3211601)) (node (node (lf 10537361555) (lf 864790090944610356) (lf 10537361555) (lf 10537361555)) (node (lf 12953559213) (lf 828739306377019400) (lf 12953559213) (lf 12953559213)) (lf 13355938164155175485482) (lf 85770967253020)) (node (node (lf 12953329821) (lf 8634058111277509328950) (lf 12953329821) (lf 12953329821)) (node (lf 13222035588) (lf 936849886958714892) (lf 13222035588) (lf 13222035588)) (lf 2007269) (lf 5637734407)))) (node (node (node (node (lf 548883) (lf 125351037075463) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 1053947873035092032) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 101165405372442) (lf 44535120437257) (lf 44535120437257)) (lf 2105565)) (node (node (lf 81000833945388945089052676) (lf 864776895194464284) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 846773498580123812) (lf 1053962166686400588) (lf 846773498580123812) (lf 846773498580123812)) (lf 14698569875) (lf 3178785)) (node (node (lf 14161191059) (lf 94564443029548) (lf 14161191059) (lf 14161191059)) (node (lf 9002857885867424759956) (lf 1103475376321282056) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15369789635) (lf 3440993)) (node (node (lf 103914386186381) (lf 1144013269855010868) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819292335) (lf 1071957875511640072) (lf 12819292335) (lf 12819292335)) (lf 69826438291503) (lf 1035922479140667403))) (node (node (node (lf 1597587) (lf 139646433132555) (lf 1597587) (lf 1597587)) (node (lf 10847144907794593103878) (lf 8412697187890150195264) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1053962173196812426) (lf 891813892429758502) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1153061708850118878)) (node (node (lf 385031) (lf 1053928081825824796) (lf 385031) (lf 385031)) (node (lf 11879702699) (lf 1144042956669141068) (lf 11879702699) (lf 11879702699)) (lf 14161600663) (lf 3309873)) (node (node (lf 10256632915856606773254) (lf 1035922479140995116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 7010591510958326464662) (lf 1103475377529241626) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 134155788124324) (lf 3342703)) (node (node (lf 4228112407) (lf 9371999930721760002100) (lf 4228112407) (lf 4228112407)) (node (lf 141300197744825) (lf 5903624713299868942348) (lf 141300197744825) (lf 141300197744825)) (lf 9372022478413690945710) (lf 1053941278180196404))) (node (node (node (lf 10000375941) (lf 1144039658134208519) (lf 10000375941) (lf 10000375941)) (node (lf 11879620745) (lf 125351037075528) (lf 11879620745) (lf 11879620745)) (node (lf 7449747535) (lf 891817192172601406) (lf 7449747535) (lf 7449747535)) (lf 3547567)) (node (node (lf 1433759) (lf 1035913684256079900) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 1144042956669141076) (lf 11879702701) (lf 11879702701)) (lf 122610245001371) (lf 3522881)) (node (node (lf 1319061) (lf 9371999926323713490988) (lf 1319061) (lf 1319061)) (node (lf 12819194011) (lf 16443179112) (lf 12819194011) (lf 12819194011)) (lf 1108012517094375590) (lf 3359103)) (node (node (lf 53328528793629) (lf 1026920777310109750) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235342531) (lf 693631315408535564) (lf 15235342531) (lf 15235342531)) (lf 1666396739890462770) (lf 1144014369366392843))) (node (node (node (lf 9740205138888510980100) (lf 8633850931400998748188) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 125352379449416) (lf 15772000427) (lf 15772000427)) (node (lf 16040845519) (lf 8191246185913173721150) (lf 16040845519) (lf 16040845519)) (lf 3293455)) (node (node (lf 10805715085) (lf 819749695819005996) (lf 10805715085) (lf 10805715085)) (node (lf 3557187603) (lf 128650914381920) (lf 3557187603) (lf 3557187603)) (lf 17114587343) (lf 3375445)) (node (node (lf 14698111123) (lf 864790092555223092) (lf 14698111123) (lf 14698111123)) (node (lf 12684992669) (lf 7674512142180183867400) (lf 12684992669) (lf 12684992669)) (lf 129207851638955) (lf 1026906483658555403)) (node (node (lf 1335331) (lf 1035927976699232310) (lf 1335331) (lf 1335331)) (node (lf 15302434948) (lf 891789699013197836) (lf 15302434948) (lf 15302434948)) (lf 8121147495) (lf 9060483144)))) (node (node (node (node (lf 1138821) (lf 126453166161996) (lf 1138821) (lf 1138821)) (node (lf 15369347237) (lf 105559559340096) (lf 15369347237) (lf 15369347237)) (node (lf 12101532530700077006856) (lf 891813892027105312) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 1810621)) (node (node (lf 95118293082253) (lf 8633941003393546321948) (lf 95118293082253) (lf 95118293082253)) (node (lf 846773498580074636) (lf 126450683084876) (lf 846773498580074636) (lf 846773498580074636)) (lf 186922681532436) (lf 3162407)) (node (node (lf 14161240211) (lf 1144008871808401452) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1103490769484300296) (lf 1499191) (lf 1499191)) (lf 15504007331) (lf 3391845)) (node (node (lf 8117414157133615939732) (lf 9371927873127721943092) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 17114325151) (lf 855758702970912776) (lf 17114325151) (lf 17114325151)) (lf 13503584176538181550126) (lf 94567329103916))) (node (node (node (lf 872488965) (lf 119854821228555) (lf 872488965) (lf 872488965)) (node (lf 15503515811) (lf 105561170116672) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 101166210678822) (lf 44535388921869) (lf 44535388921869)) (lf 2105599)) (node (node (lf 81605370723245044590002182) (lf 981870487116922908) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 125351037239380) (lf 11745452199) (lf 11745452199)) (lf 1108007568218308758) (lf 3506485)) (node (node (lf 12282224791) (lf 8634058105779951190060) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 134700912672800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 57731273252903) (lf 3424627)) (node (node (lf 10805829783) (lf 864791190456238134) (lf 10805829783) (lf 10805829783)) (node (lf 9445602264933595480224) (lf 6493920523659648335884) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 17248690353) (lf 1144013270727770164))) (node (node (node (lf 13221666949) (lf 126453166309478) (lf 13221666949) (lf 13221666949)) (node (lf 101166882275492) (lf 139646433067080) (lf 101166882275492) (lf 101166882275492)) (node (lf 6375989319) (lf 999906881764573252) (lf 6375989319) (lf 6375989319)) (lf 3227913)) (node (node (lf 1187857) (lf 1144000075715772444) (lf 1187857) (lf 1187857)) (node (lf 11879686289) (lf 8486529214475047567450) (lf 11879686289) (lf 11879686289)) (lf 990912328639266970) (lf 3227975)) (node (node (lf 1515681) (lf 8412535051706494795828) (lf 1515681) (lf 1515681)) (node (lf 104466222497946) (lf 1103503967650562116) (lf 104466222497946) (lf 104466222497946)) (lf 66527500755017) (lf 3473791)) (node (node (lf 53330676293649) (lf 1144014369366573110) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 7453232280287582666764) (lf 1613893) (lf 1613893)) (lf 2007219) (lf 105562445086784))) (node (node (node (lf 1187977) (lf 8043591149838238384156) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 1144040757645852744) (lf 1417261) (lf 1417261)) (node (lf 53331750363153) (lf 7674737355146901635140) (lf 53331750363153) (lf 53331750363153)) (lf 3227927)) (node (node (lf 11879456905) (lf 819749698234925100) (lf 11879456905) (lf 11879456905)) (node (lf 12148170899) (lf 9371981942711529554020) (lf 12148170899) (lf 12148170899)) (lf 193520556818512) (lf 3539285)) (node (node (lf 18143888236557) (lf 1053941275965325364) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823350956063) (lf 7305604282303086018568) (lf 69823350956063) (lf 69823350956063)) (lf 129207784521898) (lf 810742494416699403)) (node (node (lf 11208532131) (lf 1026920778652483638) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 828753600833699860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7986798647) (lf 125353654517832))))) (node (node (node (node (node (lf 155653) (lf 139647037456456) (lf 155653) (lf 155653)) (node (lf 12013887651) (lf 1053942376416755766) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453701) (lf 828750302432985110) (lf 44535120453701) (lf 44535120453701)) (lf 16577781943)) (node (node (lf 614411) (lf 819740899189112860) (lf 614411) (lf 614411)) (node (lf 3288703013) (lf 6443139148) (lf 3288703013) (lf 3288703013)) (node (lf 14027440272) (lf 999907975907491910) (lf 14027440272) (lf 14027440272)) (lf 3244315)) (node (node (lf 7674638256168252833928) (lf 8412580083304722071596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1466515) (lf 9371999958209550696550) (lf 1466515) (lf 1466515)) (lf 7181475939) (lf 3490139)) (node (node (lf 1279038238836817932) (lf 1026919677798481972) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575599) (lf 7305676339897124077576) (lf 12953575599) (lf 12953575599)) (lf 827469) (lf 94563100622859))) (node (node (node (lf 1204359) (lf 139647305891916) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 1144019866924712000) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410416439491) (lf 828753601907441700) (lf 120410416439491) (lf 120410416439491)) (lf 1720444884563640382)) (node (node (lf 774704907479523466) (lf 1053928081825792028) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449485359) (lf 1053967664244621388) (lf 7449485359) (lf 7449485359)) (lf 2023647) (lf 3162411)) (node (node (lf 10537312403) (lf 1035922479140929580) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 1103466580496564236) (lf 101717107957927) (lf 101717107957927)) (lf 7047258149) (lf 3441003)) (node (node (lf 2214846491) (lf 8634103146174271488052) (lf 2214846491) (lf 2214846491)) (node (lf 35738356162593) (lf 8191246156226359771144) (lf 35738356162593) (lf 35738356162593)) (lf 17114718439) (lf 98961684070411))) (node (node (node (lf 2483134469) (lf 8053850123) (lf 2483134469) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 8634112159970596012096) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436448781) (lf 7674737340853250474026) (lf 5436448781) (lf 5436448781)) (lf 3227907)) (node (node (lf 1695889) (lf 1053928081825988636) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 1053967664244621396) (lf 16040583343) (lf 16040583343)) (lf 1558297154224209946) (lf 3244351)) (node (node (lf 10805764245) (lf 94566053838892) (lf 10805764245) (lf 10805764245)) (node (lf 1515703) (lf 134701315325990) (lf 1515703) (lf 1515703)) (lf 135805726941383) (lf 3449251)) (node (node (lf 14966579355) (lf 1026920777310076982) (lf 14966579355) (lf 14966579355)) (node (lf 5033746499) (lf 7453151215494289850380) (lf 5033746499) (lf 5033746499)) (lf 17181573296) (lf 100064886882358))) (node (node (node (lf 581639) (lf 139646433427467) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 139646433132616) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 1071965575314260038) (lf 14966989007) (lf 14966989007)) (lf 3195149)) (node (node (lf 2214731785) (lf 8412526040109193527340) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 1053962167626055770) (lf 12953460881) (lf 12953460881)) (lf 69825498701915) (lf 3195211)) (node (node (lf 85232590831888008332066826) (lf 864790089602433076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1548461) (lf 134705073422430) (lf 1548461) (lf 1548461)) (lf 7449960523) (lf 774704900767711243)) (node (node (lf 106113677910173) (lf 1144014369366638646) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042086981) (lf 882806691430170636) (lf 55531042086981) (lf 55531042086981)) (lf 1859763) (lf 105561169854475)))) (node (node (node (node (lf 286731) (lf 119852807847947) (lf 286731) (lf 286731)) (node (lf 11611185315) (lf 105558754000960) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 891795196571336726) (lf 44535120453641) (lf 44535120453641)) (lf 25233924214)) (node (node (lf 1663115) (lf 8486322014807327686684) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 8053751884) (lf 97318390292621) (lf 97318390292621)) (lf 1728707) (lf 3440925)) (node (node (lf 1812127763) (lf 9371810775139363586092) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 1103469878763061256) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 106993846205060452603936802) (lf 3318163)) (node (node (lf 121506840682651) (lf 1144013269854945332) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200686117047) (lf 891813890416492552) (lf 140200686117047) (lf 140200686117047)) (lf 69826438324327) (lf 94567328907308))) (node (node (node (lf 1335435) (lf 8053751819) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1053947873035190336) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 792724800862027814) (lf 981897982089117834) (lf 981897982089117834)) (lf 140204310388959)) (node (node (lf 647185) (lf 85768350040092) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 126451891093580) (lf 4228243495) (lf 4228243495)) (lf 2023575) (lf 3178801)) (node (node (lf 12147925125) (lf 981879282807242796) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669479) (lf 134700107366420) (lf 135802102669479) (lf 135802102669479)) (lf 134155788370116) (lf 3244399)) (node (node (lf 2080595991) (lf 1035926878395613236) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 999873891047030792) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 17114718383) (lf 1026919680415924276))) (node (node (node (lf 9463472261) (lf 1053967666459263076) (lf 9463472261) (lf 9463472261)) (node (lf 11879637129) (lf 5637767240) (lf 11879637129) (lf 11879637129)) (node (lf 5436465227) (lf 7674737344151785357360) (lf 5436465227) (lf 5436465227)) (lf 3350935)) (node (node (lf 1302663) (lf 1026906485001322524) (lf 1302663) (lf 1302663)) (node (lf 1369121227842879504) (lf 126451891093588) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 121510733373595) (lf 3408193)) (node (node (lf 1237129) (lf 8634112148975479734316) (lf 1237129) (lf 1237129)) (node (lf 12819341483) (lf 134703463465030) (lf 12819341483) (lf 12819341483)) (lf 1108016365720846534) (lf 3187075)) (node (node (lf 8191210140627843104918) (lf 100061195894838) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 8781316788803793485836) (lf 15235326147) (lf 15235326147)) (lf 811091) (lf 1026920777309929483))) (node (node (node (lf 1630343) (lf 8043555121041219354652) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 126450683084872) (lf 11745468587) (lf 11745468587)) (node (lf 16040714443) (lf 7305793463174249873470) (lf 16040714443) (lf 16040714443)) (lf 3211535)) (node (node (lf 5436088337) (lf 9371756731943835041836) (lf 5436088337) (lf 5436088337)) (node (lf 1466419) (lf 125352379449440) (lf 1466419) (lf 1466419)) (lf 14967070927) (lf 3244369)) (node (node (lf 120407060603027) (lf 8412580087702768582708) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559197) (lf 7305541231908302716936) (lf 12953559197) (lf 12953559197)) (lf 131407411962059) (lf 85767007469575)) (node (node (lf 106113677893777) (lf 981884782378696758) (lf 106113677893777) (lf 106113677893777)) (node (lf 125357547602052) (lf 101164465848332) (lf 125357547602052) (lf 125357547602052)) (lf 2007221) (lf 9060384840)))) (node (node (node (node (lf 548899) (lf 125351037075467) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 105561169920064) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259970569) (lf 7674737332057157451802) (lf 57729259970569) (lf 57729259970569)) (lf 2105533)) (node (node (lf 81000834017446539126980612) (lf 864776895462899740) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 119854821228620) (lf 792728653582860428) (lf 792728653582860428)) (lf 186922681647172) (lf 3244321)) (node (node (lf 10403111059) (lf 1026915279751938092) (lf 10403111059) (lf 10403111059)) (node (lf 9002839869819446395028) (lf 1103478674856214536) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 15369789603) (lf 3490145)) (node (node (lf 121506572230797) (lf 8412697181293080428596) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819292319) (lf 7231979435594699227144) (lf 12819292319) (lf 12819292319)) (lf 13503584176538450182190) (lf 1035922481624170540))) (node (node (node (lf 1597603) (lf 1026940568519524359) (lf 1597603) (lf 1597603)) (node (lf 10847144912193109417990) (lf 981890279936835648) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8634058124478159274122) (lf 909828290939273254) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1153061708850118846)) (node (node (lf 385055) (lf 85769960652828) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 139646433427532) (lf 11879702695) (lf 11879702695)) (lf 16577716423) (lf 3375413)) (node (node (lf 1252017190627065862) (lf 1053936877918912556) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 9076653869361651925142) (lf 1103492969715548186) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892455) (lf 3482023)) (node (node (lf 6375596055) (lf 1144013269855305780) (lf 6375596055) (lf 6375596055)) (node (lf 7121298999747529801888) (lf 6051198665889813790732) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 17248936145) (lf 98964099989515))) (node (node (node (lf 11074117765) (lf 1144039658134208523) (lf 11074117765) (lf 11074117765)) (node (lf 12416491657) (lf 126450682921032) (lf 12416491657) (lf 12416491657)) (node (lf 5302214727) (lf 891820490707484740) (lf 5302214727) (lf 5302214727)) (lf 3383707)) (node (node (lf 1695903) (lf 9371981903129110954012) (lf 1695903) (lf 1695903)) (node (lf 1450159) (lf 139646433427540) (lf 1450159) (lf 1450159)) (lf 999920078253867210) (lf 3547567)) (node (node (lf 1220745) (lf 1144008871808794668) (lf 1220745) (lf 1220745)) (node (lf 12013887643) (lf 134706147819630) (lf 12013887643) (lf 12013887643)) (lf 1108016365720617126) (lf 3383707)) (node (node (lf 53330676293663) (lf 1035927976699068470) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161633475) (lf 6272640659568023879692) (lf 14161633475) (lf 14161633475)) (lf 2023669) (lf 105562176553024))) (node (node (node (lf 9740205138888510980100) (lf 774704905868115996) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772016811) (lf 1144039658134208584) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 891817186803892286) (lf 1712209) (lf 1712209)) (lf 3326223)) (node (node (lf 11879456909) (lf 8043600165833586163756) (lf 11879456909) (lf 11879456909)) (node (lf 12282405043) (lf 1144042956669141088) (lf 12282405043) (lf 12282405043)) (lf 17114587295) (lf 3391829)) (node (node (lf 8043492070650799079562) (lf 98961147363380) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564735) (lf 7305586267904576503816) (lf 1564735) (lf 1564735)) (lf 130857656139978) (lf 1053928081825431563)) (node (node (lf 2617548835) (lf 100063611977782) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 8781541968785162420236) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 8121147447) (lf 125351037042695)))) (node (node (node (node (lf 1204357) (lf 128649974611979) (lf 1204357) (lf 1204357)) (node (lf 12148056197) (lf 1026926274868248640) (lf 12148056197) (lf 12148056197)) (node (lf 1663051) (lf 7305793446681575456800) (lf 1663051) (lf 1663051)) (lf 140753864720572)) (node (node (lf 95118293049477) (lf 864776898415689756) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 128649974775884) (lf 1433647) (lf 1433647)) (lf 1827027) (lf 3227943)) (node (node (lf 7748434236364146507923) (lf 94563637755948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 1103492968507588616) (lf 34638307581975) (lf 34638307581975)) (lf 15772442819) (lf 3178857)) (node (node (lf 8117414157133615939724) (lf 1026919677798645812) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 140200551833775) (lf 7305793433487435923464) (lf 140200551833775) (lf 140200551833775)) (lf 16040943847) (lf 1144008872681259052))) (node (node (node (lf 1409359877) (lf 1144034160575987723) (lf 1409359877) (lf 1409359877)) (node (lf 12282355879) (lf 8486529200181396406336) (lf 12282355879) (lf 12282355879)) (node (lf 5167996997) (lf 1071957877524906022) (lf 5167996997) (lf 5167996997)) (lf 17249067201)) (node (node (lf 1187979) (lf 8412697168098940895260) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 128649974775892) (lf 12819226795) (lf 12819226795)) (lf 1794139) (lf 3522869)) (node (node (lf 1302679) (lf 981879284820557868) (lf 1302679) (lf 1302679)) (node (lf 12416639157) (lf 134702523777060) (lf 12416639157) (lf 12416639157)) (lf 61029808136231) (lf 3252619)) (node (node (lf 12819112095) (lf 864791192066850870) (lf 12819112095) (lf 12819112095)) (node (lf 9445602264933327044768) (lf 828743704692031500) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 17181819088) (lf 864791188308672523))) (node (node (node (lf 13221798021) (lf 1144040757645852683) (lf 13221798021) (lf 13221798021)) (node (lf 96768164659336) (lf 125351037141064) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449731143) (lf 107764488405060) (lf 7449731143) (lf 7449731143)) (lf 3260681)) (node (node (lf 1140957193) (lf 810742495758942252) (lf 1140957193) (lf 1140957193)) (node (lf 1450157) (lf 8634103167064992415834) (lf 1450157) (lf 1450157)) (lf 999919527894007962) (lf 3260743)) (node (node (lf 1515657) (lf 8633895980591412068404) (lf 1515657) (lf 1515657)) (node (lf 103366039781530) (lf 134703328591940) (lf 103366039781530) (lf 103366039781530)) (lf 66527500738633) (lf 3506559)) (node (node (lf 10625756950164884652048) (lf 100062001266742) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042021443) (lf 747674510937079820) (lf 55531042021443) (lf 55531042021443)) (lf 2023651) (lf 981890277923356683))) (node (node (node (lf 1138699) (lf 8412526031313100505116) (lf 1138699) (lf 1138699)) (node (lf 26941055131685) (lf 128650914381896) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 891820485338775620) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3277079)) (node (node (lf 14026940553) (lf 9371765739143089799212) (lf 14026940553) (lf 14026940553)) (node (lf 1499315) (lf 1053967665184194660) (lf 1499315) (lf 1499315)) (lf 193520556818464) (lf 3359067)) (node (node (lf 15944730714125) (lf 1144013269854912564) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 828750301493461000) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 1071985919098699946) (lf 819749693805658123)) (node (node (lf 11476967587) (lf 9371972910223507357750) (lf 11476967587) (lf 11476967587)) (node (lf 127007486173379) (lf 7305793440084505690132) (lf 127007486173379) (lf 127007486173379)) (lf 17114783975) (lf 126452897726536))))) (node (node (node (node (node (lf 286725) (lf 5637767179) (lf 286725) (lf 286725)) (node (lf 15235113123) (lf 9371999931821271629878) (lf 15235113123) (lf 15235113123)) (node (lf 57729259987013) (lf 828753600967917590) (lf 57729259987013) (lf 57729259987013)) (lf 2023607)) (node (node (lf 1155211) (lf 8043600157037493141532) (lf 1155211) (lf 1155211)) (node (lf 3288702989) (lf 125351037141068) (lf 3288702989) (lf 3288702989)) (node (lf 1728595) (lf 999913473465630800) (lf 1728595) (lf 1728595)) (lf 3326235)) (node (node (lf 1204243) (lf 8486367059599694495788) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 1144040757646000230) (lf 1482805) (lf 1482805)) (lf 7181492323) (lf 3539291)) (node (node (lf 1279039888305586188) (lf 1035926877187440692) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953575583) (lf 7305703361494888349704) (lf 12953575583) (lf 12953575583)) (lf 827437) (lf 94567328743468))) (node (node (node (lf 1335431) (lf 125351037140999) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 981890277923520576) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206509461699) (lf 7674737337554715590692) (lf 129206509461699) (lf 129206509461699)) (lf 1720444884563509310)) (node (node (lf 774704907278172292) (lf 1144000075715379228) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154468903) (lf 125352379449420) (lf 3154468903) (lf 3154468903)) (lf 1826967) (lf 3195179)) (node (node (lf 12147925139) (lf 1053936877918847020) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091751) (lf 1103489670241091596) (lf 105015777091751) (lf 105015777091751)) (lf 6778560549) (lf 3457387)) (node (node (lf 2214846487) (lf 1026919679140855860) (lf 2214846487) (lf 2214846487)) (node (lf 175926223028272) (lf 891787499989942280) (lf 175926223028272) (lf 175926223028272)) (lf 16040911055) (lf 981883680853491723))) (node (node (node (lf 4630618117) (lf 9329115232) (lf 4630618117) (lf 4630618117)) (node (lf 11879637157) (lf 1035933475465379904) (lf 11879637157) (lf 11879637157)) (node (lf 5167947789) (lf 909820590197129258) (lf 5167947789) (lf 5167947789)) (lf 3252619)) (node (node (lf 1302667) (lf 85769960816668) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 125352379449428) (lf 1450033) (lf 1450033)) (lf 1558295504352788506) (lf 3309887)) (node (node (lf 1237141) (lf 8634103141776224976940) (lf 1237141) (lf 1237141)) (node (lf 12953526453) (lf 134701583761450) (lf 12953526453) (lf 12953526453)) (lf 135805726941351) (lf 3473785)) (node (node (lf 12819095703) (lf 1053942375476953142) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 7674512144379207122956) (lf 13356277955) (lf 13356277955)) (lf 974947) (lf 100061195714571))) (node (node (node (lf 1122439) (lf 6715389547731715719196) (lf 1122439) (lf 1122439)) (node (lf 10994466657705893576714) (lf 1026940568519524424) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040730831) (lf 936859785516154954) (lf 16040730831) (lf 16040730831)) (lf 3244301)) (node (node (lf 3288473609) (lf 8486313016404165951532) (lf 3288473609) (lf 3288473609)) (node (lf 1581233) (lf 1144034160576233562) (lf 1581233) (lf 1581233)) (lf 69825498701903) (lf 3391821)) (node (node (lf 10404368998033136959498) (lf 864790090139303988) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1548445) (lf 134706147213416) (lf 1548445) (lf 1548445)) (lf 7181459531) (lf 819740897712504843)) (node (node (lf 12953329823) (lf 981884780768084022) (lf 12953329823) (lf 12953329823)) (node (lf 55531042021381) (lf 891813890684928012) (lf 55531042021381) (lf 55531042021381)) (lf 1728691) (lf 105562445381696)))) (node (node (node (node (lf 548875) (lf 6443073543) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 981890277923422272) (lf 12148056227) (lf 12148056227)) (node (lf 57729259986953) (lf 936831192845123606) (lf 57729259986953) (lf 57729259986953)) (lf 25233924200)) (node (node (lf 1155085) (lf 8633895967397272535068) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 139646433132620) (lf 95119232770189) (lf 95119232770189)) (lf 1728659) (lf 3490077)) (node (node (lf 10403094675) (lf 94563100852268) (lf 10403094675) (lf 10403094675)) (node (lf 169328347742228) (lf 1103472077786349576) (lf 169328347742228) (lf 169328347742228)) (lf 15504023779) (lf 3342687)) (node (node (lf 86322065875085) (lf 98962489638964) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200686117039) (lf 936849886690279432) (lf 140200686117039) (lf 140200686117039)) (lf 69826438324271) (lf 1026915279751708683))) (node (node (node (lf 1597579) (lf 9329115220) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 105561170018368) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053955576127045770) (lf 855785095410728998) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 140204310388927)) (node (node (lf 385035) (lf 1026906483658948636) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 1144040757645852748) (lf 7449468967) (lf 7449468967)) (lf 14967005383) (lf 3211569)) (node (node (lf 99516339626117) (lf 94564443127852) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 134702523662358) (lf 105015642742935) (lf 105015642742935)) (lf 134155788370084) (lf 3285391)) (node (node (lf 4228112411) (lf 9371981916323250487348) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 5534689831825006821388) (lf 175926222913568) (lf 175926222913568)) (lf 140203773485263) (lf 1035926877187244043))) (node (node (node (lf 11074084997) (lf 125352379449355) (lf 11074084997) (lf 11074084997)) (node (lf 12416508041) (lf 119852807848008) (lf 12416508041) (lf 12416508041)) (node (lf 5436465223) (lf 999895881279586352) (lf 5436465223) (lf 5436465223)) (lf 3449251)) (node (node (lf 1433735) (lf 9371972895929856196636) (lf 1433735) (lf 1433735)) (node (lf 11215908654132681342992) (lf 1144040757645852756) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 122610245066955) (lf 3440961)) (node (node (lf 1515671) (lf 1035922480349102124) (lf 1515671) (lf 1515671)) (node (lf 12819259563) (lf 134704134553680) (lf 12819259563) (lf 12819259563)) (lf 1108016365720846502) (lf 3219847)) (node (node (lf 1318945) (lf 981884780365316150) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 6125012663782550487052) (lf 13624729795) (lf 13624729795)) (lf 811059) (lf 100063611633675))) (node (node (node (lf 1122313) (lf 8412490002516081475612) (lf 1122313) (lf 1122313)) (node (lf 11611234467) (lf 1035953265466703944) (lf 11611234467) (lf 11611234467)) (node (lf 14966972615) (lf 882809987549134910) (lf 14966972615) (lf 14966972615)) (lf 3244303)) (node (node (lf 5436219409) (lf 819749695013699628) (lf 5436219409) (lf 5436219409)) (node (lf 3691421747) (lf 126451891093600) (lf 3691421747) (lf 3691421747)) (lf 17114587355) (lf 3260753)) (node (node (lf 14698127515) (lf 8486367063997741006900) (lf 14698127515) (lf 14698127515)) (node (lf 12685058221) (lf 7231790284410349322248) (lf 12685058221) (lf 12685058221)) (lf 131407411962027) (lf 85767007469579)) (node (node (lf 12953329809) (lf 9371927874227233570870) (lf 12953329809) (lf 12953329809)) (node (lf 125357547602052) (lf 7453376395475658784780) (lf 125357547602052) (lf 125357547602052)) (lf 2023543) (lf 5637734411)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353654517836) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 105558754033728) (lf 12148121765) (lf 12148121765)) (node (lf 57729796874249) (lf 828753601639006240) (lf 57729796874249) (lf 57729796874249)) (lf 2007261)) (node (node (lf 81000834017453136398098442) (lf 8043645193033766928412) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 846773498580123788) (lf 1144034160575987788) (lf 846773498580123788) (lf 846773498580123788)) (lf 186922681647124) (lf 3277089)) (node (node (lf 14161207443) (lf 1053936877918814252) (lf 14161207443) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 134702523547656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15772475619) (lf 3514795)) (node (node (lf 6936696433977169445004) (lf 8634058110177997701172) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17114325175) (lf 7305766411889671651336) (lf 17114325175) (lf 17114325175)) (lf 13503516619794991923246) (lf 1053936880133685292))) (node (node (node (lf 7158066364012550996100) (lf 1026940568519524363) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 1026926274868412480) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 936849888703545382) (lf 44535388921925) (lf 44535388921925)) (lf 1153061708849987774)) (node (node (lf 647199) (lf 1144000075715411996) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 1026940568519524436) (lf 12819243183) (lf 12819243183)) (lf 14966907031) (lf 3391797)) (node (node (lf 1252030385236402182) (lf 94566053740588) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 9076626847213796245654) (lf 134702523744288) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61029942616135) (lf 3359091)) (node (node (lf 6375858207) (lf 864791189114060854) (lf 6375858207) (lf 6375858207)) (node (lf 9445602264933595545776) (lf 6124985642184786214924) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 17248936113) (lf 98965375615028))) (node (node (node (lf 13221601413) (lf 1053968763756265483) (lf 13221601413) (lf 13221601413)) (node (lf 12416589961) (lf 128649974612040) (lf 12416589961) (lf 12416589961)) (node (lf 6375989323) (lf 909834889216999492) (lf 6375989323) (lf 6375989323)) (lf 3178761)) (node (node (lf 1695919) (lf 1053928082765594652) (lf 1695919) (lf 1695919)) (node (lf 12953460911) (lf 1026940568519573594) (lf 12953460911) (lf 12953460911)) (lf 999920078253867162) (lf 3162439)) (node (node (lf 1515669) (lf 819754093328646196) (lf 1515669) (lf 1515669)) (node (lf 104466222563498) (lf 1103490773510832196) (lf 104466222563498) (lf 104466222563498)) (lf 66527500755045) (lf 3408255)) (node (node (lf 35736342732817) (lf 1053942375476985910) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235375299) (lf 828753600296828940) (lf 15235375299) (lf 15235375299)) (lf 2007267) (lf 105558217064459))) (node (node (node (lf 1188989885118226438) (lf 810733699665920028) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15771984035) (lf 1053968763756265544) (lf 15771984035) (lf 15771984035)) (node (lf 53331750412361) (lf 8191264200311683235902) (lf 53331750412361) (lf 53331750412361)) (lf 3162391)) (node (node (lf 14026940557) (lf 8412535047308448284716) (lf 14026940557) (lf 14026940557)) (node (lf 1482931) (lf 8634112179761805312100) (lf 1482931) (lf 1482931)) (lf 1144036915530023070) (lf 3424597)) (node (node (lf 1286173) (lf 1026919677798449204) (lf 1286173) (lf 1286173)) (node (lf 69823350956087) (lf 7674521149379438624776) (lf 69823350956087) (lf 69823350956087)) (lf 130857656139946) (lf 85769960259595)) (node (node (lf 2885984291) (lf 8486529194683838267446) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 909804097522712588) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523800679) (lf 125353386082376)))) (node (node (node (node (lf 1335429) (lf 128652189450316) (lf 1335429) (lf 1335429)) (node (lf 15369412773) (lf 1035933474257207360) (lf 15369412773) (lf 15369412773)) (node (lf 58829979623499) (lf 891800694129475616) (lf 58829979623499) (lf 58829979623499)) (lf 2089087)) (node (node (lf 6346382602072256233604) (lf 85767007830044) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 8053850188) (lf 3288719403) (lf 3288719403)) (lf 1728711) (lf 3260711)) (node (node (lf 1220629) (lf 981879282807177260) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 1103503963624030216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15772442787) (lf 3228009)) (node (node (lf 8117414155484147122316) (lf 1053941275965521972) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200551833759) (lf 7674728314962298044424) (lf 140200551833759) (lf 140200551833759)) (lf 17114718443) (lf 864790088797028363))) (node (node (node (lf 2483101701) (lf 125351037239303) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 8634103152771341254720) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 8191210143922015158310) (lf 42336231399437) (lf 42336231399437)) (lf 2105537)) (node (node (lf 1187975) (lf 8634058096983858167836) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 8053850196) (lf 16040452267) (lf 16040452267)) (lf 52232909840411) (lf 3359031)) (node (node (lf 1499287) (lf 9371927868729675431980) (lf 1499287) (lf 1499287)) (node (lf 12416639157) (lf 134701181108260) (lf 12416639157) (lf 12416639157)) (lf 131407143526599) (lf 3375481)) (node (node (lf 14966595743) (lf 100060658991158) (lf 14966595743) (lf 14966595743)) (node (lf 9445602263833815416992) (lf 7010429357724455305228) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 17181819056) (lf 100064618414134))) (node (node (node (lf 73735) (lf 128650914381835) (lf 73735) (lf 73735)) (node (lf 101166211170440) (lf 126450682986568) (lf 101166211170440) (lf 101166211170440)) (node (lf 7449862223) (lf 1071964475802632260) (lf 7449862223) (lf 7449862223)) (lf 3293449)) (node (node (lf 2214731789) (lf 810742496027377708) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 1026940569861783642) (lf 106114751766673) (lf 106114751766673)) (lf 14832853149) (lf 3293511)) (node (node (lf 828750302433935496) (lf 819754096281436212) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 104465551409306) (lf 1103512763743715396) (lf 104465551409306) (lf 104465551409306)) (lf 1621361843598311524) (lf 3539327)) (node (node (lf 87046201075363972919820304) (lf 1026920777310175286) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412161093) (lf 8781397853597086302220) (lf 46734412161093) (lf 46734412161093)) (lf 2023635) (lf 105559559241739))) (node (node (node (lf 106507) (lf 8633886960198017777692) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1144042956669141064) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 936856481612562500) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3293463)) (node (node (lf 11879587985) (lf 864785691287486508) (lf 11879587985) (lf 11879587985)) (node (lf 12282388643) (lf 9371999957110039068772) (lf 12282388643) (lf 12282388643)) (lf 193520556703776) (lf 3391835)) (node (node (lf 18143888187405) (lf 98961684267060) (lf 18143888187405) (lf 18143888187405)) (node (lf 96114251527134608588390430) (lf 7305631303900850290696) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 876645) (lf 864785690750451723)) (node (node (lf 11476983971) (lf 8634112154473037873206) (lf 11476983971) (lf 11476983971)) (node (lf 15503777987) (lf 882786897804951572) (lf 15503777987) (lf 15503777987)) (lf 2089207) (lf 128651921014856))))))
set_option maxRecDepth 524288 in
private def p23263 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d44345450d8e7a1432322c73d0c891c7e39e871e8e2f1d346b746d58e9a1caa369c6d50da51af636a86bc8d231b5434847158e2e1c52382c7170e091be638b86f88d1f1c5c34747198e6a1c9a371c7350dc5174e3aa85d28d931b24399470f8d921c3a378c6c90de11c3638687308e171c3439046978e5e1c2a324c72f0d2d174e39b85d28a1b1c6428640178c92005a322c645002d34360318d0c9a4304340308d20999b022c6664cc981163322216c08d0859029e04380a68147021c051452f8bd614ba18ac5ed06290c5e2f68316993701ac64d442f811a10ba219c08d08650916035824484f3022c13c440380da100a050c0870141027e043809e814b021c05245338bd614ca298c5eb0a610c4e2f68312863317b418c43118bda0c42648c089192105d60448174996317b46584c8b80d6322a32dc51d006d186e32d873d0d620b420ccc0e71a89065e0cc861b032d0b3e15180eb074a0b3a6d5c6e9090136a636383809b4f19ec3624da586ca0d6a6d1c48b09b536862cf863b0c711b1e38686c6877b184c30d83b6876b0ef430a83b49b3f02240e28d9487e300d41f84d9d84fa34da6cdc2bf0b6508ce03182328ce311942e140bb8ce202ea6ccc1031b2f118c06c4d958206364e23280d89b23020c6944cf18dae195a335c0bb19e219aa325c05f010a192c6bc4d8f8daa1b4c1d74d8d85aa03626b9c3c51ae5349e69380ba9a1b0a9c6864d87820634b23a7c6d90dcb1d3c3724d2d81160acc06c4431811a10c203ac05f017619ac3a6865700ea001c68742e385c6036236dc0bb1a5a04d2337c0bb0cd619bc3a6873d0cae1b6c6c383f4886b023421a4d8b80d60ad406c4d89882611f26c1c1af0102360a6c3c00900e9361618e86a09b0704346c0c31d1a5135fe01d80949afb3524354464781ce11543234d79889a017c1e28d789af7017c6bcc40d07ed19d633a80ba9aef18841c04d7580be04d26b9c5690845329e27c8ca69ae335243764647881e017c3234d6f8cd602ea687cd0f04651ce63a887390ba535a602f8d689adb3524358407780be01da6b5c157033535a601f80709acf039415086a09acb017c6914d63874a0b4268cc4f909051a8602f8d350e1a1a841188011000e346269ac05f0cbe19fc69a4d279a4e08d268ec67b0d09190e00b80bb1a3a190a355c70d0d551b8636486e08cdb19b405d4ca78176120c653866a9ac3357c1d74d3b9a92199a133c08304cd19a637886c90cd10a4604380f5052234ea6afc7430d9d342e05d8d0b00e534162448d048ca3194437c4d5d998a13f26adc5f10c1535663ab86ff8ea21bfa3a1c7450e8519ce33980ba8deb1d4437a4d57857e16fa67bccf7061135563a58c8e9aa70b9c1db4d518612353e35e86d50e9618323a9c7550ea633e26a6c46701b11936078864c8d4b1d34352469d8e7a1a726a5c6951a931cf432d4d4580c63512694c0611a51351e18486af99ee182a353c6a70d5e0b326a2c03d00e1350e0758d368ccb1d3c3324d3b80aa027a695c74f0d4d349e695869c8d37018c69d464d810e013404f464b8dc202ec32686748c831a6c35086410c96195c36f8d269a8319bc05d4647817619ac33786410c8e195c36d8d279a4e01d269fc73d0db534f635982cc9a7707e41194d39878a0fea69bc0bb0cd6190435682cc9a6b01c400281328d5f1d3c3574d33811a34c623080d89a5f34b405d4d299a5202ea33dc73d0cf534b633d8d2b8e7a19ba694c671196604ca359c64b0d65349e00483f68cef1d3433b4d2580c200fc0728d2380e202ec685cd0b0cad345668a869a9a4306b40994d1f8e9a1a6a341c74f0d051b5e3a686d69a3b1d3c3364d1b8d26077233ec67d0e5e1a7a68cc13300e2345e33b8d158e9a195a689c2e7077d344632586a08e471d443914d0f8d4202ec32586729a1b07e41184d0b8e9a19aa684cc950c1132662f88c988d8718ec2d286348ca7194c3614d078402080c2f44d05892e340e37c860d0ca319443a44d018be233e432ac6550ea533fe173863f0b8933f609f833699f717cc2ad860899f317c43134cf78e821ade3a886b699eb1d043064cef8bda33ba327c7430c9e1b3c1d346558caa1cfc3064cf3858e0e9a678c6410dd211fa677c2f5062533b62e8830a99d717c43064ce983b213f2673c4fd0e2a194436883a899cb12242614ce38bf2189a670c3a906421b2c35fc7550d7d337e27d86f50ea21c4266ec1d907511ae635c83a90c9e1b3a66dc7530eaa1ad266cc4750b79335e177830a8e771cec2e94cd58d1a1bde3a286f68dfb1d5437e4cd386b20d6c181827899a31d1435c4ccf85d60b5c06c4521806200cc2904ccd840e0afc13c4ccb86da1872664c2bb04f1331e27d8cc58e861d14389452d8bd614b2661c5f906ee0c7a660c01d00660faa65fc35906ba022c0fe82bd04f132f61c48358994b0f3c6524cbb8d361d343564cb986ca0d7265bc06d0c06100a65ac6dd19671cbc33e4cb186c60bdc1884caf8196034401b4cad8b7a171415c8cab88e60362654c44d0901329e3a686e8994b0234234842c994717b410f8532993b02341e48c9c9943118c64fc06d078e100a64ec461085908561148215006d1c6e3a8871a993715246454c998c16325e3128c958e7e324e3aa87529923046c0ba4c8f8bea1832646c5cb0611322e0ff82bb0489) (q (ReplayFast.packedGroup 6 0x15cc2a6437d83520df276fcd17026d3b761508d0e8c8319041194ce1835a06bc6704edb84f20bf476cc36506b13b5e0fa82af04653b5623e8d899b121bb2769c4710805376631d8dd89da30f242164ecf8c0218d2766c2a501c23502765c4bf02cd35de0db82b11aed3b261eb85e89d8f0a9c11b4ec5836604ca6ccc1ad021a05e46cc4ec39c36183a760c46d0ada0f5c2174ebf86c2187275ec5a50bfa18ca75dc5f30c113ae630385e89d6f04fc3038eb69d3317242e58e989c8f0cfc7234eb78916135442b84ba9d6b06f472b4eb38a1e14b2758c52f0a5a017442444c189ca130266ac18719aa1262757c3770751319602b80a69727317c5c9840918c93ab65c08c31081230ca755c0870116089414c4ea9842e0c6268acd1500e53a9e2c1879a8d8717f436148418b0e210274ac5891d293a962c586249d47087c2974ea18f0e3a7e046808b1d3d353e6a7830a9d3f16142c087911b6e1e5a74ec21b05293a6e38686729d2b023404585830b0e3a5274cc4971d2f0c2c35e86fa9d230dac7484df388aa37ca748c08701163a4274ac81f1b6e205a749c08d0116372a748c2d9052d0c8619086530e953a3e27284c29b4702340448da29d1b1c843ac4e4186d63902745cd1702650a2635b8289061d3a2610282070bd11d3e041829f0ce5108e22a83c507f61d3c2114e8788b20f1429e83fa9d0b043436d4e83810a115c38b4e81855a06dc6a04e7f81ea0a340514e7d8bee189273dc0ff1cf306f406c4e7781fe06fc06c47538ea61cfa73ac48b1c3d39ce72b80d901120d72738c43b086e2f02737ce1b191d39b667883f49cd711c43194e69820203cc5e34e67889e1034732ccf107f1398e2b486a69cc300ec21d80929cbf12fc2104e5d8a92091272dcd7108fd39662b485989caf022c15e80d89cab04240868bb09ca71b341d446db80c21b6a728c1ad02c6347409a4d7d9afa099a727c1f904cd393602e80369c9718142f44e49853e07dc13e826890af11a442b4d2f834e34bc09b4e4785ea0dc41894e4599a21b3a721c4fd0e2a1d72720c2d9077d3856095831290bb085c18848598916135a3c9c79310b1215e1e7840287e7086c70743e987d200841f9484987920faa415c4e509f91e4e3c98e151091206617b835c8f271e4c1ed88190b02373442b47938f2620623d7c16f033d1e4e42e874110561bd424a85d10d6e16042c488570f2614442978209044a0c243d74e3f827e38f630384ba9c77181c19a4e398c7e0b9c2df4e3785de0ddc19043cb8bc614bc296805d07960faa71ac607027e0cd2719c273197138c628885749c5f0dd41ac4e2d8a2614b2715c63f0b79131627284c49c27137c70f485d9c2633ac42e4d138c7e344a714c63f0c391c4e38887130dea1d0c24b85c90c19389e28a8513006d389623a84fa9c4717ac30e42e385a60b8a710c3650c39387e0b784d69c3b16b406c4e1b9abe0ea270cc1230309384e70a8849103216042c488570f2614447094e1786ea0ea270ac5851031384e2cf8e1184e615da707c5110a5d383613983569c1707f413c4e098e861c92703c2d9076d38166ff868c9c07020403f818383b2060a700c7011bff1d0c3064dfd8912131a6fdc0630dbe34fc6888d41001a08ca6fcc08508b21c5a6fbc08701e603626fac057014137ce1e2840f1bcd364e0df81011b2537c60308735196a04ca331c6770cc50df615183a506f937be02080e7082a01ca6f6c5170ae937ae15183a50ce61b1c1be4de9808210246f3c3f719e333c40394de5809a0282648c4ed09161352268c4d11921378e29b85969bc3038c0238443012934f669e867e8cb7147c32d4ddf8a7e15142f443d387a60f442f44d159a2a08ca6eecd3907d5376e23184029bb316ac3194dd783ea35a468a82309bab0bd41884dd388a21c5a6e8c069038e03626e7cd3b01253736288852c9b97167c2bc4dc387420d9c6e14dc981ba00ec0384dc781ae12126e2c3a11b870bf41ae4dc186e60a621c3c38701b136fe15b81cb1b2932ae0e58caa9b7b0f041fa4dbb8b4203626dcc05d07d532ae1628caa9b6f14442bd4db58cfa08d26a5cd4b03b936ce221809297df2fbc29d8bf69b630c2435b86cd074d005e09a8cb3002d36be23184849b5b0f1c1f54dab8c2a171268dc7171a35366609a8d1d02c936266a48072993f11c464f4d838e2e36aa6bfc5ff0c6535ee23880d89aeb18c416283a09ae719dc6904d6f81ee028a6b3c3c707dd358e68b80709a8b1b4c1d44d39879a0f2c2f44d2780e2345c690462b858a18ac1d04d258d7e1ad2353c29f04fa07dc35382689a330404242433989120f7c24a43338666178419c4d0f80c6343a3aac0631a4d191e04286468c971154325464180ca19023a8c1a71a491d360748d888e8b114468c473d8546358a39dc0851ae51cde1568d828e6b115c69c473380da3662398c1a71ae91cbe0d38d668e57113c6bd472780fe35fa038c05f00e101ce02f807282c702040b1423180c608c204ac07f012909a6041826882cb02040b241678102059a1fbc06507ed024603f809087eb01941fa43fb80ca0fea1fcc06507f108de0318236846b018c11a413580c204d209bc061026d04ce030813288430214210409380fe024a04bc07f012d09ae041826a8847021421147218e8a1cea360c7450d811b9e3a886e68d17) (ReplayFast.packedGroup 6 0x3d0e01b8f41860a3cfe24785e89e7b139467c4f3b891e050471e4f3989ca1d4a79bc1d91c8b335c72283ae9e6b15743a94f3381de19aa798c3af1abe182a797c63b0c6e175430e4f2d9a06126a795c2df05353ca6283858d0ad53c9e16c829a9e1b3c346474f25933e21fc4b889b112ba3c8e0ec8e6e9e4306e406c4f1f85c23032787c209061d3bfe10d853098fb17c42c6850718fa15aa3d0c0190f413bd610d85329ddf086c2974eed84360a6a76ac2bf0b811dae00c876a8df71bec24d47ed80321fb2766c1d903013b2e2bf8a2c9d8f33b424b4ebd81d23b52004c0e900113aae03f8ecc9d03018c7404e6781d2399a6f8c1b51be1378e22e8de28c9703a43254c2788ea309a04ac04501292dce2078b729d3f06c47654db381c636ca73dc2b71cf539460868e508e8b03b43a2473d81d61cf239dc4550e751cd60328734884311342104c01838a300270ac3711c292ff60218bfc9ceb18fc7204e5d85863972727c37719c535d60e58d749c8f137c73a472781ba1c9a65ec36119790e3631e838c9c3f0dbc7554e098b123a7a6f3c12b1c8d379631d8ebc999b15bc6664d099a12007c0514d8580aa08aa6bec431085e0f5470f401f803e00846b1c27901ae10ba6a5c53d0c8134ae0b78d1d89ae179c1ae4d098186031413c8035085d33262f08356871b0e34767466f8cde000c0078e6c98fb38243064c7b8612174424a4c718bce0cda626c2f706c60d62052c0f70149312613e82ce8c83379c3204c4588e6072c31884f6988707e47634c4180b204c2541ca830b1224b2613c40d16e930864bb8a5d0246228260fc67d026d30760788de4982b146c01b4c0f8be234243114c0d8c7e170a210c3c3086e1082605c1ff1991300623584d309ed2de60e383a096ef07ec12243b984e60a4a146c1eb06da18f41dc40d19a3a059a00cc28d00322ddc207840d00d2034405f8485181d2dde033828d00d23bbc5bc8b7697ff06a43a94bf18bb2175425d4ba5891212525c3c6f50e2213fa5c2cb850e91195632a8622851b3c3c06880bf090a0a325c1c1a701d61b6a146c28d17fd2dbe31d8632851b3bbc00c8b6f1706056c1468b86833306646b44b87881a103c6104b858e2a13fa5c1cb8300ce3bbc77a8b8e97070064207840d1dfd2db60da813480332db4036801901a202fc63184171ac500660ad801896eb2dd4209841519052dd663d841718f91d8e128852e852310545ab401996da00640368f0f183a105460f401985221d8c5b6841700322dbc072803d170601b40348c0c85233bbc5b68b6f00d201b4605828d8212039401e8ba48333195c33b873080333bbc5b68b6f01ca02fc036806b00d200640bb817f02f22dd46208c0b17e230540d3809f04f60664148828d184e31146b481f5054e35f20ccc06900da302c0358c41189a2e140cc8d850cae31c435283531c9e31125bacb6f02ee2db420b817f00da2dd45f94b8580da0a8415682a718920d4c6214b83834e352a5bfc06900ce057a5bac0bf003202825b6c06700da01a45ba8b6f171a056c5bf81a7021204d433d86951dde2e8c076876303ba05dc0bf8b8316d91d8e27c87629707019c036806916ea069c08481350cfe1acc05f8019013e09ec5c18b8717092e0e033806d00d22dd40d38109026a19e4695806b17060a9c7274b87817e006404f827b00d601b40338b83051a2e1c15080eb05992ff60bf80df01252dbe06880bf090a2ff4787806d00ce2dbc5c68b8b080a2e3a5b7cf0f17fa2dba5ffc06d00ce2ffc5ce8ba308222e9a5ffcb73174210145d54b9f80da01ac301855296df055c5b74b7388162e7a5b7c06716de2dca5fec0d11dda2ff42098bff00da31840ab8c009e070c743974d4b9a9601c2141c65700e10256141809497fb01b47878bff18aa055c5fe4bff9e1e01b47818f0f0812103c0ab8bfe8ca319443074f1d86ce05d237dc6fb0d7a0c3a78dc1d909fd3c6607382a11e2f1c5c36d8657000a01c278ac1f91a1d1a6e153869a8ea71d4c6ad4f138d5e335a788c16f05fa0d62787c02900320faa786c7410d6e335a785c6090ba61cfa784c6dd1a7e32cc6a0800b02692e7e2038b9e9e0f143c2974f05855a36122aac6b7061d15462aa85dd0aa13c0e78184150812318a781cc55081e3172780c40918b13bfe7778c6a9b33003c1fd4d63890a31823b1c06d00ce3bfc3b18b8d082e318a697c63b1c41300e31d8e22975319dc09947638ec63bfc23d8157082e01b40348c0d1806056c01e8109183e2e966b1873096f717c43114b71863a0ab4697476388f23bfc033806d174a1d8c23b847b02ae056c5b88b7f00ce01b40348b75034e04240358b8301a2033436d82af054e0ab45d48b85172e18c427b84bd06a636645bd4edd83ea3b7277fc405081a102c033802900320fac5d04ee58bfa3b9277ecd5d0c1d3a160d68e849df71adc1844ef98c7e3afa77bcef317193bd60368067171a102c5c84de7802a001c6f34b7980da01a40338b7908162dd2773c3671dcd2dbe0368b6f081a104c5fe4b6f80da019c5b8840516dd3bce206841318a936c61778db09bd30f046f44ef1846e19f40994eef81a23bb605f84849dd70e9c774c6d30ebd3b9e26f816f03353b96036806b0b4a1552771c38906c20eea770c4df0c3909ae2b4826a8013197436e840d07ea002403945738ae2))) (q (ReplayFast.packedGroup 6 0x250a394c0310066358a103c01f1eae10bc1038cae8b7723a4265c58913110a2e02a80a0830b0a2c1b28d45030a1ca431d8cc91f2a3cbc1ba84cb0b76235c5798581113522e61778a4a91372a1479189cc8e530a2c1b28d45030a236444d899115a62b4445c8a2d0be218343a5872915792bce2c088a891370a2c0c2889a91af160450b489b86ca29f444747298d7a1b4c1b281d907560ebc17682c70e520c22447c5810afe2a1a145c3651a8a0614145863b19923e54797837515ea3c94579812311ae226c4478c8f05de1d043a586b70da60c241d38209058e0a4a579caaf1e9a2bca57ac365030a351457a8a7d1ef12bd60c2836514fa2bd25c2c5571d752c160918aae95eb3ddc0918a05155f3a647a9428b86ca35140c288d914fa0a2a46cc63f05c2236253ec2dd1ee50eae34886d303b20d9465c835702c20dd40c183ab011e0b1c14b428b851629263738aeb0b0a2a72373c5810afe2a62145c1851a8a0d9414586e71f162bf2373c6e711973e2446546e78dce3e3c51f46e78dce3e02145c28b140b16042bf8aa6851706146a2828b1ef1236614982970b8a0864462c0f701410a2e3ad836505161b9e37382c70e521122145c1d906ca23140b0828a918b0d6c1ae837505fa39bc2bf895a8eb716042bf8a1c8e530824149428b8e5217c414547298b022632145caaf1ee906167c1828b0309132e56888b9157a27847918a2c85170b7431d8fa4830b3e0c137818505150996230846d0b7906161378f83030a09946a286130c7e3e6c7d584cb145a2b4454588b9157a2b2c0ec8a6108f22e1467d44cb899616ee2c08a8c8997160420e8a8f15123ca43928a4d0e8633ea145c75b1f2e0a2c29783d71d8210bc23085bc830b3e0c2f5826f1a8a1ca463e81851562235c09185bb1c421d6c26588c51d9a2922462c75b11ae048c5798f7d03b23e5c1638e451c7e28122ddcaf30c7e29240ec8a7d07be11e45c3849a830b3e0c3948c7d0bd609bc1368d45030a38843ad84cd0b763b3446c85f1113618343a586d31f2e0b1c1d3837506ee3b6c44745bb85ba16ea373c1231d323e822ddcf9f085e0f5c1e48531041211260918e990aa906167c1872918fa09bc6a28365083a184c31f8f9b1f56061444d88d91166231446885f10c1a1d043a586b70dce1bd436988a50892156c23c82c70b7616dc6448c870c420e9a224c8c5114a0f7c23c8449092a023c2e8829b14970824184418584de184c7cd8fab0c7e363c525828b0a5e178c0c284d69497363c7cd8fab1e1e06160b0812315ea292c2f8818495eb048c57a85f10246061630687410d161bd40c2844709352bd657a8b050be63812787c4d707aa10bc230846d0b81363e0918ab314423dec54e4c7d84de35144d8899f10fe31f43ad8d8f12e23b361708f969b1f26cc2f88fa31f2d31f64d985f1133e262443f86130c7e25c442c8161155f076430687410e921a2c38a8183088a13fa394cf830bd635147ce8ecd1c4213342c087288eb73eac783803305163e7c217472984de09b47d38265083a3e94163828b1e0e1ca463e88b48e5309943ad8a23156a2a7c55681d91e52363c394475b8eb62a6c50f8aaf0be23e823adc12304ca17cc787858d1e521c9438c8cd10eb6335c31283751db626dc7d089d09e1f2a847d08a249d9b160413786131f363eac31f82651a8a107476682dd1e1d3b3651188b5156a2a7c55681231e521ca43488fa91d993eae287852f0a5a089c1e48caf085d3c3e7878c7d916e31f44584f0f82463c3c54d8a1f155e3dee2f88faa9e1f048c1b285f31f5a163479487250e521c6466886910eb618941ba8f7b02c238640478f0f05353eb60918aa1144a3eae7028fa982c221627d3c2e11f4b3e7c7ab842e9f470b1c7d0c1d91ac13e767ce8f829f3f118423685c29f3b09942c0841d131a262c63e89870a1e3ac27cdc49302e6135a6a7c2ef1a9d3cbe31f83891e5e18dc2668f998bc232f27cbc5c50b7e11846cd4f95872e180431b4f8d930a16044d24f839f2a3e0c6a28f8d1f2d126667684989f2f3e0c6a28f970b022bf424bc49711953e5e55388af092f048c24b4f959f2215fc7c9c58515153e46543858115893e3e2c28a209f1b15fc7c48123092e3e2e2c28ab0892f3a6430687410d6e33b424b4f898b0a22ca7c3c58114393e16301854c92bb25744d94f839eee3e064d28f7f8b0a26227bec3cf08d210ba7bdc4d70bce3b6224bc6f5092e12540918f7911960f944594f798afe16044574f778b023dd62bf89849a8b0d9426f816f09ae347424983d504de10bc657809d0252067a3afcd450ebd3dce10d82929dff0f2477f4dc582ea3712664ccc90c6d3dc665c8357038605d27b7c2ef19ed3db62ff85e89e4f0dac79345558aaa18327a6c8d7149207647a64f6b85ba17027b4c0d507413d9e2e48626998b13f466286089ecb006440047d580321f527b1c1d91ec30ddc73747ff80321ffa7afc48d006d35866b0860c9ebb0b7414d4f5b8bf20ddc31241e383c603627acc7050eba188a785c5070be63c2a7abc3d7079214b2103c20703fa14ba7aac5f11e8b38047a2495d86ee25727a9c60d1d8f1d0435b86f51d8d3d461048f4f87b614c2702ce051d993d361ba8397140a1ae466b4f4b83b2061a7a4c2d91dd93d1e1ca83348aab15543a04f458912130279bc1231e6d) (q (ReplayFast.packedGroup 6 0xdcc04d82df052d3f76301854e9fb700643c04fd982de136a7ebc0c301820e827eac20904b13f4e11c83369fa3280c3044fcf872e1b0a7dbcfb706213f2e1bb83a687cb0f947e54fcd86ce0e6c0b483589f970f8c52c4fc9873216b431a4fc789be3be27e1c585123d3f062c2892a9f7b15744b14c158a323052132c4890e821cfc37f8c9304ca130a1a0c3411aa718fc6a94fb7841e087401b472185de17e43904fb38696344a7d7c6071f6d35662728e8f1ab2338a7d4c583147d3d564a4858315f9392e334847c9c8b18ec2d28de50b7e36fc2de49518b0e15fc4a84cf58bea33d2721c5ad199e3e7406c4dff87ca0f8c528469781761a5c2754d8f9b1e2bfa6bdc4e31c86189a00fc01f128d34167278cdb15a5325e1f18ba4989b01b46bd419184a614ba00fc01f032205bc1b382f71c952e7e64b860c8323064400f422981aa12120c8c3670452300c17b8e4b03223eba53cc48d1ed91c462fa811f1a091bde1a48e148de712342f4443989ca17c46ff87010eb23a3c67c816106ea3132114c9430b760d9c21c82f71c96058437b8fbd091208a437986fd1d1e254a114c36705ee08a47d9849507b614b43ff8fa88def3ef41b3843905ee08a4725816b02c23ecc4a9848909ca3a3c38087050dfe1d0c37b875d0e22391453c8fc1092a13ec1ed84111d66356c5564a79879629e452c8a55191e15944df4a79883e2e7c7aa8a78973f143c2f58603173e17a42468fc29f8b23742c1897a9f870fac10a85309f83337c2728952845304bc114831699bf0f7c23c8cdf174935ae0ad8d6a99a70e24669401f887205bc26f83671806007c72585e709b63d5c7dfc46b085d007e0b784df003e13627dbc34519f93e0e2718636887310e40a24f518bfe3e7a21cc4391ea10a361a5828c9ea316ec1028fbd1f0617d47a84e018bea38027c1cf830b12160447c4f5189120bbc30687410d6e1bd439c8309174a14047a84f8393ae3dae2c188f09c03340c5d24cc7998e18322ddc5bb0b12160449a45bb9516160c48e4145828a16ea21cc439040912c60cd819f01e6028a21cc3670bd610e47b58f830c020e5c17e863b1f2a3b3c66684b10bd110e621c82fd06ce392c0b08e0112a5392e7db8cbf0a5d15962f58e4a88730bf41b38953157a2a0c27285f10c1a1cfc3a4874319261c541eb862309f6159421c8a8a9c97143c7254e018be2250c7de8e011d1d3ef649d85810b06247a747c4891d1d2af6542858115793eee11085329f5314542898fa89f7313bc723431f85de17d418f4fb78bca14547a940238112008c7d64fb59f4e0d5a7d9c089005a3d4a501c5f10bea17cc5014fb188d633b27d7c21f062d3eb61ac835b01163e9a7d5c08901160d6a7d4c3671f4e00dc0b58f529f4f0c0c18280369f4b0224043819e99a70d6c1ac808b0bc2334a7cccf991f3d3e8e159827899a718f41c48cd306b60afc31a4f6b85fa0e5c3008f6b06753e861ab8ccd0bd13e7e31e83890c6d33b61e4842e92a7254c2c085831255254e4a985891565236667684c2840b081446c4f9d83da0eea49dc93b0b122a4a7cdceeb0c49250e4a185830b0224827cbc2091a8d3e3e17786251df61d5a7c4c2fd072e0d627c1c2fd072e0d5a7bec6cd075d3dee1428ad2803f137c00f87289eeb27e42c289d69ee7162c2df4aeb8b0a2baa484ca210b1224224a1ca9d0b12250a7b7c9ed146a0ddc5734f6b98160d5a476c58311d93d4e1ae8359057a09e27a6c63b0b793cc60ec8f309e8b17941ab4f2f86ca29f2792cd5d0c193c3e28a82110a5d3b2628a82130a5d38be30185e89c0b16044e9489b83b23aba1ebc4e50e021d64262826599f20584717415182a2099444d8a8b08660f241eb85850a5a2b12327c64f0c15226e0a88e05113536c66638d5a924f0bf41af48d786ee36c244dc88f04cb054444d863b04ca235c0a8889b0c763b2449348d791ae054444d863b04c9235e0a8889b0c7610c47cf82dd11ad37161f283e314ad36367918adc913736340a88f251c0a10747878dc51e5e226c2c38f5512a13cbe2c3893a9e4b0544218846108da3daa791c58515253c3e56e8aff15fa3d545754ecd87c612521f7c05d07dd3b2621882dd1f3d36360a88e051b193a5e2c188e09c8b16342fb862299eb0bbc39c8cf49c2f160c49e4d8d82a2363420e8a050dce17c47a2857f0b022a42702cf57086537162c3895284cb3d5c13284349b1f160c4a54d8d8afe16045544d7d82ea37141ad4d639d2e126a6a8c1cf1c2d35162c18902914b21a42c188a49a570bf4664c605066d32261058c879ede323a63ec2ef1aa12bce1b3816f15e52e1e0478186830b0614474858713492b461748d8c830b15fc2c188e482a305440c28ad1126a16245454ad182a206142c185811239081e02a80a682a3081c394818502a22b440c282070e5205442c18af58b0221aa569c2ef06111ca626f83671a5505460c281510b762c1446c442587aa3b220a8c18502a22c14102c5810b0624a20a8c185028b160c2c088de803f1ca400f8d09181602346be836702de067406b80d5084a32bc26b819f19a608142ef814502a207ac5694af389ae176430e4ad3866e0e82103c1850e52081c4a3c8d7124f251c2c38585124d251e4a3858915492b464398a4b8b1222ca46cc9510b122ac246bc5810afe160c491489b8b0e) (ReplayFast.packedGroup 6 0x4046226847ea017017411543138692402a17cc2f9006e049c189500f86c60c5a806c929201e4034492500f92ce248c2ae890e8aa714641ff8552a01b156c487500b843e3c3c651852f062a0f3402d8127006d3a367468626a01311ac21650078a2e153a1c5c1e707160ed2802c58b1c71135621584d4a0070b9c31f8f070b8a16fc29784670a2216cc16190018696096a7ffc36106b60eec0dc89c29ffb0dac170863f07753fee02e8fe49f5b01a47d68115006d34962fc8d2484eb09d4136801e9a6306e404481011a61342e077847e8b6f017c6854165807a042c0bc80e502ca16dc0394ff981160aec06c4fe788aa0f141fa4fe3821606940b24fdf836a04ca7ecc5110aed3f562cf85be9f93167c2bb4f85858e3f527a4c5f51e9231f27c1c3751f053df631d86368cd7114c0ed866a9e93082412e4183888a060a795c0ef075d3c260b7836706b13bae20e85749db715c42174ea38246335a665c4df199531fe2048c7e9c1b0d2c7064e858c7e0b842e24e1d89ca099270dc5ff00da01a42458e1a8fe700643f94e1b89de12ea19bc06b00d217942ee83369c1b01ac03382e704c137ae31d8ece9bbb18fc17085be9b870d947064db39c2209cc7a24da3857e3a2476d4d6b86d63d22004c44f00110dc631d8fc886330dc418c4d5989be3f621dcc3650771025607080949a3b137c68e4ce186c63f9a5b8c06316e131de0d28ce098e706a46f54c4b80c23c2261fc1a713dd2e66209804100e51a7e34f865d00e2001c1194a3b80121034659873100260014736428981023a12143c28705123df24f6c217053521761b7885c93cf391436149e586de18724e4c05b07d5270e0808d4c9373386c305499b8b5638724b5c2b91ced0e3e1c8838f01b1259e2878ea28ebf139467142fb81363caa014c02906e2087c17d852f0bca055c18b4335866a092419d46fb86020c422d3c4010b4e3e12011c3670112022c06380c91b86008a09ccfa7006e04940b5848f027100a62f5802906e6086c16e85330a5e0a6c2f285dd00ae3772051c0f10145192e299852f0a260faa314c5830ffd17be2f285dd066916de34186588b6b137c6d145558a8e17a223ccf070a1e090403d82211b590736230848480f718142a94029803e14447588e310b4214bc1108029014603041e5852d095a15ec73f85c50c263f6427b83eb078e38fc00f85111d6238c42d0852f044200a405180c1079614b4256857b1cfe17143098fd909ee18fc07880f31fbe08243158c8b04c20d9c6b58c8b003e38c42c583db0bd60d544dc8ddd0bde279400f8e310b160fac1e383db00f625ac4e48fe30ebe075427c8c3f173228ec63b8c7318960a8429d864a80f733ac32a87410e7e1bd464989671eb6279c27289cf08f2270a014c5eb003e1444758857b1c620afc2d0858b0a5a14bc11083eb005200bc7ef8367039a18742db85b506ce078c0ce816901b201ec08241cd803e15ec0f683eb005200bc1ed81e313da073417e86f2839b184c64581cd1f8e01ec13041cd89be082416382e91a5a05a40cb811f039a1bec501860d0aaa1d0437a899a839b07344b589c91dd618a20e6c655173e138c1ba813d039927b626f861303da08241a282510b8a11d44dc8157032d26e61ed816106aa37742f789b913cb36cc30687410dea266c64389e4937326e44e48fe30c5235643ae87150b1213ec2728a94937333ac32a87410e7e1bd464989671eb6279c27288f591ea16244e7496792ce321c4dc41ed86ce18fc1738fc703da3eca37dc9ed0df5368e6d184d7006d123601b816b1f590f6624683d8827304e408e4ff785fa2762379c6070de53fd62c08900935f26bc2ad897c9fe7100c27b84ba98bf16742bb4c5b8112022c1ae4c5198a2316c3108c5e9fe33c642e04fe5811a3f927f7c1cb06b13fb630a85be9a3b05b468e4eb989163ae22dbc5110bd60d9c30e85b71d6238c23afc75f0c513fae06082289fd301742964db392aa162455a4047808e36ca7f3c2f706253f961e4803693df042409a49ed93da2ad24f2c9ef174a27924f3c9dd174a279a1eac3d508593f8e4a28589153d27264b58f6f06ee27d427289c88d731ae4184414382860cda7f0c2c50b65356649b88fb128a356449e4e378bf238da4ddc2f51d7126e64dc84e5137528566ed8ed30b81135e26f849302da135c7df84da89af137c50a84d7085e05b46574d2595a6349471b4fdf8b3a38c27e3c5c519fa16fa190c5f1064233aa37dc9b50df62b524cdc993174a266a79fc40b082e2e32188c6071e7d0bee29785e506210be617c82fb006d0c0617f8300895b015c6b744a1895a12842f44f19818603142d94e7d8916285267ec46709090c06180803699bf11942424b9f8be22e7a32ac5f10ca931e60318f18989f172424a4c2388f213fa571c607091e0c042f44a3b989e31e41d28c2292d725ac51d46298c5239f457184e515dd27b654083df15a927663038cfc863304ac18c496b93b225aa337c0650cdd276651a84e5147527264f689d913c6272466f89f49dff044408985e883c707a40f14a1589be13524b5ca23146a28bc66f8a1492cf25ac4b1896912ca259c2728cde9a3b124c26b438786e6144413985771dfe0e1c0b784df1a3a0d6c16286310396370a77fc5eb1f8e0e1e13985110af615dc2368eff08590e161c2838685bf)))) (q (q (ReplayFast.packedGroup 6 0x100c1e38bc08e1b2f3422980ef0a6a0a742558baf00c206cc11b8bb705762ee43a7870d0b3618846eb42378366018418e8cbb1a8234a434e8011046d32ee005800d1de10956077829d05820af45db8bb904aa2ed434d8cbb20fd3b7e5e68e6788ba117c5e18dd789462f2225bc1a7035212d65d7832f177d080e04185491786019406d80c50182030c05e820316d203f407c90a1178e2ecc5dd844f053e09f484c8d36840715245e18bcb01b600fc20780730cae197c10186b3177612be14f907e8407040c5e38203089e114c5e185491799080e0818bc7007e14d41018e671785080e07f8bb301b6017c0418549179a0aac3a88717175e06ac25b420181f62da401f80ff1766040c5e380db0186069c6eb8bb7040212bc25a420181b603ec5b48103178e03fc5d98dd7176e069c01f80c304062f0c10084b5848a0c6c76f8070840703fc5d980fb16d2040c5e380db1475080606d80fb16d2040c5e380ff1766375c5db820104062c8c25a44af9646113c2288bc3095e2f226ebc083034e0a9c6eb87511e0a0c6c2288453177a2efc5e48bcd214f0ec46ba4267853e09f4133508f836a06ac5d78bb30292423c5b4431185822c8c0188119214e17a418886030489429e01882c10a8241f412244b7896e2f22653c451194d42965de824917691b7e36e86df1966344409a90a3802208ca850c06701f6036284fc083055235026c3c2a1054e2eec6c38bb89c9b34e4726509d80d62c8c6b48071176a00e40fd8041006e34e45e0509b977a0cac5d75099834e425284bc40b179542560a68baea1270fdc848c53b1795423e8408bbb01de00fc03986570dae342c5e6846d1fce2f12846c14b175d422e0748072a1130a8c5df508784ae2ef2842c0ef0905420e38f8bcaa1031034710c15916d110c615f846d0ae216cc21784310c7600d42668e2104f141fe13e82cca0fb0c9c5de4f1581063c5212ad07904a941ee0ae8bbca0f303bc157840d1a9541de6768bc0a0eb020c0408bb91ea70d4c5d8434d8542018c68786731a6e07cc0fc870d04f62ee42cb834d06a6158c1a78f5284ab2da412a8bbc9a2b000c0068d14a0e702142268074a0e301dc5b4471f854a03bc83882cd0a6e113c38f872d18f91c7e15280ef20e20b3429b840b0e3e161c2b050718a6e102c22786b11a7e0fe2685cbbb054a03bc2068d4b176e342c6f1c2491779342e5dd8bcb081a0a9422780ef176a00fc03986570cc21b543788de30b02342a837c14f1779376629e83c108ba0fea338c63b01b2266c3388dd8a0db0ba42e280fd04c53f062c38fc0a0770b7481d44b58952127c2f444af895e12d4683506b96ee098a65ccc8f13f925ce1b28cb8913b28bc44e812312e524a62c28928a02318ec80d4d8981d236248085069829e2c5a833c0530261419602d8130a02310dc8085063a0b60a62334c66908fd39661558e58a00f167480350618db6312c00983f4997332e40e18356a0bb09cc14b504381ee337a74ec2dd1c1308241dc4ba18b0e1614487481b881a10145d048039d620fa22fec50f0b4a37942fe84a30a991e463c8905d1d3a38223c8c8030f22155c045881b18be16142bf881e8f231e4416e90428f233a543c8484d8b0a1604426481b8b0a206a82fce9120b2007c2f2904e9b83021c0458dc0a0b7006c016905aa0bb0b74704ce951c1211e2774cee91c9d416e16e822aa0b30d8462d4b75881e2dd282bc2fd18b53a9e045808910c30bf465c48039006022c04488611dde179465c4861a07a3a9c4305043810e022c821505584ba3c1c122505384aa14ba74ec08701163a72821c365052d200e428808b2086317c401885aa0a3022c0448397124d413e046808b0af541362f184baa09705ec0ee429585ba0a52824c36b1c0d369604580891b49411e0458089208b0d841ad4819811602241b1881890071564401504390c215fc42850418916137218cc217063140fe288803304e60c147088db7197211b40b9842ca07b022c0468db6814309cc1b283b9053203d4050503b86de085c1494d7f89de35fa81bcb21206e2d8a69dcd3b0e4d40e630885c4a06f10345b050358bd617b481a89770aae25e281ac5eb0bda15742ad89a29df704245b645cf8e363bec2e785288d5f17d43578ad2a0671614526503183ea0a841194b9981d22e62817c43b1d7940b62fa89b8a05713cc6ec48c7918e048c55f4d6780a2359a814c58514b1409e06a861108ca32b2812c5851559408e2d685bea0430b5411e8260a03f16a44e14f99837e06e47cc501d81360a6a744ce8904f11bee37d803692d711cc4b5501b8bfe13d431b4fef838a3fba0efc4f903bd02ee02f80e7053e02ea165c2cb1ad12dee2728b7a812305fc02180df012216245fe40a3809a028a6b7c0551add317e28b8c5e9bab0cf46ea50198b3a37b280bc08b057e270a11ac2ad046940562b882789a9711746a5501381ba01ca774cee91d5d1e6e428879b04161eda086c10d0269403623584d31da135b625e8174859735b41654d53855a1c5a676c46119d9314e619831d18a5005600780151a1d31f62c18596924b117c22984fa86470184031832285b30dac16c8292924719ec4f747878696354a3c1c2c316ed0fc602e83f1045511e680688df1252243c2ae89230f0e1e0c2ad892513ce24ac2f88f0704123acc63e847911e1) (q (ReplayFast.packedGroup 6 0x8fc6da8bb68513310c5dd8033091e100c8378baf020e128c5e481b5026632cc167853520de2ebc08b8b230d3e2edc153854902322f345d8845f0511310e65d8bc7004a00ac03a8c430206307c76f4cbb9bae0a0c01984030a6a123c8378baf022e041c59181b508a234a40408cbb17622edc08c82a6988741bc5d781070066352c15a82b705662edc5df8bb9080614d4762867d1885352e8378baf022e041c012802b00ea036439990a101b603fc5e38b691766069c0998d291966000c32e81bb00e5329e75a8bb68db311bc2348bc9097e2f12343c31d046115be8408d4b16d10fde012802b00ea036c14180d908ce2f1a155c53717950a9e2a1854b0bd1045e14e811707ee2f3401882a70556167412242ab854e3ad45dd82a305550fde1fb82a68aab009401580fd1b2d045e1538117179a0fde1528d20865f0cbc0994117854e0a7408380310aaa119c238847308da2f1c5e18bc9178a0fdc122831b212e045c5d78fdf065f32d47f3411780620a9c14e83f7048a2c8c08a811706620cbc5df8da31be50fde2aa8471178611b45e283c508e62f242338bc7054e02e40838033003a00940158b230a6a2f2c20583f70db21a0c7d38e9f0a82046c5d8455580560a74012807501b20a9c019801d00622c8c7d3848f0a8209142d982e9072e42245dd45418a82155225cced918160d7a153c29d004a00ac0188075176e0a841538bbb1772329c25c82e304f112e65db82a717720ab45df8353006600ac012801d1f4e0abc5e68031164615bc3438bc9091e3d0c25c811c8d0f2edc1538bb9055e2f342b88bc5055a2efc1a98bb105422eec0158ca7004a39ec5d9859b178e02e405a810709f212fc74f86870e1e13aa653cbb7055e2f342368bc508e22f0c1e28473179200942cd8bc7054e2ee41568bbf0172041c1a98bb11d3e1a1469f90972125166e1578bcd00ea119c6c3451b8c6617742ba44b38356329a1bfc539055e08cc35186f10d92166a11dc51b0b162c8c11d8baf0966180c6838fdc847714d41bf823b176d0dfe1bf828303e600b403a82af202a020c0428bb9178a0acc0fe8469176a42845b482331a3e195c6b45015855e114c14181f31a1d0dfe0168027036a069c0d98bc917662efc2378e7a864f187c5d981a70636036c05e8bbb00ea01bc0828bbd064e2efc85483a506fe1b146a48249215537ce1548bb89b3b06cc03082830cae002c38b82ad054634845db472b8a6a15243958bc29a9b00fc625c247176931263a28bc8983f0ae46a64b7181063672527cc4b07e908d618e8c1f04691cde6888c4280eb0b2c03a8feb178e06ee20b8bca80eb3fac5e3807508a22f240dd83d189462f0a03ac075059741ec5b4407580ea2ecc7f58bc7050631245e481bf80ee19840d1c6f10e8901d67f58bc705060b2c0df8bb7034605640dc81bd16d22ec45df8081055a01d2141c0e901da0a0a165c53505962da40ac8bb303762f0c7f58bc7037e2edc06a840310ae0f1c1e88bc5010a39c409e8baf16e22efc0e181cb176213745e484bf149d0b2e29a81bb1786068c06a82cb0806215c1e38bc51782021439b42cb837e2edc156822f177e37cc1654737808216da0ddcfeb178e1cdc5d781bb176603b40e08bb10102068c0df8bb700c6071c5df82ad03922f2480a8b69081a329a80ac737212938862028dbc8e6f3fac5e38737176603b42279015177e070c5d88289037e2edc1508bbb1fd62f1c39b8bb3089e03b451d8e20a02b3fac5e387371766113c07681bf176e0ab484882368e6f3fac5e3844f037e2edc0ac81b9037a2da45d88bbf01d21cda710d08716d137ce68b8076989306fc5db81a30392072c5d78f05177d2dde42b8bc4837f34840df82cf81d6039c141ce21176506fe5bb81a301a62ef4127824916d22ed402f8283037e197c5e486b31be62efc1518e83178a42645d781bb17660e9462482cf06562ee413d8bcd03fe405284ccbbd049e37cc0df8bc916ee19dc8568bb3037239545b64df396ee19dc0d181c703862ebc72a813496ef195c14190b086570a9416842839796348419580d301ce01dc6b4840f176a2f0c5bb8549179a12ac1418bae8657378c5da8d2121322da401f831b01ce01c432b867705962ef41958baf1a4e42ba165c1c703860b2c5d742aba0fa2efa0dfc1cb037e37ca141c2ab037a0a0c5d950b1a1322da2155d09905560204857cbb1037237ce8568bb285572da45df82b1215a2ecc0dc81bf17622f2422f8df3007e2ed412382ab01ce2eea6f9c1bf1792117c15880610346348c0738d219d6a2eea141d09903962f2422f81c317622da4072828305110b2e6908bb084fb2da45df83a5054603946f18bb5007e0b2c13d827d177207fc64d8c8b04f22f0c29a85711be62f12856cb6901ca2efc75a8bbb0e7a1ac46f18d49215735a45da4eb584962ef2155c081034642ac6b2428381aa03040668b6901560aac15882a517722efc5dd8eb5038e070c5d98baf1caa091c0cc8bb4800f343c38b80070505166e157844b08de118c234859b17922f1c5e2841701d241cc2748482840703a42db420185562f3414f8bbb04060802736c40f017202ac14e83c5215a14d45bb8bb5007e39b2856c0ab1be642ae01f90a4a1530a8c1588bbb179a040c2338d8aa10709348418bbaa133093c5de4db59b6a04da83fc4151de3) (ReplayFast.packedGroup 6 0x2ee2127c469178a11bc5e48471179a0b3c00a824504aa42c420b824e84ab06d40db84b4849f017c04282a508963ccc2db8e7100720f1c6574249977641f45df82490112249a124c4b706360b3c00a82fd06fa1b143638d491a6a42741988bae846f1444298413581ca04765d9811b82b62ef208cc283178e036c6e3411780ea01ac7fc8bb90cbe1acc32b86d500be1e4406c8d8b05860b045dd8bcd177e0b3c22c8df906560dec72c40ad83563a0a015c103183d00965d98b69015a02dc05c802500d600ac5db8bbb177a045c5df90a706361a8208bc0ad016e01ac083cf05176d00960688075004a0ae46ca40d18f222f2a015c06b00da2edc5e18f0308aa2efc5e286311802041a012cbb316d22eec012844b00ea03640158bb70232046c193831b016e112c03a84f7022e12f472a8bb101a204da08dcb69004a09f45e5411997662da43188107022f30045e2845507a100ae3978f03177a0c6c5df8d75076600ac083ce55176202dc62284bd01a21cc2015cb23188a132475f402585860b145db8f03177d00565918033026a2f0c08e8bb10232046c00a844b08ba116c22a8bcd17922f1426984350ada17a43168c00802b04745d8906f175e045c0838025005601d41248bc9046e00545e6848f08e603641278bc71cd2367c5d98b831775093e11b8249179200545e6848f054e41bc5d78117020e093c5d981a70db5093e11b824917920a9c09a8bc302b242045b4824f0dc2198403b424f826a2f0c8408015179a09245e48473023a2ec40198fe705962f1200ac23704922f24012811d176209545dd8d9f178e04d45e1824f176e14f4153906f175e045c00a81a7176605642b74255826a2f0c1278bb70a7a09245e48237054e41bc5d78117004a00ac00a81a7176605646c98b6920f22f1a11bc24f176e04d45e1906f175e045c15583f706222f3429e8237177e0adc15e8bbb1772095434d8bc70d461b847438dd9178a32745e043f781ae093c5db8249179204d45e1906f175e041c0548283059e2f1c5dd8cbb05720acc0998bcd177219fc29e87368623093c5db906f175e045c08382c5057e2efc5dc81b3063a3642155c24f176e09245e4811d176241bc5d78117020e134c5e2808505560c445e682c5177e06cc6c04311855604745d882491792134c5e284bd049e2edc09a8bc320de2ebc08b853d046e108c5df8569057a2ee2155c0d704922f248378baf020e02a414182cf178e2eec65d82b9056604cc5e68bb90cf21b9408e8bb1026a2f0c25e84d30e762f12127c2ab056a2eec167906f175e0b045df81b305762ee4041824e855709245e4811d1762046c08c906f175e045c083803116460a9c1558bcd0a82123c122831b1a5206cc1888bbe85570aac1fb8b69026a2f0c75a8d0a87ef04d48418bc2869b11ac165c4d308590aae1248bc9054e41bc5d78025005601d45e38d9308ca2ecc06c81a701fa2da41248bc9023a2ec409a8bc320de2ebc08b81070db619bc0428409178a2f042698c9c854f0094015807501b60a0c06c8465178d09261fb8bb704920b3c6904249823a2ec412483531772020c1a6424f822e0b2a124c3f7176e04d45e18025005601d4124824f01b60a0c1678bc71776307c15a8bcd05560a9a127cbbf049e04d45e1810720de2ebc1248fdf0d021b8433d83f7176e06d408e8bb10232018408b80311a52427c0078bb907f60aec29a8e3b0489093e12481351786041c8378baf1fbe1a0437083f7176e06d408b824b0a862eec1fa82cf001e34a2124c3f7176e41bc5d781b5026a2f0c08b831b1d6a2eec5de82cf049e09242a18b69176a00fc03986610aaa16dc37085351b31150e1278bcb081e2da21fbc543176615145dd813517860fdc5e6853d20de2ebc08b8bbd0dbe03946c346df836a00522a1c3f7179a15145dd906f175e041c2a182b7177e0c746bb8da71fbd150e09a8bc307ee2f3429e906f175e06d408e8bb1022e00942a18283178e34c45e286df0e690fde2a28bbb20de2ebc0da8117020e0ae41fb86db091f04745d88033091d361e12b8b689a9714f400a454b9b4e0df22a2c2cf0a8741bc5d781b5026a2f0c08e8bb1022e00cc00a853d179a0d34247c083010a2ee45e2846d0ae205cc21a434da0de2ebc08b81b50597041c36d40159bf600541fd411d805600948378161006600747d3811c854f04d45e1906f175e041c012802b00ea036c14180d9178e11942308bc91be22f1209acb23054e04d45db854b0a863d0209ad06f175e04d4144c1b51bad04d6019802b004a00748378baf05120c745df8117054e14d409a82cb00ea0d345dd8fa70e662f1c1418f1517720d4c08ec48f02390d36153834d0a7e1514019801d004a00ac0188b231e850d3608b82cf026a0a9c29a8f15177241bc5d78289063a2efc5e6834d01023d4a165c2b7057a2eec5dc82cf1e2904d616580ad016e0a9c29a906f175e045c083813519661a7c5db85491dbd32ee8378baf004a00ac03a8cba854f00cc1538402997736fc0818bbf1b160c745db4c4386a62ee22aac11719162ee404185b6854f41bc5d78117020e112c237846908c62f245e28bc7036a021414186da85130a242378bc920de2ebc22581b508c62f1c1418107022e11a45e280851a510a268378baf022e00cc03a84030a6a32ec5e3828916d205642aa8bb3034e))) (q (ReplayFast.packedGroup 6 0x1d208cc00720de2ebc0d38bb31cd206d45e480db20f62da403b908107a1041e0688bbb20de2ebc83d8c7916d103460059075002341bc5d7800701fe2ecc0d380db20f62da402f8f16801741bc5d7800701b641ec5b48bbf0366041c690800701b641ec5b4906f175e2efc0d98107002241bc5d78bbf036641ec5b4805f000e036c00587170cae00ac5e080d1007200fc5da801583f6001c06180bf017a41ec5b48015048a14d401b8fe5078e2f145e18647179503468378baf177e06cc83d8b6900be001c06d800b1a4500ae83d8b69008200aa005cbbf20de2ebc001800d00162ed401586571a3e1a1c6f18bb68057001c06d907b00e22da2005c2c720f6082412e80070022002c5d98e69020241ec5b480831772003c00182c701b6322c5e5841700e6195c36b872b0b81002e83d8b69001641bc5d7800701b60662008d06f175e2efc0d9800701b602fc83d8b69002a0c6c0088bb70056020c042800b17722f140ff80d117823fec5da81178266345c6b440d18056002c001831b20de2ebc0d9800701b641ec5b480d11776040c5e384131d1601ca068c02b00160c6c8378baf0366001c0688e691766152c09940d1863641bc5d78ba920f62da432b8b9880570c6c8378baf0366001c06d907b16d2017c38b865701a200ac5cc8bc081a3001c06d907b16d2017c5e38e6902062ecc6398bba805741bc5d781b320f62da400380db017e02f400a8b23177a0c94196802b176a00fc0dd85b6805707ec7264011a0de2ebc5df81b3000e036c83d8f0516d1001e0088007178600ac03ac289175d00ae00384ab1785004608c8bc7022e001c5e1802b01a22edc150907b16d20b3c0088bc10082104c2db8d15010a14d45bb4011826a2ee40458119178e045c0038bc300da00ac0688bb7054241ec5b482cf00be01d41e380111a8202145e284691cae03645df82bf179a1c340688bb70f2614e45e54011826a2ee40458119178e001c5e1806d005601d400884031cae03645df82bf0e19004634e907b16d2017c01582cf022e03445db82a1000e2f0c2348bc5010a19b4341846f17923a0c35682d10746035c09a8bb900ea04745df81f90c3e0e8418d835304622ec400886d902cd07e601580d1176e0a84167907b16d2017c08b8007178611a45e280850cea1b242388bcd1a6e09ec06b813517722c8c2cc8563093e12a4744411d805603445db82a1059e41ec5b4805f000e2f0c2348bc508de2f2474186ad0e7a047209ac119178e045c0038bc3005603445db82a120f62da4167805f010607e478a874f1a8214d43558d4917322f041e388571da62f141358bcc8233001c6d78bc2822f001c5e1806d00ea399c5e681171792114422b8bc7178a34cc2d48856822f0f44003c117016e41bc003411781a22edc848907b16d200ac15082cf06222f2a003c117178e00ac0688bb7054241ec5b482cf175e2ef4003853502322f345e5831108b62f240ad8024823300ac0688bb705420b3c22e8d4a800f00ac0688bb7054241ec5b482cf00be04645e6853d08ba1e4c0034119822e33f45e34117805603445db82a120f62da4167840d089e424432040d180560b1c83d8b6901a20b0c5e68119178e045c6858bc2822f03440158119178e0aec5dc82cf20f62da45e58417026a08fc5da8857022d04d601f80730cbe1acc257411981a20aec5dc82c3179a00ac167907b16d22f2c6f18bb50d4e12bc2b185690d622f146a48ced1bde2f0208bc1fb005641ec5b480d105762ee41618bcd053a035c064806b002a2f142b481171bde2f0402e8037078e0f345e1857d081e14dc11f8a7681a301ac03a8119178e34cc5e280d1026a2f0a068c119178e01ac03a846301a104d608c8bc700d601d409a8bc908ca034606880d8826b04645e3806b179600ac83d8b6900ea1e4406c8467179a14dc15282a70c8d0466035802b058e41ec5b4807517961e4420b80d9026a093c5e1871f179a09f4239846d048a2f245e2831b04aa426c1978fe7000a1b843308118826b2f2c09a8401178504d629a907b16d2105c01582cf0e3e2f3423682ca805700ac5dd4119881a422a015cbcb194e00ac3c880750a7214ec5e68bc305723132015d07b16d200ac035806d026a2edc5e1840f177a09445da81f5007e01cc32b86d71a3e08cc05c83f8805700ac5e6879100ea0c9c11d8bb70aa20a0c69680d91772046415b80830d362efc34e84a31cce3a045e4423b864e00ac5e6879120f62da403a8d8b04762f0c1238bb5026a0cc211dc2b50f22005403a873308d20ff45e38bc506f600e411d8cae86f741ec5b482b50f2201d43998bc7082e422c6c4865f17821c2c2b0852307d10c9e1938ca6866341ec5b4840f007e112c732432780562f343c8907b16d201d415782831a5a03645dc81190d36347c32b8327178611741884327a0f62da483f907b16d201cc0208ef085070abc3c8907b16d201d406b844b05060c445e1873308de11a45e38bc9178a105c839837f036206dc0fc8bb118862efa188c40f0c810a0e83d813516d100ae3c8907b16d201d401582b9178e0364141841708e211b45e182cb978a35e4370866120f641c2155c353177d0a9e0d581b5211a2eca13ec2c7179a11cc5e480650506112c0fd81ff176a2ee414f908f16e1093e5dd82cf08e211a45e68bc5049e07ec0ff8bb51cc6) (q (ReplayFast.packedGroup 6 0x1a2466886fd11b108d60d98234891b28ac2c68a2c888f22dc5828a8e855b267443e81d912d90aa615682a91851061e223818688ff2c1446744778b3e35fa19fc4f31cd506960d2833e802b040400a4165834a059222ec40b1035039e1b68f9c8177020c05d407781ce01da1fdc03107f50bee1b682fa87f30fe43614459889e38820ddc63b0375046e301811a86330d2418c44558076404a21ac6030aa50e2e0bc8fe284770d0c1c54023805e008a0c4c1890475108e2ff902a880303dc6fa43ff8c7e390a1fec36709190fee00e84d687f33b9472240238036008a1fbc5ed13750f461b08cd286fb118c68c437ba0d6098219fc0df209504360d6810c8507018c19f8283045e348a19fc6e10cc201c2198c1e707690afe15f85711c150c962ef8c7083073bdc63040b7816e26c44bd84cb0aba156c474837b134902de4d8818306ea02dc192833e8307060c4d985ff0c7602dc4d8899f0d8618dc4d584e30be633120c1c0b71362267c19289710c3e0df46ad83310e821d24272868b0e2a265c24581511c26410443f816109fe060c4c44331936202dc4cf8d5d1ab502de7c083310dea0c944b8899f03b221fc4c8897b016e265c5d283df13110cc64d887b10f661d041e889ab13ce0cc21e8c9b10be61832192c3d11efe269471c814506d63a14233832487a338e42d587b30f620a9c31f8f7f134a0bac2e280f71ad605121e6c4df15e50e362d2838c86fb138c1be89b086ff0764774437d86fa25c41bf88e90b0e26941e6895d07670d141d943cd933e26cc67c875d0e2a33a4014887e86ff267c4d982dd06fd0ece1ba82d086ff33ac32a87490b161c5471285c086fb267c4d9863f136233ac32a87490b161c5466c84fa86f700944d5433f9d8625c200ac46700290cc667589b2865f0dac31f8e06865b0b04645835685f30cfc17c812d19dd0cae0d58bfe864f0d9c26f816f09610c9610d8f071c1e366c53e42c185820912188c1c307410b962bf891685a30bf471a42b983de0ae2167c44f08fd0b2e28085c71d4a15da15dc65b0af50ae617283be856b113c51d42ab88ee139c6d842a7871e40444cd42958aae17cc6a34289989e18320a4c14906650a0e22d83fa833b1184216419b88ae397a029c19d00a6066a0cfc05900aa067a13eccf11fcd09ae05e80c703e1099e11c89d88227044c7af425586ca09cc81f83871ee1093e6cd8fe106ad09262c2858115fd05d671382250a61043e0878174847f014c462423b821e06e40ba42158926124410a42338b3e08c62ff863b0c6908062c48585127107fe54a8589127907ee1398294825f16142bf8a9281a304bc06841f984323d720ddc59f0c69066631d82d52045059e5698cdb1eb504ee09d82fd1e8d04de2d18dba826b0bd419f812d062904ce17a833f1c69047619e8cb0823714641ff854c82330bd419f89d8822f0dbc10b8dd4820f0d9414d40d18446004205ccf1d06ad02de7dc8028813f17b44f24075885615d201fc27318bd00e6139857a805703dc04f402584363c1a00ac2c51cf1002e0768dd2800f13c47094005802a2edc75a8025063600545db907b16d2046c00280b9000e036c5dd8105054a0a7c0058bcd17722f0c5e58c8b1cda14d42a38bc51bd215cc83b4025a0de2ebc83d8b69000a001c06d802517760a7c151800b17722efc5e18bcb081e01dc1a986571ae62ec2012c015176e00148378baf000e00945dc8201189500960128bbf002a2edc8378baf20f62da400380db06a62ec46a68d26804b001c0818bc7002a2edc8378baf20f62da400280b9016a036c6a680710cae36745d44015977a00141568bbf055e2f3400380bf0b362f1c1508bbb20f62da408d8bb301b600545da8d690cc21bc45e58417004a429c6244025800a41bc5d7907b16d2001c06d8015176a35a432b8677016a0c6c09b4015800a0a841288bba801700141518bbf053e2ee41528bcd05422edc83e8c9a800b001c00580251786001401f8e68800b002c83d8075000e041400a8bc5176600945e1906f175e2da401c8bb7000a195c33b8d1f10ae14d48518730802b41bc5d7907b08b2115c00a4005976600e45db906f175e41ec5b48075000e041400580251786036c038802b000a2f0465085350d3e32cc3984039a14a41ec5b480751776001c06d8d690cae1a9405b8039177102de32f86b30cae1b5403a8bbb016e002c0128bc3000e036c6458c9b0a6a2f3419582cd0e7a0e8c13d8bbf1fae302c30f85630b2901d60058007020601d45e340b7801602dc8378baf000e036c83d8b69063603443508bb681a30c6c05b906f175e001c06d907b16d2378c5da8075178e39a40818bb3022e34d41248e550d66001c03a8bc702062eec7348bb30e7a0aaa03ac025178600fe2288dd6804b41bc5d7800720f6113c22e845b178e39a400acbcd004a2f22008c2f7201d002e00a81190cae1a948378baf035a2ec40058075176e41d40088bbb06a62ee4852803983ee099a00ac00b00ea2edc83a8011177641bc5d7800701b641ec5b4805f1a4600e40028041007e34a45e08bb50636005203ac00701b603445dd80750746186c00380db20f62da403881190006041a03ac0d11776002c8378baf000e41ec5b49075020e06b40da81a717622f245d98e690232195c68f8075178641e45e68d75063634346214075a0de) (ReplayFast.packedGroup 6 0x9be1378292900b0e4c1ca809e8d071a0c2de412983c604a40af4801941a157451447ff8be2139466347fd8c2616fa3fbc2c70b7d1fce120813f068a34aa3f8cfbd12d91d862ae87608fdb25f42ae89a88397072c04f47d59aa23b9a3dfcfa9120904d610e81348f672b0c3d8c9a3160a23223d7c3651b65044e0898e2e8f430bbc7cb478199ae02da068c2f701a238cc0b5869e8ed7167471c47618afe29fa25cc57f138d046e2c5811a86770bf40e481c509720cea328c59f0b7913ce1a59048887f09cc1d5423189e6027a0f7c1ef046210ec21b8be48463315c2218be883df2fac633843f18b103660e384ba80d301a41c4904706c218f42119011046203640f783ba81cf0b9c1c490470c7a039c118c423046118ae315897680d301a48198a5c80d301a450885851415006600c86508c4f006431344938032124a316c0190c59158600c8560841b00641064569803215a200ac01900290be600c82f88e9f006456842bb80320aea10ac019042905d600c817482270064089473d8032305209bc019026d08c600c82308e77006469947378032393239ac0191ff519c600c86708e630064713472f80323d0a395c019204d1c9e00c901e8e3f006480b471380323ed2388c01913850c4e00c83128e1b00644cd470b803225aa37dc0191ffd16d600c85b487fb00641fe4139803204e20f1c01903c51b7e00c8fe4870b00641c2430180320c021ffc01907fd1b6600c8fa68d93006469646c5803239da355c0191ce51a9e00c8e7a85c7006417146a5803237da351c0191b251a7600c8caa8d0700646df465b8032367a26ec0191b29036600c8cce819b0064656409f8032036201bc019006d01a6034806da05229ca034c069013e01b42c2868280db17fc31d8fb90a9a01b45d0409f8bfe18ec5298977160a22847dc85890b022454538806d8b3e09cc03640698cb601a45d082f70bda17fc31d809f09c213bc2458d7f0c6e3db476084dd06a640ea034c3630bda17fc31d8a7314d622840ec80cd09de01a2066c63b1bca3e5453789c50be6033232dc65b1742006417b8fcd0846206417183630bfe0dc406c809b13d9196e529865b1f72299c34e8a7280db01b431946a185ee0d2442e469f8506384234ec217022e004438889c48d0f1534314468392ea2c1444f465b8b1224522a6c5850a9918a63148a52873f0e7c172c58705c918ae6108aae80db372c0368fc88a9b15fc52b451b994a15320ddc0190b3e18ec2de85471d26146c2ba8dbf0bba06ea314c58114e1135616e854687ef0d9431543e584e63d1401c43c19396322448d40a7814e319402a8236875b0d24658433794c60f9453943338032124c26a8036864b0d9c3d742838032196a067c12700323eda036c51d201101ae00c87291c2609bc24940199c1a0062034c4e10c39019e1b38f10804f113c1fa401980d20d1400c880100d20a0c00c87bf019e019c013806d00d6086c16e905480d700643df806b00ce3d240348fdb00321efc03682511c1e18a2036c0190fee01b42c3878105ba0c942bf87fe864b3824357406d80321f54036806b00ce155c3fe8ee50aa220142c581670412082c12e82dd0f010a0e1a487a0815302a403940cd9e4a3e0c73740bf86ea368203dc1ab03b901a63ea8325017e03345bf811f1eca00643b0806d00d601a403387ed0fe61c4c095876b03b233a46028c1b182e2df403d84ff08b606d41e080410f7e03a414140cd817e2dfc08f8f650f422abc3f6407b80d601a4199833706ea0064036806b07521b3c3a1807b0c1a17cc3fe40bf8d0600643df8f650bea073c3ea80cd017e01b403487f303e23c94271869d0f4238542f385e109750c961d683f700d201ac1998375064a1f540e7806d0fe638fc2718ce687ef3d945bf87ed023e0fdc55787a087ef0cdc034806b064a0fda1d6c69f039e3d9400c87bf0bea18343a086f50fda2e943f88f6500321efc2fa87d50c1a1d2c36987490e2a033c066806b00ce386c3f983a1100a0ddc5cf84ff0d0e2e24617907907591a7e3f68b7f023e3d9400c87bf0bea3cb234ec5f50c1a1d0435b806b00ce0bbc1848f851ac11a1e036806b00d2314c604468380d63fda33ac27706b918ae1398e3306b6176c2f282fd039618743158e1088bb0d542f442b986960ae21c7c38f175631fc641439f94e2160c48a438f984e11745d342a7873e4042118c2a7071e08c2337c397037519b621d87268cbf18442de465181123c82323cadf09ca2bb2267d061001e293a1eac4cf08d60f52320c36506ad18b637986fa8c4f17a4249c493092200da30dc453090511b601c846d1c21147e28f82710aed177e1b2905c8b8f0dbc75440b981720d7a2cdc46d1db5165652a8a8907c62a8a2bec3890ae70d841ab456f991e32547ad4569819610a426c84db1956178c2be45618c6a25ac31b4555807a0394038455381060a7c6a0454b810601fc5f045478c763f522a2c2731fb115062a08543954e16244a445418b0e24a228cc9511ea914062fb84e50c4d13ee2c28a9489930b741b986150436132219fc5ff078e0cfc20144f7827e0d1471d44f18aba194476644d7804a28a2269c46d0859132e10d82dd099314cc2e28401020d130e7b384c2896f0ea46af8d5a896b283c2ae8a32895f15fc05b420d841a086401b448f998241920c0c1810d1a))))) (q (q (q (ReplayFast.packedGroup 6 0x39e186830b04ba0dcc282827b023604cc03482dd01ce124c2ab8a710ff21fd44e288c5030a1482249ca770afe29ba12ec30b061a09ec08d813304ba297c4e08a610fd61fbc2ab8a5d099618ec31f8a65030a2832145c28b05250976185830d023604cc3f9855705ba18ac264825c861b0c2c186837309261416014863b05ba086c80e8fc68927156c2ae811b0925039e6ee863f01ce3c647e3430d8616046c099850509920b7412ec21b14fa322c12d815d04b90c2e1868fc5003e0c34185830d0b6a04cc2d6430d8ab6046c18685968b1f0f7c2ca430d8ab6046c099830d003e163c2fa8d4f024621c42c188d08b1f007c2c7430d861a160c56546ad980600a233ec9c70b0623ba2dacf0d114a048c18545ad960a220a2cbc0b70b06239a2c7cb05111914162ad855d0f6512e60798296896b12d44878581122d12d62c1858914ad121e5ba8b73173a10445d144399e7e2e3c2078c60886b276c2c488fc8783162c3fb43158c1a1d0437a86b70a1e14b478383db041231ea08dc11b004a0c521ddc6b50d7e330a18ac11b12ce0c52198cc8711b90c5608d8f0f0f220fe478382091d66017428785eb0c061cbc69c82ed12a633ac67b8144861729842c1891085cb23cc2c189e0843b321c0a2418586ee15bc0c28d008237046c3c883f8830b163c107411b830a1a8408d420f991e1d2c369856f08be3d847e581e78356350a08dc11b0ec2092208dc11b030a083c675874b0da61cfc35f8c930e821adc13d81e71c9e15bc22f8f611f9606ac07582a5059a1ac433d821d0f561ea469b421d99ae27bc71b41e7830a046c0f38438841f04cc70289f883cf0d940f3411b830a0d9413d8535026615740f38ceb0e7e1d2c64986d30972046c2b78e4f08be3d847e580eb054a0b3435686d50afe165a08dc55d19d61d0435b85f110021fc45098ea305de14144498739090e122425a8e471ab2138c32a811b02a1079e3c88ddd1d0a249c170863f0b520ec41dd81e70e2106160c2879102270d242f682f719623384107821d024e1cf40894185830a1fb46c781330aba0f020c2c3150a6a0c2c172818486170dd48028b9e85cb15741724185830a04cc1858330862b14d40998435062a0b944bb830b138910d629a81330aba0c541988185061733ac39f86bf19261d0435b82ef190e0c2c3df8f5b1c9e38dc66181b513de19f476b433191ee160c4fc431586961e443c382e71b563fb41da83310e4d02e61cb80b8861b24442ad89328343015402c81a08293078c0d041338266252c18681490f2218ec1538423073a027c18a84350436051221ac34520d90c360a48423054e1e441ce809f02660f2c21a85ad0c760cfc71f874f0b7e18c42e28d1901fa0f6c4a58345027e057c8368e35023e082410d82ed061a1aec37c88a68b5b052409984350c021e4431d82a7084614cc2968fbb0e9e179428987310b7e28540a08f3b0c620cd21cec39d0b5a37aa21ac1330bd6143c5718241086a250228ac5eb1d7214542da494b8c0e17ac3c88e0f1b9a241c78782fd0e6d25063c88f07127b3c3c1108036925324a45558589129924c62c48974925316042c18478920f17ac2888ae29147100445148ff942e16244814105820a04da159c27905663b5246ac5a11da1229e24d85ba914737d407a8ff08a9f340c24a433d8c0a16a4121854e862b0cf417a821f194614bc18a8513139117be43885891161052609985ef02911fce4518a5f160a25e22f7c79105ea0c4a0a4c1330fe6052401485ef135e23542ad8a65160a229a46acacf160a23522f7c13f068a04cc49485ef11fe156c48349298be218343a086b707960d1401085130c9614b47778eb104120f1c71f84e31a0219541ba858b1c6a15d41768309028917be2f8860d0e961b4c1e589290bde0dd468084e31c7a33cc50a48ff941624c4777858911fd24c62888581142524a62968db90a5d241e50f85890b02241c1f98a44829338e41c1814882a33efc0a8428b85160a5a1d8c63f06ea0ec47b98b9e924f39d43c889159bba3a1400a832e83e3031406a81f08927124c57b49059296162455448e9915e162443748d99262162454348cf920a162450e47d5823e04ea3d8c9150b12294a290ca3d0ab62842249c58115450ede2c58dea826704cc1db80690fe6156c3c882a708461d3c55185470b022bda21ccf87147d0ede099855d00d10be62908ae285a30b741dc423d9282162454c413b8faa019a099c1330ab604ec53582fd0266156c09d87f30f220d147fb8e3514ea08e41ba823d12ee40d46708117026a049c48a862d0b060a0c538423d94ba0c1c3158d0109c613947238a66826704ec3f982fd15f617c4574823b147a1e44561823d13460cf46588363043a083c21c8adb0926181c2f68de705f204cc46483d306ea07646bd8e3e847b0c1c3d8834505a20dd468084e309ca391c56d413b8fe6155c2ae8a7b05fa0d143f985570aba29b409d86131c6a0dd468084e309ca3adc534413b99d61cfc64982fd068a17c43f985570aba29b43c886071fee38d409d823d06ea1894680858b09c61394534848b1d6e38fc3fe87330b790d0613983750c8108ee1b0838306810526173823b06860ed41db9021058605221dbc791076e1c441da48c594ea21fe2ad8afa800f122c00343b78c7e36ac1db424984922aa240dc4471319) (q (ReplayFast.packedGroup 6 0x39a160c7310c4d0af623384650c7108fe2d885af013d087e06182d3057a0a2a10bcaed119a076452040bf99d2076427180bf0751063e6e680e6802300441a482f710ba159c658412b8a160cda08ec5811559045e12282c10255044e0ce85bc819f15dc2bc851d085900461a380cf022e012410b811305ee0044719818f03f5044e0678347022e0124089836f042e04742cf863b05ba08fc2e1411d8b8e033e067821f023a033c10f834705eb383c02440cf819e251a08cc1370aed033e1b18119103200cc0674239848e16fa09acfc11209046609a82f50bda046440c8239050618b215dc03708560aea03ac31701160a0c03a803686c70d1c024811306c618ec2f6861d05ee1bdc23b84e08c5717f42e9461b8b0a161c49045fd940a3e2a2e9ca0515f9163e1008a9086af16142c3890082270d2408941c386ae0e841ab81c306b9124642b8c9f0ae9121e1bb8b00884f0a8c61643bd884e0ef2089c3630225109e2138b95081e31b2213c415080e2e5a08dc50b0236156c2c743d996fa121c60c43d382de137c248842b09b50cb606b8f68825b29ec54085570a09046e2ad855d1585044e40c80cf05ee17b41e98ce102aa2064067803505ee044c196812d068e1a8413082d505d2046c28e83e907b2109c24284a9844a14621e9c4a907a5165e46c85958b0a161c48e451997421ec2089c8190225142e2858519158d159e10f85408a633a54750451987be0f8c553450b87c20f8c546450980921462243c4091835005631f82e7002a1872214c429192110e62c48aac881b1cec2ba43bf95760f7c54c436987c20f8c542434785ce0d1c1b4863f077e054c67043ad86a6410218ac3151ce90c6618c8b80873f162452c438f840616dc06e8bea863330cc2068c36862f15dc2bc808d05050c567488914800b00f401d8004858703940f04225890e0e3a09cc139044a105c2088b8a844b2e442098c5c830710e41124175830605d47808b8e844b2e44635840d18c5078e2bf8af882eb3bcc2028b8a827331ac5c7841518b101ae26f8e22809301ac02489d70b2a04e412e806b00923dd209cc04900d6275c024806b13c216144fc89c700520f7c2fe89ff19f61d0437a8ba51f7227aa095c2c30c6901ae073804900d604ac30785810b2e1d040ba89cc825716042cb89cd0f8a255c5828aaf110a047c09c802880d71aac024c049025a04aa024c04900d602dc2fa80e70c161d0435b8ad3003e24240f18589050a039c4a18f311165078e4398b05126904ae4a3806b8d420124035825d0bea039c30587410d6e02dc4658ea30c5501ae325804903c62a74545881f154a17d4073860b0e821adc09587490e2a01ac6c68dc51c01078e0248aeb009217d4073860b0e821adc095862b109a1d2438a806b1b1a38041ef868682eb1bd40ba412b823e04ac3c041278116021c83182968093039c0f18c8f0e921d2c38a86d30092049c2c08583128621ac0ec8ce91d5e3b0c271831712a5049e00f804983c6323c3a086f500920c5418c82250b020eb409381d9073d049e0938a84873f0d9411285f5073d0eb609388a8863301240f18c8f0e961b4c3a4871501ce15fc2c086e71ef207646748eaf1d86138c18b8aa8862b012412e8314862f0dd42ff8f7c862b1b54024c3190c96078c64787410d6e039c44785810afe1b9c4c282ef0d5e335c024811f024215fc4098815102e05dc64787490e2a1d0437f873f0bea01ac54884890ba6142428585670c8a37f43428c7702c5078e30d81e304ba1d6a0f1c3650eb617d407381e3044a04ac18b85e50c1214c43a083db075a1bd42c08a17174a28620f1c0e70eb60eb42c08a1712ca2864244831482730d94211830b0bfe0dc437d8227042617ac17181e3013e04e404d851314f2065c1aa82968df73704171901d013d0eb61b284df0d5904b610f83ac824f2064008811f025a049c24d87311e9d192e10d81f983f2192a36acf770447223c5828f7882eb08941118011023e049c24d83db02e9171e1a485c6847f08fc14d426f806a0b74106836504dd1ad63588a28862b17d417783151e16287a358c585142d1aae2bf8e048c573e4c562461b8b063fd21cfc011023e0e7a118c4f5046116d62048b908b5b0f6c29945978b023daa2cac58911f1033e17b80ce86770e5419d40d190320342290c0ef0c35077e07681de856b039415a432589be0c921f2c36507c911de31d8476892f031424b43fb80660fea282c06914e913f682386fa87ff0db41ff400b8356002a0efc1ab03bd13267d58fac82eb387c0ba449781961caa195cfab0e2507d619580eb054a117c0fa8d0e89273204642840917590ef663a8b9b081231ba1ccc39b07321aaa035c4df1dce0c940e7809d09fa138c035439f8c1a35843a082c70d162e1c14d40cf86920d8c0678ce08627277c4ad81c9960a222a0e3c1c9038e18da188c5f50be627da0fcc373013a07e212ec02504b905c60b8831109b2179c7f7431182e2136a111c223025a0042186d04d0a590c2e1cd9010830b125c562411b85ee0d8c658811b062232fa08dc2f706c632c47058356802b1ff41de85c5002a0efa073c0e702361e4410f852f0bca0c4a08dc1850236039c185839e830b046c0738185061704cc81d821705ba322c1a4825a84bb0b742648ef50436132c14d863b1145061608d855b1251) (ReplayFast.packedGroup 6 0xc9622a8b8086032ff45fd42ff965a1872160c2091c1d0aee0b782730575078e0998752831b084c11382c082db0dcc14d8293013a05b208ec209062d023e0c68011135a17f408e8a4711a62bbc0ec832503c62b341b28ef505ba086c1ed829b011e33542e88d62844b1a343478cd10da2089418742bb87ee1ca2127c5c71b990636556818d204a2be4556838705fd06362c08b02823b0c9408e8aad0b0a160457c8545160504760c685a102390636192818d0b1600444d6823b14020e2458385f906ea0b841b58fe104e60a4c1048f8e83cb0e24170836b1d0a377423383851fc203dc82e41e386022ab20c6ce3905760c94170863f031a2c0c13985a309f9063615d83251ffa18fc1b5885b0ac6063426581e2831b119c0f283ff0e3e093c1ad85db03190aee7428324852f09b414b417382e60aea192c439129d047608e8b028603161457c42ff8b12253a0c6c01f1ffa063477c40d18782370c16280d0856317ec2fb8a08850b224409189e2839711940e542758a8e039a11ec03706023f4a11bc04f0a5d089614283ae840306e472940a1870e028411b41b98dea1adc23c419f871218f41738e390b8a3c3c0cc854704f213f20cec21b03f1065e1ba85aa826b130402441299f46355a027c01f009e00a4089c5111d6206ea027c01f04ea00440fe820901161c9c80582ff1b0a00840278325033a184c30b8113203206ec0f68519033e08947f581b90b1616846668711032e0d4c1aa83bd094204a41a281350472080432a85408473186c11e420189ca3dbc67587410d6e08044c08ad3139d06e61128feb0376406430985630ffa08e42ba82510e9e13747fb85e30bba112c196872b077a06e41de8b9318a2188408d849283732e4c37385b707b20ac42cc807f01be06a474d419f9da6376c2de419d83fa007c0088d8505fe0c94393804f0042402c13a8367011606840cf81b9033a17042ce8ed3095117060fe8727009e00442e08251201604e428c419d833a346438886a30aea118c2f185dd0e57052c25d41138ae2044a393c1fd002208aa389ce330bca00e22a9c34b1c81082e105801112bd0a563a0873f0dfe324c14a40e181c2154a226c44d086e1d32167c405059d1bde55489d306ee2872373cbe716d610245f245b780be01945c64031836616da00ec031003a08aa36acc3308b630e2355c133193112e625c828a8d43370c315465b85fa1946296852f00ba18b231cc50509ca299a312c1370b7917f6566812311a516be49b812310e907ee17e82dd0bbe370c719827301360e5408c851d02d60a0c106809d03f510ce21284328b570bf46e1402b80aa00aa2b4c2fd072e370a137c26f006d12c61208cc885ff0164115426785fe099a138c4730b8105b613884f6824b00740b681250961159e31d86508a7b2e442b38bec89ef137c68e8332898307b411144af97ba14f45f943c184e6070a14acb7b0c721302111c011017e08242c284af04460a542ae8c87137d0a5605f82090d5e02fc10485870092274444289b711e20f0414a8b8505da10fc3a544af84461614257822309ee149e2fa87a1017d13de1118585110a2c144e644af817e155c0738209190e1dac4ea43c1807e2752111c585044615744ba42238b0a161c2bf88df016e00fc2c280bf0412255c2fa860b0e821c6c4c385030a5225d41f1897e817f004411181f9017e26144578b05150d0d5e39f874b19261b4c31283c1074d088e008822285eb0bf427b422385ea02fc0fc82231f190bd60fc82d105e902fe0088585017e15a4257857f160a2a2a05fc585017e07e41ab881b05fa0e5c6e185268ad315fc45945278cde04d2223c06914b50d5e2c280bf026607e42f88d5b0b0e1d0435b86f505fa0d5c22382d10b2e11e6091830f0a4e1262223c2d109b10d5e2b4889510d6370c1dc82d986ea0b1c32740bf8b0a02fc2b480490b0e0b4423c40bf8ad2161400882d90b0e0d5c2d784470ad216ac2fa860b00921d2c36987490e2a161c168861b017e21aa2d7c56900920b4448043578ad200442c282d90b5617d4305874b0da61cfc35f8c931e26161c1ab83771eb638dc7e5902d054a03ac69e8c3e86af15a402482d106ad16ae2b4858700920b4447842d9809225944ab898310f217d40ec860b205a1d243a583770e2a1b4c05f898c857b0b6415e8f2685af0b5c073456986960b9c2d744d98b0e161446f412d825a157443f44b38a4617f2137c02d04dd05267d281488253006c094442d81da12ca1ffc5ab07fd0cce26c8332870703142b442d78c7a06ec2a3859f05ae0bac2de873b072218d46d085e10cb632f215ec63d071209b47fe8f990d4a16ac15e8f1e868700e4236842c865f0d0c1c1832e8447088c0c2464591ca16244c243bf81fa3f1a1b4c369077d1366044808d09b1163e2c785871f850bd62c285970b122394582886e80d70dcc03541f985ea07e4322801f05e9191632282450cdf1804337464580520bd231cc58b1dd5171e288857b11aa3f6217ac2f51c1e097217ace0f00220c5c2dd81450af20bd42d8c583149516be31f906d1f8d15e60918e991d8e182217acaf510e5091617a8f0720060b9c0cc8f0f048a40022b3cd3b1b910286050805703f514560e2809e8a17180c397436f829e12ea1b1c24f05c617021a4c5eb1d72144c28a433791ee16244e943179c1e))) (q (ReplayFast.packedGroup 6 0x30e202dc2ef0776335a02cccc100b230cc000815517020fa40a98147182e301c15a8c37090a108c014801120c9016602d8dac808b104c0aa8b8080771a9c130403181c619a4049400b8296301a001c45308a230f43858c38800301dc0188c390006305c1de8c3709f211441ff80db00fe025423e86eb0dd21bbc332864900b2077c0498001008a00ec0058c251702094c61582c9012d016605a8bfb0006305c02c80c102ee05ec03240b5877a30dc0188c390006305c27c845107fe036c021817f04fe30c405a8e4b012502d602c83bd186e031421d80ba800700c461c80c50182030c35280ff17ae30ac0018bfb016a1a1407081a7182206c40be810b02c5038605a86670182030c06286a517ae03e45c08059077a30dc6f0866d186202ee7688c34816b030406180c50d4a2f5c07c83cf1701000e02c80311872062460881b10006030406180c50d4a2f5c03f80f9170200ec07f8c2b077a30dc0188c3908a20ffc1c782a3053e06a46174059897a02d405d8c1101c22f5c0bd817d182e2fec07c80ff01e2016412c40f1800612f405a80bb182203845eb817d17f6044409840e1800612f405d8c11016a05dc0798c1702f22fec08882f720cd02ee1de8c37006230e4228800306a230bc1aa81b7185203845eb80f101ea03cc5c08c2b182e02ec27c83a50c920b0a070c00306a230bc1aa8c29006230e40db83bd186e114406d80e1185603ec5c0805f079e427a070c00306aa30a40418351185e0aa40188c39036e0ef461b80db01c22e0407c8c1709f2068c1d281e081c30ef461b8031187211441ff803b040502d605a8031033502d61348c1701f206b45eb803118720b3c05a840b087230cc0708c34859f0ef461b83ff006230e422881ad17ae09a460b80f9170213ac210870884ff110c725804684d300c461c81ab077a30dc27c80db03ba068e0188c39077a30dc1ff81a30d3106b61de8c37006230e422880db01e6305c27c81ab09d61c3c34c81dc834f000c2f285e10bce2d0413f81a680630ef461b8031089e128c61941a788ba30a2018c003077a30dc01884a3094e30cc60381a717020024659810d06a230420d3cc3300060ffc06d80fb01f230ac60b81a7099e0a7c0d4c34f185104c60bb8011026100c661780bd018a030c0d48c170d8a30ac15181ad17ae03e45c0803b00fe0ffc06d84a70062301a0d4cc2f07fe036c0d48269170203ec61582a30946129c61984cf180d09a61de810f186d06b61de8325186d043e2518301186502561de8445186d01960878c1080070ef461b80db04d230cc2258bd7000630c422182cf0dda34fc22c400380ca112c5eb83bd186e0144001843b109230d2001c06501f630ac2258bd7077a30dc1348c33089e0ffc06d8003184a19a404a400380ca000c5a081ac83e718ec2e241ad80a2129424e8d390bd214ac1f6406588962f5c1de8c3704d230cc2278b8103e6112c5c08bd707fe1084001844b17ae0ef461b843b186a110c61883c9069a30447d883d5017a031406182691866124c60b86c51856113c0328b41094a129c2f48c070ada06b47558c3c89272e041de8301186d120e608900d1869112e1de8c3700060c961348c3301e22e040798c170603129c15a8c0680ef01dc5eb42698946000a0f9c3ff077a30dc06d8e5b08a9000e001819b877a30dc61c84f9182e03e407f8260800730e40018c3300ee2f5c0cd8c1701f2038421c8c3481c303e45c0803b064a0ef461b845107fe3af407f8c2b01f22e041de8c3708a20ffc0628443092630c461483c9085e158c07084210d51038613f829f00ca09a472481f3184a1cd421080e1036206d46088115180d066e03f8065077a30dc1ff842d064a0ef461b845109062e0407d8c2b05460a7c6178c2908961bac3728665060230d41e2843b03361282180c3bd186e036c0618571092602546128e0b04f60d4c18080968927110c2cd83c918610c9661e8325185603ec5c080ff182e0ffc1de8c370e8a1bb41e7c3ff08410c9603f8065077a30dc1ff82a50a4210b43768c171a9203e4192407781ea03c413040039872000c03b8c35079e12a45eb80f5092512a661c800300ee30d41e78483170203ec249cc2b054a0a7c61e859b1851120e1de8c3708a20ffc22586ed0843352422a430182f6304203bc3bd186e11441ff84830dda1bac6a486e50cca01dc61580f501f60c945eb407787fe0ef461b8b4105460a9414f8c2f187a30a403b8bd70876025461281fd084230c402e8455170203e42498301182d108621084bf09430d4c6084493818a02f41e38037080632dc29f8efe80ef0ffc07880771701120e1ff83bd186e036c23e843b17ae03d48428c2a80070ef461b8c3908a2102c5eb80f101e6112c5c08c17077a30dc1ff80db00be1bb43748d490016000c039444b87fe0ef461b80db0905102e1de8c37187211441ff80db00fe12ac6038061036a102a21ccb8100760ef461b845107fe40ba205c7170d2e1ba425e847d0876102a1ffc3bd186e03145a083ff1876105c2088b81186203ec07880f9078e128c6158bd7182e100c255849f187213e40d58c0700c210e415182a5053e30bc61e8c29069e377a21cc3bd186e114403f80db1b061a5c21d84bd0817329461a43ff877a30dc61983f7881630ea1ecc14d180d0ef607e810304c1024632c86650121) (q (ReplayFast.packedGroup 6 0x147c1dc80550bc6177428e869f02e604547f940ed874603a453980490a0a27142f282f71c2225dc2c58e9d02cd03a617e8a730d0e0d04099850503c60cbc5088a6b09c614142f886391c8e22840ec89b881cb27cc57883771471038e2888039207e1cd2070c0251bba3a142338e911a3207947fe40df86ca0f0206ec0d31342260c2c2819d1339034e4718589130502ee1cb82fd1f4213447c440b386ca0b4c14b40ad8bd6144411b8ccb049d02ae01880a0815318ec201833f1c59028e2bc8008812f12bc5fc409596c210245ae4093847e1a7a025c04b11f501ee31e8ee280d701ac12e40778a6614b4289893c80e70e14402804880cb0e6c38640599fd214ba028c28512bd013e06480cb0b6501360fe80468097082c4fd4047825209e200ac3610bd60052022c2e71a260ed46d58fed07220b1431780fd0ce1010e2768e468083373400f403d83b63cac27f40318a2200e41098227207e10ac01b402789120a52010c035004208aa004c031157e00ec4ee8009125e00444c780410d5e08240508027157e0104008898f00762774357820920060122013c027007a2aea020c009125e086c18b403d801224bc10d803b157e002449780a1057a012201dcabd157e002449785690b562b041ba86ab0b161514018cabb004f1614542401989be0aea00bc23b0981002e1bb8f9a8013162454240038be60ac2000c0090016305c000837d186d00060048147002e2e0461d841700822fec01e80e900e6195c33b8d4908ea1e44004800b182e00044f7810d036a304461c846f00060062004c00b182e052c00b8008802711cc3188fe08013301c6198009186a01045fd8b81007a004c0138fe680272e040098c32804f1b743708cb30cc202a44f7401780160112009c40f1875002e0208bfb000200ec0d5800b186e004c07684f917ae005c6188df502ee077434a867b0062009c05d4031801630dc00b8c310062002461a83c7012900c60188c07008612ac013c00b1866009c0a68318804f002461a83c51a7e002c0138c368087002c01d8c3709f203b40048c350dda32a2018c04117f600ec0058c3709f203b40048c3508ae1204376867b187d005e005801317ae00ec61b84f9001230d422b81ab086e01dc5c0803101da11f4377864903ba05dc60e400b8086005c0208bfb001630c40258009186a00ec22b81ab010a2e040728d648087002c01d8009186a0374233846300862f5c0a68110808730cc6188009186a115c0208bfb029a028c6038ef50212010c61d85510235005e055804117f6002c618804b001230d400b8c07008e2e042558c331d5a09f2023c3d9002f02cc0048c35001630c41e1804117f6012c01d81ab010a042461f8017008e2e040878bd7009a30ac14f8c2904b60a3c027864c809b01341298c2503ee0142023ccb30cba03c2005c00b180e011c0048c350002043c5eb84ad090a0b742338064808f00ec0058c0700822fec0848009186a115c0d580850db62e0c06f80468017002c0a68b811876103c2558c3280170164608808900f607040058009186a00ec0208bfb0002017c01e80e500e6195c36b80ad053a027c2318fe7186501ee02c8c11001230d40888bd7080206540c986ad07d1016601d8009186a01045fd84bf02ca0e2c5c086850cf60534085404797ae30ac16e84ac807730e42518c330076011c1fb8c36808f011c61c403b807630e2028ce7f1851004e0208bfb02fe004a023c00119bd00ee2518c33001230d40208bfb094e3f9c0238c06801301045fd803b182e00245eb817f01c2004a005c14d170100260708c370076305c0048c3100822fec00584a3094e30cc603844f080a36f4023ccb5187d002e01d8c1701c230dc0768009186230e40d584f9001607740bb8c1d1702104c0df400b80161a4a01dc03b08c2346201dc047186d000e0698c37170203a402f8001007630bc0d9826100061b2484f8c28808f0024618800b0cae2e6403d400b801230c436b867708b230cc251800b1871010e5b686810dc236f2004c04300122f5a021c057109100c62088c3a802730dc071804117f6010c0098047186600c461881590012305c0a68c35180e10ec61f8663012500c62278030808f128c61c800b0cf219940238c3100a236b2022c159182d00c622184050061004e61b804117f6010c5c08013088a0162009cc371702105c61d400b80822fec25580ba801304c400480e1186d002600480971701002607181551866113c0208bfb00860f2403986570dae0fd40098009180e129c61c80450016305a022c04117f605fc27c804480170f24619815501c601045fd804300e6113c32b86d707ea004c0058009801232cc0868b6d18220d3461c40978792025a0aac3c908ea025c18c41478956301a098c857079211a4217851710050446603810f80822fec61f86790cca11045fe410b987e301a078c0410aaa2fea070c46101bb000424240bb9df6301a05ac1910b89025e02883ea812b10ec1f5805717ad01ee0ac8b8080ef2e646b8844c808b037422a80450cba30e4324807a80cb30f41528c2a80b3115406e8dce808b03b422a86590cba19943248e61034a120a020c0591862054c0aa8c17170201040aa8059186200040228ead1b5e30da020c04101ca000403986570cc21b5c3788065186e36bc66f8c330daa36f2032c10f0e8a) (ReplayFast.packedGroup 6 0x1ce039800d008e0e8c009c013009101ce039879302c61d04391800d008e0e8c02480850106212c2838397076e15aa039c00d008e0e8c7e78048808f02bc0068017008e01cc00680a719d62152053c00d008e029c3e685f500e602bc16b860a814f003403980690266011c05780a910a9011e02380af001a33fc71c819d014a029c0738133031e1dac64e8ca1095a1e4c3c1814a814f02bc67f800d033a029471c808500fe020c6b78be3057e2fda052c1f90019025e0408085098e1f22023c047047602ba023c0af014e18fc2f58ccb001a01fc041819d19fe3c3c04b80f5008e02945f140f580e6003405782e70ed6151c7e840979c7233fc006819d0bd6039c18b818f0a221dac3c18491095a1e4c04b814a814f003405784c100e601543e685f5014e039c2ad876b0f2502a61c68ebb0f25029e305800c80e702bc3a080a70152004434581350c7e003403e8081010a01fc04187ab105238643b984df02de3be459283cd01ea176c59a8b3308d60f4c7848d0900e60a3c17d41798b022052054c0a90e8104663e68ad30f5502a637f800d002e020404288371bfa20a2053c011001a08ec0ce81790a2204642f5863f1d7e020403f8083014e05fc7ab8189015213345e8418982fe15c471c417f801a046405381f90a2240642ba87930f06373464f814a82f3003431f817302f201340fc417b810201fc3b38e190f8d05e600680e7010a020c62341739eae05420b2c081010a1e946fe87a6826b005c00640af815e1f8c2bf87e102c61d0437f800d009204d43b48081010a007c17e87d903f237f411383490fb9058e00680e70c1d02be3ef81350ed2003405787e101d2161c3bf82fd0cde00646e187e90fba0dd427281e2815f04d43b48387015d04d60068177017e082409a874100221e7c0068c8702c504d60bb87d70d6e16043f181350b121dfa09ac00d017e08243eb807d00221e7c56987bd01be04d20b1c60f02661ef209ac5850fc102c600880dc801b00343f281630eee211470186890dfa04d4058883a82c705cc42f81630f320e1c4278585104102c604080851bfa20b2057c77f0b121f5a007ce3304e60c141ad839b01250036040808500fe04d441d882d1bfa1c1c348800d00220e243da8e19051a1dda006c165010a020409a8845107620b46fe87050eba21940bc823b0f9e17e4311875f06ea1c1c3488701091201fc70c87210eee07ac0bd8ffd00fe02040428dfd0e0e1a4470c8777001e00343cc801f0b0e02bc2b1850d0e5902be05880af18f905ee09a884500fe0204042883b105a37f438386911c321ddc432823b0f9e1c0424487210e0a1d740bc85f90c46162c3af83750e061c640418f290a06217c42787af023105e609a88451076138c2728f5110c905ce2c08820812f1e4c040807f0106025c0b98bcf17aa2f64218853717bd025e3c9814b010201fc0418bd317c610c404b417380fe14e429d8bf50ae2152a0a5c08500fe2fbc5ed40f582de137c1b6807d0102021403f80830c7e3be41e685db16662cd4592846b0296166c07a80f71819059600887b4826b04d43cc81638b12208209ac8210b02161442f80ab109d03a609a858702f605940048dff0b0a2744490881114a2323c2ae87410e7e1d2c38d86f50d7e1b4c26a8495154217342e8816301d215bc7b08fcb0a52330c29a81f482cb16140bc817b026a161c2918165088e243c01f817282cb05e4278817b091204d4111858702ca0f8c27885cd0aba183c3a0871b0a520824168813482cb247c23b816482fb237c00c898082f304d42c38585149a27342ae817d04121abc0bc417d85a224720bdc4c10b0e1ac409a8223098216144808a0b09e2122400c8a1882f300444bf402786e6006450c84e5004e17941324173826a088c2608ceb0e821cfc3a486ff19261c540b989d50f821f0c00c89cf16f63a3c3ff882b0a02164c0d7866a82e704d42b7858b0a3e33ac39f8c931c9e13a427187490e2a24941bb875f0e961b4c1118e6f007a3f2c0e782c7054a05cc406880b1a6d05ce1b984df02da068427b4165925623c41bb8d0109c61394723891e81a30bdc068416393a20ddc2c3880f10222a6c2ab8b850ea632643a5845f0b261b4c1d381e7096d055636c835c829b22d451181d9153d050625c8552822b0b8425c8e74820f161456f40b986ca004409340a98aee134c2bd407785ba0a2a009c6010c76108c153905107f21d3c05485bf0a8e02e4296853300ee17940a08013066902e682881150c76108c153874f0b8a03dc2a38f0f020e011c17e8f9509de02e2083c5eb020e084c295865a8173330405c401380260c320a5c38506b1051e0318d5282631a9c2b041298e1a027c31a82b70b8504761699022823318fc056801e822b108c153839d013d04462e5810f8266182a086c1330c1d042e2fa8cd10e862b4c08e860a815740f405541098202337a078c34504cd03b61b986fa81d30ddc79a40df85fa00c412a40d780aa030c06b802904ba12d206bc907207a144417e85eb0de624f429740c380aa00a40618e0f043623bc2c489be8187097433e40b3823e0c9a034c1331ab5015628c87fb00aa284431482e10bbe01a42f280391c22168c74280f704521cea034c03f03ca370a02ac0e90ff601a41d18a73009200fc13980ed01be38cc4b980c301ae168c16980b30232)))) (q (q (ReplayFast.packedGroup 6 0x148c012831b0226035a012c0cd0022148c08980c3004a0b04036833101c2321c4b14025819a00442918113018601b401480e302161b3c050802481c701b406e897d1ec621da066c5110a5e082403680110226148c0618c87126101b603680cd01433b2400d80a101c63732066c39f123103260748054818f061405b4093960a0764003408d844207e2044c3030ce9003e1398367018e0a642ef82db04320224389808d001d02261398367018e0a6410c85df05b6022404940c786ce021c04d809d001e024e0b58169012502a606380a90bfe167c7498154818f0e5c17a40af80221912054c045009101ee05f88b911150116022819d033e011202bc63708e618d2022c0451d0a0b846ee80a90c7a0e2427e807b015e1c7a022c2e700ae09d411d84c100220c4406380dd02fe27c430487410d6e2b4c104834b04c6056402240c78c7a171411d84c100ae0c4413a86090e921c5423a84ff039e01ea02bc3890d8500be11b824e804b23bc434891b1136244a00dc02f0bd60384764836500d6015c00d8fef004a3bd479782dd043609b414d80c904e2031a064c46501da1002063c36506c500be2f28eee8037022c00d802f0192415c063405780ae03320a5c1b50295015e2f58ec905fa3a9c328850f0a260d9477a82dd04360a6c02b826f142a3cea066c06b1d9203840128ef505ba3bbc10d85e30bba144c1b2829305362854136805709762de426440c7838617942f0872f0656031c1d0406b86ca18ec0358eef0bca17742898c5b20560554066863707360e6417181f301ee3bb2066c36518b617ac6978ec91fde311417181f32086138414d822707f901f603e81c50199055631d85bf0c6a1a0c319406b8c7601aa08ccf5b1c9e117c1bb82ef0da61af432983a707522b4c66180eb03560552009c0ef08a20462003c6b5000e28bc0898012800f23fc00386b1043628a2003c009146206342728a2709c628bc3ed80071d9607e45144007817e05b426f800708520b8a0c6ca2f031a28c4680865506ea162c3d7848c831b1f6c0c68a2d18be406428b803f04ee240c2c38a290bd63d5c02c850a831b35142bf84d681b313d406c901a813f40ac31d809f0e1a16fc15b8634816b14bc12983bf016906261c086c7023105fe420878c828f086c49b858915190036006814682f700341074179801a346a0b2c00d0859058e006864282ab003476e4151801a2e0a0a5c00d0db504d60068716823b00346a04119801a19ca088c00d0ea9043e0068d3681eb00343a840df98ba16d463140b389f62b7a057cf9900f502a631d811c814f2a442c08adc814b24b42c38ab6812f22fc5828ab881232c1445e40858b0e2652020cef5008102065738085010224fa042c589152d02060ce808115c1020e10480be8103161454b407f8122155203ec4650a2901ce1b3816f003e0f4c2888059046e0552034c4e70b22303a023c5f103a613a4792403180522202006c00d00621d04086806900fa01a4018874100e600340238375046633ac3e9404780d200c43e58073008e1b341d38cdd058e1d9c2a3802880fb1f342c287c280d300c43a08c8f001900c600880a5010601cc00680310412029c03e856900d220ca03ec073006208240528083001a011c1d180bf003201fc30640318d6e00c403e87a515a61f1a03fc6ff001a17242fa809680fb029404186b700e600342b48069021e32343dc4031806201fc04280810dfe37f405286b700e605942b48ad30f9100c603f80a7014a1adc039807d0ad200c406f407f814e02943458073008e0e8c03e808100fe02a400c8031015e16143d58e190ee502be040807f0f4638643b740a9810a020437f8dfd01061adc0068165107a2b4c03487c8814f021404086ff1bfa029403980470746003405f80a90b0a02ba052c011014a03d42c480a6814b082405280b281eb020c35b800d0ef62b4c18481110ef9037e00680e9023102ce05985870b0a1e12059c78f0b122052055c0a104120c2417680ab04a9020e04188070106029c04280810dfe37f43458073008e0e8c03f880d00221e8c70c80190edd02be00c880c814f029c0528807010a020437f8dfd00fe082400886b70d1608843d1880d1c320c3c059876e814f20542c3878481071d2c369800d0b0a020c05380af03f216243c740af810a020437f8dfd0d6e1a2c023807f041216243c580110ef62b4c70c830f0efa1f543b240a7810a020437f80831bfa02a410480a6815301cc02383a3001a07e405f8019106d029e35b868b00e6029c00880a915a605ec1c387cc81531bfc039807d0f5600c40b240a7814e0044039807d01be1eaa053c083010a020437f8dfd0d1601cc02383a300fe3864053883700321dca053c07300fa037a041c6b700e6003403e882903f208242c4878900221e9456980df0f8d01ce03980830b0a2072041c57f00e7003402383a30092020c040807310c601a43a082fd0dfe1a2c42585eb01ce01f404281f91086131470188390eea05bc03383fb003e304c194818c8107003407380830e4a1d0c307408380e6029c3c98179001a011c1d180490c0a039c042807f010617ac2878f07067a0bf40548433188e2fdc1478e0a8153143c02c8eb31e0e17ac00680470746012430280e700fa021404182fd0aca34e4313821502a207f462340a7810a020c79485811045) (q (ReplayFast.packedGroup 6 0x28cc4f4804b045e2adc1778377155e0c847b0856f1a0204840ed845f0295018e045807b010a01bc0248091012a018c519883513d20ddc025803f15b608bc0bd8d0080c7018c04840958122022c03d808500de012430f8033070e00cc1b980d113290246045807b010a01bc0248033005e24e2045c06f01d201ea037c08b0b06022c2bf806e8117022c019801f0066022c017858e81170044031808b1e46030c019408b80660dcc09381fb15b9020e0088082810f18fc056408583da00ca03dca95020e07fc031c64b006500be288802e809f03ac0874033809e00440198969112e28d458280068067004401980dd11762b6458280088067018c03d8033118207640088999010a0ea436686b7015607fa042c113009e0dd47b785ab03fd01ee031803315ca006c70b4063816600ce03d80850066021c054808b0122018c4364091821a1d2c3698b0519ba065c052408b84f6161c04880a480670214089851100f6013c05f8209011622ac2c48c8710da00cc443408b960a02845414085810a006c49d85230b0601ba042c07b010a15fc04b4085917a2c1455b407b802201ec05b80850afe006c4ca407b802221ec0ec807b010e25640898f61010101ee00881330cde020425b83750b5601ea043c04f00c2088c4f440859d2e02da041c08511c1013e11d80870106022c11189e90a4e039c3b5804f15b5022e0598087810e03840ff4087810602fc10480e1190e23d2041c0111332088c4ca801101c201ee4708589130101be2b18581123e006c548403386ca16ac1398343072a0e4c0198d7c80c70d9404080630b5609cc1ba86ab0b16033c16e80c50515018e09780a680c30c6c11180bf041201840088c8712d901860548035806a0c6c11180bf0412004464389a880b700444d44035863600d4024805b009608b4030858b0106059a030c31b044601844648b051585018628b8fdc80b70c6c111801110fa3d8c0584035863600d4027c55b0049012e1bb831f0ca6355201ac2230bea182c3a0874b0d6e1b4c01a889b00f6004443e40358bea182c3a586d306ee32642c8859311863abc1d381d703a220fc2fa860b0e821adc0588f7b021d002e005804b02ba00d2025cb53004a17ac0258b4d080e0332025c025006a11c40258b4b08222d3c07e8484809700d42f58d66806b013c01a802501c6012a027c04f006b128c2f583e9004a00d402d806100de10540ad8b3b00c2055c012803500b601bc20a86170c32184417f8063035601840a78025006a016c03784150aaa195c33b89ef166101be0ad8b390baa17641b78daf02ae03dc595807f164d018e01a8b65004a17ac20a83e916b5002e00586110b7d0186012803500c217ac0664061882a2d4a01ad069163e2fc45858b17036a01840058b1502b6055c5868b0901d627bc33f867b0d6634440058b150c2216fc01a85350b3a16a42a48b11054240c434d82cd161e2c4c13d8e0a806b002c30885bf162a285442b8035163a0d1472e845716220a8408e404b80962c8202dc00b2071013e01285eb07d201bc04a804b80960a4458d404b880e103c58c400b85ce013c2f585d500c60b74005824b200e1422005c04f00c617ac2ea8b53001601248038025049a2c5c20a80cc8017013c03182dd05d203b416a85d70b4e0fe40458b3d16a614d416385eb0bda012c04d89a71482157c0438b010e3a2d242fc86771a3e3744353800b1dae2cbc59b8c3f00b5026e2928b528117013c16e85d70bd617b4123825300423f741f780250b7204e2043c5eb090e2902031c04f0bb609047d7404f8bd6175c2f682dd00c6022c0438791209e416c0648b3f168e2ca40548281009e1e5c3ce87950b1a2d9a031c06301360b543a7849701ae2fc204dc063013a03ec04d85d70c220b5412b84ab16a62d34000853b011e039c09b840d0c49018e04e809b05ce095c06c80630152280c00080e9027a2cbc5a980a90bd61844012812d0ab633ac51e823506ad018e04d809d04ae036412982e701aa023c16e85eb167a00045a980630a7614e45a68b550b722d3c025822f09562cbc18e8b491aea1a9c5a88b3702ca13e42ac8aec81b317542ed814281af1ccc238865e819b0fa45a5409d85ce027406685b901360b7406b825101b2035a076c5d7209e012406440d9804a03645a28b2116ce2cfc15780e316ba10245b084a30956056c5b28b311676117c07a40e38bd60fa206cc0250bd6038c1f480d881c717ac08d40d9804a175c58c8b5f1686103c29c8b57011e215c2ba804881af00942f585ed04be2d4c58b8021082a103c6ed83ef18a9033604e82c7019a035c04780030cbe162c00580250ab20362005c5eb148227ec0058b0081af197c2c585eb01d2009406b80d9a06e2c845b18c9f08262d7206bc025025a156c5cf89f706ee28f2066c0a901920ba421180a90cbe18442f585d50bb204a406c8c9f004a04ac58c8b5d082e2d62064c2dd0bd617b43c8905b0f362cfa04ec09b0bb63eba04dc24d0496009458b8b53082a105c2078b4b169e32845a6406d89ca12247464055813602742d582fd100a38cc236816b0505009602a8025096901560368055004a006a036c54d004b009403680c9004a033406b80550b0a146444f8a5100da04343a582fd04e60eac50540d780da009400b8054819b0094008851901870dcc09381fa804b) (ReplayFast.packedGroup 6 0x1d2c09980a9101225fc5478a8b06120bb42d5827306ea0eac79c88a9012200ca01bc52307d204cc1a28c5d006e00ac01283e10afe0b4454540378a4604cc1f4802507c60d1462e402b802e00aa017c2a5021d00ae2ca801100561364111810d0e821bd435b85870b0a11e4435402b86ce00bc26f802b006500be054802306ce148c00f802b006605bc09283d3011200dc0008052805703a417e810d01523f0470e861a805340f40094021935203741bb8f3c802701cc017400980b204fc004834505fa12c2004c05900020024009801d03e2008417e802b01e603fc07c81010bbe01c413d860702660d1405f820d00ba01ec0f7853c804303c402c401d84760162009c0b9001301640088001001208ec135400980b204fc3038133000202fc1f88345003a008411e8079004a0024009849f01bd004e02c80011c7e100c6ed8ed31c5607c2004c025094604240ba400180b200040148009021a1d0437a80430066009464b8012805307ac05481e9004600a2009c001039e07ac086874b0da628dc1d983a88003073c0f58013021a1d2c36987490e2a04cc18d80a909fe3bf422880670002214c52183af075203bc037400186ce073c08687490e2a13fc0998efd08a2138c18d882b09d200cc2458e7d09be216475b815b02a638fc0c58535004a11a40a4847b053a090c088800080df0a8c0db818880cf04cc0e78efd09c6391c08687410dea00cc64b80248027001c01d81331dfa04343a4871509fe1d2c369831b01520ea41d782a3036e019c4188da90025019e086874b0da60ea41ba87490e2a20ac0338032809f013c037808103da2902037c08114820d84270806e809f013c03a408181061504040809b0ba609cc466804f011600cc1d18b0115da191c10b837f030227ec0b0886081030214027c62b009e0204466404f8c7617fc0bb85410c56013c277836509c200e203ac08b14820d8403a85410c5618fc17082730281022e58083a300ea2bb410b808b06ea0ddc4fd82fd0022269c04d8075119a024c3508948811701d41d1821707521b3434586b70dea004403a83a3042e23344d38aa701362b1c0c3849880eb15040458a4106e601d431d8085810a2c02045c4df0115026e4668123158d024e14382251e95021604d808510a2024c2a0862b012b0bf40488e3300aa00cc0b085df012a33ca04dc9fb158e02140bb809319c63ba43ab8759039e1adc37f86c10022269c71b8cd71ca2047c67280979dce00ca042c541010a18aa04ac6cd0d961bfc64984c28127138c7238646812305bc26f82730032411416f83830709022e1b6806e810b0dd41bb85ab13f5020e00889a68103003c2a1400b801602ea03fc00b0ca101ee005842480eb002c770407180160be202fc00b0c5901760058736809b002c683403980161872015cea70053201417a400d80b202a400280492006016405480050022006c104800d00f60512006c059001a0014024863f003601342f290590ae60ec400a400d80b202a4012800501ce183c3a386e30092004400d80290a5e14b467f820907b611d4015841b001a11d4073860f0e921c5427f83db043a039c30787410dea0124172849b00fe0d2c5f640318b9617c42fa830912c1003630787410d6e034c56980a31111001602c851103f2020402e8dad100638c480c808300720d2c02c851103f2020402e80110152200c80c8e310b161e0c10d8dad010600e482987630052081c2d0848f07b640f400285c51b56184c0ad81710209001601280590152280c30687490e2a1d1c3718029002207e41038475090a036c0188005173e156c2f780e509fe024c0ec896e800b195420d841900be00140388657193206dc22d8135001a109a018c0a900b207e4104801100ea01ec0188f1b01b900e62d18511004a00e405a81830b720dea041c05903f2086c02c80a9006607e40408511100640645018e310b160f6c10480110c1a1d0439f86f519262e940048b7b00f6264a040cdcd00b100c6054805903f20824008803100f7321c21a4075944a1624486405981d20112027c59f16dd011602280250022013c0308312809f02a4027800712da016439f8c930e8201d4467404f82ee02a402787a912b626a41bb8c8f1cde34045cf874b09c606ac22f86d31f9603ac152817909ca391c019404f8152013c02c873f0e961afc19b80a9120a3c3417785f506461b4c7b0856f06ee34041908fcb08be0a940d580eb12460472027c27b015201643a0873f0e96324c35f86d300ea277c4138ac905de38dc08c8fcb1eb63d847278cc3036a08bc2c8804e80eb1bd40248019006609cc24483391552274c37b82cb19e901be0058e2880b333ac65c404580b207b405f8209008a130403780bf0412130467587410d6e01d42248ad313bd01d605f8209190e222a037cc8713f901661a384c10c8a0d1c260802506d601643b589a319f61d2438a80dd130a308c0e78fb280b30d1c2608f8c80733c3c00583cb00de1854309851100b2373436f833300ea36dc26d835300720d542528fa080df33046e6406384e619040e1832d058a033a025c2ef06ee1ae2019c033010202a403d4033810a022c019807b00de0124031827b005e012c56d859d1bda145c301851a809700cc03d808500de0124031827b005e022c56b8083006601ec042806f0092018c13d802f0116))) (q (ReplayFast.packedGroup 6 0x7c7508003002601a2007c013003d001682f80228007192c027857f0006003c00d40038c96013c0378003000a0d9c012400386ce000c00b802584e600a41ad40178c9601c2001c161002e192c0278025008601bc2728029007e0f943d785ab00ea10742c580031eb21312012c64b0105005e3258047009d00460088016803300940918018806710ac01940178072005c2c48048807301242c280a1009d00b62c1801a801701240218041008a01e40494009807a07640184007800e17fc00485670c7600b42f285c50016094c2978946801718ec0048567003e40ac2e28055001609ac098400b8c7600242e282e9058e015401c800b005a179c02683050ace007c02b825f00b2057c0e38053013d01660088c4080af00242b3863b0b8a00b42f28763128d015631d80090b8a0dc42b3838907a23e7c175904700f900b60048567005a0acc2be83710016007c31d85c5058e0ba40298055011201f41af402d801218ec2e2802d06e20ba411880558c7618cc0328636801700242b3801f0c76180482883971f2a3b3c02b833b00161d3c6d540098616066402a800900d601c202ac5470376040c39d40538022018402d805500be016479b805c809b013408b403987f2032c05e84850b4a3d32014c029000f135400340298022021c1ba800707e600e462f807506ca013c09385030b0a0114021802900a601242fb808b012200cc03684e505da0254031408b808a01e4100804081130e6c2ff809e810f09cc003403981c2013c1b58e9105c218fc2798553057206f401c85c3026e01ba01cc087069618fc279836b057207b401c81cd022a0eb427040878c7e0dac15c81ed09e63a4434e8f1f043e072a023c5850051006e023801b0011011e0418046810b161c02740838b0a013a040c1d90125000600088c6809f0004027407b8002051a028c00100a101e6000814c80eb00040474073800216ba038c0010c5501be00084b280d300042a0406780022272030c0010f6d017e00087d080bb00043bc405b8002211a02cc001105d015600087e680a7000454640498002262a023c001156101160008a228087000454f4041800222d201ec00110e900ee00089bc806f000449b403580022512018c001121500be0008954805700044fa402980022ad2013c00115a9009600089b4803b000447d40198002236a00bc00111d5003600088908013000410240078002006c315400180320284000400582de00ca000c0170002007400b8059004a0014104800d023e00646e0810d003202a400381fb05fa3b9c0198a4900560922002c00d023e04343a086f50d6e006400280a9000e0c242e882ed092a0da41ef8aa9102e07ec0158009012d005e0138029003a0064003802f006200d43b88899032e005a01ac1330af20012018c061000a001c0e4402f800a02a4003847e805300740088007018e039c00285791ef1009e1a583150031007600c80a1003202a40038ac9104e011400e8a29004e005e09985f1003209ec35581e31372193c22f81ab002d009e1ba85ab1f21006600c8027063609141048c870009009e013813300520064013818f07b600bc35d86bd0df21d2c144402f8032009c18b8209031e0f6c0548133000a004401883090ba2153a013c005004e04343a086b70dea00bc01a82090076009c08687410d6e001401b8035041200640178345061e048c00f8c5d002205cc634843d0b6221aa01bc01903f20824013802f021a1d0437a86b7000a00dc01dc3db18f500de6e68018806b07e400c402f8b760064787810d0e821adc0028511207a383c046820906120bb402f4027804e00a647985891399009e0148019015200bc47e8583140e021c013402f800a006412282090052356c3a086b70dea0c242e8849507b60102014c005160a219c2c4888480430a940a840198b2e003402c8019023e02a4017802903da0082017c007120900a6086874b0da608e41b382fd027638740194021800e233a00cc00d000e001409188e8801b2abc002c00d000e02bc003800d0022001400e896c800b09ec0088007001a006405483a3006a256c0128133003200340028007002225b46ad874b0da61d2438a887d0f5217c406e82ad007a011c1558ec31ac20de4087400d814200440a2800d0a22023481e8019017e084417e805e800b02a40088005016e23b40548005000e006c02d40058152001c02d851100221eec787800505fa01fa00cc1ed002202a4003802900b633ac39f8c93005e3e34003801112da1eb400c81fb006600844ad402f8022001c3224029833a007c0ce802880571d0c1b9800709ca0f5c1328ac5083e2a1a013c0290091005e075802e800f03a4008810d0e8215fc00b86f50d6e02a401580070b0a00dc51289651436288423c8027112900de01b8209026604343a080070b0a02a42bf86f50d6e00ac01d8825131a2acc23c8309116e172c02a85ab05b2177a01dc017006e001c01d85f1006e0824099810d0e82001c2c2857f00561d2c36987490e2a1bd435b804308f20c242e788b30eda22b417982f107ce0f742d5803f007a0dd4458864f0d560ea403482a503aa058a021c2fd01ba02dc21f8878807708240158373021a16142bf827b05fa00ec06e80b71c3a05f201dc133021a1d042e783e30049001e00b8037041215fc01580070076161408687410d6e) (q (ReplayFast.packedGroup 3 0x1da002c7af0b42369409b82e30bbe09cc320830506ca0d6c1f280c1013235b401986d88003001400080690a620d2c00a400180220c1c004800100a20034015803b01020072000c00700220c1c005807300ce003c0008587009e004c104807b1a0a059c0258d2511ae048427380208027383c016400b8022001c1838cd70d6e1b3400985890015004e01e802f0062226c01a400985fa0044004801300e5002611d82fd0022005c01e803700620d1401a80091c6a0dd41d486cd0d6e1bd40dc830f0932013c10485ac802f0bf4009c0f10b06006c2c3804f0a2240f403f400f8032009a002c003000e001400780850006) (ReplayFast.packedGroup 0 0x10142013c037802900060d9413980050182))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23263 : (runProg 6 (evenMask 217) (s23263,get4 s23263 0) p23263).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h76 h84 h93 h102 h107 h108 h116 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23263 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4506 u100 100) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),(R Z5501 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1808 107),Z7153,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4951,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R (R Z5707 u100 100) u124 124),Z1082,Z1082⟩,⟨(R Z2054 u56 56),(R Z7815 u116 116),(R Z2054 u56 56),(R Z2054 u56 56)⟩,Z3430⟩,⟨⟨(R u71 Z369 71),(R Z5236 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1277 121),(R Z5862 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2507,Z3737⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5365 u102 102),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1579 u29 29),(R Z6808 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u62 (R u54 Z2780 54) 62),(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4547 u102 102) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z906 84),(R Z5604 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,(R Z7481 u116 116),Z1893,Z1893⟩,Z3231⟩,⟨⟨(R Z295 u102 102),(R Z4996 u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1135 7),(R (R Z5737 u102 102) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u108 (R u107 Z2219 107) 108),Z3505⟩,⟨⟨Z450,(R (R Z5261 u102 102) u112 112),Z450,Z450⟩,⟨(R Z1364 u28 28),(R Z6022 u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2556,Z3799⟩,⟨⟨Z704,(R (R Z5401 u112 112) u124 124),Z704,Z704⟩,⟨Z1604,(R Z6861 u116 116),Z1604,Z1604⟩,(R u120 Z2854 120),(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4652 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z952 84),(R Z5641 u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u54 Z1934 54),Z7613,(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z3318⟩,⟨⟨(R u71 Z320 71),(R Z5034 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R (R Z5773 u106 106) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2316 u46 46) u61 61),Z3575⟩,⟨⟨(R u107 Z535 107),(R Z5292 u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1425 84),(R Z6410 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2652,Z3859⟩,⟨⟨(R u71 Z742 71),(R (R Z5444 u100 100) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z6893,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z4325 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4716 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5668 u100 100) u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2007 71),(R Z7749 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3359⟩,⟨⟨(R u7 Z337 7),Z5200,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),Z5827,(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R (R (R Z2396 u102 102) u106 106) u112 112),Z3651⟩,⟨⟨Z599,Z5326,Z599,Z599⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6646 u116 116),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R (R Z2689 u20 20) u56 56),(R Z3927 u100 100)⟩,⟨⟨(R Z783 u12 12),(R Z5469 u106 106),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1724,Z6975,Z1724,Z1724⟩,(R u121 Z2957 121),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4516 u102 102) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5508 u124 124),Z864,Z864⟩,⟨Z1822,Z7258,Z1822,Z1822⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4959 u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1095 54),(R (R Z5712 u102 102) u106 106),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u57 Z2089 57),(R Z7848 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3451⟩,⟨⟨(R u1 Z389 1),Z5243,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5958,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u57 Z2524 57),Z3753⟩,⟨⟨Z679,(R Z5369 u102 102),Z679,Z679⟩,⟨(R u93 Z1583 93),(R Z6839 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u62 (R u54 Z2792 54) 62),(R Z4215 u106 106)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4567 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R Z5611 u106 106),Z910,Z910⟩,⟨Z1911,(R Z7568 u28 28),Z1911,Z1911⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u7 Z304 7),(R (R Z5002 u102 102) u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5742 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u108 (R u107 Z2223 107) 108),Z3521⟩,⟨⟨(R u76 Z477 76),(R (R Z5266 u102 102) u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1374,(R Z6094 u116 116),Z1374,Z1374⟩,(R Z2584 u58 58),Z3809⟩,⟨⟨(R u7 Z713 7),Z5407,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6868,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u120 Z2858 120),Z4289⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4675,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),(R Z5648 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1946 u46 46),Z7698,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3323⟩,⟨⟨(R u71 Z325 71),Z5042,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1184,(R Z5778 u106 106),Z1184,Z1184⟩,Z2325,Z3613⟩,⟨⟨(R u76 Z577 76),(R Z5301 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z6534 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2658,Z3863⟩,⟨⟨(R u71 Z749 71),(R (R Z5452 u100 100) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z6898,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2940 57),Z4339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4925 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z5682 u100 100),Z1046,Z1046⟩,⟨(R u71 Z2016 71),(R (R Z7757 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3380⟩,⟨⟨(R u7 Z341 7),Z5204,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5838 u112 112),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,Z2411,Z3689⟩,⟨⟨(R u93 Z628 93),Z5344,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u126 Z1539 126),Z6713,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2735,Z4071⟩,⟨⟨(R u76 Z795 76),Z5482,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z6995 u28 28),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,(R (R u121 Z2964 121) u125 125),Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4527 u102 102) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R Z5592 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1830,(R Z7322 u28 28),Z1830,Z1830⟩,(R u126 Z3200 126)⟩,⟨⟨Z268,(R Z4964 u124 124),Z268,Z268⟩,⟨Z1114,(R Z5726 u102 102),Z1114,Z1114⟩,(R u121 Z2126 121),Z3458⟩,⟨⟨(R u65 Z421 65),(R (R Z5248 u100 100) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1336,Z5978,Z1336,Z1336⟩,(R u121 Z2538 121),Z3759⟩,⟨⟨Z685,(R Z5378 u106 106),Z685,Z685⟩,⟨Z1589,(R (R Z6846 u28 28) u116 116),Z1589,Z1589⟩,Z2842,Z4232⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4585 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z938 u20 20),(R Z5616 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1921 u102 102),(R Z7589 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z3257⟩,⟨⟨(R u7 Z310 7),(R Z5007 u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R (R Z5748 u102 102) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u107 Z2228 107),Z3547⟩,⟨⟨(R Z491 u106 106),(R Z5271 u106 106),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1387,(R Z6226 u116 116),Z1387,Z1387⟩,(R Z2611 u118 118),Z3824⟩,⟨⟨(R u7 Z720 7),(R Z5413 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,Z6885,Z1637,Z1637⟩,Z2866,Z4298⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4688 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),(R (R (R Z5656 u100 100) u102 102) u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1986 7),(R Z7733 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3337⟩,⟨⟨(R u71 Z329 71),Z5047,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z5784 u106 106) u124 124),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2334,Z3618⟩,⟨⟨(R u76 Z584 76),(R Z5308 u124 124),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u93 Z1485 93),(R Z6558 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2662 u116 116),Z3875⟩,⟨⟨Z761,(R (R Z5457 u102 102) u112 112),Z761,Z761⟩,⟨(R u65 Z1700 65),Z6920,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2947 57),(R Z4364 u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4932,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1056,(R Z5694 u100 100),Z1056,Z1056⟩,⟨(R u71 Z2022 71),Z7777,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3386⟩,⟨⟨(R u71 Z361 71),(R Z5211 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),(R Z5846 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u107 Z2440 107),Z3696⟩,⟨⟨(R u93 Z641 93),Z5348,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u126 Z1545 126),Z6741,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2761,Z4097⟩,⟨⟨(R Z808 u112 112),(R Z5488 u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R (R Z1763 u102 102) u106 106),Z7017,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u57 Z3019 57),(R Z4482 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4535 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),(R Z5600 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1839 u44 44),(R Z7445 u28 28),(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u126 Z3206 126)⟩,⟨⟨Z285,Z4985,Z285,Z285⟩,⟨(R Z1127 u118 118),(R (R Z5732 u102 102) u112 112),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R Z2161 u46 46) u58 58),Z3475⟩,⟨⟨(R u65 Z430 65),(R (R Z5256 u100 100) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1340,Z5998,Z1340,Z1340⟩,(R u121 Z2547 121),Z3769⟩,⟨⟨Z700,(R Z5395 u124 124),Z700,Z700⟩,⟨(R u93 Z1594 93),Z6853,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2849 u56 56),(R Z4247 u124 124)⟩⟩,⟨⟨⟨Z35,Z4635,Z35,Z35⟩,⟨(R u84 Z945 84),(R Z5633 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u54 Z1927 54),(R Z7594 u28 28),(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u7 Z316 7),(R Z5017 u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5764 u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u107 Z2234 107),Z3566⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z5286,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1392,Z6318,Z1392,Z1392⟩,Z2620,Z3835⟩,⟨⟨(R u71 Z733 71),Z5435,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1655,Z6889,Z1655,Z1655⟩,(R u120 Z2914 120),Z4311⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4703 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z5661 u100 100) u102 102) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1993 7),(R Z7743 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3352⟩,⟨⟨(R u71 Z333 71),Z5053,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1219 84),(R (R Z5821 u112 112) u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2345 u125 125),Z3644⟩,⟨⟨(R u108 (R u76 Z590 76) 108),Z5319,(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6610,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,Z2669,Z3883⟩,⟨⟨Z774,(R (R Z5462 u102 102) u124 124),Z774,Z774⟩,⟨Z1706,Z6964,Z1706,Z1706⟩,(R u121 Z2952 121),(R Z4431 u106 106)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4941 u102 102),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1072,(R (R Z5700 u100 100) u124 124),Z1072,Z1072⟩,⟨Z2041,(R Z7794 u116 116),Z2041,Z2041⟩,Z3424⟩,⟨⟨(R u71 Z365 71),Z5218,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1270 121),(R Z5855 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2463,Z3713⟩,⟨⟨Z653,(R Z5358 u100 100),Z653,Z653⟩,⟨Z1562,(R Z6762 u116 116),Z1562,Z1562⟩,(R (R Z2769 u118 118) u125 125),(R Z4116 u124 124)⟩,⟨⟨(R u1 Z823 1),Z5495,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1790 u43 43),(R Z7036 u116 116),(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u57 Z3031 57),(R Z4491 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4508 u100 100) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z853 65),Z5502,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u100 100),(R Z7156 u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4954 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R (R Z5709 u102 102) u106 106),Z1088,Z1088⟩,⟨(R Z2055 u56 56),(R Z7825 u116 116),(R Z2055 u56 56),(R Z2055 u56 56)⟩,Z3443⟩,⟨⟨(R u71 Z370 71),(R Z5237 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5864 u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u57 Z2509 57),Z3738⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5366 u102 102) u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u93 Z1580 93),Z6811,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u62 (R u54 Z2781 54) 62),(R Z4210 u102 102)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4551 u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z907,(R (R Z5606 u102 102) u124 124),Z907,Z907⟩,⟨Z1897,(R Z7486 u116 116),Z1897,Z1897⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z296 u102 102),(R Z4997 u100 100),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1137 7),(R Z5738 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u108 (R u107 Z2220 107) 108),Z3506⟩,⟨⟨Z459,(R Z5262 u102 102),Z459,Z459⟩,⟨(R Z1365 u28 28),Z6030,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2560,Z3803⟩,⟨⟨Z705,Z5403,Z705,Z705⟩,⟨Z1606,Z6864,Z1606,Z1606⟩,(R u120 Z2855 120),(R Z4271 u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4659 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z961,Z5642,Z961,Z961⟩,⟨Z1937,Z7636,Z1937,Z1937⟩,Z3319⟩,⟨⟨(R u71 Z321 71),(R Z5036 u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),(R Z5774 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2318 u46 46) u61 61),Z3579⟩,⟨⟨(R u107 Z538 107),(R Z5294 u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u76 Z1426 76),Z6418,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2655,Z3860⟩,⟨⟨(R u71 Z745 71),(R Z5446 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z6894,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 (R Z2928 u118 118) 120),(R Z4327 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4719,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z5670 u100 100) u106 106) u124 124),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u71 Z2010 71),(R (R Z7752 u28 28) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3372⟩,⟨⟨(R u7 Z338 7),(R Z5201 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),(R Z5830 u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2401,Z3656⟩,⟨⟨(R Z620 u29 29),(R Z5340 u100 100),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z6682 u116 116),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z2719,(R Z3931 u102 102)⟩,⟨⟨(R u76 Z785 76),(R (R Z5471 u106 106) u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1726,(R Z6980 u116 116),Z1726,Z1726⟩,(R u121 Z2961 121),Z4455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4521 u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R (R Z5587 u100 100) u102 102),Z882,Z882⟩,⟨Z1824,Z7273,Z1824,Z1824⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4960,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,(R (R Z5713 u102 102) u106 106),Z1103,Z1103⟩,(R u121 (R u107 Z2121 107) 121),Z3452⟩,⟨⟨(R u1 Z392 1),(R Z5245 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5962,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u57 Z2525 57),Z3754⟩,⟨⟨Z680,(R (R Z5371 u102 102) u124 124),Z680,Z680⟩,⟨Z1585,(R Z6840 u28 28),Z1585,Z1585⟩,Z2825,Z4223⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4571 u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R Z5612 u106 106),Z915,Z915⟩,⟨Z1914,(R Z7578 u28 28),Z1914,Z1914⟩,Z3246⟩,⟨⟨(R u7 Z305 7),(R Z5004 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z5743 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u108 (R u107 Z2224 107) 108),Z3524⟩,⟨⟨(R u76 Z478 76),(R Z5267 u102 102),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1375,Z6138,Z1375,Z1375⟩,Z2596,Z3818⟩,⟨⟨(R u7 Z714 7),Z5408,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6876 u116 116),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u120 Z2859 120),Z4291⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4679,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1001 84),Z5649,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1977,Z7702,Z1977,Z1977⟩,Z3326⟩,⟨⟨(R u71 Z326 71),Z5043,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),(R Z5779 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2326,Z3614⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5302,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z6538 u28 28),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2659,Z3864⟩,⟨⟨(R u71 Z751 71),(R Z5453 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),(R Z6899 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z2941 57),(R Z4343 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4926 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z5687 u100 100) u112 112),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2018 71),(R (R Z7761 u28 28) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3382⟩,⟨⟨(R u7 Z342 7),(R Z5206 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1228 120),(R Z5839 u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2423 u43 43),Z3690⟩,⟨⟨(R u93 Z631 93),(R Z5345 u112 112),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u126 Z1541 126),(R Z6721 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2745 u61 61),(R Z4074 u100 100)⟩,⟨⟨(R u76 Z796 76),Z5484,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z6996 u28 28),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z4473 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4529 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5594 u100 100),Z897,Z897⟩,⟨Z1831,(R (R Z7360 u28 28) u116 116),Z1831,Z1831⟩,(R u126 Z3202 126)⟩,⟨⟨Z269,(R Z4979 u100 100),Z269,Z269⟩,⟨(R Z1124 u118 118),(R Z5728 u102 102),(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u121 Z2128 121),Z3469⟩,⟨⟨(R u65 Z422 65),(R (R Z5251 u100 100) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1337,Z5982,Z1337,Z1337⟩,(R u121 Z2541 121),Z3760⟩,⟨⟨Z686,(R Z5381 u106 106),Z686,Z686⟩,⟨(R u93 Z1590 93),(R Z6847 u28 28),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2843,Z4235⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4587 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z940 u20 20),Z5626,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1922 u102 102),(R Z7590 u28 28),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z312 7),(R Z5008 u102 102),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1158 71),(R Z5749 u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u107 Z2230 107),Z3550⟩,⟨⟨(R Z514 u12 12),(R Z5272 u106 106),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1388,Z6246,Z1388,Z1388⟩,(R (R Z2612 u116 116) u118 118),Z3825⟩,⟨⟨(R u7 Z722 7),Z5414,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1639,Z6886,Z1639,Z1639⟩,Z2877,Z4300⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4689,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),(R (R Z5657 u100 100) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1987 7),(R Z7734 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3339⟩,⟨⟨(R u71 Z330 71),(R Z5049 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1212 120),(R Z5785 u106 106),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2336,Z3619⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5309,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u93 Z1487 93),(R (R Z6562 u28 28) u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2663 u116 116),Z3880⟩,⟨⟨Z762,(R Z5458 u102 102),Z762,Z762⟩,⟨(R u65 Z1701 65),(R Z6930 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4367⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4933,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1058 93),(R (R Z5696 u100 100) u124 124),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2023 71),Z7779,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388⟩,⟨⟨(R u71 Z362 71),(R Z5212 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1245 57),(R (R Z5848 u112 112) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u107 Z2444 107),Z3707⟩,⟨⟨(R u93 Z644 93),(R Z5350 u124 124),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 Z1546 126),Z6743,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2764,Z4099⟩,⟨⟨Z811,(R Z5489 u112 112),Z811,Z811⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z7020 u116 116),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,(R u57 Z3020 57),(R (R Z4486 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4536 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z903 84),(R (R Z5601 u102 102) u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1844 u44 44),(R Z7446 u28 28),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u126 Z3209 126)⟩,⟨⟨Z287,Z4987,Z287,Z287⟩,⟨(R Z1128 u118 118),(R (R Z5733 u102 102) u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3498⟩,⟨⟨(R u65 Z431 65),(R Z5257 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z6002,Z1341,Z1341⟩,(R u121 Z2548 121),Z3776⟩,⟨⟨Z701,Z5396,Z701,Z701⟩,⟨(R u93 Z1595 93),(R Z6854 u116 116),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2850 u56 56),(R Z4248 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4643 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),(R (R Z5636 u112 112) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,(R (R Z7595 u28 28) u116 116),Z1928,Z1928⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨(R u7 Z317 7),(R Z5029 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R (R Z5768 u106 106) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u107 Z2241 107),Z3569⟩,⟨⟨(R u76 Z525 76),Z5288,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1393,(R Z6342 u116 116),Z1393,Z1393⟩,Z2623,Z3837⟩,⟨⟨(R u71 Z736 71),(R Z5436 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1656,Z6890,Z1656,Z1656⟩,(R u120 Z2924 120),Z4312⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4704 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5662 u100 100) u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z7745 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3353⟩,⟨⟨Z334,(R Z5056 u124 124),Z334,Z334⟩,⟨(R u84 Z1220 84),Z5823,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2346 u125 125),Z3645⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z5321,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6618,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,Z2674,Z3884⟩,⟨⟨Z778,(R Z5463 u102 102),Z778,Z778⟩,⟨Z1712,Z6965,Z1712,Z1712⟩,(R u121 Z2953 121),(R Z4432 u106 106)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4944,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1076,(R Z5701 u100 100),Z1076,Z1076⟩,⟨Z2048,Z7798,Z2048,Z2048⟩,Z3425⟩,⟨⟨(R u71 Z366 71),(R Z5220 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1271 121),Z5856,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3715⟩,⟨⟨Z654,(R Z5359 u100 100),Z654,Z654⟩,⟨Z1563,Z6772,Z1563,Z1563⟩,(R (R Z2770 u118 118) u125 125),Z4191⟩,⟨⟨(R u65 Z840 65),(R Z5497 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),(R Z7097 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u57 Z3033 57),(R Z4492 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4510 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z854 65),(R Z5504 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1819,(R Z7192 u28 28),Z1819,Z1819⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4955 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1089 54),(R (R (R Z5710 u102 102) u106 106) u112 112),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),(R Z7830 u116 116),(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,Z3445⟩,⟨⟨Z386,Z5241,Z386,Z386⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5865,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u57 Z2512 57),Z3739⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5367 u102 102),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u93 Z1581 93),Z6822,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u62 (R u54 Z2789 54) 62),(R Z4211 u102 102)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4552 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R Z5607 u102 102),Z908,Z908⟩,⟨Z1908,(R Z7491 u28 28),Z1908,Z1908⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z297 u102 102),(R Z4998 u100 100),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1139 7),(R Z5739 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u108 (R u107 Z2221 107) 108),Z3517⟩,⟨⟨(R u76 Z467 76),(R Z5263 u102 102),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1369,Z6038,Z1369,Z1369⟩,(R u54 Z2573 54),Z3805⟩,⟨⟨(R u7 Z707 7),Z5404,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1614,Z6866,Z1614,Z1614⟩,(R u120 Z2856 120),(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4667 u112 112) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z969,Z5643,Z969,Z969⟩,⟨(R u54 Z1940 54),Z7668,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z3321⟩,⟨⟨(R u71 Z322 71),(R Z5038 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5775 u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2319 u46 46) u61 61),Z3609⟩,⟨⟨(R u76 Z573 76),(R (R Z5296 u112 112) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z6442 u116 116),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2656,Z3861⟩,⟨⟨(R u71 Z746 71),(R Z5448 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1672 1),Z6895,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z4328 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4731 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5671 u100 100) u106 106),Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R Z7753 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3373⟩,⟨⟨(R u7 Z339 7),Z5202,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1225 84),(R Z5833 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2404,Z3663⟩,⟨⟨Z621,(R Z5341 u102 102),Z621,Z621⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6702 u116 116),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u54 Z2722 54),Z4055⟩,⟨⟨Z787,(R Z5472 u106 106),Z787,Z787⟩,⟨Z1729,(R Z6993 u28 28),Z1729,Z1729⟩,(R u121 Z2962 121),(R Z4463 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4523 u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z891 84),(R (R Z5588 u100 100) u106 106),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,(R Z7276 u116 116),Z1825,Z1825⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4961,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R (R Z5715 u102 102) u106 106) u124 124),Z1105,Z1105⟩,(R u121 (R u107 Z2123 107) 121),Z3454⟩,⟨⟨(R u1 Z398 1),Z5246,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5970,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2530,Z3756⟩,⟨⟨Z682,(R Z5372 u102 102),Z682,Z682⟩,⟨Z1586,(R Z6841 u28 28),Z1586,Z1586⟩,Z2836,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4583 u106 106) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5613 u106 106),Z917,Z917⟩,⟨(R Z1919 u102 102),(R Z7586 u116 116),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3254⟩,⟨⟨(R u7 Z306 7),(R (R Z5005 u102 102) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5745 u102 102) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u108 (R u107 Z2225 107) 108),Z3545⟩,⟨⟨(R u76 Z480 76),(R Z5269 u106 106),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1376,(R Z6162 u116 116),Z1376,Z1376⟩,(R (R Z2607 u116 116) u118 118),Z3821⟩,⟨⟨(R u7 Z716 7),(R Z5410 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6881 u116 116),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u120 Z2860 120),Z4292⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4680,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5653 u100 100) u102 102) u106 106),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1981 7),Z7713,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3328⟩,⟨⟨(R u71 Z327 71),(R Z5045 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5781 u106 106) u124 124),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,Z2330,Z3615⟩,⟨⟨(R u108 (R u76 Z581 76) 108),Z5303,(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u93 Z1475 93),(R Z6542 u28 28),(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R Z2660 u116 116),Z3866⟩,⟨⟨Z754,(R (R Z5454 u102 102) u106 106),Z754,Z754⟩,⟨(R u65 Z1695 65),Z6900,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z2945 57),Z4347⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1051 93),(R (R Z5688 u100 100) u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2019 71),Z7769,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384⟩,⟨⟨(R u7 Z343 7),Z5207,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1235,(R (R Z5841 u112 112) u124 124),Z1235,Z1235⟩,(R u107 Z2438 107),Z3691⟩,⟨⟨Z632,Z5346,Z632,Z632⟩,⟨(R u126 Z1542 126),Z6724,(R u126 Z1542 126),(R u126 Z1542 126)⟩,Z2757,(R Z4077 u102 102)⟩,⟨⟨Z798,(R Z5486 u124 124),Z798,Z798⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6999 u28 28) u116 116),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u126 (R u121 Z2998 121) 126),(R (R Z4474 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4531 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R (R Z5596 u100 100) u124 124),Z899,Z899⟩,⟨Z1834,Z7378,Z1834,Z1834⟩,(R u126 Z3203 126)⟩,⟨⟨Z270,(R Z4980 u102 102),Z270,Z270⟩,⟨(R Z1125 u118 118),(R (R Z5730 u102 102) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3471⟩,⟨⟨(R u65 Z424 65),(R Z5252 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1338,Z5986,Z1338,Z1338⟩,(R u121 Z2542 121),Z3762⟩,⟨⟨Z687,Z5391,Z687,Z687⟩,⟨(R u93 Z1591 93),Z6848,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2847 u56 56),Z4236⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4625,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),(R Z5630 u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1923,(R Z7591 u28 28),Z1923,Z1923⟩,(R Z3259 u125 125)⟩,⟨⟨(R u7 Z314 7),(R (R Z5010 u102 102) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z5752 u102 102) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u107 Z2232 107),Z3563⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z5273 u106 106),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1390,Z6270,Z1390,Z1390⟩,Z2613,Z3830⟩,⟨⟨(R u7 Z723 7),(R Z5417 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1653,Z6887,Z1653,Z1653⟩,(R u120 Z2912 120),(R Z4307 u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4691,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),(R (R Z5658 u100 100) u102 102),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1990 7),(R Z7741 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3341⟩,⟨⟨(R u71 Z331 71),Z5050,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5788 u106 106) u124 124),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,(R Z2342 u125 125),Z3620⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5312 u124 124),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u93 Z1490 93),(R Z6566 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2664 u116 116),Z3881⟩,⟨⟨Z768,(R Z5459 u102 102),Z768,Z768⟩,⟨(R u65 Z1703 65),Z6959,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2949 121),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4935 u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1064 93),(R Z5697 u100 100),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2030,(R Z7780 u116 116),Z2030,Z2030⟩,Z3390⟩,⟨⟨(R u71 Z363 71),Z5214,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1265 121),(R Z5849 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u107 Z2446 107),Z3708⟩,⟨⟨Z647,(R (R Z5352 u100 100) u102 102),Z647,Z647⟩,⟨Z1553,Z6757,Z1553,Z1553⟩,(R (R Z2766 u118 118) u125 125),Z4107⟩,⟨⟨(R u1 Z814 1),(R (R Z5492 u112 112) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),Z7021,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u57 Z3022 57),(R Z4489 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4539 u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z904 84),(R Z5602 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1871,Z7461,Z1871,Z1871⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨Z290,(R Z4989 u124 124),Z290,Z290⟩,⟨Z1129,(R (R Z5734 u102 102) u112 112),Z1129,Z1129⟩,(R u108 (R u107 Z2216 107) 108),Z3501⟩,⟨⟨Z436,(R (R Z5258 u102 102) u106 106),Z436,Z436⟩,⟨Z1358,Z6006,Z1358,Z1358⟩,(R u121 Z2550 121),Z3793⟩,⟨⟨Z702,(R Z5397 u112 112),Z702,Z702⟩,⟨Z1597,Z6856,Z1597,Z1597⟩,(R u120 Z2852 120),Z4252⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z948 84),Z5638,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u54 Z1930 54),(R Z7596 u28 28),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z318 71),Z5030,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R Z5770 u106 106) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2295,Z3570⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5290 u124 124),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u84 Z1422 84),(R Z6362 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2632,Z3854⟩,⟨⟨(R u71 Z739 71),(R Z5441 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1657,(R Z6891 u28 28),Z1657,Z1657⟩,(R u120 (R (R Z2925 u116 116) u118 118) 120),Z4319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4707,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5666 u100 100) u106 106),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1996 7),(R (R Z7746 u28 28) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3355⟩,⟨⟨(R u7 Z335 7),(R Z5196 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5824,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,(R Z2347 u125 125),Z3647⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z5323,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z6622 u116 116),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,Z2680,Z3885⟩,⟨⟨(R Z780 u12 12),(R (R Z5466 u106 106) u112 112),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1720,(R Z6969 u116 116),Z1720,Z1720⟩,(R u121 Z2955 121),Z4439⟩⟩,⟨⟨⟨Z194,Z4946,Z194,Z194⟩,⟨Z1077,(R (R Z5703 u100 100) u124 124),Z1077,Z1077⟩,⟨Z2052,(R Z7801 u116 116),Z2052,Z2052⟩,Z3427⟩,⟨⟨(R u71 Z367 71),Z5221,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5858 u124 124),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3733⟩,⟨⟨Z657,(R Z5362 u100 100),Z657,Z657⟩,⟨(R Z1574 u29 29),(R Z6783 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R Z2771 u125 125),Z4195⟩,⟨⟨(R u65 Z843 65),Z5498,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1803,Z7145,Z1803,Z1803⟩,(R u121 Z3055 121),(R Z4494 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4515 u102 102) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z856 65),Z5505,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1821,(R Z7217 u28 28),Z1821,Z1821⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4958,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1092 54),(R (R Z5711 u102 102) u106 106),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z2083,(R Z7846 u116 116),Z2083,Z2083⟩,Z3449⟩,⟨⟨Z387,Z5242,Z387,Z387⟩,⟨Z1288,(R Z5868 u124 124),Z1288,Z1288⟩,(R u57 Z2518 57),Z3741⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5368 u102 102),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u93 Z1582 93),Z6832,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u62 (R u54 Z2790 54) 62),(R Z4212 u102 102)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4565 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,(R Z5609 u106 106),Z909,Z909⟩,⟨Z1909,Z7547,Z1909,Z1909⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z298 u102 102),(R Z5001 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),(R (R Z5741 u102 102) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u108 (R u107 Z2222 107) 108),Z3519⟩,⟨⟨(R u76 Z469 76),(R Z5264 u102 102),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1372,Z6070,Z1372,Z1372⟩,(R u54 Z2579 54),Z3806⟩,⟨⟨(R u7 Z710 7),(R Z5406 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6867 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 Z2857 120),Z4283⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4668 u112 112) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z997 84),(R Z5645 u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u54 Z1943 54),(R Z7676 u116 116),(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z3322⟩,⟨⟨(R u71 Z324 71),(R (R Z5040 u112 112) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R (R Z5777 u106 106) u124 124),Z1182,Z1182⟩,(R (R Z2320 u46 46) u61 61),Z3611⟩,⟨⟨(R u108 (R u76 Z576 76) 108),Z5299,(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u84 Z1431 84),(R Z6486 u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2657,Z3862⟩,⟨⟨(R u71 Z748 71),(R Z5450 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z6896,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2939 57),(R Z4331 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4922,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1044 u29 29),(R Z5681 u100 100),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2013 71),(R Z7754 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3375⟩,⟨⟨(R u7 Z340 7),Z5203,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5837 u124 124),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,Z2409,Z3672⟩,⟨⟨(R Z625 u29 29),(R Z5342 u106 106),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z6710 u116 116),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u54 Z2725 54),Z4063⟩,⟨⟨(R u76 Z790 76),(R Z5481 u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1732,(R Z6994 u28 28),Z1732,Z1732⟩,(R u121 Z2963 121),(R Z4464 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4525 u102 102) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),(R Z5590 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1828,(R Z7285 u116 116),Z1828,Z1828⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z247,Z4962,Z247,Z247⟩,⟨Z1108,(R (R Z5716 u102 102) u106 106),Z1108,Z1108⟩,(R u121 (R u107 Z2125 107) 121),Z3456⟩,⟨⟨(R u65 Z418 65),(R (R Z5247 u100 100) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5974,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2535 121),Z3757⟩,⟨⟨Z683,(R (R Z5375 u106 106) u112 112),Z683,Z683⟩,⟨Z1588,(R Z6843 u28 28),Z1588,Z1588⟩,Z2840,Z4231⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4584 u106 106) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R Z5615 u106 106) u124 124),Z935,Z935⟩,⟨(R Z1920 u102 102),(R Z7588 u28 28),(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3255⟩,⟨⟨(R u7 Z309 7),(R Z5006 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5746 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u107 Z2226 107),Z3546⟩,⟨⟨Z483,(R (R Z5270 u106 106) u112 112),Z483,Z483⟩,⟨Z1384,(R Z6194 u28 28),Z1384,Z1384⟩,(R (R Z2608 u116 116) u118 118),Z3823⟩,⟨⟨(R u7 Z719 7),Z5411,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6884,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2865,Z4295⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4687 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),(R (R Z5655 u100 100) u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1984 7),(R Z7730 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3333⟩,⟨⟨(R u71 Z328 71),Z5046,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1206 u56 56),(R Z5782 u106 106),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2332,Z3616⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R Z5305 u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u93 Z1484 93),(R Z6550 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R Z2661 u116 116),Z3868⟩,⟨⟨Z758,(R Z5456 u102 102),Z758,Z758⟩,⟨(R u65 Z1698 65),Z6919,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2946 57),(R Z4363 u124 124)⟩⟩,⟨⟨⟨Z141,Z4931,Z141,Z141⟩,⟨(R u93 Z1054 93),(R Z5693 u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2021 71),(R Z7774 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3385⟩,⟨⟨(R u7 Z344 7),(R Z5210 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1239 57),(R (R Z5845 u112 112) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u107 Z2439 107),Z3692⟩,⟨⟨(R u93 Z635 93),Z5347,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u126 Z1544 126),Z6740,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2758,(R Z4079 u102 102)⟩,⟨⟨(R u76 Z801 76),Z5487,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7016,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3018,(R (R Z4475 u100 100) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4532 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R (R Z5598 u102 102) u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1837,(R Z7413 u28 28),Z1837,Z1837⟩,(R u126 Z3205 126)⟩,⟨⟨Z271,Z4983,Z271,Z271⟩,⟨(R Z1126 u118 118),(R Z5731 u102 102),(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3472⟩,⟨⟨(R u65 Z428 65),(R Z5254 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1339,(R Z5990 u28 28),Z1339,Z1339⟩,(R u121 Z2544 121),Z3763⟩,⟨⟨Z699,Z5393,Z699,Z699⟩,⟨(R u93 Z1592 93),Z6849,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2848 u56 56),Z4240⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4627,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R Z5632 u112 112),Z943,Z943⟩,⟨Z1925,(R Z7592 u28 28),Z1925,Z1925⟩,(R Z3260 u125 125)⟩,⟨⟨(R u7 Z315 7),(R Z5011 u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5762 u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u107 Z2233 107),Z3564⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z5275 u106 106) u124 124),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1391,(R Z6310 u28 28),Z1391,Z1391⟩,Z2619,Z3833⟩,⟨⟨(R u7 Z725 7),(R Z5432 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1654,Z6888,Z1654,Z1654⟩,(R u120 Z2913 120),(R Z4308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4695,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R (R Z5659 u100 100) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1992 7),(R Z7742 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3351⟩,⟨⟨(R u71 Z332 71),(R Z5052 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1217 120),(R Z5817 u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z2344 u125 125),Z3642⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5316 u102 102),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R u93 Z1495 93) u125 125),Z6602,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2668,Z3882⟩,⟨⟨Z772,(R Z5460 u102 102),Z772,Z772⟩,⟨(R u65 Z1704 65),(R Z6961 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2951 121),(R Z4427 u102 102)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4940 u100 100),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u93 Z1067 93),(R Z5698 u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2035,Z7784,Z2035,Z2035⟩,Z3422⟩,⟨⟨(R u71 Z364 71),Z5216,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5853,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R Z2451 u112 112),Z3710⟩,⟨⟨Z652,(R Z5357 u100 100),Z652,Z652⟩,⟨Z1560,Z6759,Z1560,Z1560⟩,(R (R Z2767 u118 118) u125 125),(R Z4115 u124 124)⟩,⟨⟨(R u1 Z817 1),Z5494,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R Z7025 u116 116),Z1788,Z1788⟩,(R u57 Z3029 57),(R Z4490 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4540 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z905 84),(R Z5603 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1879,(R Z7472 u116 116),Z1879,Z1879⟩,Z3211⟩,⟨⟨Z294,(R (R Z4991 u100 100) u102 102),Z294,Z294⟩,⟨(R u7 Z1132 7),(R (R (R Z5736 u102 102) u112 112) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u108 (R u107 Z2217 107) 108),Z3503⟩,⟨⟨Z440,(R Z5260 u102 102),Z440,Z440⟩,⟨(R Z1363 u28 28),Z6018,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2551 121),Z3795⟩,⟨⟨Z703,(R Z5399 u112 112),Z703,Z703⟩,⟨Z1598,Z6858,Z1598,Z1598⟩,(R u120 Z2853 120),Z4263⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4649 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z950 84),Z5639,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,Z7602,Z1931,Z1931⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u71 Z319 71),Z5032,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2310,Z3572⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z5291,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u76 Z1423 76),(R Z6394 u116 116),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2651,Z3858⟩,⟨⟨(R u71 Z740 71),(R (R Z5443 u100 100) u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1658,Z6892,Z1658,Z1658⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4715 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5667 u100 100) u106 106),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1997 7),(R Z7747 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3357⟩,⟨⟨(R u7 Z336 7),(R Z5197 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,(R Z5826 u124 124),Z1222,Z1222⟩,(R u126 Z2384 126),Z3649⟩,⟨⟨(R u76 Z593 76),(R Z5325 u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6626,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R Z2688 u20 20) u56 56),Z3886⟩,⟨⟨Z782,(R Z5467 u106 106),Z782,Z782⟩,⟨Z1723,Z6970,Z1723,Z1723⟩,(R u121 Z2956 121),(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4948,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5704 u100 100),Z1079,Z1079⟩,⟨(R Z2053 u56 56),(R Z7810 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3428⟩,⟨⟨(R u71 Z368 71),(R Z5235 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1276 121),Z5859,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3735⟩,⟨⟨Z663,(R (R Z5363 u102 102) u106 106),Z663,Z663⟩,⟨Z1578,Z6786,Z1578,Z1578⟩,(R u62 (R u54 Z2777 54) 62),Z4203⟩,⟨⟨(R u65 Z849 65),Z5499,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1805 107),(R Z7150 u116 116),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 (R u107 Z3056 107) 121),(R Z4498 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23263 ok23263)
