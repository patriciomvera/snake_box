import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s21036 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117654455762955) (lf 57349) (lf 57349)) (node (lf 15637717129) (lf 8265042167208377647162) (lf 15637717129) (lf 15637717129)) (node (lf 14966972619) (lf 7231844335302459260950) (lf 14966972619) (lf 14966972619)) (lf 3293463)) (node (node (lf 9887580933094851559428) (lf 1008905279020367900) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3691405347) (lf 1008923970986836054) (lf 3691405347) (lf 3691405347)) (node (lf 6510288983) (lf 1044931881579446308) (lf 6510288983) (lf 6510288983)) (lf 3342675)) (node (node (lf 3691241495) (lf 1117019159478976540) (lf 3691241495) (lf 3691241495)) (node (lf 104466155454618) (lf 675614716802023432) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504007363) (lf 936856480538820676) (lf 15504007363) (lf 15504007363)) (lf 123154362794012)) (node (node (lf 1318945) (lf 8043681235024925491252) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 5903651734897633214476) (lf 56630687899719) (lf 56630687899719)) (lf 2023543) (lf 837769590141796363))) (node (node (node (lf 1335443) (lf 123152013983751) (lf 1335443) (lf 1335443)) (node (lf 837765199679471754) (lf 1116994970223247418) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 123709085573321) (lf 855766398478565398) (lf 123709085573321) (lf 123709085573321)) (lf 3195179)) (node (node (lf 1433759) (lf 1116992771199516700) (lf 1433759) (lf 1433759)) (node (lf 101716973740197) (lf 9150593986731289870426) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610245066907) (lf 999900283486847014) (lf 122610245066907) (lf 122610245066907)) (lf 3539301)) (node (node (lf 2214764553) (lf 100062672109612) (lf 2214764553) (lf 2214764553)) (node (lf 12819325111) (lf 1044925282630533128) (lf 12819325111) (lf 12819325111)) (lf 131407277777063) (lf 100064618266668)) (node (node (lf 1008911880453079184) (lf 1008905279691817012) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933166964805) (lf 936849886958714892) (lf 48933166964805) (lf 48933166964805)) (lf 16577650871) (lf 100064618741814))) (node (node (node (lf 13221568645) (lf 9329049700) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 981890279399964736) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 6272613645666841002010) (lf 14430134419) (lf 14430134419)) (lf 3522871)) (node (node (lf 10805715085) (lf 1116998268757737500) (lf 10805715085) (lf 10805715085)) (node (lf 11437512784544503480342) (lf 126451354222692) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101321435) (lf 882798991359115306) (lf 15101321435) (lf 15101321435)) (lf 3391859)) (node (node (lf 981886983952621706) (lf 117654858416172) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 106115624272032) (lf 1044931879700398088) (lf 106115624272032) (lf 106115624272032)) (lf 1630363545428901930) (lf 136348502523948)) (node (node (lf 55528357404707) (lf 7896107283534492270646) (lf 55528357404707) (lf 55528357404707)) (node (lf 1044949476249747652) (lf 675621313871790100) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16510599358) (lf 102263910432826))) (node (node (node (lf 4899020805) (lf 105557411594268) (lf 4899020805) (lf 4899020805)) (node (lf 35737416622125) (lf 981894676641169480) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151174) (lf 765699903489130528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195205)) (node (node (lf 14161191059) (lf 1008926169741606940) (lf 14161191059) (lf 14161191059)) (node (lf 16711622839) (lf 828743704423596040) (lf 16711622839) (lf 16711622839)) (node (lf 6510223393) (lf 107764488273988) (lf 6510223393) (lf 6510223393)) (lf 117656804573195)) (node (node (lf 2080595991) (lf 6863008549512073887796) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 8191246156226359771144) (lf 15235375299) (lf 15235375299)) (lf 202317723713584) (lf 981883680853491723)) (node (node (lf 88859811120685952352403462) (lf 9150566945342316298294) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712269) (lf 765693306419363860) (lf 1712269) (lf 1712269)) (lf 3211529) (lf 963880280748900424)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804786262) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880969) (lf 963872582355566650) (lf 15637880969) (lf 15637880969)) (node (lf 16040845519) (lf 738672808166719510) (lf 16040845519) (lf 16040845519)) (lf 3293467)) (node (node (lf 81605370723245044590002182) (lf 98963563118620) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170915) (lf 9150593984532266614870) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769417) (lf 891802892078989348) (lf 66526963769417) (lf 66526963769417)) (lf 3440987)) (node (node (lf 118209782145171) (lf 819754091852234796) (lf 118209782145171) (lf 118209782145171)) (node (lf 1564735) (lf 6051252706886319079432) (lf 1564735) (lf 1564735)) (node (lf 195719848542244) (lf 909835982286176326) (lf 195719848542244) (lf 195719848542244)) (lf 126450682527755)) (node (node (lf 2214830097) (lf 8043744285419708792884) (lf 2214830097) (lf 2214830097)) (node (lf 98531217821735768159698950) (lf 6272613637970259607564) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7986798679) (lf 963870384875814966))) (node (node (node (lf 1089541) (lf 1035951068658057312) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 900825485301841984) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322158224) (lf 1044942875756363798) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3440941)) (node (node (lf 1187857) (lf 1008908577555300380) (lf 1187857) (lf 1187857)) (node (lf 101167217918116) (lf 1035947768579670106) (lf 101167217918116) (lf 101167217918116)) (node (lf 122060489179290) (lf 7305793449980110340134) (lf 122060489179290) (lf 122060489179290)) (lf 3441003)) (node (node (lf 1261056276323024916) (lf 1008908577555300396) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 12819292319) (lf 747672310840082440) (lf 12819292319) (lf 12819292319)) (lf 9076870068535266394278) (lf 105557411594251)) (node (node (lf 2885984291) (lf 98963563561012) (lf 2885984291) (lf 2885984291)) (node (lf 48933166964745) (lf 891789697939456012) (lf 48933166964745) (lf 48933166964745)) (lf 206716307161176) (lf 963872583899070522))) (node (node (node (lf 13221666949) (lf 126453166194790) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 1008911877164236864) (lf 7449600047) (lf 7449600047)) (node (lf 1720516) (lf 6272640667264605274138) (lf 1720516) (lf 1720516)) (lf 3473723)) (node (node (lf 11879456905) (lf 109957874253852) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669463) (lf 1117019159479009382) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967070935) (lf 101166881636400) (lf 14967070935) (lf 14967070935)) (lf 3375481)) (node (node (lf 2214830107) (lf 1035947767908483116) (lf 2214830107) (lf 2214830107)) (node (lf 1597507) (lf 101164197281800) (lf 1597507) (lf 1597507)) (lf 62129856929871) (lf 819754091852234763)) (node (node (lf 55528894275589) (lf 9150485880549023481910) (lf 55528894275589) (lf 55528894275589)) (node (lf 1044949476249731208) (lf 6493947549655459119124) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 3195139) (lf 981890280943468608))) (node (node (node (lf 900799099506311300) (lf 123151745122332) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446929) (lf 9150566955237920948296) (lf 62126769446929) (lf 62126769446929)) (node (lf 122609976631495) (lf 7305793446681575456800) (lf 122609976631495) (lf 122609976631495)) (lf 3227975)) (node (node (lf 12013756563) (lf 1117012562409111580) (lf 12013756563) (lf 12013756563)) (node (lf 1116998273120780468) (lf 8191020976244990836744) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101313232) (lf 127556637884486) (lf 15101313232) (lf 15101313232)) (lf 9328492572)) (node (node (lf 6375596055) (lf 8264961099116549947444) (lf 6375596055) (lf 6375596055)) (node (lf 55530236715013) (lf 1044949471886704648) (lf 55530236715013) (lf 55530236715013)) (lf 974899) (lf 98965107015732)) (node (node (lf 8486322024707295297670) (lf 1008906379606097974) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 891794095985967124) (lf 5436465223) (lf 5436465223)) (lf 3178765) (lf 1008916276754251848)))) (node (node (node (node (lf 1335429) (lf 119853479051275) (lf 1335429) (lf 1335429)) (node (lf 1044936279761125512) (lf 9150566947541339553850) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 62128917192777) (lf 765694405930991638) (lf 62128917192777) (lf 62128917192777)) (lf 3277089)) (node (node (lf 1433745) (lf 900819985864507420) (lf 1433745) (lf 1433745)) (node (lf 12282388627) (lf 1035945569153761366) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 828755801064947750) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 963870386419851398) (lf 98962757812268) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 96111964126363120197550110) (lf 720650713075810312) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 56631493189671) (lf 999907975236354118) (lf 56631493189671) (lf 56631493189671)) (lf 9329000476)) (node (node (lf 4362346513) (lf 8265123228703135580212) (lf 4362346513) (lf 4362346513)) (node (lf 127008023044291) (lf 828753600296828940) (lf 127008023044291) (lf 127008023044291)) (lf 16712130791) (lf 1008906381149601846))) (node (node (node (lf 1409392645) (lf 123154362925152) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 8486466149786613104704) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5839151123) (lf 909809594007109654) (lf 5839151123) (lf 5839151123)) (lf 3309873)) (node (node (lf 5435957261) (lf 900825483422728220) (lf 5435957261) (lf 5435957261)) (node (lf 101167217803412) (lf 1117012562409291866) (lf 101167217803412) (lf 101167217803412)) (node (lf 745501) (lf 936839987864404006) (lf 745501) (lf 745501)) (lf 3285391)) (node (node (lf 1269787) (lf 981890277923356716) (lf 1269787) (lf 1269787)) (node (lf 175926223028272) (lf 7305676339897124077576) (lf 175926223028272) (lf 175926223028272)) (lf 9076870067985174806694) (lf 119856096297004)) (node (node (lf 11476967587) (lf 837769592960401462) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852041) (lf 5903633724897170210836) (lf 48933703852041) (lf 48933703852041)) (lf 136905708339384) (lf 1008908580172857402))) (node (node (node (lf 188423) (lf 1117019159478976523) (lf 188423) (lf 188423)) (node (lf 16040468655) (lf 105560633278528) (lf 16040468655) (lf 16040468655)) (node (lf 1605780) (lf 7010528444612839030810) (lf 1605780) (lf 1605780)) (lf 3350935)) (node (node (lf 14027202705) (lf 1117002666804314140) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 6272523563778688778248) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14967038111) (lf 7674737344151785357360) (lf 14967038111) (lf 14967038111)) (lf 3473785)) (node (node (lf 2214830101) (lf 123152013983788) (lf 2214830101) (lf 2214830101)) (node (lf 13356277955) (lf 7305793433487435923464) (lf 13356277955) (lf 13356277955)) (lf 61030076833871) (lf 864790093561856052)) (node (node (lf 12148056197) (lf 8486466144289054965814) (lf 12148056197) (lf 12148056197)) (node (lf 14698537163) (lf 1044923084412551188) (lf 14698537163) (lf 14698537163)) (lf 3326211) (lf 105559827677195))) (node (node (node (lf 352267) (lf 7516553244) (lf 352267) (lf 352267)) (node (lf 12953460881) (lf 9150593976835685220424) (lf 12953460881) (lf 12953460881)) (node (lf 1108007568553951430) (lf 909815091565248544) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3195211)) (node (node (lf 3556941843) (lf 123152819290140) (lf 3556941843) (lf 3556941843)) (node (lf 1414164371814629402) (lf 6051207670890045292552) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101198496) (lf 15570763864) (lf 15101198496) (lf 15101198496)) (lf 102263909990428)) (node (node (lf 12819112095) (lf 8043618184630142189620) (lf 12819112095) (lf 12819112095)) (node (lf 1614019) (lf 1044957168468213768) (lf 1614019) (lf 1614019)) (lf 1666396739890462770) (lf 98963160465419)) (node (node (lf 15637733541) (lf 1035927976967716918) (lf 15637733541) (lf 15637733541)) (node (lf 6375989323) (lf 127553281654804) (lf 6375989323) (lf 6375989323)) (lf 3326221) (lf 109960223342664)))) (node (node (node (node (lf 1597575) (lf 119853881704459) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 9150593969139103825978) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716465226540187664) (lf 891813891356016662) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3162407)) (node (node (lf 1695883) (lf 100062269456412) (lf 1695883) (lf 1695883)) (node (lf 169328347856932) (lf 1008926170010091610) (lf 169328347856932) (lf 169328347856932)) (node (lf 6107521051) (lf 891813892429758502) (lf 6107521051) (lf 6107521051)) (lf 3375461)) (node (node (lf 5972877333) (lf 981884780365135916) (lf 5972877333) (lf 5972877333)) (node (lf 106115691372719) (lf 7231862342004387381256) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400238163494748198) (lf 127558247759960) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 136348770959388)) (node (node (lf 123708011454609) (lf 981883682330198068) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486466157489772093574) (lf 1044928581433901068) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2023639) (lf 1035927978913873974))) (node (node (node (lf 4630814725) (lf 126450683117579) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 8265123235300205346880) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 127553415872534) (lf 1728707) (lf 1728707)) (lf 3473717)) (node (node (lf 3288604689) (lf 105559827677212) (lf 3288604689) (lf 3288604689)) (node (lf 11437260579116744491030) (lf 9150621011627589025888) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034775) (lf 1044931881982099498) (lf 53332690034775) (lf 53332690034775)) (lf 3457393)) (node (node (lf 120409073901723) (lf 1117002666804314156) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691389089) (lf 7231916385199915925512) (lf 106115691389089) (lf 106115691389089)) (lf 16712016073) (lf 126452897726508)) (node (node (lf 12013887651) (lf 8486367065097252634678) (lf 12013887651) (lf 12013887651)) (node (lf 128106595147913) (lf 828744804740546580) (lf 128106595147913) (lf 128106595147913)) (lf 16577716415) (lf 102263641948218))) (node (node (node (lf 1237127) (lf 136348502524016) (lf 1237127) (lf 1237127)) (node (lf 12819226791) (lf 8043744296414825070664) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 738678305724858400) (lf 48934106488855) (lf 48934106488855)) (lf 3473729)) (node (node (lf 5570256915) (lf 1035945568885194780) (lf 5570256915) (lf 5570256915)) (node (lf 106115288719541) (lf 630578720528236552) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690018337) (lf 1044949474571059248) (lf 53332690018337) (lf 53332690018337)) (lf 3219847)) (node (node (lf 2214846491) (lf 126450683117612) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1044942874816839688) (lf 13624729795) (lf 13624729795)) (lf 16040911023) (lf 963869285364187188)) (node (node (lf 56628540203047) (lf 981884781036519478) (lf 56628540203047) (lf 56628540203047)) (node (lf 1712331) (lf 747678907909849108) (lf 1712331) (lf 1712331)) (lf 3514795) (lf 105560632983559))) (node (node (node (lf 1400971) (lf 864790088797028380) (lf 1400971) (lf 1400971)) (node (lf 3959857203) (lf 981902373222563926) (lf 3959857203) (lf 3959857203)) (node (lf 1108007568553853078) (lf 828753601907441700) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244369)) (node (node (lf 12147925125) (lf 7517011996) (lf 12147925125) (lf 12147925125)) (node (lf 105015911276699) (lf 7231799291609604079624) (lf 105015911276699) (lf 105015911276699)) (node (lf 6778806339) (lf 891820484265033796) (lf 6778806339) (lf 6778806339)) (lf 117656804573212)) (node (node (lf 14966579355) (lf 8265006135112823734324) (lf 14966579355) (lf 14966579355)) (node (lf 47833655337027) (lf 7010429357724455305228) (lf 47833655337027) (lf 47833655337027)) (lf 1859795) (lf 1116991672695062580)) (node (node (lf 11879620745) (lf 1116992771199991862) (lf 11879620745) (lf 11879620745)) (node (lf 14027448519) (lf 1044919786011836438) (lf 14027448519) (lf 14027448519)) (lf 3293455) (lf 981902375571374166))))) (node (node (node (node (node (lf 286725) (lf 1035945571099918422) (lf 286725) (lf 286725)) (node (lf 12416589961) (lf 9150485882748046737466) (lf 12416589961) (lf 12416589961)) (node (lf 16040714443) (lf 7305631311597431685142) (lf 16040714443) (lf 16040714443)) (lf 3490073)) (node (node (lf 9887652990688889487364) (lf 98962757812252) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691405331) (lf 8486511197877514797142) (lf 3691405331) (lf 3691405331)) (node (lf 66526426882121) (lf 7305793448880598712356) (lf 66526426882121) (lf 66526426882121)) (lf 3359063)) (node (node (lf 5838725143) (lf 7517061148) (lf 5838725143) (lf 5838725143)) (node (lf 104466155389082) (lf 8191029983444245594120) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504007331) (lf 1044949475913236548) (lf 15504007331) (lf 15504007331)) (lf 6711115783)) (node (node (lf 2214846493) (lf 8265042163909842763828) (lf 2214846493) (lf 2214846493)) (node (lf 56630687948871) (lf 6051225687487578062860) (lf 56630687948871) (lf 56630687948871)) (lf 8121147495) (lf 837769595577647158))) (node (node (node (lf 1597587) (lf 123154362826848) (lf 1597587) (lf 1597587)) (node (lf 95668988559498) (lf 7896107289032050409536) (lf 95668988559498) (lf 95668988559498)) (node (lf 15101206729) (lf 1044939577221431318) (lf 15101206729) (lf 15101206729)) (lf 3244331)) (node (node (lf 1695903) (lf 864793387331960860) (lf 1695903) (lf 1695903)) (node (lf 101716973740181) (lf 1035947767908565082) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610245001371) (lf 127555698212902) (lf 122610245001371) (lf 122610245001371)) (lf 3359079)) (node (node (lf 5972959253) (lf 100063074762796) (lf 5972959253) (lf 5972959253)) (node (lf 12819325103) (lf 828753600028393480) (lf 12819325103) (lf 12819325103)) (lf 135805324288199) (lf 100059182366731)) (node (node (lf 1008911880453079184) (lf 1008905280094470196) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 40136939708425) (lf 101164465717260) (lf 40136939708425) (lf 40136939708425)) (lf 2039929) (lf 100064887177270))) (node (node (node (lf 10000375941) (lf 136348502524004) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 9150566950839874437184) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 6493974574551758274586) (lf 14698569923) (lf 14698569923)) (lf 3359035)) (node (node (lf 11879456909) (lf 963880277192015900) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 1117019159478976612) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321431) (lf 891806190613872682) (lf 15101321431) (lf 15101321431)) (lf 3506547)) (node (node (lf 8043618172539877081226) (lf 117655261069356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115624206496) (lf 882806691161735176) (lf 106115624206496) (lf 106115624206496)) (lf 1630361895557480490) (lf 136347495268363)) (node (node (lf 55528894275619) (lf 8043681236124437119030) (lf 55528894275619) (lf 55528894275619)) (node (lf 936859236700815496) (lf 1044917586854330388) (lf 936859236700815496) (lf 936859236700815496)) (lf 15973728446) (lf 1116994971498381370))) (node (node (node (lf 9740205138888510980100) (lf 109955994976284) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446959) (lf 8486484168583169130568) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151126) (lf 792721501253402656) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3227973)) (node (node (lf 10403111059) (lf 119853479051292) (lf 10403111059) (lf 10403111059)) (node (lf 12953526453) (lf 7305577260705321746440) (lf 12953526453) (lf 12953526453)) (node (lf 53332287299617) (lf 936857586492899398) (lf 53332287299617) (lf 53332287299617)) (lf 9060614155)) (node (node (lf 4228112411) (lf 7084369478396991160372) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 1044943974328483848) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 202317723467824) (lf 981883684142137396)) (node (node (lf 15503515811) (lf 1008906378800791606) (lf 15503515811) (lf 15503515811)) (node (lf 1613965) (lf 7010555462912068419604) (lf 1613965) (lf 1613965)) (lf 3227913) (lf 981894678989979720)))) (node (node (node (node (lf 1106053) (lf 1117010364392734806) (lf 1106053) (lf 1106053)) (node (lf 828759099600830600) (lf 8265123232001670463546) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1712209) (lf 828753600967917590) (lf 1712209) (lf 1712209)) (lf 3391773)) (node (node (lf 1187979) (lf 1116991671687872540) (lf 1187979) (lf 1187979)) (node (lf 12148170899) (lf 1035945568885309526) (lf 12148170899) (lf 12148170899)) (node (lf 6510288969) (lf 936838888352776228) (lf 6510288969) (lf 6510288969)) (lf 3473755)) (node (node (lf 819742003734659206) (lf 864790088797028396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356244535) (lf 828750301493461000) (lf 35738356244535) (lf 35738356244535)) (node (lf 1603336999258325028) (lf 936857580050448454) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 126453166161948)) (node (node (lf 4362346525) (lf 8265105214304626065460) (lf 4362346525) (lf 4362346525)) (node (lf 127007083520195) (lf 720652912099065868) (lf 127007083520195) (lf 127007083520195)) (lf 7986798647) (lf 963870381587218443))) (node (node (node (lf 872488965) (lf 1035951066443415563) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 900825486107148352) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 7674737329858134196246) (lf 1728595) (lf 1728595)) (lf 3457325)) (node (node (lf 1140957193) (lf 102261292744732) (lf 1140957193) (lf 1140957193)) (node (lf 101167217918100) (lf 9150621008329054142554) (lf 101167217918100) (lf 101167217918100)) (node (lf 120410617757850) (lf 882796792335859750) (lf 120410617757850) (lf 120410617757850)) (lf 3457387)) (node (node (lf 1261056275651919880) (lf 102261695397932) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 7084410014100092207262) (lf 8191102041038283653128) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 8781695141208057757862) (lf 109960223064108)) (node (node (lf 3422855203) (lf 1116991671688314932) (lf 3422855203) (lf 3422855203)) (node (lf 48933703852101) (lf 936825694213242892) (lf 48933703852101) (lf 48933703852101)) (lf 25233924184) (lf 963872584167505978))) (node (node (node (lf 13221798021) (lf 126452897808486) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 9150593972437638709312) (lf 11879702699) (lf 11879702699)) (node (lf 1720468) (lf 828753601236353050) (lf 1720468) (lf 1720468)) (lf 3522875)) (node (node (lf 14026940553) (lf 1035937872303685660) (lf 14026940553) (lf 14026940553)) (node (lf 105015642841239) (lf 1117019159479058534) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070927) (lf 7305793455477668479024) (lf 14967070927) (lf 14967070927)) (lf 3408249)) (node (node (lf 15944730714125) (lf 119853881704492) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 999900281473581064) (lf 4765294659) (lf 4765294659)) (lf 62129856929839) (lf 819754097556504628)) (node (node (lf 10773132750418740527108) (lf 8043744286519220420662) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663051) (lf 6272613642368306118676) (lf 1663051) (lf 1663051)) (lf 3227907) (lf 1008911878707740736))) (node (node (node (lf 1138699) (lf 6711246876) (lf 1138699) (lf 1138699)) (node (lf 11215908654132681342992) (lf 1008916274405441608) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122609976631447) (lf 882793493800976416) (lf 122609976631447) (lf 122609976631447)) (lf 3293511)) (node (node (lf 14161240211) (lf 123152013983772) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1044916486537379848) (lf 1531963) (lf 1531963)) (node (lf 123709957996704) (lf 114361558040656) (lf 123709957996704) (lf 123709957996704)) (lf 98959536390155)) (node (node (lf 6375858207) (lf 819754094939258932) (lf 6375858207) (lf 6375858207)) (node (lf 1459205866317692932) (lf 999873890375893000) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 811091) (lf 98962757812235)) (node (node (lf 11879637157) (lf 1035927976699265078) (lf 11879637157) (lf 11879637157)) (node (lf 6376005711) (lf 1044943975133790228) (lf 6376005711) (lf 6376005711)) (lf 3195149) (lf 1008916277022687304)))) (node (node (node (node (lf 1597573) (lf 119856096378970) (lf 1597573) (lf 1597573)) (node (lf 1044936280432230536) (lf 1008908577824047162) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 53331750363153) (lf 792716003695263766) (lf 53331750363153) (lf 53331750363153)) (lf 3326241)) (node (node (lf 1695889) (lf 963870381587218460) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 1035945569556414550) (lf 12550824099) (lf 12550824099)) (node (lf 6376087627) (lf 828759099599880230) (lf 6376087627) (lf 6376087627)) (lf 3342687)) (node (node (lf 7896026205551422750854) (lf 864791188308672556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732412989545260630046) (lf 8191075019440519381000) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 61029808136231) (lf 127556637098054) (lf 61029808136231) (lf 61029808136231)) (lf 9060614172)) (node (node (lf 6510092321) (lf 981883681524891700) (lf 6510092321) (lf 6510092321)) (node (lf 7896134315035445444742) (lf 6494019602851450667020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16712130775) (lf 1008906381418037302))) (node (node (node (lf 2483134469) (lf 123154631360608) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458380) (lf 963875880487796800) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12470404365078690807826) (lf 936831191771381782) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3375413)) (node (node (lf 2214731785) (lf 963875879145439260) (lf 2214731785) (lf 2214731785)) (node (lf 1499191) (lf 123152416669792) (lf 1499191) (lf 1499191)) (node (lf 794653) (lf 999890383050309670) (lf 794653) (lf 794653)) (lf 3309935)) (node (node (lf 50031738724379) (lf 105560632983596) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926223028256) (lf 7674611221371986198536) (lf 175926223028256) (lf 175926223028256)) (lf 136904835915977) (lf 123154631229484)) (node (node (lf 12013838499) (lf 8043645207327418089526) (lf 12013838499) (lf 12013838499)) (node (lf 114912455614661) (lf 6051207677487115059220) (lf 114912455614661) (lf 114912455614661)) (lf 16712122552) (lf 102261292744715))) (node (node (node (lf 319495) (lf 9060614250) (lf 319495) (lf 319495)) (node (lf 11745452199) (lf 1116998268758032448) (lf 11745452199) (lf 11745452199)) (node (lf 1761367) (lf 101165405241370) (lf 1761367) (lf 1761367)) (lf 3375425)) (node (node (lf 1204243) (lf 981902372551442460) (lf 1204243) (lf 1204243)) (node (lf 9076626847213796245654) (lf 7231754255613330292744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8265145767599913156766) (lf 891809489148756016) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3506553)) (node (node (lf 2214830093) (lf 123152416636972) (lf 2214830093) (lf 2214830093)) (node (lf 13624713411) (lf 7674728314962298044424) (lf 13624713411) (lf 13624713411)) (lf 61030076833839) (lf 864790088797028363)) (node (node (lf 98967120789636) (lf 963870382929657910) (lf 98967120789636) (lf 98967120789636)) (node (lf 14698504387) (lf 6272631656766815633428) (lf 14698504387) (lf 14698504387)) (lf 3350935) (lf 1035933476472012864))) (node (node (node (lf 614411) (lf 136347495268380) (lf 614411) (lf 614411)) (node (lf 105564995960976) (lf 1117002666804592712) (lf 105564995960976) (lf 105564995960976)) (node (lf 999917328870719638) (lf 936836689329520672) (lf 999917328870719638) (lf 999917328870719638)) (lf 3342667)) (node (node (lf 29139004465171) (lf 1117015860944044060) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414164371814563866) (lf 6124994647185017716744) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1859683) (lf 130854232637528) (lf 1859683) (lf 1859683)) (lf 105557411463179)) (node (node (lf 14966595743) (lf 8264979113515059462196) (lf 14966595743) (lf 14966595743)) (node (lf 1646789) (lf 5534689831825006821388) (lf 1646789) (lf 1646789)) (lf 2023651) (lf 98965375500340)) (node (node (lf 12416589991) (lf 1035927977370370102) (lf 12416589991) (lf 12416589991)) (node (lf 7449731147) (lf 6272586621870053474326) (lf 7449731147) (lf 7449731147)) (lf 3162383) (lf 109960223391816)))) (node (node (node (node (lf 1204363) (lf 119856096428122) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 102262098395194) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716473473078771728) (lf 101165136805910) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3211559)) (node (node (lf 1302663) (lf 1035927976698888220) (lf 1302663) (lf 1302663)) (node (lf 169328347856916) (lf 8486511200076538052698) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232909840411) (lf 909828290939273254) (lf 52232909840411) (lf 52232909840411)) (lf 3391845)) (node (node (lf 2214780937) (lf 1008906378532012076) (lf 2214780937) (lf 2214780937)) (node (lf 12953575607) (lf 7305649318299359805448) (lf 12953575607) (lf 12953575607)) (node (lf 131407277777123) (lf 130857453863000) (lf 131407277777123) (lf 131407277777123)) (lf 98959536521227)) (node (node (lf 105563922088080) (lf 9150566944242804670516) (lf 105563922088080) (lf 105563922088080)) (node (lf 8486466157489704943750) (lf 828759097855049740) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023607) (lf 100064618692662))) (node (node (node (lf 9463472261) (lf 7114358795) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 981890278594658368) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 1071939182068957206) (lf 1728659) (lf 1728659)) (lf 3522869)) (node (node (lf 5436088337) (lf 1035933474257109020) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578662) (lf 123152819372128) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913153249393756454942) (lf 909828291207708714) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3482023)) (node (node (lf 120409073868947) (lf 981902372551442476) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691323553) (lf 7305703361494888349704) (lf 106115691323553) (lf 106115691323553)) (lf 136355080093896) (lf 126450682658827)) (node (node (lf 15235113123) (lf 864791191127326774) (lf 15235113123) (lf 15235113123)) (node (lf 128107132035269) (lf 7010438369321756573716) (lf 128107132035269) (lf 128107132035269)) (lf 16040845503) (lf 102261695397899))) (node (node (node (lf 1368199) (lf 98959536521244) (lf 1368199) (lf 1368199)) (node (lf 16040452263) (lf 8265105225299742343240) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 828753601639006240) (lf 47834326425623) (lf 47834326425623)) (lf 3522881)) (node (node (lf 10134659219) (lf 117654858416156) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 5534689829625983565832) (lf 12416639157) (lf 12416639157)) (node (lf 53332689952801) (lf 127555160703024) (lf 53332689952801) (lf 53332689952801)) (lf 3416479)) (node (node (lf 2214846487) (lf 7114358828) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 7453376393276635529224) (lf 14161600707) (lf 14161600707)) (lf 131407076245678) (lf 963869282075574283)) (node (node (lf 10846928735012479320070) (lf 8486484158687564480566) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663173) (lf 6494019607249497178132) (lf 1663173) (lf 1663173)) (lf 3547567) (lf 105562445316160))) (node (node (node (lf 1663115) (lf 900818886352863260) (lf 1663115) (lf 1663115)) (node (lf 3557187619) (lf 8486484176279750525014) (lf 3557187619) (lf 3557187619)) (node (lf 9076798001593970114710) (lf 765702102512386084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260753)) (node (node (lf 98966046916740) (lf 136347495727132) (lf 98966046916740) (lf 98966046916740)) (node (lf 105015911211163) (lf 7305586267904576503816) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778806307) (lf 8191246189211708604484) (lf 6778806307) (lf 6778806307)) (lf 117657073008668)) (node (node (lf 12819095703) (lf 864790091213045812) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 5682272791614206427148) (lf 56629748359235) (lf 56629748359235)) (lf 1859763) (lf 1116991671687872523)) (node (node (lf 15637815461) (lf 8043645209526441345082) (lf 15637815461) (lf 15637815461)) (node (lf 14966989007) (lf 6051252714582900473878) (lf 14966989007) (lf 14966989007)) (lf 3326223) (lf 981902375839809622))))) (node (node (node (node (node (lf 548869) (lf 117656804737110) (lf 548869) (lf 548869)) (node (lf 15637881009) (lf 8043744288718243676218) (lf 15637881009) (lf 15637881009)) (node (lf 14966972615) (lf 720658409657204758) (lf 14966972615) (lf 14966972615)) (lf 3195163)) (node (node (lf 9887652997286160605194) (lf 1035926877187244060) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12282405043) (lf 1008923971389489238) (lf 12282405043) (lf 12282405043)) (node (lf 5973401673) (lf 882795692824231972) (lf 5973401673) (lf 5973401673)) (lf 3490135)) (node (node (lf 5838921751) (lf 136347495776284) (lf 5838921751) (lf 5838921751)) (node (lf 102816283967642) (lf 1044917586049024008) (lf 102816283967642) (lf 102816283967642)) (node (lf 126459072495778) (lf 999906875724726340) (lf 126459072495778) (lf 126459072495778)) (lf 6711115787)) (node (node (lf 4362346527) (lf 900818888634728500) (lf 4362346527) (lf 4362346527)) (node (lf 98530627489893313900199942) (lf 6272586616372495335436) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8121147479) (lf 864791193073483830))) (node (node (node (lf 1597603) (lf 123152013983755) (lf 1597603) (lf 1597603)) (node (lf 102266259726474) (lf 8043681241621995257920) (lf 102266259726474) (lf 102266259726474)) (node (lf 15101206673) (lf 7305793441184017317910) (lf 15101206673) (lf 15101206673)) (lf 3309867)) (node (node (lf 1695919) (lf 900822184887795740) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 119854284439642) (lf 99517816152213) (lf 99517816152213)) (node (lf 122060489244874) (lf 1071957877524906022) (lf 122060489244874) (lf 122060489244874)) (lf 3457383)) (node (node (lf 5972860937) (lf 900822184887795756) (lf 5972860937) (lf 5972860937)) (node (lf 12819325087) (lf 7231871349203642138632) (lf 12819325087) (lf 12819325087)) (lf 131407143526599) (lf 100064886702124)) (node (node (lf 123158188531856) (lf 9150593965840568942644) (lf 123158188531856) (lf 123158188531856)) (node (lf 48933703852103) (lf 7305793435686459179020) (lf 48933703852103) (lf 48933703852103)) (lf 206716307161176) (lf 1116992772206690358))) (node (node (node (lf 13221601413) (lf 136347495727115) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1008911876358930496) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 6272631660065350516762) (lf 14698569875) (lf 14698569875)) (lf 3391803)) (node (node (lf 14026940557) (lf 981894675969933340) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 7517061220) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321423) (lf 127554758049834) (lf 15101321423) (lf 15101321423)) (lf 3539315)) (node (node (lf 18143888236565) (lf 1008926169741606956) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194036617376) (lf 891813890416492552) (lf 869299194036617376) (lf 869299194036617376)) (lf 1957999) (lf 136348770959404)) (node (node (lf 55528894341157) (lf 8265042165009354391606) (lf 55528894341157) (lf 55528894341157)) (node (lf 1044945627757707400) (lf 6051225691885624573972) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 135255903944894) (lf 900825487650652224))) (node (node (node (lf 13490004101) (lf 117653515894812) (lf 13490004101) (lf 13490004101)) (node (lf 35737416605713) (lf 981894677043822664) (lf 35737416605713) (lf 35737416605713)) (node (lf 103367511405016791359471638) (lf 101165807894560) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3162439)) (node (node (lf 12013723795) (lf 119853881704476) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 7674512142180183867400) (lf 16711622837) (lf 16711622837)) (node (lf 12986944728738332016672) (lf 108863999901766) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 136348502523915)) (node (node (lf 6375596059) (lf 7896026217641687826484) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 909801897425715208) (lf 1613893) (lf 1613893)) (lf 974947) (lf 1008905281637974068)) (node (node (lf 12282355879) (lf 8486511180285328752694) (lf 12282355879) (lf 12282355879)) (node (lf 114362766885004) (lf 1044931880505704468) (lf 114362766885004) (lf 114362766885004)) (lf 3293449) (lf 981894679258415176)))) (node (node (node (node (lf 1138821) (lf 1008926169741606919) (lf 1138821) (lf 1138821)) (node (lf 1044936280432230564) (lf 8486484160886587736122) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 53331750412361) (lf 7305658333195195957270) (lf 53331750412361) (lf 53331750412361)) (lf 3440925)) (node (node (lf 1187975) (lf 837769590141796380) (lf 1187975) (lf 1187975)) (node (lf 12550856883) (lf 117655261184086) (lf 12550856883) (lf 12550856883)) (node (lf 8120967257) (lf 1044949473765752868) (lf 8120967257) (lf 8120967257)) (lf 3490139)) (node (node (lf 963857191810515078) (lf 981883680853491756) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35738356211759) (lf 7231844327605877866504) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848296484) (lf 8191291226307494019142) (lf 195719848296484) (lf 195719848296484)) (lf 7113768967)) (node (node (lf 6509830173) (lf 963869283015376948) (lf 6509830173) (lf 6509830173)) (node (lf 127007486189767) (lf 738667310608580620) (lf 127007486189767) (lf 127007486189767)) (lf 7986667575) (lf 981884780365135883))) (node (node (node (lf 2483101701) (lf 123154362876000) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 8043744292016778559552) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107619411) (lf 891795195497594902) (lf 6107619411) (lf 6107619411)) (lf 3522861)) (node (node (lf 2214731789) (lf 102262098051100) (lf 2214731789) (lf 2214731789)) (node (lf 828761849185206420) (lf 119854284488794) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 999919527894007962) (lf 7674737338654227218470) (lf 999919527894007962) (lf 999919527894007962)) (lf 3506539)) (node (node (lf 1261056276323024904) (lf 102262098051116) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1581121) (lf 1044926382142177288) (lf 1581121) (lf 1581121)) (lf 9076843046387410583718) (lf 117656804573228)) (node (node (lf 2886000675) (lf 1116991671688364084) (lf 2886000675) (lf 2886000675)) (node (lf 44535120437257) (lf 127552744783884) (lf 44535120437257) (lf 44535120437257)) (lf 136905775456441) (lf 981886979388424203))) (node (node (node (lf 1105927) (lf 126451354222603) (lf 1105927) (lf 1105927)) (node (lf 11879702695) (lf 1035933474257403968) (lf 11879702695) (lf 11879702695)) (node (lf 14094467220) (lf 6494019610548032061466) (lf 14094467220) (lf 14094467220)) (lf 3244351)) (node (node (lf 11879587985) (lf 109958276907036) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 5903588682303826657288) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967070879) (lf 882802289893998640) (lf 14967070879) (lf 14967070879)) (lf 3424633)) (node (node (lf 1946378261) (lf 119854284357676) (lf 1946378261) (lf 1946378261)) (node (lf 5033730115) (lf 855758701897170952) (lf 5033730115) (lf 5033730115)) (lf 62129856897103) (lf 837768490630152203)) (node (node (lf 10773348923200854310916) (lf 8265105215404137693238) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 828750302298767380) (lf 58829979639883) (lf 58829979639883)) (lf 3293443) (lf 1008911876090232843))) (node (node (node (lf 106507) (lf 126450682658844) (lf 106507) (lf 106507)) (node (lf 11216124826914795126800) (lf 1008916274808094792) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 122609976533143) (lf 891800693055733792) (lf 122609976533143) (lf 122609976533143)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 1035951066443415580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576050203) (lf 5682272789415183171592) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101313184) (lf 127557308973136) (lf 15101313184) (lf 15101313184)) (lf 100064618266652)) (node (node (lf 10805829787) (lf 819754095341912116) (lf 10805829787) (lf 10805829787)) (node (lf 13490495683) (lf 127552476348424) (lf 13490495683) (lf 13490495683)) (lf 811059) (lf 1035926879402246196)) (node (node (lf 12416508069) (lf 100062672486454) (lf 12416508069) (lf 12416508069)) (node (lf 7449747535) (lf 936830092259754004) (lf 7449747535) (lf 7449747535)) (lf 3244301) (lf 109960223293512)))) (node (node (node (node (lf 1204359) (lf 1035947767908483083) (lf 1204359) (lf 1204359)) (node (lf 1044936280432214152) (lf 8486511182484352008250) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 62127843385361) (lf 1044931880639922198) (lf 62127843385361) (lf 62127843385361)) (lf 3195173)) (node (node (lf 1302667) (lf 981884780365135900) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 117655261233238) (lf 12550824083) (lf 12550824083)) (node (lf 6376087579) (lf 855785095410728998) (lf 6376087579) (lf 6376087579)) (lf 3490145)) (node (node (lf 2214780949) (lf 900819985864507436) (lf 2214780949) (lf 2214780949)) (node (lf 106115691405495) (lf 1044923083607244808) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400242012121219142) (lf 127556905533514) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 9329049628)) (node (node (lf 87046201075363972919820304) (lf 8486484157588052852788) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8486430125394151096454) (lf 828755799320117260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712130743) (lf 100064618643510))) (node (node (node (lf 4630618117) (lf 1117015861950873696) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 963875880890449984) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1761491) (lf 1044949472826228758) (lf 1761491) (lf 1761491)) (lf 3391797)) (node (node (lf 3288473609) (lf 981890277923356700) (lf 3288473609) (lf 3288473609)) (node (lf 30239992635415) (lf 123152819322976) (lf 30239992635415) (lf 30239992635415)) (node (lf 191321466421276) (lf 127554489614374) (lf 191321466421276) (lf 191321466421276)) (lf 3408241)) (node (node (lf 85231410240267290920763402) (lf 981894675969933356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1441187619047604256) (lf 765686709349597192) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 16712016103) (lf 9060515884)) (node (node (lf 15235063971) (lf 8265006136212335362102) (lf 15235063971) (lf 15235063971)) (node (lf 128106595147973) (lf 6124994653782087483412) (lf 128106595147973) (lf 128106595147973)) (lf 136905708339384) (lf 1035930177937129530))) (node (node (node (lf 581639) (lf 9329049706) (lf 581639) (lf 581639)) (node (lf 12819226795) (lf 1035933474525855808) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 1044943975536443418) (lf 52232775721031) (lf 52232775721031)) (lf 3408193)) (node (node (lf 1812111379) (lf 1008923970718318620) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 7305541231908302716936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 1044943977012838448) (lf 1843297) (lf 1843297)) (lf 3539321)) (node (node (lf 1946329101) (lf 123152819290156) (lf 1946329101) (lf 1946329101)) (node (lf 14161584323) (lf 882780299661443080) (lf 14161584323) (lf 14161584323)) (lf 13503521126143398363182) (lf 900818890580885556)) (node (node (lf 1368103) (lf 963870383332311094) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 6272640663966070390804) (lf 981897982089117834) (lf 981897982089117834)) (lf 3449251) (lf 1035933474257109003))) (node (node (node (lf 1155211) (lf 819754091852234780) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 1117002666804641864) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 999887084515426336) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178833)) (node (node (lf 3557007381) (lf 126450683117596) (lf 3557007381) (lf 3557007381)) (node (lf 1414162721943142426) (lf 6493929528659879837704) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913040483) (lf 127556100227134) (lf 6913040483) (lf 6913040483)) (lf 109960223064092)) (node (node (lf 10671579287) (lf 837768493851426868) (lf 10671579287) (lf 10671579287)) (node (lf 13490495621) (lf 5682263784414951669772) (lf 13490495621) (lf 13490495621)) (lf 2023635) (lf 98965107114036)) (node (node (lf 15637880999) (lf 100063075188790) (lf 15637880999) (lf 15637880999)) (node (lf 6375989319) (lf 7305604289999667413014) (lf 6375989319) (lf 6375989319)) (lf 3211535) (lf 1117002667811340360)))) (node (node (node (node (lf 1335435) (lf 1117012563415990362) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1116994970223149114) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298454544) (lf 999900282413105174) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3227943)) (node (node (lf 1433735) (lf 100062672109596) (lf 1433735) (lf 1433735)) (node (lf 1387137825643986964) (lf 1008926170412744794) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12765570287405265141786) (lf 936849888703545382) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3424613)) (node (node (lf 5972959255) (lf 100062269456428) (lf 5972959255) (lf 5972959255)) (node (lf 12953575599) (lf 7674584199774221926408) (lf 12953575599) (lf 12953575599)) (lf 128108608643271) (lf 98965375057964)) (node (node (lf 123156108132496) (lf 1008905279289163828) (lf 123156108132496) (lf 123156108132496)) (node (lf 1646665) (lf 792710506137124876) (lf 1646665) (lf 1646665)) (lf 16577781975) (lf 100062672109579))) (node (node (node (lf 10000343173) (lf 9060614244) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 8486484164185122619456) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1044957169407737878) (lf 14698602707) (lf 14698602707)) (lf 3359031)) (node (node (lf 5436219409) (lf 105560230330396) (lf 5436219409) (lf 5436219409)) (node (lf 11437512784544503578646) (lf 1117015860944126048) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195735) (lf 101166478983210) (lf 123710025195735) (lf 123710025195735)) (lf 3539313)) (node (node (lf 837756402512576650) (lf 117654455762988) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288670369) (lf 7674638242969750470664) (lf 106115288670369) (lf 106115288670369)) (lf 1630363545429098570) (lf 126453166161964)) (node (node (lf 8338730055520019054755) (lf 864791191529979958) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912455598217) (lf 7305586274501646270484) (lf 114912455598217) (lf 114912455598217)) (lf 16510730462) (lf 102263641997370))) (node (node (node (lf 1630343) (lf 100059182366748) (lf 1630343) (lf 1630343)) (node (lf 16040583343) (lf 9150548940839411433544) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 747685504979615776) (lf 52232641372183) (lf 52232641372183)) (lf 3547567)) (node (node (lf 10403094675) (lf 117655261069340) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 5903624711100845686792) (lf 12953526455) (lf 12953526455)) (node (lf 6510288977) (lf 104465953390654) (lf 6510288977) (lf 6510288977)) (lf 3383707)) (node (node (lf 4228128799) (lf 7517012012) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 7674737322161552801800) (lf 15235342531) (lf 15235342531)) (lf 62129856716849) (lf 981883680853491719)) (node (node (lf 10847144907794593103878) (lf 981884781439172662) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 13624713357) (lf 828755799856988180) (lf 13624713357) (lf 13624713357)) (lf 3383707) (lf 1116998269764829248))) (node (node (node (lf 1155085) (lf 963869282075574300) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 981902373625217110) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348809) (lf 1044928583044513828) (lf 53332287348809) (lf 53332287348809)) (lf 3293521)) (node (node (lf 3691175955) (lf 126450951569436) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 7453160220494521352200) (lf 102816351084699) (lf 102816351084699)) (node (lf 7181492323) (lf 1044943978355015748) (lf 7181492323) (lf 7181492323)) (lf 119855827861532)) (node (node (lf 14966579351) (lf 864790091615698996) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 828744804203675660) (lf 47834058006599) (lf 47834058006599)) (lf 1728691) (lf 1116991672963498036)) (node (node (lf 12416491657) (lf 9150449853951027707962) (lf 12416491657) (lf 12416491657)) (node (lf 16040730831) (lf 6272613643467817746454) (lf 16040730831) (lf 16040730831)) (lf 3211543) (lf 1008923973335646294))))) (node (node (node (node (node (lf 548899) (lf 117654858416139) (lf 548899) (lf 548899)) (node (lf 15637815433) (lf 963872581952913466) (lf 15637815433) (lf 15637815433)) (node (lf 16040714439) (lf 1044923084546768918) (lf 16040714439) (lf 16040714439)) (lf 3244315)) (node (node (lf 79174300680324) (lf 98963160465436) (lf 79174300680324) (lf 79174300680324)) (node (lf 12550840499) (lf 1008923971792142422) (lf 12550840499) (lf 12550840499)) (node (lf 8120901719) (lf 7674737337554715590692) (lf 8120901719) (lf 8120901719)) (lf 3391835)) (node (node (lf 84023517546408279781031942) (lf 136347495825436) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 855786745484361882) (lf 693629115311538184) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 195719848542276) (lf 127556502880324) (lf 195719848542276) (lf 195719848542276)) (lf 9328951324)) (node (node (lf 6509830175) (lf 9150485879449511854132) (lf 6509830175) (lf 6509830175)) (node (lf 98531217785703672605851654) (lf 6493947545257412608012) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8121147447) (lf 900819990092513334))) (node (node (node (lf 7158066364012550996100) (lf 123154631262304) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102266058326154) (lf 8265042170506912530496) (lf 102266058326154) (lf 102266058326154)) (node (lf 123709085524113) (lf 882787996242837526) (lf 123709085524113) (lf 123709085524113)) (lf 3391789)) (node (node (lf 7600842271574581133446) (lf 981886979388424220) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 101716973625493) (lf 1117012562409193562) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489244826) (lf 855775194571587622) (lf 122060489244826) (lf 122060489244826)) (lf 3391851)) (node (node (lf 5972959241) (lf 981886979388424236) (lf 5972959241) (lf 5972959241)) (node (lf 12819292335) (lf 7305658325498614562824) (lf 12819292335) (lf 12819292335)) (lf 135805726941383) (lf 102258474057739)) (node (node (lf 2617548835) (lf 98963563511860) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 882782498684698636) (lf 44535120453641) (lf 44535120453641)) (lf 25233924214) (lf 900822189115768890))) (node (node (node (lf 11074183301) (lf 126450951569419) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 1008911876761583680) (lf 7449468967) (lf 7449468967)) (node (lf 14161584277) (lf 6493992588950267789338) (lf 14161584277) (lf 14161584277)) (lf 3440955)) (node (node (lf 10805715081) (lf 1008916274136809500) (lf 10805715081) (lf 10805715081)) (node (lf 101717107859607) (lf 126451354255462) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321375) (lf 936849889374634032) (lf 15101321375) (lf 15101321375)) (lf 3252619)) (node (node (lf 18143888236557) (lf 119853479051308) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 936849886690279432) (lf 106115221553312) (lf 106115221553312)) (lf 62129856929895) (lf 819754097288069172)) (node (node (lf 55528357404677) (lf 900819988146356278) (lf 55528357404677) (lf 55528357404677)) (node (lf 1044949476249747592) (lf 6272586620770541846548) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3187075) (lf 963875882433953856))) (node (node (node (lf 13490069641) (lf 119852807585820) (lf 13490069641) (lf 13490069641)) (node (lf 62126769446957) (lf 981894677446475848) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511432038939215052822) (lf 1044939577892519968) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3211591)) (node (node (lf 14161207443) (lf 119854284357660) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 666607517547266056) (lf 16711688377) (lf 16711688377)) (node (lf 123710025113761) (lf 999907981276201030) (lf 123710025113761) (lf 123710025113761)) (lf 2953019403)) (node (node (lf 4228112407) (lf 8043600170231632674868) (lf 4228112407) (lf 4228112407)) (node (lf 55530236715075) (lf 936823495189987336) (lf 55530236715075) (lf 55530236715075)) (lf 974931) (lf 1008905279020367883)) (node (node (lf 15503646887) (lf 1008906379203444790) (lf 15503646887) (lf 15503646887)) (node (lf 5436465227) (lf 101165002588180) (lf 5436465227) (lf 5436465227)) (lf 3326217) (lf 1008916274136809479)))) (node (node (node (node (lf 1204357) (lf 1008926172627337306) (lf 1204357) (lf 1204357)) (node (lf 1044931881714614408) (lf 981886980865081402) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 62127843434569) (lf 747680007421476886) (lf 62127843434569) (lf 62127843434569)) (lf 3178785)) (node (node (lf 1302673) (lf 864791188308672540) (lf 1302673) (lf 1302673)) (node (lf 12282388643) (lf 1117010363385938006) (lf 12282388643) (lf 12282388643)) (node (lf 8120901705) (lf 127554355396644) (lf 8120901705) (lf 8120901705)) (lf 3178845)) (node (node (lf 963870385950048390) (lf 1008905279020367916) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356211743) (lf 7305631303900850290696) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892455) (lf 1044949476047454278) (lf 1892455) (lf 1892455)) (lf 7113768971)) (node (node (lf 53330676293661) (lf 963869283418030132) (lf 53330676293661) (lf 53330676293661)) (node (lf 127008023060679) (lf 1044925282898968588) (lf 127008023060679) (lf 127008023060679)) (lf 2040055) (lf 981884783653765174))) (node (node (node (lf 4630585349) (lf 123152416636939) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 963875880085143616) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151171) (lf 1044943975268007958) (lf 5839151171) (lf 5839151171)) (lf 3211569)) (node (node (lf 3288473613) (lf 1116994970222805020) (lf 3288473613) (lf 3288473613)) (node (lf 99517749035156) (lf 1117012562409242714) (lf 99517749035156) (lf 99517749035156)) (node (lf 794715) (lf 891803991590617126) (lf 794715) (lf 794715)) (lf 3539307)) (node (node (lf 1261056276323008520) (lf 900825483422728236) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 35738356162593) (lf 7231889363602151653384) (lf 35738356162593) (lf 35738356162593)) (lf 9076870068535266164902) (lf 117657073008684)) (node (node (lf 11208532131) (lf 8264979114614571089974) (lf 11208532131) (lf 11208532131)) (node (lf 48933166948361) (lf 5682272796012252938260) (lf 48933166948361) (lf 48933166948361)) (lf 16712122600) (lf 981886982677020730))) (node (node (node (lf 73735) (lf 1117019160485757030) (lf 73735) (lf 73735)) (node (lf 12819243183) (lf 105560230625344) (lf 12819243183) (lf 12819243183)) (node (lf 14094467220) (lf 828755800259641370) (lf 14094467220) (lf 14094467220)) (lf 3309887)) (node (node (lf 14027071633) (lf 109958679560220) (lf 14027071633) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 6051162634893771505672) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14967038159) (lf 1044942877501194288) (lf 14967038159) (lf 14967038159)) (lf 3449251)) (node (node (lf 18143888187405) (lf 1117012562409111596) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 8191210127429340741640) (lf 5033746499) (lf 5033746499)) (lf 62129856897071) (lf 837768496066019380)) (node (node (lf 12148056227) (lf 963870382527004726) (lf 12148056227) (lf 12148056227)) (node (lf 12175256455500754599946) (lf 720657310145576980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3318163) (lf 105562176782400))) (node (node (node (lf 221195) (lf 7113900060) (lf 221195) (lf 221195)) (node (lf 12953460911) (lf 1008916275210747976) (lf 12953460911) (lf 12953460911)) (node (lf 135804653068439) (lf 1044943975939096608) (lf 135804653068439) (lf 135804653068439)) (lf 3162443)) (node (node (lf 1220629) (lf 123152416636956) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629418) (lf 5903633718300100444168) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123709957996704) (lf 122058139484248) (lf 123709957996704) (lf 123709957996704)) (lf 100064886702108)) (node (node (lf 10805829783) (lf 819754095744565300) (lf 10805829783) (lf 10805829783)) (node (lf 13490495683) (lf 1071931485487562760) (lf 13490495683) (lf 13490495683)) (lf 679987) (lf 98965107064884)) (node (node (lf 11208532105) (lf 100063075139638) (lf 11208532105) (lf 11208532105)) (node (lf 5302214727) (lf 999880487445659668) (lf 5302214727) (lf 5302214727)) (lf 3293453) (lf 1035937874518523976)))) (node (node (node (node (lf 1335431) (lf 1035947770391609434) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 1008908578629353530) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502259728) (lf 882806692101259286) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3227941)) (node (node (lf 1433739) (lf 1008906378532012060) (lf 1433739) (lf 1433739)) (node (lf 1482805) (lf 1117010363386036310) (lf 1482805) (lf 1482805)) (node (lf 6107586587) (lf 882806693175001126) (lf 6107586587) (lf 6107586587)) (lf 3514795)) (node (node (lf 1543675913) (lf 963870381587218476) (lf 1543675913) (lf 1543675913)) (node (lf 12953575611) (lf 6272631650169745866760) (lf 12953575611) (lf 12953575611)) (node (lf 13208400242012121219110) (lf 127557308186704) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 136348502523932)) (node (node (lf 123708011454623) (lf 981883681927544884) (lf 123708011454623) (lf 123708011454623)) (node (lf 8486466154191170060422) (lf 765688908372852748) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2023655) (lf 100062269456395))) (node (node (node (lf 2483200005) (lf 126452897726564) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510409228) (lf 9150548936441364922432) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1794259) (lf 999881586957287446) (lf 1794259) (lf 1794259)) (lf 3424565)) (node (node (lf 5435957257) (lf 1008911876090232860) (lf 5435957257) (lf 5435957257)) (node (lf 34638307581975) (lf 1117015860944076896) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 792726998811541546) (lf 1826911) (lf 1826911)) (lf 3441009)) (node (node (lf 85232590957989897410068490) (lf 1008916274136809516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926222913568) (lf 1044928581165465608) (lf 175926222913568) (lf 175926222913568)) (lf 15638257865) (lf 6711246859)) (node (node (lf 11476983971) (lf 864791190724673590) (lf 11476983971) (lf 11476983971)) (node (lf 110514274869385) (lf 6272568606372032331796) (lf 110514274869385) (lf 110514274869385)) (lf 16577847519) (lf 1035930175722176523))) (node (node (node (lf 1122439) (lf 136347495776267) (lf 1122439) (lf 1122439)) (node (lf 16040452267) (lf 9150620994035402981440) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 127553684307994) (lf 52232775720983) (lf 52232775720983)) (lf 3440961)) (node (node (lf 1812127763) (lf 117654455762972) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 7674476113383164837896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 936845485422542896) (lf 53332690018385) (lf 53332690018385)) (lf 3187075)) (node (node (lf 10477894764999764770828) (lf 1117015860944044076) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 15235326147) (lf 8191237149027105013768) (lf 15235326147) (lf 15235326147)) (lf 16040911055) (lf 900818886352863243)) (node (node (lf 56628540137507) (lf 8265123229802647207990) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027415749) (lf 828753600833699860) (lf 14027415749) (lf 14027415749)) (lf 3482023) (lf 105562176831552))) (node (node (node (lf 1269899) (lf 837768490630152220) (lf 1269899) (lf 1269899)) (node (lf 3691421747) (lf 8265123247394833252438) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 127554086961184) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211601)) (node (node (lf 12147925139) (lf 7114358812) (lf 12147925139) (lf 12147925139)) (node (lf 105015911276715) (lf 828744803935240200) (lf 105015911276715) (lf 105015911276715)) (node (lf 7181475939) (lf 7674737355146901635140) (lf 7181475939) (lf 7181475939)) (lf 109960491499548)) (node (node (lf 12819095707) (lf 8043645206227906461748) (lf 12819095707) (lf 12819095707)) (node (lf 1613957) (lf 6272559594774731063308) (lf 1613957) (lf 1613957)) (lf 2023603) (lf 98963563118603)) (node (node (lf 12416589989) (lf 1116992771199942710) (lf 12416589989) (lf 12416589989)) (node (lf 7449731143) (lf 693636811892932630) (lf 7449731143) (lf 7449731143)) (lf 3244303) (lf 1117002668079775816)))) (node (node (node (node (lf 1597579) (lf 1117012563684425818) (lf 1597579) (lf 1597579)) (node (lf 102816082649251) (lf 1035930175990972474) (lf 102816082649251) (lf 102816082649251)) (node (lf 15101206735) (lf 127555698081814) (lf 15101206735) (lf 15101206735)) (lf 3309863)) (node (node (lf 1695879) (lf 100063074762780) (lf 1695879) (lf 1695879)) (node (lf 169328347742228) (lf 1008926170815397978) (lf 169328347742228) (lf 169328347742228)) (node (lf 122610245066955) (lf 101166210547750) (lf 122610245066955) (lf 122610245066955)) (lf 3457381)) (node (node (lf 5972877321) (lf 1035927976698888236) (lf 5972877321) (lf 5972877321)) (node (lf 12953575583) (lf 738665111585325064) (lf 12953575583) (lf 12953575583)) (lf 131407277777095) (lf 100059182366727)) (node (node (lf 123158188531870) (lf 8486511179185817124916) (lf 123158188531870) (lf 123158188531870)) (node (lf 44535120453701) (lf 1044931879968833548) (lf 44535120453701) (lf 44535120453701)) (lf 16577781943) (lf 100064887128118))) (node (node (node (lf 11074084997) (lf 7517011979) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 981890278997311552) (lf 7449485359) (lf 7449485359)) (node (lf 14430134467) (lf 6051252716781923729434) (lf 14430134467) (lf 14430134467)) (lf 3408183)) (node (node (lf 9731940489) (lf 105560632983580) (lf 9731940489) (lf 9731940489)) (node (lf 11437512780695877238806) (lf 126450951569508) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195727) (lf 7305793452179133595690) (lf 123710025195727) (lf 123710025195727)) (lf 3359091)) (node (node (lf 981871590588432522) (lf 1035945568885194796) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115624272048) (lf 792708307113869320) (lf 106115624272048) (lf 106115624272048)) (lf 1630363545429098538) (lf 9329000492)) (node (node (lf 1351717) (lf 9150449851752004452406) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 7453160227091591118868) (lf 128106595131529) (lf 128106595131529)) (lf 16510730430) (lf 102262098051083))) (node (node (node (lf 1122313) (lf 102258474057756) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 8265123239698251857992) (lf 1450033) (lf 1450033)) (node (lf 65426780905495) (lf 1044926383752790048) (lf 65426780905495) (lf 65426780905495)) (lf 3178821)) (node (node (lf 12013707411) (lf 1117010363385823260) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 6124985639985762959368) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510288929) (lf 127556101013566) (lf 6510288929) (lf 6510288929)) (lf 109960223064075)) (node (node (lf 6375612447) (lf 126450951569452) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 891787498916200456) (lf 14161633475) (lf 14161633475)) (lf 202317723713616) (lf 981883683873701940)) (node (node (lf 10847144912192639614982) (lf 981884781841825846) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712325) (lf 7010528441314304147476) (lf 1712325) (lf 1712325)) (lf 3178761) (lf 963880280480464968))) (node (node (node (lf 80999653353768227677749252) (lf 981883680853491740) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 981902374027870294) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 792723700276658212) (lf 66526963769431) (lf 66526963769431)) (lf 3342673)) (node (node (lf 5838659603) (lf 126451354222620) (lf 5838659603) (lf 5838659603)) (node (lf 104466155454634) (lf 7674521149379438624776) (lf 104466155454634) (lf 104466155454634)) (node (lf 7181459523) (lf 909834882774548548) (lf 7181459523) (lf 7181459523)) (lf 119856096296988)) (node (node (lf 14966841503) (lf 864790092018352180) (lf 14966841503) (lf 14966841503)) (node (lf 56630151028807) (lf 675616915825278988) (lf 56630151028807) (lf 56630151028807)) (lf 135255098540210) (lf 837769595309211702)) (node (node (lf 15637880997) (lf 8043681238323460374586) (lf 15637880997) (lf 15637880997)) (node (lf 13893198023) (lf 828750302432985110) (lf 13893198023) (lf 13893198023)) (lf 3227927) (lf 117656804687958))))))
set_option maxRecDepth 524288 in
private def p21036 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x360621a8d689a87138c20b4d3f86960e1236ec405072501fe116807e8343139c0d046c58d8a0caa36dc5e300c51b661a883948daf174431946cf83fe1b1e2c785ae8d8b09742de40a5814a0caa361c5990b791a0627a8d2a8c4b03846b445718d0a1a0210ec5db0ae101fe01981a900fe189410e435586ae0d542bf46bf8b32130c2de42d585aa043235dc0db1b95188e3118da31b890b562d082d0859f0b3c2bb82d48c9b36541c346098c9a18222f4c06d0bd1199602986648d67017469f45c780aa171a239c47308e91ac61f48dbc8d5701b46df46a58482364a34ec3b11a85018e0278062826b01bc09a41db80a6076a041c06d01050876038821c826f01bc09b438780aa0e1a03fc06d00fd0e1602a8384871301541c441df80a6077a0f0c05303c1041e0288106879f01cc1e7408180da0202042c06d01091a5e367869c8c4f1b6c313460b8db6182a2e5c6c70b95185e36386168cdf1b5c6c0465d8dae19ba32dc65d0cb5192e32e864a8c77197431d462d8cba18b234ac6970d291a3634b868c8d0b1a5c34246a38d761aaa34fc6bb0d491a4e35d869e8ba31b742e846518dba1a8a219c65108651a4632886928cff194433f468f8d221aca308c6b10c21172636c85c88cc31b6433046158db218522b8c6c50ae11a0636185708ba31afc2b844b58d1e12d2219c681086500262e880088b97172c00445c98b9200226e2c0531b89372e153804701f537262c985b29ab301e46ac425380f2094a6aac0791aa907a602d81e8844301e4110422380f2088a112c0790449089e03c8226872b01741ca410b80b2042a088c0590221044e02c811280d3015c034408780ea021a087c059021d043602c810c9a4f01dc693413f80ee04fa09ec07702790e5e02e8396873301741cc439380ba0e4a68ec05b1a3936260b78d7d80b23622315c6bb0c5519ce17181d28c9f039c225462f8b2616ba310c62f0c41193630e8312873701741cd461d8d22193a188c24500a6058c1888d7d0c3a1b1c326461f8ca219ca2e6c0090b9a187a696c0791a590ef602083bc83bb014c0ee43fb87f6029a2f4c5e90105371e13780a69b8736342ef45f58d7a197432d8336811302246e185f49b8b09046be46718db219c26e1c6d90ce20f3a1eac07b07a9370633a84168833157420c401980320f526dfc02b010536ee1f3804f069e36ea6dec04f1b770e9c1c340198032029a2fdc5fb011117ce04485f30dae177c0314db389b636ca6c0c5f3011119966c081dc8cbf199436b865f06d51b0636d86c10ae10c4617683108bff17fc3034d8b801202246c585c89b6f058c0378db68cc71b1c3314db981b63692336c6510cd936de18881351b6b193c34886088bd317a4044460585da022430281349a63022469884169b67022420e8d319a6217ca6d8cdab066d36be2f185ec843701c410d46458db619126d6c67f0ca217c2312c6250d2217ba6d5c6cd0cad173e2e7867e8b9b1a442e646878db61a1a366c6cf0d9917e62fc80888c8709e414d45dd8662177432141eb83d60b426d4c2790531363e0608d8e9b4f0ff40534619817e186235cc08f012a1ae26d2c05902f60b140854da38d8e18722f1c6c70bc5368636e86429b3f01b411780829b3b35c42d34d9b8846068a6b9cd730b4d17ae36c85ea9b3314246c2c5711b0a1a626cbc3650891364e0388053035a364c10e861b1b231b6431045e98be61b5c2f4461980ea00ec04345d390da22140e288f48b9f02242e985fa8b8f186430f85c70b9e177c3358d908bef17dc0444d919b22018a334c6c70cd1365630f86910cd5364e0d681dc8c5f1b6431745ff8d8e17fa318c5cf0c61364600283869b1f01d435c4d879b0e18626c6c6d70cc918163028d8b8db217d20a0c0770281362606d810a9b0f1b5c2ef4d858dba1afa6bfc0791afd34e603d8d389b07173c30f46a78db61a9a6c0c61f0112173c2fc4d7f84aa08920a1c077028535f60d681da8287038c0a146b98086021a2ebc5d70d7135ee03b81428c83101427445db8bb619026bcc5830b4935866b086429aef09e46bac5a91ae70a6c6b8c6cb0c6b1b6c31a4d6f886e35a26b6c285055535ae21b844a9ad30dcc224465381de0a6a2dac5390b6906d60da80268bbb17743294d6783260cca31ec6530c6f1b7431e45d58c6e0ccc2ea86569acb09dc14d4d63820a0af2301c58f0b7d17662ec86029ac31b7436446838dba1a0a6afc30106060a4c1114d5d8d9e18da6adc021004614126acc1bb04ae088a6abc10508c5355612a82209aa709a40c8833684a7094c1114d51974e08bc6664d4f86020c1403c81b104aa088a6a6c3170601352e03d83ff06b20f526a4c2e30551351e06d80fa9a8b10140be846d09a5350e1d28b629a8301741ca859d072534fe1ca851d8a3a148c2bf4d3d850e0aa269dc099013e009a0dac1b3036a15fa239c59d08e601741ff83949a7310041ea4d3780ba16bc2c8859307350696046809b0341067e0d2808f033d34d62c785b29a6703341394d318dae19d2697c58f0b2e14ea23cc4790aea11ca1d9c3f900ba0ecc1a88394877b015c06583bd00d134b612b82249a57169c284869b8d96109e36d869a8843108421380a69a53161424385a89a4f03ac09f4d258b0e16a2691c4390876009a690c2670ac5347e13f830b05dd34760db825303d1) (ReplayFast.packedGroup 6 0xc842a28a09152a10dc2b48565094e129409883cb05e2192429e4b7b884a13c25bcc585096223725bbc199084a13ba5bac6cb084e141a5b9c4350b4215fa2d9c59505c216ca40dc4f70a0d203e2cd831b0b811ebe21e84a51c3611ea3d5c7ab0d2614242b2856d0b4e35c414e47ab8c721b4414e85690b4d1e3e0b88e328f071684238477d851603dc157474f8a8e13f429e47458d2e1ada38cc4f70a121bc670c86a08933126437884b10e311c766ef80628e332e0c3d747118d06118a24cc00d1a6a12645e384b10e311ba618485be8933003437484990dde2e0c3c7813300f201dc62782190f3d1266374849909620034374871d09322e0c4078b830e22397424784870fca36043fd47119706398c18486ff0ff6311c3648d288dff10d4261859908e912665c186ff001a01ec03c80770e220864627849919751c762598b83095e1bfa374cb830e6212c4374401d8d9618d4321400d9cc600743a2872517061cc4171871d00ee1ba400680f502662ebc082884d0e5d1d2e34986388e8b0b9c3a287830b0e1d2c36585a68e971e0c378863505c61d3c0fbc27701ea0a6a006c01b001a07b617180fa803b0b9c3a28e63003a1e0c2c3807b0036003403c82e30e9e09dc07d86f101ea0a6c319868317061ebc42687ab090e04142168463176e2efc24d8b74828b0fcc2aa868f0bf1007617182e70e8a398c006801d028a0cf419c81f703da1d2c5c386730ef91d2e00d800d01f601d409982ed16e62de41158be283db0ce419e801b001a03ec03a8079003a07b43a580f516ee2f6c117867317a507b600d800d01f601d403c8077103604cc5c98b7316ee08bc0f64b73970603d43b141ed96e62f7c5e982b703da2f5240dcb8517e6313462882b7045e31240f68c4483ef07dc37746fb9aba36a20fbc095011606746e686fb090e041440d8079182105161718e63028a07dc40dc2190e2107de00d800d01f601e40fb8bcb176e04745f041f780f207dc5fe811918c107de08a81231821051600d800d05c603ec731807500ee051440d8b7503ee2dec08a8b8090370b8c5c1801b001a03ec0a28219103507de115822d029e310c0fb8c3e96eb01d403b8b75045608b45e481f717892e4e03a80791726052c5ed4b8780ea01dc1168229170d2eee27b8508971301ec03b84c10951051603c8c41028a051c0a58bca828b310403a807916ee05145c4481b90361c425b9cd6316e60ce45dd4b73975e2dcc0a38bb09ac72edc1768bae988f09fc31b8da105e204cc3fd87c38b1a358a3a2c7c30e8a1c640998bc7903e2e0e03d80771bd51d163a287188efb01d403c8077170631141158c468e8b1d1473280750036003403c807705c603ec3be80f516ea2f141168bc69ccb01d400d800d00f201dc0fb82e301f61df407a8b75179208ac5e34e63812a006c0854e618e3212c440f46498d461922620c07500f201dc5c28c41029e2f1a40dc1331035176e2c385da8c7f191431f45db857a16a42ed86d49cbf108c2784e5d80f201dc6298cbd05da337272dc4c309d906e60dc81bb0afd39662bf81bb0609374e1a88dd2959b02bc05c8acc9caf069c0e54e55819a394e0b880a69ca30334727c173014d393620383989c9700fc0344e499a3632d42898d129c8f1434722c69b0b4d38de02c8e369c8713dc2854e419c0e14fa71fc5611c7b175c3684e3b9072349271cc43508ed187e30f80089c6f017423c42c1880e16f215cc2b90ad20b0271ac3b1075a309a09ac16101ae04d2719c07904aa029a718c57d089538be2e485e09c5b012c013421b835208b410d4e2b841216ba714c5010b3e15fa310c23904d6188410d411382ea038c0894e27880a0e6270dc3ff1c3538966ae86569c470c5414682fe9c4313d428446998ca21a626ccc4f51b31387e21e84a69c3b037409e4e1b86b20e5270cc63b0531385e1b984509c2b0a1c1824e09886e113a426c4350895191e3238d5d0c85211e3308676905710dc2244815853615a42d4473b886e1292384ce0910561c2440a84c10e75150603980710a8120e66d583328fab099c11947b7885a127239dc8390e7615d42528e148e77211c4268e09105601cc03885c10b7a0c242a2825d0a82156c35783fd0cb6192c27787b703021f5419a82670e7520e642388390b8216f4201885184ba156a41cc58f10a216042d386cb0d4e20e270ac8150e1312c43844e138c5a08d241cce0b1071384618483328f6f01bc038830905e60c5c3db4e0f84f20bd2706c1b10445382e03980711c09382625987089c0f1b343544e0589ee150a701c5990b89380603a80c1014d37fe17683129bfb033c0d04dc38bd6199a1c3c3871b86018a1fdc173019e0fea6fdc0af006a17a2665cccd19a60ebc6654ccd87460ea46664df9887a12926fbc17501c604f2250c4a11a4d37d621e84bd094937ce06e8df182da04f26f7c35108da1b72075c13d028203ac2524ded8bd6020a293c5250a4e15fa6f5c437095515c6216857108c937a6050819a80ff051c03f4de7849e09ca6f2c59b0b79378e26184e89bc30d741ad857e8c0b01c412186049bbf361c0ee4ddd87f20e526edc435089137661b980689baf0a141544dd5880a0e6a6e9c3b5072937461f5866e9b9f01640bd80a69b9b166426185c09b7f05f40854dbd829602026cac17f0655364e17681630269)) (q (ReplayFast.packedGroup 6 0x2d1c273805d07be31a402e805902363092206c02b08192d2e42c82670fb92d1e02e8d11075e0ec467d83df1a192b5e02e8bbd040a33441d88cd281730e7402e805701720b7c56b8b5f17822d745b183ab16a2015c02e81ff1636016457d8b5d009a081422f8b3b07b60f8c05e823b16b62b541f38033167b08bc59985e895af0b7c02b839d00b601640268ad716022ca45b38b6d073e2d540ff8b1f034e081422f8b3f07c602f411d8ad9006608bc5e48b3382061cb256bc2df00ae0e7402c83a507422bfc5b48b5308b2015c04e8017040a117c59e83e30e5a2ccc56b42df80ba015c5a28b49074a2d1a05cc18705be016402b84e701722bdc5a4811d16152c265a58b6295cb0e8459d40b9830e2b9416f84e700b2015c1ef8b0917be2c045888b1f16aa056c01c8b6d040a2cfc05c8b6497df08ec0d3822f179317a4041837f0bda368c0ee4b6580b6015c594823b00ba2d7c04e804d002e0f641f08b6504462b641f78bc897bf061c16f83df09ce017402c805717be2bec08e8b0e97bf139c02c805707422be408e8b0c97932c5c2f44b4b87422d62584c2a71b852b465788b1f023a2c22567c09d00ae005c1108b17159e08a45684b2b8b0e36746b24b17845608bc58b483190121f1c133872c88bf3044624853a85bf015c5a5805716d62c4c71b805b1656026c04684ed091e202c16f819a881b08ac2f442758b362f220c3cc47030e2f5441a805d00b609d41d383a918a239944148c110ffa16142d286cb0da2109c2eb8c730b2e14c42a2855f106109d6623818717aa20d4572805900ae2fbc5b58b01081a111c732882918221ff422d845f17be1694365842718e615fc13a882d0d8213dc4114e6587022fb2628c3a3074e0e747324c4780ba015c6238bef16be2f8c6284c47830e2f546238e6d813e02341ce842897df061c5ea8bef106932b636586351ac9311e41a805d1a162fbe2418bed9ae21ff25e0c05d00b632bc6238cac977b343c1d88d1295cb015c02e8ae515c60164574cbbd023e2fa2572cae5073a2ba45e383a9074e2fb2574cae507520e9c5f78bed00b2139c5e0811b179d2b96426805715d20e745728c3f15cd2b9602b805915b62b9456e811d15cd39ae2d28e698ba21b22572c4e715ce0e945724c7386ca13cc2838822830f1354639839d013e023421481869ccf15e42b9847696af1c5c0c787dc881b027c04d8057089210d421b84d316d60e845ab4187830e2f5402b840d16cd318611d804d0bf2360c63081da9bd7046c6094c739bd60ea40c3839d013e023421480591866026c046811b033a31ca732cbc71a0137ae5ea840d1bd5398e25987169bd701746f5805d00b2046c6164e5d901630462ce8c109bd72f8c636452f823630e2295c635053d11f629785730a551036244847d1ae2202a0c3cbe3081a0ec40c3805d09c231b2209c11b17811036245818700ae01745af4187874e0e9402b8b491bd62f542088859074a16ac36985d90dc60e9c2068413073a026c046805b00ae061c594853b040a07fc2878b3f163e08ec0d3866502ce056c5a68b111c730ce40d1418780b6016402b8af3025a061c29d820503fe143c57a8af11c33069c5df4deb80ae0e9c1d28b6c9bbf0d3c1e74dc3802a002c07d4bdf80b6015c59480591602166c2db85970b722dbc5ef8b4c9ae316646084d638e821de40e28842997718d414c4c6789ea141a00ec01d0b5517560e2850c870f17543214003800e000c1c34bcd80b2015c5e64c61820203f46c54c438bbe36341c24c419b8602025efc2b70f312f566208c4317aa318469a82e705c22f7a630c05d00ae2dac1d38d1097bf026c04681a300b2015c2c785af0a6a2ed46288b0116222f7c08282b7169a31242dd8b6f1005314602e8059074e30b4626c11b18d92f56621840b189a310404d808d00b234d417382e103462f543c38c05020a163c60887de9883310c2058c4d1882164c61f4c4d80ba015c29c83c69893164c6084c4780ba016c02b83a507622c9a622c6f11c412dbe02e805716de144c5af4c438b1e16bc5a7809f0136023402c8057034614e42148c4116ce30cc08d8c729883304461f4bb580b6016402b8b29181e046c62e4adf80b6016402b8adf15e604945da4adf80b6015c08f811915bd30fe61f87fd09161f7a61fc481090a1fa2608c05d00b238e25b0c37307892d3e1738d349627017402c805716d62c0c22c8b6085bf016402b8b0305be1e2408e8b4f06722c4a5fec539178d2fce5a4811d15ed2f365e68bf315c2016402b811515ed2fce02c8bcd00ae2c2a5e6cbcd023604845dc4bcd979a045c5ff4be3813602340ce4b4f80b2015c58182b7169d2f86005801703a52f7e3c881930f092f6e31a829a97ab1fa40c987c497a70adc6334bcb862e0d0a5e4c05b00b20c8414682d6978f027c0468428978b016c02c831b059d2efe11d86648b8f171c0ee463d8c7a0cca5dbc5790afa06f25d7c34b07420e125c9c1a7048f091c0ee46db882e1b6c33c403b807602fc034444d9a461132203c40707292e1e2cd85be966708ac1118b32820f058406b8106970b01440b485f89703030404341e1848207825bcc193141320e42d546498c92160437fc4c30d7e37344268e5b0dfe13a46c482cb086a11c422483b30a4a15fa324c5850b0e16044ea8b7914fe13042e085bd0612) (q (ReplayFast.packedGroup 6 0x13f42c183e0966715145a2474f8b062ccc3a74c618af215cc2384c5182ea038c09f4c4d819e10a25d7c317175d312621184e8988f357414f4c3f8dc20cda615c52b0d95309e7128336984b36ac2d34bdf870214525e4c4f70d812f066568d248eab01843aa4bbf80c21bd25dec53708f92ebe2e185c10b2e07825d3c58f0b811b6e05b86da96f312345bc460582c618125c2c2431bfd2dd62bd830088bf102c22f4b3d8066367a1f8c05307e12b5e56b8b3c96cb00b472b4b5b81620202566c24f1ca9101e1f38406815b00c4056478382de043237fc5990dfd1dde05a8acc8ee305cc6fe46ab81561aaa382c28705fd12860bc84a08dcf01b4038870f0dce192c38247678eae1eca3adc51300051d5e03780711c1d1d362048257014d1abe2bb82fe8c97382c0e28e130d5d18b614682d085e71dac3b88e0b0d5e192c35486cd0c5a1ddc38d82670ea61a343b3825f05e60cfc6e682e70eb634a43bd42f380de01c4179468d8d1a1d5c3bb862d00de01c4208876b0e361dc41338e0b0ea61abc353864b0d6a157c2a285470e12165c2df82f386120c5c179874c8d1b35bc34646ad8f063622346cb5b0ece1d8403780731ad2108c3b58771085613a470584b70d5a1a3424e4b5b895e1d82316c7710c5a382c3b5462d8d5e18b4036807104661c6a5a6c3170b7d2d1e18d8b86968b0c245c34b438b3216fa59dcde11bb92cce70385a8962f15ec2964b038ac638f42d54aff816a000a2e3c2870601078620182570ab5000e00185c6835b06b40f04afd8b3210f426484708d3b132470f445f874e117a206c40d16d21a745b6440d881a2ef20edc1a7048a076a567c1791c39211e2bf83551063140c0134407869a0f3a129c51f080d06de0db82528e43379419541af835e07a232fc3ab006a0fa41a587210cbe2eba390c3ab006a02c4240836b108e105a1dfc041077e01a21f1c58309ea2dd42d343e19cd2169a123c513048d01861f183e10e4201823fec12118091c8639083a900b20e9c61983a3162d1c8602c805701de2c041d283a115fe2be41eb8afd1cda1c8471b8b0308aa016402b809b002a35ac3fc849b027e2bb2390c05900ae2c04273861782462bba0e6c5ed0c2e0732339c49109a5128e251813e87c7018408b806102320184077845100c203bc3fe8057022a2c4402d8b290136016400a800b002e20c419e8339167e2d3415b8d6b089604fc2ba857d07c6353416b8673159e1c82418c05700c2045420d8b108ffb018402b87fd022e04645a447fd87c2016402b8af70752306a370cdab0b550f8603083e1022e017402c81251859173e133833688bf33f41d68d0e8837026c046819a87eb03bc22840ad829e02b21f8c071035a1722056c0ad01010f86030805700ba016457d811916bd0b7e36885aa830f17841178dec82d3173c20d40b98432347a030c0b9096e38dc02d805900ae061c1f082df00c205a41fa845f07e22cfc5b38b01165202f411d845d0dc207fc5c28b1f1b06069c0ed82b7169a13a404d808d1c722cca1f8c4b71c6e0e742748c3e82d3017402b84b71c6e01645ae8b5f15f6135c22b84e90ff9018602e805900c22d6c02e84b700b230b42748be31899018616f84b71c6e016c02c83f5081a0ea41d38cb11866335c0ff816908ba02d464586e100c2069c5df837b18c10f8602c883107e20e8c1d483e1162f0f7c61343e190620fc41d183a907c20f7c68343e181720fc40c38831162e0e8c1d48b3b02d20ea41d1804d07be333405a806103fe32141f08bef174d2cee02d83df19550fc6418805d00b60fc465783af07be32a21f8c83100ba01641f88c2d075e0f7c61243f1830e20c402e83f107be332a1f8c0b902d220c404e805d009a005c11d811f07be33e41f083d9175234241f882231bf608ac6614b17968e20c602e80571686061c05c84b71c6e027402e805900ae002c00b8b3b167e2d7c580845d07c220c43968223162e2b6259dc0b9030e12dc71b809d00ba016402b800b002e2d1459d8afb08ae0f84396883104462c5c56a4b45896e015c22a83a107be2ce402b8e37013a002c00b83e10e5a20c41118ad3162f19cc58b418780ba015c0c382df168e2d0e5a28b4907420f7c5a14b4780ba01645a38ce5023e30625a3c2df07460ea41ef8ce085bf017416f8b4707520e9c6754b4799ca0ec4671445f80ae103422f83a516d1061e0c380b8810736bc0414b3d99fa0ebc6894ad787460ea46834187896e0e740c384ed178e2b5a206c3a908192cce25b8e3700b2015c5888b671602136c22e87fc95af097c02e8057040a2ccc34e8b3d15ae2d7259ec3a916d12cce22f840d15ad117e02b8b6c881b0e9c68b4187813a023419e8272817302e459e83a70752061c2068d17040a33aa206c3a307520f7c67082051a0d061e05c8b3d030e117c1d483a3013a016c02c804d002e0f7c6828c271956333427383d9016a08ec6358cff02b60f841f78223174e1034660445f87520e8c1d3839d00b601640268d17196234046758c3319ae07fc05a8c8b08be00b41f18bab045e2ccc5f74b3d8172017402c8b47167a2d6e1d8811f18552cf65e0805d177a0e7402c804d19ca30b468583ad016e33e40ff8c89005a081422f8cd307b60f8c11d8d0917520f9c59e4b478172016402e8b5b185a061c5a384e718992d6e05c83af030e) (ReplayFast.packedGroup 6 0x173441a8059090e2f8c6028dc305c61f2c0c587009b87173441a848700ae01645f18dc3082538be2e6883500b2121c60d4cff9c5e018a2e6c6c70a7233fa15dc27f06160aea0edc1a70b9a076a5f7c5371d992cf60578b3c8f07036c3c1464d80aa2fba0a2c0730289091e289864d048d309e61386429e3b00f40344f198abe38f469449f78b2e15642df41e183c227dc2764da7898e13ba3cfc0cf1b4d07860f089f70b8205c43cf8f1903351e7e0f089f70f3e170278cc0cf09d13c5e0cc8f1283c307844fa49f79e2e22720f0c58f13ee07844dd85810302169c36a865b1243173c49048399072169a19ac267066907863cf889d03c23c5e2608f1683c322742cb85750b863c640f084a51e2d3c6e13c8d7581ea35d278cc5770aea0bfc25889dd094a129c1ed8df3089d1e7e44e81990f3e1e6c78984c51e3215d425889dd07a2129278cc89d062e1e6c3cf81991e2613140cb85bd080603ac2548f178962277278ac2511ca13c4e18f831d014d3c4626084ee97cf2f9c5a481171835387e08484771e1e11d26bdc10905a532de246848f0fd51f86243848f0fc131fe1488d7a887f10fc1b142c9859215fa118c219046131ee25e8e1e98e701dc03c8304973b31cc1104b97997a33241158ba295cf01ec573417f82fe0c025c6cb8d196e2e741168c7e971b2e34114822f172d2e365c6822b18f536de125822485df0864177417582ea04325adc03516b536d614382aa979f05d4071810a95cf0d4c01344138ffa2f3c2098ae68ffb364c3fe8b009b27045408b8b10970b0b4c168817b02190bb612182ed1b6d035606a8d931b6a2e12787c405072914be63b852f16d90b5616a82ce9d2f123474b4f0d85a63c2e073857e9e130a2414580269e0f0a3c14880269e0b331467a82ed18ad3c0e2be82d081bf037c070857e9e03024c05181a29dff0a4416849af84f209dc4d74efd81ca11da77dc93b090a24d277cc4771b7e11c277bc9bb020a28ca77ac3a3025534e669c83e49de701843954ef186a20e5a777c4f70a793bb61098e4b04193bae21183c29dd31b4c2d54ee786422e1a772cecf0551355e2168d569d1b0d941f14bdf8a8e2f7a6a8cd51190936166c28e2086470c8c74682fe883f109420f80a69dc7121c5404ee186ca0f126dbc0d51b6d3b7e1b884488de31bc42844edd8b3a15fc418c50110613a962818ea49db710e47684ed9896e170a76bc10518350b7e16f85088e231c443644e6d9cda113a76ac2671a42138419b4ebb8d2e357414f829901de15b475d844e836f0c842cd81b69da716142c389ca9da30dc42274ecf839e07440134ecd8b3e079c280838b0a593b2e31386549c5310fc7144dad9b5a105a16fc69305bd3b261148c469c1f161c7074ec7842e151429f4ec58b4a1a6c5dd4ec383262c4408b8c04836f0a340db862c9d571a84213865b0d6a0cc475585608daf071413b842d0b1a1b5c6cf401980f60062760c3cb07c93afe07781289d7b1d1440d4ebb86ca142a623c4f70a7d08d60e28c470469396672c82548e33071438c4eb984ce17d62fa85629d6f099c6908eb58d160cc2759c4fd12b138966b38e2505351a4634880089d6314e43634eaf9bc20e6a756c585122d1a2e2eb86588d131a2434586cd0d46169c2b2853e9d57151418486029d5310fc67e4ea784ce1582747c3171d1d3a960f1852c9d47167c1c7852c9d4316647434e419c82169a149c29305fd3a7e27e85470a7d25962c3858512c93a76246848713153a6e180830300f20a4a74cc07700f20c0a74bc487091e296a149c293052a009a747c303060201e42bb8e8e9a1b34347434e95862e0d025a5cb4b0e813a4e2088d209d23099c1984e8f862e357c1818e8d84ae16fa745c5850b0e2732744c2ff1ab215fa743c3170b81194e215856f0ca6113a623cc470c5116c629a85b09d0b0c242e14e83851a0c8417f4cbb84ce104458148478b2e211a5d7c0270526211a357cbaf0d5d1eae69586cb0ada32ea2eac1c50f5603bc2ea8e8186ca11422eac1c51c8e1754378c5690de1239674084b311c93a0654e84b111dd39fe0fb89209cfb07dc4f649a1910e12cc4d04e7b838a367c3a58e209cf312cc4824e778a0615fa73ace75154212c44794e75895e12cc47441b7836e0bfa12ac305060209541114e739ce6220425889909ce712bc259887e916f278c25789d8916b22d425788b69ce316a422786cb01de2f6a737c365089d39b61b28e109cd71a6c2d24e6981de3592732c48d0b55390e2ce857e9bcb37947214e57934a12cc4454e5581de35aa722c59f108d38ee21b804b008e113a709c28d060d3846722881a91cb12bc4724e0f84ee39aa6cec1e71b39381e01082228d5f0c5c3574dfd8702120c6fe4dff82720c9425385750b8137f66fe85a88ca319443644dfd8da21a7c28a4dfb830238426f6c4f50b0634aa6f2c74b053d37762cf82d29b63163c2de4dab8b06169a6d1c1c51b3f09dc14c4d9d8b3e18b21b0c3610a093536222813b094d34362bb8d4c9a0b0c842cd85c08d5f1abc2e04cff80c21fa2356c6ad08f133f62cc857e99f7190c14d8277136130ae61585a899c7063445c4ce185ba0b3a668c0dd01f533366f984ec97df02bc5f74cb1861638ea656c0610fe91f1603087c48fe301843f84c73804235ea634c43f004d2d166d885a887c3)))) (q (q (ReplayFast.packedGroup 6 0x229e4548a0b0966229a454c4b1095e22a225fc8b5096612c451c43d187a212fc252429b89921b0a079c27d01e60a6a6f1c3cb1ddd310620184a483bf069c0ef44338ada0a62004c43300111e7e6e686bf1bc6396c18e831f0f3d09d60588c4104e920e62c388389c7b167c16b42f584320bd271ccca3183e0adc66f4e2f89fa151c7204e2585fa12847444deb8c72350c14d44ad89ee37ac2d3449f895a37dc23d435f86be127c1ea4df98d961b2470885d10c6a0d943294deb8d961b2470883650f952dce16882d302f63c345b9810c9baf0c5c19f4dc389562b3c2524c8786621ba62a286e8963b2c741d48c869af314d43634d4381de2132686c4091e2913462cc84d10b8105fe0bc817e99df013c6774d0384f60a6a677c05100aa2bea0cac4db0329339e21a884d089201246a34c75909a30ee024844888330fb420c4c1d81ba03842534c1b85b6375a1b1c3d306c52ff62ba8f028eb70fdc3ad4bf58156018a2fdc15d017617ea5f9c55b081217025f6c3f90731177668f830b0bb92f5678985c08adf15bc2324bc589d2033c2764b5785ba0d12123c3f706960e8412345638e02158a0e6c033045e073459e4b13854e0d1a57acbf3024e046c60d4af195e2049c6f54af196262bd215acaf1024e0ad2589c11d167d2bc658f811d15e12c1e01080fa95ff037c07d46138c2619fc20b4aed892204fa476c8ed160e046c5fb4ae795da2fdc1d48bf491db049c08e8aec906b161c2c289c085e309fc178462182f204f22dac17d022106a60d482290c4116562ca82e10b6905d647681931175038e0718174905b0444087808f001e01a21ffc3ff06b20e6a3fec3a51a851fa60288053057d1ee626084a68f6b036c08747ab82f60442378c7ab0aca1bc23d5c7ab0b4d1ec602581d28f5315f42bb84748e8b157c3a285068f4f348c224479b888211da3c8c2d91ad91e1616c8dd68eeb012c573475f899237e23a8c3d7089117ce11d8afe8bcb05b409e80151c01106605e841888af013c2f9427587de0d3c1c2426b84d61d6422b880b0b9a12342d586cb0c6a09d413585e50eb109d632187a904ea2f043c445e581ea1be222bc26b00c23ac43ef42b582363022135c1a50b9a017402c82b504d62f543638d35096e17042f284570bca2f542e6876909b6041402c8bfd1865179604d808d1c7109ae2e68481056a04141354339993e0adc66e426b856a0acc030808d00b6016402b800b1602303c60d82e9065a0ce40ff82051812304c016823b016a018c2f2863104d608bc0438b7e8673016461c42b58b9a027c04d808d067212dc2698bd50ea2068c02c805709021ff421b875f04ea0ad46b48754856b0ad424080610f2235a43d3475f85d21e140c98c648ea30ce404d809f09a601843a38d6f0f0d1d1e16e8bc486731d7c2e68481013602343ba83390e8e203c3a8877f8346064c3b44775834a1dd4743880f0efd1dd62e684810136023402c8057002a002c0d180fb08251da602e80590f350ce62e684810ed2069404d808d00ba016402b87750672068c3fe87910fba064c3cdcc0508ba31b23c8c5851aed0ce602c8057101e17043d283390b0a1ff46bb4775974e0c243ba82e705c21e123bac2790b9a026c046805900ae0cb471281a31d851d7e0d285cd0136023402c84810ebe2c4c61b811b18ea068c19c85c088b7116c2e844d980ba016c5de445788ae115426c8c028edb12bc2e6475f80ba016460e8cef08b2339a25cc11b18e906962c785cd034a12e423f85990ebd12e673185cc834b15d425c81a517aa0ad66b48cac834b12e425b81a50b1e38dc40541a58b1e12e42cb81a508ba20b20d2c4b9056a173402e8b57034a31b23b4c05d00b2339422e8c1a8ddb076428b44b98b360ad4046809b0346168c1748015001603ec5e642b5897216e43f482b50b2e166c3c8876d0136027c26985810aee15d404e809b002a005c11182ff027a12ac1e583db0dda09dc73846ed8f321e843a7879a897316043f485cd056a165c3c8876d0b521b2c32285750ed21bf425284a7079604c425c85c306121bb43da87bd0e9e1ee237ec4af09661bf23b6c5cd08fe1d7a3b4c09b002a343409f86af8aea1abc252475f80c21ec43ef46ed84f20bc2342c0ef0b6f0dcc227451189661bb225cc09f013a156a15ac5cd0fd21e442ba875908fe165c3b682b5096e12e43af84a507961dd43a7876e856b1e443ac87e90b9a11fc2cb876d056a027c04d805b1966134c41583650ed10ad62cd87470b2e1db43ac847f0b02016434285110b4a1b242db82b5186d16de2cb876d0a22166c3a385810b6e0ad622d82b50ba116de2db85970eda144c02c8c3a8d0b166c3a38581020a119c3428ee8905b213c04f809d00b6016460785130ab630ea414c36508160f0a411c3a31a051fa62c780610fea1ec62ba8d688f231e442c98d8119591e462ce80610f2236043f747918aea11246c0836500c20f8c3f6476987c61da22e6c5cd17d91d962cc805d00b210f4264847a8e0338f42d345cd8e0220a402e85cd106a01843f485371046161402b882d1dc2384208ac117022a2c52380c7010f22173441a858510462f8c3d8876497c7016c02c82db050a166c16947b18b9a20d42d386cb084e13d428383650d9209d43d887cb8c6a09e432985d08e030414380469b9c421a6c6bc47019c5e) (q (ReplayFast.packedGroup 6 0x309606d8c268c430f4c31045198b0614620d0c17303412fd61f78dde8f1f015c3c7432b87d234020a1c4d502850b36166832a81a303447854b5d80562fd25aac43518e92d4e1488f0c96a316146fe40d582c60352585c1191b2513362668dfe835f06bc10941b5808e06d24d5cdbf1c06043a4d4c0fb009220aa12bc2571c1926864d08b5507520e941d08b52934326844d483af07562d724d4ccf707622d424d0cb0b19f1265e0c681931179153e131854f0ac1263e185896c930b0b74769497d820a15924bac6cb0c8a0bc223dc43508f5108621089a092db09fc3e1464f821a036c32747118e221692443c1e503ce156a210c4210982265c25888868f3f38fc2d34773873e37d23b7c1e719c115661c7859d0ab11c06274882b07ae1cea2edc10301fe362a210c76f0ee62f1427684e908161c044be880f0f3e065c4b6898f020a26a4184831d062e320421089751b62261413f89ab091e176a4d4c9a9174e170c4d585451e311c06274840b0e0213a42768bc50ede1dcc6408c251b6226aa612c7730ede2f1427684e9190216f42c08c251bf532061fe8c809bf737ec2764e45890e3b5a380c9a9174e17042e189ab0b0215143804df589ea1452585cb0b1a1531ee2c183e306ca36ac36587cb0d911d2e0e28c44853b14243a5829c8d5b167423b42d585aa042a25ec59b170911ce21b8b83109a12f463d8df518ea037471b835307ae11cc2758d891bee1ab41468e451c353c9623b80db1df10a7613c829c9e47316c605811b1645096612c81e89e430b9469a41eb863607aa769cd550b813ad618b8d551d0d39ae13f86c09cb7160c380c7010abd10ce0e284270c6a10cc2844e4f80a2013c0964e2387961cea6f5c11b023a2b626f4cb8f0a0a356c00880fa9b73165c26285570b7935561a0833f1a1a16fa63fcde1072531a60488de88f1f031c3c74c438b2e1702362c6c50b810cae0bd82590655309e3da8db909a2042a5eecb9307d2310a5dec2191d3d2e660708c6882db03740b6813e953b37841cb4a399cd61432505c30b031620e2502c377089d26463c280470f211fee0c580f5184d0d7e0a1858713ae0d7c5c381430b062a6c1af858713ae161453b86bd14be2d1c51c8309091e28240c588e08ff3062c50441438b0a0d7c35f87f91312161c4e585810b7e160c53d85bd098e0c840f382db050a0b4c0a1893b140a043401080db1aaa29f44698219189e05345ee47f986be1afc2c28a790baa24ea35ec38f0c93079c5de45658b5604a42ec86d286bf15145cc864906be15942c389d7063628e4505858713ae0c6c51c83091d6a15822b2cb990c920d7c54e858713ae15142b287f90ff6158435a86a70a7e085c38286bc8ff716044a281eb04ce28e23fccb990c920d7c54e854513221fe451c87fb0ac2282e13389448ff7161453b85690bae37aa3fcc9910b0a29dc2c389d70ad21fe46f541eb850a1e1416c81eb067d1fe62b286a30a7e085c71186bd941608644a24559886a11c21afc5870b021af41af8ed31386130c6e6838f08f211c40bd844102150d7e37f85590aae1af42c287f90ff629641af85bb06522f14053435f8b02170426385850ff21fec21084f11c0235a41b9835f07c92f9e18d8dcc8d7b161435e86ff14f91af637f86bd0aae15642c2858713961fe43fd8a2d0636203c26380a717ce06641a04be78b0a161c16e89ca8d7b15142c285870aca1af45f38dcd139628141468c7f091e16aa63fc6cb0d4e14fc10b82fe97cf16142c386ff13960c84502433584ce0cd434585608d7b15642a285850b0e16045f3840b0abe1af432d8c7f1c9e37ec72d4e4f93961fe43fd8329083d31fe2e08dcd098e1fe43fd841e97cf151427484c3091e16142b285ab0d961a9c29f821912752e662c2858315361bfc53d46498c922a7a5c7c023002603ea200c07b0802393a116c22d173e2e3c1148b9897730a3463f4ae197ce2b845dc812515ed2b8608f811915c12c2e5aa83ad16bd1d1627a874495eb2bd45854f1f86ca22a278ec2771ae9394e2a3855e8e3b00b438e4e3b81f238ec71640c5818a021a5cec16d173a31f46da4cb98af615cc168466f87d605ac3374c8184ba394a63ec0dd027d08b663e8cb9045a320263ec22f045631f2785c25104e5374605d8dd09c5b0a1c1574db3805e0eb42ff4b93874e17fa0efc1df005a2e4a5b3c35116cd1a3e0af868e9b0f00bc36d47fd87d21ff2164c29101ce0b2269fc01300d134061cf8d3e98bf02dc22b4bff81ca3c2a5c9cd8700c51a3e1f58db284db1574136467d86aa38b2335c17d02190e261c485130cd6360c5c945ff816e018a1fbc68f0cf90e26289834b07ee0e2209ac1070bfe04d25b3c3b504a52d565b38b55074e34025b3c39f07462d9a328cdab0ca214620d7c1af04292c2e6328b0b023e2ffa28cc4f50a312ec608f8125024e2ec209cc1390b8d2f4e6038bd318bd3c56074813c9e07032c78e4b59874e0e7c5ac4e43886a390a68fcd251ac2347a383c81309621c1a774c3651bb53b3670a84989d8739c418b84989cef025c04a849906552c5e2bb8b16976704145d9466d88460f1a2fdc66d0bf5398e2cf8e629ce33a6424c4e6383ce14b42bd82d0801b01e403b82dd0606003270ac07900ee3852720c5971ced22d62c288a88c43008c22184ab0c421292454ce6b1035) (ReplayFast.packedGroup 6 0x16402d852d1cce2c5c71e8b6908fa15140308057034606ac77087de848f2da442981a31009072e02e805900b600242cb852d1cce068458b8e3d16d206ac708883c8357017402c805b0a5a399c58b8e3d16d211f42a281a31c221ffa0d1c4870b521b442eb855e8343017402c805b0012001c2cb852d1cce1b1c23e8b17083601843b2808d00ae1fd4372880b078a0f1c1eb81ab048e068c0d085bb08262ed471e82e90f4a0a9c0828c09184230c46168c05034e0c3c18683ef032219920d1c09b011a016402b8c3703962dac0d184b8848f1d9404d808d03961dfc2e641cb8d8e015c02e80610cda1fd20d5c4811e3d002600380610fde015c02e83c70d8e108c42787650136023400441a5813602340d185cd000e01843b28193034a12342408e5c834b017402b8bb5162231b46388c6307de17ca003c1a50d8e0694003809d011a016402b81ab04e62d2c57841ab908613d402b809d011a016c0d58273041d06ae421874100ae017403087f5078a0d943b281bf0a161a8432d85cf10b106963b28007035606940c58716834b001c0d581cb0349075e02c805717622bbc08c8adc8397106c04d808d00ba016402b80150016066c70b80fb06e6360416d83c310161e9421181050b9a120460241ab8a720696003841b195a0b943aa87650136023402c8057002a002c0e5400780c2001c3f68583000e20f420d85a70daa196c41482050e6a03663b2805900ae099c57885ce801317340d1848d032631da003c5830eca106c030805d00ae013427a8dab0d961b4436486450d3e18dc00381a51d1a06ac28a851705b61fcc3d086e3078a075c0ff83e31a560d2c01c82470f7a0c2c13f8d5f1cd61f0c06c84970011091e3b28e2d01de35c44048713090e062c4be41a59b561b5432d8e8d0eca026c046805900ae005400581a50eaa072e0cd8bbf01f603d471f8412834b106c2d181a505d106ae3b2841b1b56001c36986950136023402e80571d1a06ac1e283c303fe102c21185cd034612340c984e5176a31646368c6b0ed20e220d5c0610fe5001e3b2841b1b561b2c21384f50b46143c02e805b00ae388428381bf00720d9412382e9052e1b7c12f826904ce083c29d83c30816396c2a2854d0e5a15146d586c909ea160c03087c5165a018c2ef85e11b1a18540e58b65000e06ac328845b07092cb602d805716de2ca23e2c05d00b601646878c0e8e5b12342e684870d7e1cb236fcdab0da2175c2c185a30a1e01842b087e30a8a14ec3e284871ae21f7a123c765083636ac365842709ea141c7108039037e1b442eb854f0daa196c2d1850f00c2017402d805716c21b7c29d82db041e1d5412f81c306620cdc2b08d5302ba15142a684570f8a2cb41238b6296c3106c6d586cb084e13d428383650daa196c16d81a596c2017402d80590b9a069413584770afa0b5c1848d670ec92d8602e80571dd52ce62c185470f3d2b9672388369053017402b8b60903b0d9441547e380ba015c1f188290ac5144628884230fbb017402b83730785144628885cc8faf12c440e40b3816602d45a247d3885a118a20dc05900ae106c57a47cf977e12c43f147c996722b9459f47c795de0e8c60147c580ba016c724476d8612016c02c8e388ecb31243e2876509861db43e447c58f8a3ac43ee87c70b0a3d2c3eb87d30f9e1f1475887dd00ba015c1f1836507863ad478fc4230b991f5e3e28eb10fba017402b85370fae0f1478f87ce9e971f1475884870fb931266248eb59d6a12bc3e44eb59ade1f12737c4c31c6d312662485cc9a1f144c6164c4998921f12663c4371a4d2e6e18b8e991d692da62c285870f112d66737850c90473c4c769455588be2da44118d0e88bf117c5ac8b628a9306445a280b5025d103e2a4840f0abd10762cc8f2908ed02be0578ba1017a2e6a057c0af0162331a1fbc41d07ee0fb411f855d0aa911162bf84450886009a679ccf30aba33226c9c5791b2536f60188dbc883b0fb42ae841c9e9313c40b984e8984f17042768c2709d13a0e1908e831d8e16fa7a3c5a70d961a9c3cf82290a7d06a62c185471b5638bc6f6879f0da206a42eb80bd0abd38be2c18e2e9e8b121c00e4f43952e0e045654f1582761114076474d80f21d3217cc17705f23c527a0c08f014610a279fc31705fd3cf629d8cf09e7716fc68685c08bef01c411c85f69e73114c74b848114e13c5e19f8f17068d3556407831b05b2355279bce9714ba122c5444f358982310a799c32713ed3cc663f85309e5f11242288f2d887603ea479c8c1032623ca795cd6b1ce9339e2588998876b0ed43174a478962264a1dac435109a376c5238ce7171e0ed47874ce78b2610d467384749e5316641a882c107293c9e47584b115312f6e46384b114bd15a619b8b450caa15a45ed4f0d914212c44f04adb823a2b6a320c3f90c813b5e5aa80fa9c7f062c5d88adc93f7284425888ae9147228c25889fa9bff23042588a429bf712c444744d182e213425e2cbc5033613b240ac3330caa195c31a86cd1029377e259888e9b2703b44184d5f86160bc25e8cbd1022a301a680c18d117d33e61708dc8831f2674441818f12f533de21e84c90d3a16646fb8474990305dc3624a478b26339c23b4997848a090c64848ef932e291c0c588ee899f22c40c988c68583133c1604c759d32357a613c0cf1901))) (q (ReplayFast.packedGroup 6 0x3cc2336c1c51271198629685bc8ca328ac5048a74866b282419a89388273021c1f240b5862e0b8c05a8dd71d2a04e4138819c892f09c424b4625894204fc14a8e888c2b066405345ff816a11362608058816b0c5c2e380b505c6375c74a826f1739000e001844c8be7000c3a64445800611122e6c0031b2516360018b9a8a5b000c61341b5800606d2288c0031e75142e0018e9a89f7000c769440180061002273c00317311396001883089b3000c76e44b9800619f2254c0030ee9125e0018dc68903000c5ea447d80061e9a149c003052511760018f1288b7000c686441f80063c2220dc003083d0fee0018f0687df000c76743c78006211a1ddc0031ca10e260018e32870f000c566436b800638021a9c00307f5029e00180a6804f000c01343478006348a19ec3211b990ce60c580f5070d0bee27a85891b09087613f896d0b1a087214bc2c50f5503ae07584a88427166c109426b84ce24da12fc5451bc5091e00185971b722f52109c003063626120fdc5d5126907ae2cd81ea80fb102c03e8ec083db000c2cd8d5483af000c41182711e2d072e0778e2c83570a5414380fa8343163c04e409b800613246a6873b0b322e0c21b844915fa01241a9809a81b31304380409d800613045c48c270119026e5d78e1a811b13042de406180063b9202ec5cf0d163a9a02dcf391e6d01663578e8680af189407d401785f6050200ac0db0219001e5ff810c8007000c00382e71a6a000a005c4fd17bd000e003800b05c6016402b8af50006026c0468e6f0339002e005801501f62134001c0030016005402d80fb00b9000e030800705ba2da4001833d0016005402d80fb013a005c3c4409d80b2015c00b86f90eb23c7407a80d8802f121c00b40618016005402d80fb000e016438b880b0ef203d45f0805d05ba1e946b18bb280bb016402b8ae080b7000c003805905c601843c882b103f6016c40587a5179a041419d876d1845016e001800705c6018415881fb00b601741558b17037e1e445b48bcd0676337c3b687950d021e62030cbe30016001c171808d010e017402c805700c2027440587a5195a041460c8af716fa00ac5ae85e10cc20dcc60b80af86960daa04ec00705c602741238b690006001c12f805b00b2015c2438af50f12202419d87ff0fc6200c29b8e38813b2da403085a90da6176404e85110f0d0276077800705c6000c02c805715ea001c02d818106760ce4094404d890e25f200bc00700b2015c570833d0825000e001801700ae016c5f0820e8007005c001840b000e017402c8057002a002c04e87170ef203ec57080f505ba01840d087a5009a07dc42788590c72175c2af851315d22b8a04ec0170006005400580fb1ae209ac05783bb08a1005e00181ab000e0b8c1a384e71c6e002c0468087013a005c0e583df1056088c0eb87d70e2d075e1238b971de5072e00184230357072c00185cd178e0eec0d540038fba000a0e5c00700b6015c17182128007072c0018cad015f21340578247000e01843aa87df03ae1d1c3c341d78b0a01840eb40af800e026c00a82e31b6a0aac09e857d0f7201843e74003995a016c02b800303da084c0578247891e121c3ef40af982214ea001c247037e001c02e805b00ae0054005806103da03ec5898d8f0fda33246728b4919d6327c0578ded04760fa400141ed800e005400581ec848f001c02d8057002a002c0f6820a839717340e58cad00c2001c16e87870b0e1234171875503af3c7437a41cb8136023402c8057033a2bd20d5c82b0df9069600482ae834738c415741a180b62b7c5ec40d997622b6c0eb40b5850e3cfa04fc5471d4d006601586da801315f4227400780c21d9404f808d000e002405a80d90fde013400c840b085239bc3ef85850ac6099c39540d98eca106c0308007001202d429c81ff0a6e213c00c840b1ae2200c2c28d29090e158c36886d304c609a42eb86950abe068c06c81a08347017402c805703462d7c22e8b008347017402d8059034632bc6168c89020a077a0d1c05b00b21d6c22e8c0e8343017402d805716d632cc3ad8d1081b3102c3b284b71e3e064c27240b58fe614dc425404d8a6a14dc3fa4019883601840038009040a027c04e809b011a017402c85a3009a02d406c86ad1c6e10f426180190349036629b87de816b35c4401404d816a1fc406c800900ba015c1e183650a6e16142d386d10bae1b2c213800700c2017402d805900ae1c2441b8ae5090e141c2b0855f09f613e405e804d16be2ca458083e902063862026c05d00b2013401685ff19fe177c07f8d8d0d6230b206cc0b50012106c2c285a70daa196c10287f101b2151400384d90e7102d60048585000e02d420d8009040a169c36a865b01b23bca05ac05d00ae0f0c1b28e110a6e20da004c00700c2017402d805900ae002423e85450b2e14b473381a103460f1c3f987df0fe21fb424385851d8a30e465a8b6d0f3e041405a81de8347068402e805900b600242cb852d1cce11f42a2806100ae102c0d181cb0356091c3ef88050ffe0f142af83651d79091e2058f188357018404d808d0fe620240d584871b361da20e5c1a300b2015c68c8c3d023e2dc20d5c1810eca064c27685cc8347102c0d0805d00b2016c00485970a5a399c23e8545162e018402b85bb1c7a091c0d187f3078a0d940e541a380ba) (q (ReplayFast.packedGroup 6 0x1db62cb83171d1e113474385bf0c4b05e43124759913212cc4f14755956612cc47b445d9b9a130c5bb845c8e9f086468f474d81c62ee416b474789921eba3a0c4c309dd1ce62d08e1e82eb062c0ba47358b360ca426385c08e5b360402e472b8966235a38ec4b311051bde6f48afe8dc710dc6e146df868e15fa358c4370afd1abe07185c68d4b15e4280844b071b03e41c6466d81ee1392328cc3b089519262588a768c7f35bc53f463d8f06112a2ffc80f08122d1a27dc6cb0d920dcc3e544d9891a121c543406580ca0842249c4c30cc10e3607b8026868312c4552433583320b741388344860f0a341908d0505ae131c071810d1c0e0c1a14ec8b9096228ea135c31505ba3672032c26b17de079c2cf806500ce0fec16882d3064e373a135c38d0aae192212fc0db05a5089e5a98b84843b079c75141fb99e633aa0f6ce691099075e13386a4837306e411340b589ea31ea04dc219188d017602e8b4f00ba026c46784b3096229bc10e8a66813709ac05a84d90136017413581ed016a136425881d7130e29a42268a030cda29cc27b80f50539075e37f84b1066a161c4c086e31e3902d60f6826b016a075c25984b114e229b452f8587103a38420ebc8d1118e097c4668587095e22a440e88c4816b01740f680b503f6087425882b30dfe20d402e826b14b21f94371810503ae299476281bf05c61df40878c1e83f7017405a81ed05661bfc41a86f71186075c6948487020a1b2434181fb118a113421b87b91bee0b8c60f41fb8dee10b423184b7092623345bb874f048e232a0f6c26b00ba07b40fd809b09f507ee1a0880f03da130427d84b114d207ec4c044fb83da1366468887b0baa218a1a0c4d90e9907b61a084fb09661d343f581ec89f70d0425884d9101e07b426087e489b308743a043418dee07b444842f181de04aa05ac6ff14ba23443fb805d03da272408281d705e202d450184d905c613ec1a08577032e0aac0888e1d17f10bc63fb805d03da272437f8a5d11a20c2418b8a0309b218fc17844d9826204cc3ac8a6883af34bc0eb40b5816a0172267cbf30b7d02d62ff80b484d7017446484b3096229ac530821d889a195a02ec05d116212cc2588a2701b228920d0c8cf096612c453780d914cd01760d0826b0342017432884cf0c7a12cc2588983126e297c0c5821c899f231c2678f2110f612bc4628863043b10dc35841a180ba087426c81a11a6a1b1c31e853505c212c43a086df130118f6790805c89b3233c790887b10c6099c0e28eab1c4235e4465421d80ba0684395405d843a1364328805d013712cc3578a7080bb017410e84d9033e0a1c70a84b30962297c0c584371ad620ac71d809b01ee016c1e384ed8a7631da26cc19f119e133c12f8c6518ee14ec0ff81f5040a08242878c5918ba318c588823b034e09a438e421d80ba133410e873500ba087426c84cd899a13045e244d989621bfc02e86e314d21e1c2d5421d8dfe234446788c30b0a34a424386d10d921b542eb86830cb61db43bc8181112213b408284b709821dd202ec05d116208743aa43b581ee0ce621a84d8843b195c396405d80ba34d41708739043a01742c78d79076a0ce46b589a91bd2037a1dac8a511220ed431e47399e42017210ec05d1e42195c69a821d05c20ce639c84b10e8226041858338843b195c37f8d35114a232446188c5085a0b846bc8891043a232a0efc3470895017602e81df04d729bc25988ce83bf01740ef805b04be12cc2588cf714bd097e468848d118d077e02e874703be12cc2588a5f031633dc5388a5b0b0a09ac5a241df833e2344267825f0c7a16ac63b8c650daa14ec0ff81f50412196c2878c5918ba2c446a981de80bb1e2432b805d0e6b12c4533405d8cae1bfc3c4805d09621b8a32bc4371ad61ee42608ccc866b35ac2608c1d135101763c4818b0f1212c402e82670b9e17d432b840b0d9a13a42d5833480bb12c439a859b00b91e2637f88a511a2233c4618d290da21b2436a85d70c6e196c4c787791121187e30f83ce8f0f1b5432d818b0b9e0ccc49a8309098210dc1e887b91a0a170462185c30ab62f3c48a8d2f18d2096c5e9477f8316173a3bcc76510c51dd63e988c48edb23442d586d50cb6173c431425f9192097c458408d8a8a02323b4c007059d1d96133875b9d4e2ccc198425f91a2231c2d58b79095e1b2c18488c50d4e132439d88cd04be380a328c8c9096629aa19ac4c114d101760c58335061217042df84c10a8a299c02e8934866b062c504865114d202342a283348eb310dc3dc4495885a1254231463d918e18f446147558966289a3a6c891096627123a3c8a509662802076c0ed140a009a3a0c8910962270a39cc8a5096227fa39ac925125e218c49c8a0b12291cb645884b114491cae46484b114c1146e290851b16e51c862e181710e411c5e0b781108e27024c051819a8e03166c74142b5856a2b4462c811f17f51bf613c87188df30c6c73b845c8deb131c372c55b0b85075e29d8db905c6075a36fc2770dbd194e1b286531c1d1b8e534848714b11b7e49a874b14c51ac60e285cf1d76195a10ec4f506160872296c58f0a5a36c231fc63f12d918f618581930c7a25b2357c9830baa24da345c1e3176d19b63368986841b0844345820c8d2b084410680410d1703240344681883613c233ec5790afa) (ReplayFast.packedGroup 6 0x17403e86ff086a123c1458d3d055216ac6b082f10172107c25984b10c422a7a145c6ff0b3a01742478435013201f40df81cf03a20aec3ba832905160a942278365095228e43af858713be12bc4f443299c8613cc16f42bb9c2a0a1c1da8db48133167402e848f01320a1c2e84099886a167402e848f013201f472082bb05e20e3471685d085e31f6c38a87a31c2a282c3e040998b3a01f40e882a10dfe017424785ab0d96109c0df8e4309e614244208775067202646a742bb8a023aa215cc2850b3e0b6c0f382d3021238a41f742ab837e0a9c5ac406180c21124328844b01ee0dc43e740998276156203ec07d05b6079c04c82850b2e0916168832905a607ee25e8007004210ba04cc6ff00fa091402e848f050a38a416d81e70b2e0b4c08482d1064e0c6c0a1808b013209cc2148eed0a3607ea0a1c3ef0cd901f603e812d9d9a0aac0308edf083d01f612282bb00fa0fe42cb805d091e11ec0a1824500ba165c15d807d07f2123c143838b0646385423d841b0b0e169436985d90d921a0c31b86d10bae165c6dc8287064638541c580a70152143c28183090a620a7417884b1117a22cc379886109ee22a42078ec5020a14a421681c11e8e0ae41d184630a9619940af812c85e3161c2d286d30bb21b243418637145a28fc45a81050a523b141b283a3037e0bc40d245318b0e16943648683141208cc0c084ef096e062c4338d5710c911ee2cb84c1050e385471d86b11a9a13921fcc3f90b0a161c23d8e8a87f33a5c2d282871c2a0fe421b8e3b1ad620ac07b83c687f31b2c3538427050e38542cb88e50ab22eec40d83c1037e0d9469e8e2d0efa11240fa80f909ca0d1c09cc1bd042e381462383cb0a8a19f4298809307f204e22accf27095e12cc471447b8966224a221c57d1da2107a0ebc953096621ba03ec2bb048a01742cb807d091e0e440eb8143828637ec4d94143828612c442e8893046634a20a1c143123208cc2d243f7913212c44ec41d78b2e091415d807d00ba123c28781d6872310dc26087b9190217020ebc09d0722075c45e84b1147d075e2c385a50daa196c36486370d9619140eb823312550e4604e85870b4a1b2c1c8829d09ee22a41b28449085639ac45143918b0e169436486370d9619140a48233057f217c258892684671b5432d86d10bae099c6438ea680fb0174247807d170610dc15f8d6a80fb12fc45388e50b561b2c36886c9084e189c32286a70bae18dc0a48759059a13dc40d821904ce34841b2854300fa08ca15dc2bb0b2e0b8c76682ab05120a2c221839107ed110e1c683ef05610aee21a82bb1c2a0a1c2ac443f871a213215dc24500ba1bfc30d86ff091e110c37f848f086a15bc2bd828b083e0e4435282bb06e2188421f88a7079616ac36586a71c0a0864166c85d0966246a15dc3910dfe165c2c385a511521b2c36483650d4e18dc21f83cb1dde151429881d5059a11ec26484bf0576229a352c75903ba188425f874f141621aa166c2cd1355107e144838d140a107a336c4351c86390415685010719174637f85d10c3733dc47245d18dfe1744221cb83088612fc453874f06162de439945d1886a17242b740ed828203b22e4c28905160a8c5028ed1004d15be21a85599c8639043524529820a15bc3e145038b2e1c142e38c431c4a16fa1c5c32502fe310a0ebc5870292347c18582bb03ae0cc2122c245071613fe171859f050a079c18d82d08557165c03082e31a920aac2bf81d10cd90e2e1228ecd06e6018422443638c42107a030c2e30afa10ec21c8060848b14dc1c5836306ea09121b1ce1517de0b6c6b68c1b01ee0fba122c53707160a1c3568e1506e6091421b8e0906c60f26720838c848b239425f82871c2a114422480f901ee15d42bc8439068e0fbc0f181bd0a52085c2a28245116e311c35486a70d9a1ad42d38ea71d5909162c385a70d961b4c21386a70bb20f041b6824487830a1c70a8bbb09ee06fc716877d01f213942bf834703c606f47638528871714dc1c5837588460dcc6b783c10792352c30c83e486df0dd41b7838d03bd110e37784b30f250afe31080f9071a107c72041498e9e357c1858cb1029225b44324245848a0afa1c5c537071616746b48e170aea15e42be80f90886073c0f181bd1a5a14a2221cd6f1ad210e421d83471a76025473b84d318850e2e2cf828503ce0b6c16882d302f62dcc281838b021a10be00d86a487171af42dd8558834f1f5c72240f181e2069a1b6c48d1dc50afe3958a80848b041415f88eb117212bc0c9824511c50afe25984b1148a2a640c582459d7e38220eec8ab0966284a0d3c637020a1f0c15f81a7048a077430d85c909fe10bc2e843638a020e2c1b6844306c50bd613f82f48fc709cc0d747df820a11923eec4e50d611f5e08787b50876112a3e9c9e90966227a05cc89f120621c445f80b911591f3e20f80608f97130439d47c5862e310a3dec8f109622a7a3d7cdcd10a21afa3d3c5850b0e273a3d2c5850b0e27523d0c5870b0627aa3ccc10515051e562c18794852b0a5478a459d8b3a0e3c21a8f2510990fde2be828b1df102f605e83f68d5b16741c78ea504aa2f3c35684a108f1011e02380268f2b16142c389d08f13226c3c3c4b313c91de64f78a5111f2349436a865b09622a940c5833306123cd23bacac513de257450d874f14a1))))) (q (q (q (ReplayFast.packedGroup 6 0x1dfc54a4053952229544c7818b0396287a005c0370016014c044878709661d6425883e3103a275a044c05d033e224c44d8899111e03c41f183810a6231b2029c00b00a600dc2d1819f0f2a169436885d70d3e1b2c213853b00ba31dc169854b18721ed417840538b46067c01b88ef09d9002e01b808903c21e542d286d10bae1a7c36584270b4614ec02e85651036002c02989b90a0626f2029c7950b4a1b4434f85d70d96109c40d836906ca0ca43538e0b17761b5432d84b10172140c4ea89df07021fe421b83d11c1214641cc87b500a603fc61740b9923e1dfc4f9400b913e224c005889a811300dc04480b8828b062c3fc83371c9e0c3c1868265045238140a28c46811313543ca85a50da21a7c02e81c70112052428d84fd0b4a1b2434186370da2175c34f86cb0d4e109c5dd881b1c160ca41b485030fb228d449984b1070204146fe81c10a52119c232855102d612ec2188690829301742d1853b0f2a169436985d90d96109c5268a31103604142588365147a10dc3dc83d11c12044c1cc80ef1dea30ba044c05d0f2a169436486370d9619140a4836f0f2a169436584b100ba168c29d86d50cb61b4c2ec86d10bae1a7c353842703161fe419b8e4f061e0c34044854d154a2a3421b87b907a20e040828113073230ba2a6c6d50cb61b4434f800b0b9e24f2044cbbb1036382c19481bf0a06153413282291c0a311c1f980888a9b24b40e5894286df1e542d286c90c6e1b2c322814909621b5432d86d30bb21b442eb842703160dbc4ac84ff8b9e2b021b7cbbb103606fc1b2836f01de38b47048a0c86df0134097893f06de2a4a0e3c7950b4a1b2c35381c710c222e445d88bf177a06a20e3c7950b4a1b4427f81c70bae1a7c2a3800b1d4e21920e3c4fd0b4a1b24341863711ba0e040828b510a52071c23344ff8b4a1b5432d86c90d061b442eb886d11fe236447a8d211d4e099c08283c7073e1514198846706123b6205cc0370f2a169436a865b00ba02e40d286c90d0618dc368869f146629545278ef70702119c6fa8529038f12dc2a28e84834b062c19b81a512b6173c56241a5838e0f8c6f68365037e069427f80ef04ce01344a041c7958e099c4af40b98b4a1b5432d86c90d061b442eb86cb084e22f4481870d0e1e23f446d88f710de173c2a78d5309ea37b41c0810516a20ca40e081c7030a11942a680b88acb27bc4f589ed0016273a169c2d30316338c522454b9036152c2b285031a0229222b2c8bb031a1e622a5c1750a06064c0828a868a630d941adc39706b6112228dca51001628ba0e5c1cb0099140e2a387731ca513fe5638903152a0f8c0c58365009a03bc0d2421d8a6e0872249c599092513e618b86f889b302c46de44bd9e523bc2254c0bb0ff9065605d8194802f05dc00b42c18b320b020edc0510bb5014e02981da88f7013c67f442f80661932214c3a717b9107e2c38f1c87f3057c6e843c7890622d20cac15f03290a4e74c829280171624005436f875a3482194c36709f2141a169c8b9032623aa01bc07d006e14dc2d182e919e1063e0c7888f031a26d20c7c18b01e3064c44b408d8316064c440403780fa168c174850f011a067c632805d0b561b2c213818f064600dc0788758811b0ca402e807d0a1e16ac36a865b011a00dc07889ef123a26dc3bf889881e316ac36a865b0da2175c36586a7084e17545dd881b1c16070c491891310ba1c7c48b81c906ce103c6a987f9031603d416940378b561b2c31a86c90b0e2f046cf836f01ea00dc31b82770fd2235c37380f086df16ac3658635084e13dc329881a811b16ac36a865b12ca0ed404689111106269c3bf897a811b16ac36a865b0d96109c40d8365011a03bc2278e090aea0dbc2588151078324344cc85cf12ed0ed64b1896f12121dfc43a408d8b561b2c2138bbb09ee165c1b784b1076a25fc4858977011a3d1a1dac7f903160c2402685c1098226221b7c85b10f208cc444432980fa1084191c5ab0d9618d419185d51cfa23da191ce7f10dd0bc6740881a831f063c21042d38ad2159411e85da8577291c441418f831e206c152c81d1ce50a2e2588a7d13ba01340c58a3e83c7078c0de41fb8afa17220a1c597057504e622383c6825b15f421d843907de0ab204cc36f089101f604c84ff01320a142cf82db03ce0b44169817b00fa07ec2cf828505b6079c16882d316e61404184810902861bfc3ed8b79106502e62188d8a813304b404c859700fa04e414582f101710a2e05c83291c2a36e4143859706460e2c05384250f4a169c3658427054a017423d8c7f0ef20a2c7168c7d04aa396475284470412268205cc7a50b4e1b2c322859707220ca41da84b101710ed65568a4113be283c3a7894c8653123c02e82a58a6e0dd209cc07d01321e942cb84d90b4a1b2c36486450c6e04e415282f19c2a0a1c6da8d3d01f203dc0e782bb89ca1b7a09cc07d013213643d285a50d961a9c2cb82f10576385414381df1c5a1df407c84e50d6215fc2ac88e5088e0d1c0f1813883bf073c0e882a703bd0bc603e84d90f4a169436586a7084e14dc15d8e15050e0dcc1788e2d0efa03e427286b10ab20f0447242f1839e07441538002857713643d285a50d9218dc3658645054b0a9425980b8854b2a1c52489e9131e285a145c1bf039e07441558bbb10aa0d1a04cc0990b3a) (ReplayFast.packedGroup 6 0x30341d48af284e73b7c1c641af814209cc29d81ae879f02440f442738142023c13943b59776388456442e3956e12cc47d41eb920e12c4558406183d60b8c030436f86de11d2187c30f1755046e5e8812102362f0a1cdc8fb09622a9a167c2cf16090e0e5908b4104522cda1bacc8d045e33621b7c0a31af90da66198e3516010d0659f8cd7074e334a191cb7f1bd62e2a08ac11516090b3e61a83ad18510abe2be8439071a0aba071c0e3059d0c3e1d883a717510b961d28afa834b0694482425b85ca2c8a030cecd00c1016e12d805a861b0ac41a2425b9d2e096a185cc9f023e302a178cb2707422c92055cc5f08ae02ac5d042e599320e9c64e4297852e1aba169cb1f19160e9c64442bd965232ac1d18cae85630244050819c85173854143844485070e8457d428195ae2c22132ce4b00d203e4158425b89161214544424d9a36336c2ae8d1683db389c7268db083971eac2da85c0838f2a240c688de835301ec1f241a784a2156a0d2c4b1155d06462c882e50b61063e5c18706831312d432e83ce80cb079c29b8064830703641fb41519b1e2dec043414d84b616fa0a4c8970962275a0a2c2691b15040e259888881ff08cc43584b1128d014e1a088f8806f339c444400b801600dc0298487091e274c4e38ddb0b3a0d944f883e313d902ce70b8d6f1ad20dcc211843909d213c46c78d3880a7014c005848d091e00dc37f8d8114d9014e005848d090e00dc5198a8500a6281c46d84cd096229f201bc00b091a123c243803701fe1bfc05940ff891e121c44989c1096235bc4e540b393c627344e2859d1bb63a344f240638c92235201bc00b091e1cb400585870166169c36a865b091e121c031803700b9018e49e88d70316173c5464037801600dc2c380b30b4e1b5432d86d10bae1b2c243818900fa2a4c49f877f11b100de01b86ff0016121c0314037806e002a059c00b091e121c2c385a70d96109c0598ddb06ca206c6c08a28816703fc51140638b0e169c3658635030638441b28451105603bc6b2819080a7161c2d386c90c6e09fc18582bd023a20e201bc48d0b0e169c3658635084e00dc21a884d089203bc1b28d651036267201bc48d090e161c2d386cb0c6a109c74e8a811aca03bc178400b80a6002c4dd85ab0daa196c4fa889d03162482005c053006e002c2d586cb084e376c1b2881b07ee3604239403780a600dc2d586d50cb6063c16685cf0fa5014e005858700a616943658635016607b4210807d00c6161c2d286d50cb623bc08185cf03ad04ae259895282072aec259890281e30d2c21440b380a6161c2d286cb0c6a109c00588bd03ee108403e8a551bb60d946338a4e8107356c67e40638d7e1ebc1fe87130e81014e00586ff0016018c03e80531b02020c2ac409f8966217a041c5990e8e2f3c34e40638016018c029808311061fe425983091b9a2672041c5870b4a1b2c31a81ec80c7161c2d286cb0c6a014c0f6897a80a7161c2d286cb084e3ba440d404d849a07a201bcddf1369002e026800b113a12cc0a4400b809a002c01b837310560fda01bc06300a6013400580370f2a169436584271776206c0df8365010611242be843906ea108c154820907860e6c38984f081071e542d286d10bae1e24166809f0fa5018e029804d00160e7401b87950b4a1b5432d86d30bb21b4434f86cb0c6a018c4b588990f2e273c4f5818b0ff203d42a48151066e04bc14f8129047a00b4081845680c7168c1748053009a002c1ce80370f2a169436a865b0d96109c5dd881b00720d942248451087603ec01e8043076a2d245d185d50166020c031408990ea12cc4b44053809a00dc3ca85a50d96109c4dd89b710360d94447882b096226ca026c00b006e1e540298089009a03fc0788d6f053903c62d286cb084e206c1b28bbb00721a9c70586d10d3e054407884fd073a1b4c2ec844908a210ac0778e6b035204ac45f40ff916612c46b78a2c809b00dc005805301121e5407f81450b4a1b442eb85a3034a013417481a6809b1f5c08281a7031630e40268c0503fe03bc0aa814d18d21c4c7168b7f0bca2fda0d2c86b013e23e207fc5a50da2175c07f85a50da2175c0c486ca832321f425889888313109c40d836510560624258893b013e18fa0c4c865013e2372044c0370f2a0c8c210808903220624527419180a606940c888bc834b00dc3ca808906460624210419187c60d94228882b01de0a2a0c4c7d70f2a169436a865b020a069c61c8205034a240c609826710dd02262d286d50cb6236c0448a32830726340fb88d682570414026812b0306062422b41458f2a05120a8c4fd0aa20e0c28a41458b4a1b2c2138bbb103600e41b286a71c160e742248451085603bc0a283e081e313f42a986ec80a7002c01b87950b4a1b2431b86cb0c6a109c02980f1117612c46b78a3c81e3169436584270d4e1b4c2ec86d50cb603c40a888f512b2062c27f41518b4a1b2c2138bbb09ee206c01c83650e120e742d286cb0892114421580ef0d82051614182810b4a1b4c2ec86c90d0604140268465025606441a5847a81e324fc51888d91516062c5dd85cf0289014e47e8a55157e212454880f103ee062c210804d00a603bc0e781d11b6a0d1c155414983c2279a07fc93d013e2a32078ca91131e287a05cc1510b9d002e00580370b460ba479e40899282)) (q (ReplayFast.packedGroup 6 0x15ec18d818f099d04b60cb861482370bd40828494822b13247504113862e16647508b430992189207cc4410b323bf467e40f7845e2ea2076c5850e21031618e89f68107166421e84c90536170412e855b0582100c24f40259c3a2b3c01240538142028c18f86f4804b0284051831f0dc9002600480831c2a0a1c01282db0b3e079c6ee8d6d1836036c15c8b84804b00240c88053004a1a740128083050e00242cb8e15179e04ec062811280a7009402986ff1ce90096004859701da009404182871c2a002471d80f70fb9009602980090106385414380ed01f203dc0a18025055e087c72084471cea36e41ea838b083605441f240ed8012165c0418db5052e03b4089c0831c5a07440e78e1500120a2c280828081db020c1438e2d1a9e073c2398d270895020e00481910105031607c8338810703b40048191010635ac04184370012165c0dc8b8301ee03e41b180c48107053408980090b3e0a1404181e70489044e004859700c20e440298dff03d6119c13381a513f608642ee8f0c818b00242728597028615fc0e7868a8107020c15082a30345020e00480830c4210dc6b58b830791020e0a681df00120b6c2cb806107220b6c004859702ee09040e580531cc2020c2288449079e15e40f1408380120ddc04180f70271020e22585cd03c60d1a026c7bd096612bc47340099e42002402682db036d0136026859900120a1c6c0843519fa020c72c8bcf0e8e06ec09f8e2d039e11ca026c06100a60134062882b0299026643984b312ad013600482871c2a01340e78099071a0c141e987ca813301340e880091c2a073c04c853b050e353c089834700c236d46b58edb089e07f428283df0afe045417f83090b7213bc0c0805303a2002470a81cf068e01846ff83330caa109c155839a822b38346348114809b002403080b30a76133471682871c2a018415783051a3a087c14a804d064a1a02026c2870b8e31f4051817f0dc9002602981f3025a073c004859b050a0d84029804d1ce903161b98ef102350136029812d037e03140048285031e166c0308735016605dc02e853b153a05d409981af009a0d946b680f7170a0ed40f7842708be155435a81f1083506be4838a2115623d0c27e41339182295c51b89fd0266290a026c50d084e1ad4350865b1bfe119c026875a82eb287447d8ac3154e2a3c099c13307023152096cc1b00130024076c05303e5002600480ed039e05343108b83071a35aa076c06100a6002406281e901da1b8c1ff8d6f0237067c02e853b00b607ec0ba8d1281db0534004c0c500c200240e780b30a7603b41168621098210dc1c6873b07a2113c1eb827f1e2103b600481cf018a018429d81af045a046c096844301d908b604580971c961f8a0d7c08f1c9606ba076cedb022203b2026c26708cd002606280b3001203e402682a883f714ec02d8c76818b014c06282a71e5603140efc2a700c2077c228808b07be1112062c053018a07ce37f8cf71ce9031602980c5037b35bc0c6c0b31ce9031602980610a76031432b819f00b60632062c0531cea018402982db00ba08b429d828903d6398423381fb04ce099407c827302a200941cb80c503e60ab46db85730379031613380c519b633545cf83df074a0dd2132c06108962f94132857505590a2616d87d700c2014c02e822d0a7603bc22582650aea0b441568288845b28dc242822c85a30f8c5658a97070230ba144c46704ce0a22156c203081a10940688de70b7d0a2666d8119182909fe634855b0e41031613380c519aa333c781839f19b108b652989bf14ae28dc4fe8a430b1613d4082838104fe15c2062c20f1a3a099c1c1822d19aa0e9c0628cd884230e041084259880616f20f4ce31055905360298e748013018415680090aee0a24214814d0a761a520e3cde70c05013614282890a7601320bac1c708f60e040ba40838882020a0a6c1e904b2053214ac2af0e2605b418083870f1e083a0c6c18d18ed0a06716829507dd08566df8214848334b46bf85be842b36942e04177828205dc0bc85c081ff009c27380db08e900b60168b9281c7090c1208ca680fb038c180405380fa014c07f84ff039e10fc37f8d81196d03fe25d847d050a166c02984ff039e07441408b730afe10ec1a382150fc20dcc07f42818b36356c282835706ba03fc5c241f19a42157c39f85470e79063e2cd832703ca0b4207fc1ef03e20a041e2805c80a701f423e84bb036e11f42cd828500c213fc0df81cf03a20d840c783470afe13cc16f829d00a603fc2d54361886e1ac425c83611b8512e65c186b11c12356c25c44ff983611f227ec13318a9063e0c7869b0e1612c440b44ed89ea145a25dc06105b6002a25ac48f00b911f6030800a831b0634479443f886a3b7c21f41bb855e06ec182c25508e631f2157c305055e31f223dc18d118111ce0508223055d0dc61b28c66855f0bfc0bb830484e70abc139411b871a0dc41e7411582360454575430f861e2b62233c8730962253a232c8d7070223d2214c4650852397a232c067077a11167a4819b09e10f3e07c847c84cb19041cc400980120ab210acde11a763aba106c7c718010136026820d079e0992108c4f50a2a1a64284404d842a0134108442998d234cc10582150a6e07a20c6c18d0316292a04cc34701310ff60058e7487c727e40828a9687c3) (q (ReplayFast.packedGroup 6 0x327c0638c5b0192324c00b805116b617c433f8419194a328c08e83b902e611b460540ad800a326400b809306a20edc1c981fd194500160658c9d07d2031c62d80bf1722327c00b8051011e12a433c86770cd219c42f580ad17ae011c002838508a6116400a8c0a808f02fc5c880c718b602b45eb80a9011e020402381470922057e63e8c4a805b324c63c802d1b5e2cf2023c0a9011e02b40408bf5050d005e0658c9d1942005c00cc4d7193d005e6508017193200645c8804718b6019e0638280808f01b402a80cb193a0fac02880a9008e032c64e83eb04de2c8c0648c930472324414486770bd6024459e8e0d18f1011e1fc8dc08033005c64c8055194201440658c9d018603046498c5b0032326c0398047194a08fc2ae817e808f02fc59180cb193a32840288067008e325a033c3eb1b0d011e64d834f0182316c0af80c3192601540658c9d07d601440548047192217dc334838508aa327a023c045193602fc59180cb193a011c0e9802d964600b463c40478196327404980910bbe36346dd850f0ab5006600c85e70cfe01440658c9d07d6019a00cc0bf1646032c0b48c9c802f032c64e8ca107d6006400b8c9b008e2e4405f8b23051219e42f1816987ba0a52023cca1019632741f580470be219fc14440479942006400b8c9b06b2022c0b48b230192031c6498c5b047232446a58b3d015a31e45eb8c1d0362011a06fc5e316b9005e0658c9d07d60a2433c86770bc619c42f58017192603340648270804f09bc591401780a2032c64e823d047e08e464a8ca519220a5c5c88b3d18f206c400b8c9700962d7459180c7004e099462d4017880e124424d80171895009e049808b06a20edc01383951a82149406f4297817e2c8c6518ca5019632745b382959b66325a00cc01917220a2e05f80c104e309c4591428980a2032c64e80678152105a00cc0cb193a32841f5805100ce316c063801916450a0659181698056032c64e83eb00a21b6a033cca102be01b40658c9d07d601440548d3103020144065804f1646019c27587e680a30a040658c9d193e0ec459180c919260e9464c8ca30756325c5b38ca5047e0fb41ce80c718b6138c05f8b9100da15740548def181601440ad8168850f2f5c1398c9a8503032c64e8c9f0756325c1d28c990126328c6e9852316ce16f213fcca316ce3262139c1471896037425140cb81962c8c067827198b609be0938c9e84cb02b45eb425f98b62c8c79181211afa2f5a12ec58f1b6236542df423184621bec314425984b2138426e8c3e84b32c0c26f85f4838f3c2c0e34247871217cc2df42459202091448084b101b22aaa122c4b31571090615981050482079461682090e2e1ed45af8c6d02422fa20f2c39d03ca3bc41cb8bed0046043c1b44241873a09040f28ef1072e2fb4011810f059d090661687170f6a20b46378beb02422d8a116c9791346099c4874227891e1cb474e401180222c1a04fc28d18e6084a03ec315051a01f404f421f85a62c741d883a5163505ee0bd80148423047408f8b1483fb11a435941d3836200240e941fb8012269421a844906ca21340778ab7157a37940e2895682e7147c726417182e205cc5d341f388262ec40f98b0b0c2d07ce5d88adb15b907c659a8cc3074633020f7cc6b18da0e8c58841eb9e0231320f4c7710cc107961cc8397012634fa0f0cb8f01f60fec12f41c19c4e39342de41898aea06220ddc5a1052235ea0d7c5ff09a6203a0d2c1c5042106262bc857d044d04ae14880db025505de0e28d9882672f9c18d85ff0e6a0cd409980a68257079c6ee4113896612bc23f88d2813f0c5431640899ad23cb470b40538802096201cc3710891009600580090072014c74781130baa00942c28587122d009601c802502561754708881d03bd014e01c80250baa014c2c382cc80a704ac01c80250baa12b404f89288073009409580391d1e044c4b282a51c2100e601280390b0e022201cc12b004a00e42d38e111ce61b2c1b284370d4e113c70283cb1b8500e601c84b302ee243a01cc8770432216a012c12b004a1db42268e8f034a014c63e8cc71cd9009601c812b09ee00942c382771bf2169a012c039025612642ea80b300ba1bfc0d7891709620f1c48c8365004900e637f8965025638441b280390eda11347478053198e31f4227403982561bfc4b285a70d961a9c70586d10bae02cc02e8e1106ce13dc695803906ca135424c81bb031212c4012803712e224344c4875d081e086473581c11c0a10c430f4025886e130470487b916ee091c01241898d4e13dc43b885b10fa0864735842d0a7e38141f98188837721d44b08909096208644b38e050982388a0d7c85d0dfa2232095c1af0842175409581ba835f10840f086ff0baa21bc0d7894083c719746e041bb884217544374149829212cc0dd41df83a212bc258886883a325142598866839f25542598870837712bc44a41b9804604fa0dbc0f51e8904ce18d859b101e06dc16e81e502661da20dbc2dd03ce1dbc77f866a835f121c20f41a58dfe1e5207cc0f90215068e138826f1d86029a096ce71025a0d0a0c8c4391dbd063e19e830682ff02ec34740578086015a0bbc21912e505d62fd838480fb168403e414d88961944668414398a632f41888cdc827721345aa8435171e1ce407d41398992203a099c2dd0ae6) (ReplayFast.packedGroup 6 0x267401289a3121e009c4bc808d044e1b842e7402784d639cc4ce842109ee243c01f8219086e011c354854307961b8c3af844f13160d942c28026808f108434b8016808b01140e28267046e011c0aa829e808f18d432a81530b9d01160e286290c56357432c80b9053d010604d86e905dd00fe01f8a190012284c4b985d5125100fe50985b31af228540048973135e1d2c494403d87021214120403b81362aba01bc09f004900d6073802304a611c2019c4790f52147c59d402f87020902016c199032e03146dc80a6804f38442104017903a206a00ac1031346005404e8036802b166c01289a6800b365c40d4001800a316c00a8b230616327c0928bd70f0600040b780db0336018476b4015802a32741de801717ae00f4004801981f603842244017802a32741de83f4802b001462d8001002a005c0cd4015802a18640028c5b02de006200bc01709aa009c64c83e9002a102c0028c5b032e1864591825b016e363c5c08bd7001e011408b8417192e302c33c834b021a19a42298384802f005430c800518b600040ce816f181600545918117002d009e00a802700760edc004805708a100ae044803a804f00540028c5b004e005e6c78bd6802b005c00a801986162c8a00ac015192e00040208dd8802f005c0028c5b02de04440c4863c802f001462d816f002a325c000802b021635f40078bd7002e327c0928b23076e01a200bcb91000a316c0b7802b1afa2f5c0188bcf1896052c00c810b0036005c00784530162102c0008c9900aa00b464d8275073a01a412d402d800a316c0b78d7d17ae2f3c625814b0216034c011800f004200040168c950c0a3244125850b044100b60b7810b0036093c1c3859900a500ae00c8b9100562f5c0dd82b3000a316c0b7800103360cb419d807d192a0b546f8828f1896052c1768c910496088a015c1bb000a316c0b78019002a325c0008049033603ec19d828505a9006600a8c97000200641df8ca28033005464b80091646082c0258c9f061604946a38bd6802b2e440588001002a0e741cf83ad19322c8c651820100d2081c63c8013192608bc59e82530bde3294318823f04d900565c883650816005400c81a9164600d40028c5b002e36cc36d85e10bd612cc5ad4019802a2c8c6498b9101be17b433c86ab167a10641158c79194a095c648401597220054009803f18f2328c01a8019040e324c59e85ed0be2198c33f8419194a094c0578c9880330ee464f865f1931005e1f683eb194a116c650401580120d947974005805a00145eb8123193d00161378b23000200f4034837301b6376c0bd810f17fa1122000c08b011e00142bb801918b600045c880bf1646048412f8bd7050a010c0f04001802a328400c8c5b0196327426d83eb00a202a403684170cee19d433d85eb0c22005c0ca8081000200cc01583f918f22c8c0fc8c9304c2021200bc02f17ae006462d8017011e051c0af402f8196327400a8ca10032316c26d83eb00a202a4018814f1b5a020200cc01917ae031c013cb23024a327a00cc017002a32840b68c4b02ca001400c81b3011e0244049836b172201b40638b230056033464980cb193a005465083eb00a202ac11e8239192a324417b82208033023c048809306d62e440638b23005603346498051015231e40c38b5c802f0054002857d094e001404780e9027a0a3400b8b91017e030412f4017800a005c074808f027a0bf4648807105f232544cb8015194205ac00c8b23018e316c0a78bd7007a06aa00cc0cb193a005465083eb00a200ac62f40178196327400a8ca10032009c62d8017172200540338ca0804f00140478027192a00bc0164027802a32840658c9d008e06541978c930192009a023c0151942032c64e84db07d601440548612802f032c64e801519420014054808f017e030c0608b231926316c02784db002e00bc64a8345065e08f40ca860f0cde13ac3e6402f81ca0b2c0854017818202fc7914015993e005c62d8015000a15ec2bb808f023a001c6054017802a00142bd8577011e031c59180070615005600b80c718b6005464c846d005b327c08e8c0a802b005464b80bf172200d40658c9d08a60cac33386710bd6011a00bc453002a325c0658c9d1646005c64c802f01e1005e236830a802b032c64e801507da0fa413f8ca4802b327c00a8005002e2c8c093830b024a316c1658d8917ad005e00285770afa01440658c9d0192031c6498c5b09c6005c23b8351076e3c3c28785bb017a329200bc0050aee15f416580e508da3be200ac005012602440458c9505162e4400a8c5b018e0eec5918c93047a327c00b816302ce312c6058125179e2f5c1468df2802f2c8c015806d00a202a422b4015992a09bc5918041193e09bc59180c9192608f41458b9100da114c002805101963274047808b024604745eb8c0b08da35f464c83fb00aa0d240ba4005993e00145918015172203040938c5a802b00145918c9f002e032c64e808f005a325c18581250cbe2f5c64c846d002900b60458093002e02440568c5b077600145918c9f01963274047830b024a2f5c00a80db08de11b42358355036a00b464c40ad804e001664f801700a2032c64e80a9011e02fc0638b9118b6138c0568c97000a053c0a38bd7189609cc63e8c9b09220f9c0f18406800b02fc5c880cb193a02b464b80051932)))) (q (q (ReplayFast.packedGroup 6 0x1bc0388041129e2a9c5088a43038a099c1188aae808301c402080730baa28ec1338a3b04b202cc54c4073928e249c4a584f71b02016c49d85ab0b0a13ea020c935144a01044ff406584b20d7a020c07104ce1fec462403b80e201bc02e803b154e204c02088e3026612cc54c40418082276413b85871656169c07786c90c6e1a0c4268a79090e04143e183090b8212dc231842b0b6d01062ba85810b36276413b86851ae500ee01d802513c209dc4a781c51b46311431c8633048a1a8c6d08597155e010450883171d0e3a3c2df81790a8a311c10b8022807700ec39885d5103d00ee5a3854505ba166c2c68065129e28440e28da90c721a8c01d40658de217540df892700ca02d44a4407180de00244cd876300e2264c109802480e300244bb807104ce2432038c06f001226044cd80710b0e16142c1835f12ce26244ca86bd0a8a158435b86cd1cc901c601b800900de266c2d386d50cb6158c3cf83ed12ee1d7419b83310176057412484e11a6101be758805c80db132c62085c2809f3ac40274023828204fc007802280d70ac41a940539702021c0618342806f014c03b80371c161aa436686970b56206c774805a806f01dc01b832d001601bc039800900da20bc06c806b10321b2c32286870dfe024440380a91a0901b6259870e80a7014c36586a70d0e191403b8037065a002c2cd800900de01cc038883b00f60a3419085410a8a150c03685c50ad6027c408406d80a61b2c3538077006e0cb4005859b00e601c435884f30a8620ea029c0770b5601ac029807680d701dc2d5805b00d6124a029c48d104900de03b80370b4e01dc036808f00de01cc03885670b0e014c05580090ec22d1c4078545096e029c21040ab80121d22029c0770b061c242c285870ace01b4047806f00e601c402980ab0f1a1e2c3c087c5062e12dc5a1849d0a8a1a243ce40ab80a601dc2c18709011e09ac04780770ace01b4037807300e21eb43dd8b47101e151425b80a78d121272029c077006e014c2d58d4300b5027e25b849c80db027c047811500ee01b401280371a52200204fc009013e0364055409f80ee01b401280a70f6501b603b8037011e04e402d85aa806f023c365864500da00da03dc7670ed500de03b85a3107e00dc3df875700c501b6047806d00ee009436586a70c8a01bc038807b1d3e150438485450f2e1cdc17a8597169a1eca03dc077004a20ea036c0770d961a9c047807b1c1601b42ea8009084101b604786cb0c8a01b403d409188421d5c3dd406d80ee01bc0368071006e1c9c3ab871b13220b643c2879103a62e5462786b91c3901ee365864500121dac3ab809f0f6501de03b807b011f0024394875300e201b404880f5046a1f4203bc08f00ee002438d4077811e024403b806f00da062c07a81570c1a35740fb85b30e4502ae3468026811f02ac048806d00e2062c07a808f046a20fa055c00905e502463738090815312dc3db40a79caa014a048c0090dd5023e03680710faa3b2c2e7407b969e01de42b80090ef61d0c422806d00e2192a029c6470ead00562ea801480970014210401580f6014c2d586d50cb61b442eb804b001201dc43c80091daa0052029c07b001201dc23f848900ba360443e404b80f639940128b47001215142ea86cb084e1a9c2d1804b0da2175c2b084211d92014a03dc0090baa009a03bc5d5096601da034c319061900ae03d802680470a4c0dc8302803721340048ed7086a11241b98009003600843d8401b88820424148800f00421684004879b027604ac170851d0a4e006c1de8203005601a404882230dfe01740118b8d049a073a011c48b091e07ea00dc291001204ec08485a10f361104011801b001e008407f840503ce0b5c28e820f070e14bc108808e813b0c6c16e8e628127024c36e409b89420532049c4051baa14cc69b408f960a049c603408d80ce2e3c1ca8f0f086a0dba044c105070212140f28c2d0f6a2fa2042c2bd05e20ebc1d48ca881030ec4172407d870e1442031c0090095016e02d848f0166017202dc05b0912044c6b7805c80b7016c472806300121614241802717b6385c0778b2b0292169c6b986cb0ada09e43538701007d016e2d18d6f00b501ee321803e80ef00240134067886a3c92030c127023a2be202bcc6b161a047c60040559a6a213421a8ddb184a1072029cbbb0841014626184d118c203e423c404399961f22015c043005500c66788453056601dc03c807518ae33145d6803118720b1467a805117e2052c06a405199e2114c0188c3900f2331416382c501c601dc7828075175a0acc35d8cb5191e188c10d403180ea2eb403c8cc500ee315c00d8cf10566041c2fe8d9100622fc402882c319ea3c14121821b1b96323a028c07718ae041c3008d8300f233146e28cb480630acc03b8c57020e18046c185fd0bd6035c03d8d1500ea2eb403c8cc519e2052c01884d9026a345c78282c3196a0fc40d6834f069a143c68983b31a0d013e00482e8809700544d640478086054201cc59b031d009e01389a500723ac44c14039873a012c1168047133e009c4d2858f1a6a1b1c01c898b03820e04242820519a500e64d18047133e012c1168979004e2694755843500722672025c027134a0b9c0138d351349011e0138d791349009e4878027133e267421089a31c5e2ce41148dec804f) (q (ReplayFast.packedGroup 6 0x62c00f80f5129e071414f86350caa173c558400b8026007c07a800b09aa0d7c24780210046062c6158815168a16a420f8f1b1aea08f436586d304f609f430585d9025207340b381570c1204da011c00d14750086247800b09aa0d7c009801f01ea00340398d770d961b4c213860b0c6a10cc29585d901e6340c0e48021031624c2010ce4f025e04a4010832900bd00862f686070d56055c0b08136803f002c26a800f0012266c1af848f001a25dc2d486d50cb6004c0c5800d00120f02009c00b09aa003c474835f0012123c2d486cb10fe238c2198866801f007c0078013109a35e40104013801e0e740048d79002600862d980f5007a276453c80891545004e2c98cf90119003e004803d1325002e026800d097e002c259803b0822004c47484890b561b442eb8d2110cd002e0058009004e238401f8a99001e006c53b803d036e2a82007ca99004a00f4550400b80162a6401e800e801712cc005400f801a003c1fe400b801e003400f800b11d1007e01e88e2801f003c73a8013807a1562007c2eb007601cc36a865b0da2175c159800d097e01340ef8d211d4e173c7488e9307da1054124815d06262034032400d969e00040068e75103e04ca006c001169e2a9c4f080091336253c13b8719155d001e159800a8007170420485be8003000c000800f000e17fc5a381a70b360c6c267800105ba01a2000c0b30001001e00080b30006001c18d800e800f310c003817d098e1dbc03640078b2e16fc2ab80010a6e003419f81a3110e02743b78cb9071e001a006c5970b7e155c0628003001a0b7424b8025025a1562000c0030002009400f87a10b4e0fdc36486830d96004c004805d091e1bfc01088e311ae119421687de804318d40fb82ba8027000c00780018636203c0108023005a00040358b5680030c6c2ff801f0002168c02c801300620d6436c805307c90166000801f0bfe168c1ca803180ba0b746748ced074a3cf2016cb4704a20c6c2cd801f099d008e010800100ba000c04a806f035e122401840218636166c00f8133012e133a00fc021004604cc011802117ce36e4000801f07260272011c021018a000c01683170f8a31d42638022805b008402e8499000600940048db907ee161c22e805b0b4a1b2c02c86c88043000c00780010006203c18d876f1a8a0272000c05d00060cb401080c5005a0acc18d8b470a42338416e826b18a20004112848f028501b6001800e805b000c0128559004236e4016808b09f239c2016c0211b720094004805d00061174016806d091e369c2d581a30d961b245e580598c6a1a0c15d8cfb00b219143d3848f01ea226443588e311ee046c46b406d9b7203142cb84250836131c2404059936207dc45540218b4614ea007c0250ab1000e72a8b830006132402c80d90012084c01287a706da16a43658635005633ec38e400380b2203c01280d9086e129c09884a50796003c2a28003018a020c3ca805b0b4a1b2c3ac875503ba191435382f51d6614f2007c80f004a036402c86c30b861e9c02d83090b4a1d644ba81dc800710dc0368059063e03ac40784a71c3a04f4010800f00b212641ed800280db310c2e0855b0aea01b202cc0591d1e002404d402f88a600ba039c5ab00b616ac6c084b480e305741f680bb0626019630e806480df1ccc00a8826804704fc7038022806f00dc0ed4065806e17e202fc0370b9501562628246808b16240d240418b1e37246e684c30d7e18bc162803309d100f65a7803b007a002402080450dfe262424287630b1e19842628d350b5e25dc486826700aa102c278807d0322024c104834080ab00244bb890d04ce1bfc3b1858f0cc2131c3278d350b5e015475b8181061213c430180d104122bc202ac6ff00121d8c2c78661098e193c01d8989090a34d42d789770bea09a46bc82e103fe07d44b38065048101160048e72807b34d417382e100760e7401e8d7900a900f602282e10076017c2c781cb00820e746bc81ed007a01bc03889d7005e2a6a038c39d0822064c038838113b6041461981eb180901c668581eb18d901be53b84b311a5017e242848b14ed01161708045008200ec2c7839d0b5e1bfc3eb8d79040a07b402f803c80cb00dc01d837d0702276c0828c09181e30cc70c81e9030a301201eca2d136600f451e405f873a017c1d88efb024e3ae202fc05f04ce24ec48c802f1291017e02f8cd315e20e9c2fa404585c2163c71582e70082163c01d839d0d8e35e40fa820500aa072c0f6804514f6272c5168277188a07240e1806500de0f8457d80810a260e843a2406f823a04646b286390c6a1a4c32a8c6706660d9415b808480cb00dc6778b0116be2ca459f80fd02020dfc1bd81d9028901162428b0116be04141c089da808334d41708041153e00ec2458d35073a277c6bc8aa900aa00bc53f40418d8e34d401d86ff14fe1214170853513be00bc554403b807601045588eb1034101060048999129a1754552403b807601040378a4300e22a9c4a7804511d1010601d804100e201cc2ea80770a8a019451d40779dce002a032c26700ca1e7a039c94700760104012893500e6169c368869f0e62166c146832103a2124c39a8b870a8a01dc31682d70e9a04347098d59059101de0ea81e709da2522039c5870b0a160c48c893b12920a34190821d03ce2dd46288e3c8083) (ReplayFast.packedGroup 5 0x1b442eb8001000a005c005829d096221ac3b288f8802f004c02e801701b2009a00bc001000a12cc45c886b001e23e200ac4370015003615980730da21b542eb865b1d4e34842e78e91049201c2002c001000a00a400a40058052003400b803f00e612bc00584370d96109c002892a801b00942cd80730d96109c004800d0056002c21b801300ba122400f80ef003a012a00fc4371706382476d8a0506ca0fec00f8506805712bc006c00d005301cc3658017005600a40e280d90dfe002c25882bf10ca21bc13c8585085a2f22014c009004a01cc2d180d9001612c442d859b005100ae00480730d9618d42138bbb0a1215b414c8420801b0054434800d002e009e03986cb0c6a002472a802a802f009c00a81d7004e00540ef80730d96109c00b40278b460094039800901b21bfc2cd8321001634142df84b70a8a12c4014800b09622194243802680530024365843300c608cc43c402780e6002c25886d50cb61b2434186d10bae2194430887110b6161421680ed1aa6157c2b086f10026118413181c9038601741f48379006d008e06c800c80430b8c06c839a803f13cc35840198042006475886bf09861b1c69a858f008213a401980350429006601d86c700a21b1c0278b4f084a071c211805d00761b1c69a858f008616cc6bc81cb03ea00f400c87250e7a008c39740198076108c02e8085084a00b40188b4f01b2002c2c7800903d214b426381f3056a011c63e801900520f6401381ef00ae0e8400f402791da009c0268061023a049c141404d8eee08ec67781f1064601fc2f4842f079a3422016c58f00f200b201ec03b008600c42c7803d009a01d4016c02d0a590146017804f9d6214d40f6404d809a013c028822919060ea46424051997e0ea40f8404f809a0ebc1d181f104523222026c04f009a08a459a83a11661013e58c8229165d00f6021803d009e2c641178ad2809f01341178ad907422b52026cb1b07422c7a01ec03d075e0e8c07b8c88807b35441d48c83045e2e9201dc6c7041234d2018c6cf1a6900be4d083c300b900b62638054803f083400f81ee804334d41708020804f056c0ac8ae6804300845a78d35009e00246bc84bd02e2066c06780510d8e07fc104805d043e1c4c634836b040a036400580270962174c0168485005e0d04187822f10b900b646b88931cf62192013c4b110fa21d44428023890a00ba010c3df09e1007e08f8b0e80273ac400980b3037a009400f40139ade004c2ca818c802702cc0098015003f35bc2ac4013816635bc0ef4007804a001c0c180070eb1003e2448cba800f0004003400d8962002e01d800f00162a9c009800d1486))) (q (ReplayFast.packedGroup 4 0x1c0014001800e097400040299af20002013c5b3000100962d680008047163c000401980320002010c6c70001007e003819e803b34d4000401b8016005e778835a801f14e400040038d8a000c0528672801b14d40004005802a1d440024003800619ca005c001109a164c00d801300ce376c6bc84bc800f2d3c00040058956002a000c001000e003400b80050012003c13c871900390036011801e800f002400f8023000a0034003801f001e000427b80d90016008479981e70071003637f801e800f00a400f80070012036437f800b0962007400b800d001e1624216827902ee0002003c01f0dfe0004009805d0052007c00480d9001612c400e800d001e10b40e2804505f6151413b8ee7000d007e0008025003e0014004802709ee071428486a10c76395414f402b9ad6002a010c00d000e1b5c00e400180020082014c0010489009e0008e56804b000404c401f800239d200ec00110e5005e00088ae801f0004445400d8002237a003c001114100160008005157a00040118904800b39e4000c0070002001400b82eb001e22e4381886b001a23e2007c001000a12c4005801d001e12cc06c8a44801f001400784b301b22ad200ec4b10016001425980d912a1003e003801300ba005c1758005001e003406c8820802f001c03986d50cb6) (q (ReplayFast.packedGroup 2 0xc006801d0009002e0048003001a007400a80058ca21bda001c0190016009c3eb8007003e07ca000c0290042004c01380190046002c00080171e8238740018004802f004c00080070016005c0048023005e0ddc37b4001804e0064011800b0056000c05080a30ab6000200ec0250039001e104801c8007) (ReplayFast.packedGroup 1 0x21001e003400d80070012000c00c800b000203746688aed00923d0401740018002000c0048011000a15f412a40058012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21036 : (runProg 6 (evenMask 217) (s21036,get4 s21036 0) p21036).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h52 h64 h78 h84 h102 h106 h108 h118 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u63 := (R u127 Z3211 127)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s21036 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4599 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1012 84),Z5525,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u71 Z2018 71),Z7194,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3428⟩,⟨⟨(R Z269 u38 38),(R Z4945 u78 78),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u57 Z1250 57),(R Z5796 u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u12 Z2249 12),(R Z7520 u52 52),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3706⟩,⟨⟨(R u12 Z499 12),(R Z5049 u78 78),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6760 u108 108),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7808 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4094 u78 78)⟩,⟨⟨Z758,Z5355,Z758,Z758⟩,⟨Z1773,Z6917,Z1773,Z1773⟩,Z3018,Z4315⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4649 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1070 u86 86),(R Z5584 u120 120),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2061,(R Z7261 u108 108),Z2061,Z2061⟩,Z3519⟩,⟨⟨(R u71 Z330 71),(R Z4964 u78 78),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1316,Z5821,Z1316,Z1316⟩,⟨Z2334,(R Z7594 u28 28),Z2334,Z2334⟩,Z3783⟩,⟨⟨(R u12 Z557 12),(R (R Z5218 u86 86) u117 117),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u127 Z1592 127),(R Z6804 u52 52),(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2646,(R Z4194 u86 86)⟩,⟨⟨(R Z808 u78 78),(R Z5399 u117 117),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1820,(R Z6996 u28 28),Z1820,Z1820⟩,(R u121 Z3060 121),(R Z4358 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4684 u114 114) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),(R Z5629 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2125 121),Z7295,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3579⟩,⟨⟨(R u71 Z362 71),(R Z4989 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1366 u28 28),(R (R Z5854 u114 114) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u127 Z2430 127),(R Z7663 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3835⟩,⟨⟨(R Z649 u78 78),(R (R Z5281 u86 86) u117 117),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6837 u52 52),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R (R Z2743 u54 54) u61 61),(R Z4246 u86 86)⟩,⟨⟨Z871,Z5445,Z871,Z871⟩,⟨(R Z1865 u108 108),(R Z7049 u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z4412 u120 120)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4924 u78 78) u86 86),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1184,(R Z5681 u114 114),Z1184,Z1184⟩,⟨Z2210,(R Z7430 u108 108),Z2210,Z2210⟩,Z3633⟩,⟨⟨(R u65 Z422 65),(R Z5029 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1429 84),(R Z6738 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u46 Z2469 46),(R (R Z7744 u28 28) u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3939⟩,⟨⟨(R u7 Z716 7),Z5313,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z6866,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4283⟩,⟨⟨Z943,Z5486,Z943,Z943⟩,⟨(R u118 (R u102 Z1966 102) 118),(R Z7114 u108 108),(R u118 (R u102 Z1966 102) 118),(R u118 (R u102 Z1966 102) 118)⟩,Z3352,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4610 u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1016 84),(R Z5556 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2023 71),(R Z7211 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3447⟩,⟨⟨(R u7 Z317 7),(R (R Z4949 u78 78) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1270 121),Z5800,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2259,(R Z7548 u108 108),Z2259,Z2259⟩,Z3737⟩,⟨⟨Z535,(R Z5193 u86 86),Z535,Z535⟩,⟨Z1553,Z6779,Z1553,Z1553⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7819 u108 108),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,(R Z4103 u78 78)⟩,⟨⟨(R u12 Z769 12),Z5382,(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1791,Z6934,Z1791,Z1791⟩,(R u57 Z3032 57),Z4334⟩⟩,⟨⟨⟨Z35,Z4654,Z35,Z35⟩,⟨Z1077,(R Z5592 u114 114),Z1077,Z1077⟩,⟨(R Z2081 u120 120),(R Z7270 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3530⟩,⟨⟨Z334,(R Z4972 u78 78),Z334,Z334⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5829 u120 120),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7605,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3805⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5228 u86 86),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u127 Z1598 127),(R Z6814 u108 108),(R u127 Z1598 127),(R u127 Z1598 127)⟩,Z2661,(R Z4203 u86 86)⟩,⟨⟨(R u1 Z817 1),(R (R Z5412 u117 117) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1827,(R Z7018 u108 108),Z1827,Z1827⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),Z4386⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4696 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),(R Z5635 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z7320,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3594⟩,⟨⟨(R u71 Z366 71),(R (R Z4996 u78 78) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1377,(R Z5864 u117 117),Z1377,Z1377⟩,⟨(R u127 Z2439 127),(R (R Z7693 u28 28) u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3858⟩,⟨⟨(R u46 Z656 46),(R Z5287 u86 86),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1659,(R (R Z6844 u28 28) u108 108),Z1659,Z1659⟩,Z2828,Z4255⟩,⟨⟨Z884,Z5452,Z884,Z884⟩,⟨(R Z1870 u108 108),Z7057,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3319,Z4438⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4930 u78 78) u86 86),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1202,Z5685,Z1202,Z1202⟩,⟨Z2226,Z7461,Z2226,Z2226⟩,Z3645⟩,⟨⟨(R u65 Z430 65),(R Z5034 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1443 u76 76),Z6745,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R Z7752 u28 28) u52 52),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,(R (R Z4056 u78 78) u86 86)⟩,⟨⟨(R u7 Z723 7),Z5320,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1728,(R Z6876 u52 52),Z1728,Z1728⟩,(R u57 Z2941 57),(R Z4290 u114 114)⟩,⟨⟨Z969,(R Z5491 u120 120),Z969,Z969⟩,⟨(R u7 Z1984 7),(R Z7154 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3372,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4627 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1020 84),Z5564,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2047,(R Z7234 u108 108),Z2047,Z2047⟩,Z3472⟩,⟨⟨(R u71 Z321 71),(R Z4954 u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1277 121),(R Z5807 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R Z7568 u28 28),Z2295,Z2295⟩,Z3756⟩,⟨⟨(R Z544 u76 76),(R (R Z5202 u86 86) u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1574,(R Z6789 u108 108),Z1574,Z1574⟩,⟨Z2629,(R Z7827 u108 108),Z2629,Z2629⟩,(R (R Z4108 u78 78) u117 117)⟩,⟨⟨(R u12 Z775 12),Z5390,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1805,(R Z6961 u28 28),Z1805,Z1805⟩,(R u121 Z3046 121),Z4342⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4662 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5620,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2099 57),(R Z7279 u108 108),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3550⟩,⟨⟨(R u7 Z338 7),(R Z4979 u78 78),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5835 u120 120),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7623 u108 108),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3823⟩,⟨⟨Z599,(R Z5239 u86 86),Z599,Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6822,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2665,(R Z4224 u86 86)⟩,⟨⟨(R u65 Z843 65),(R Z5425 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1836,Z7038,Z1836,Z1836⟩,(R (R Z3119 u122 122) u128 128),Z4394⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4703,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5640 u114 114) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z7334,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3613⟩,⟨⟨(R u71 Z370 71),(R Z5000 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1389,Z6719,Z1389,Z1389⟩,⟨(R u127 Z2446 127),Z7713,(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3862⟩,⟨⟨(R u46 Z665 46),(R (R Z5292 u86 86) u114 114),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1689 65),Z6856,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2837,Z4262⟩,⟨⟨(R u84 Z904 84),Z5476,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u102 Z1899 102),(R Z7080 u52 52),(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z3327,(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4934 u78 78) u86 86) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1225 84),Z5691,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2236 u108 108),(R Z7475 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3663⟩,⟨⟨(R u12 Z443 12),(R (R Z5039 u78 78) u120 120),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6750,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z7764 u28 28) u52 52) u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,(R Z4068 u78 78)⟩,⟨⟨(R u71 Z739 71),Z5332,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z6881 u52 52),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4299 u117 117)⟩,⟨⟨(R u84 Z1000 84),(R Z5499 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u7 Z1992 7),(R (R Z7168 u52 52) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3380,(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4635 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,Z5570,Z1032,Z1032⟩,⟨(R Z2053 u38 38),(R Z7250 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3498⟩,⟨⟨(R u71 Z326 71),(R (R Z4960 u78 78) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5817 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2304 46),(R Z7590 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3775⟩,⟨⟨(R u12 Z550 12),(R Z5214 u86 86),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1584,Z6798,Z1584,Z1584⟩,⟨(R Z2637 u52 52),(R (R Z7849 u52 52) u108 108),(R Z2637 u52 52),(R Z2637 u52 52)⟩,(R Z4116 u78 78)⟩,⟨⟨Z804,(R Z5394 u120 120),Z804,Z804⟩,⟨Z1816,(R Z6980 u52 52),Z1816,Z1816⟩,(R u127 (R u121 Z3056 121) 127),Z4350⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4675 u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),Z5625,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7288 u52 52) u108 108),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3568⟩,⟨⟨(R u7 Z342 7),(R (R Z4985 u78 78) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1362 u28 28),Z5845,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2402,(R Z7641 u52 52),Z2402,Z2402⟩,Z3829⟩,⟨⟨Z641,(R Z5256 u86 86),Z641,Z641⟩,⟨Z1638,Z6831,Z1638,Z1638⟩,(R u84 Z2712 84),(R Z4234 u86 86)⟩,⟨⟨(R u65 Z854 65),Z5438,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1854,(R Z7043 u28 28),Z1854,Z1854⟩,(R u127 Z3256 127),(R Z4406 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4722 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1172 71),Z5672,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z7407 u108 108),Z2198,Z2198⟩,Z3617⟩,⟨⟨(R u1 Z405 1),(R Z5024 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1421,(R Z6727 u108 108),Z1421,Z1421⟩,⟨Z2461,(R Z7725 u52 52),Z2461,Z2461⟩,Z3868⟩,⟨⟨(R u7 Z707 7),(R (R Z5298 u86 86) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z6861 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u127 Z2869 127),Z4278⟩,⟨⟨Z935,(R Z5482 u114 114),Z935,Z935⟩,⟨(R u118 (R u102 Z1953 102) 118),(R Z7103 u108 108),(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,Z3337,(R Z4457 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4939 u78 78),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5790 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2240 u108 108),(R Z7491 u28 28),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3691⟩,⟨⟨(R u106 Z486 106),(R (R (R Z5044 u78 78) u114 114) u120 120),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨Z1485,Z6756,Z1485,Z1485⟩,⟨(R u57 Z2515 57),(R Z7799 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z4086 u78 78)⟩,⟨⟨(R u71 Z746 71),Z5345,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1767,Z6892,Z1767,Z1767⟩,(R u121 Z2961 121),Z4306⟩,⟨⟨(R u84 Z1008 84),(R Z5506 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2010 71),(R Z7186 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3388,Z4590⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4602,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1013 84),Z5530,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2019 71),Z7195,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3437⟩,⟨⟨(R Z270 u38 38),(R (R Z4946 u78 78) u114 114),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u57 Z1251 57),Z5797,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2250,Z7539,Z2250,Z2250⟩,Z3716⟩,⟨⟨(R u12 Z500 12),(R (R (R Z5051 u78 78) u117 117) u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6761,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2548 121),(R Z7810 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4097 u78 78) u114 114)⟩,⟨⟨(R u12 Z759 12),Z5356,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1782,Z6918,Z1782,Z1782⟩,(R u57 Z3020 57),Z4316⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4650 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1072 u86 86) u117 117),Z5589,(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨(R u102 Z2067 102),(R Z7263 u52 52),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3521⟩,⟨⟨(R u71 Z331 71),(R Z4966 u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1317,(R Z5823 u114 114),Z1317,Z1317⟩,⟨Z2336,(R (R Z7595 u28 28) u52 52),Z2336,Z2336⟩,Z3784⟩,⟨⟨(R u12 Z559 12),(R (R Z5219 u86 86) u120 120),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u127 Z1594 127),(R Z6808 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2647,(R Z4195 u86 86)⟩,⟨⟨(R Z809 u76 76),(R Z5400 u120 120),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1822,(R (R Z6997 u28 28) u108 108),Z1822,Z1822⟩,Z3071,(R Z4360 u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4686 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),Z5630,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z7296,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3589⟩,⟨⟨(R u71 Z363 71),(R Z4993 u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R Z5855 u114 114),Z1372,Z1372⟩,⟨(R u127 Z2433 127),(R Z7669 u108 108),(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3840⟩,⟨⟨Z651,(R (R Z5282 u86 86) u120 120),Z651,Z651⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6840 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R Z2744 u54 54) u61 61),(R Z4247 u86 86)⟩,⟨⟨Z873,Z5446,Z873,Z873⟩,⟨(R Z1866 u108 108),(R Z7051 u52 52),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128),Z4416⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4925 u78 78) u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1191,Z5682,Z1191,Z1191⟩,⟨Z2212,(R Z7440 u108 108),Z2212,Z2212⟩,Z3635⟩,⟨⟨(R u65 Z424 65),(R (R Z5030 u78 78) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1431 84),Z6741,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2472,(R Z7749 u28 28),Z2472,Z2472⟩,(R Z3963 u120 120)⟩,⟨⟨(R u7 Z719 7),Z5314,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,(R Z6867 u52 52),Z1706,Z1706⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4284⟩,⟨⟨(R u84 Z947 84),(R Z5488 u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u118 (R u102 Z1969 102) 118),Z7119,(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,Z3353,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4614,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1017 84),Z5559,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2030,(R Z7217 u28 28),Z2030,Z2030⟩,Z3452⟩,⟨⟨(R u71 Z318 71),(R Z4950 u78 78),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1271 121),(R Z5802 u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u12 Z2260 12),(R Z7557 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3738⟩,⟨⟨(R Z540 u76 76),(R Z5195 u86 86),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1554,(R Z6783 u28 28),Z1554,Z1554⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7823 u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4104 u78 78)⟩,⟨⟨(R u12 Z770 12),Z5383,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1794,(R Z6942 u108 108),Z1794,Z1794⟩,(R u57 Z3033 57),Z4335⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4655,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z5595 u120 120),Z1079,Z1079⟩,⟨Z2083,Z7273,Z2083,Z2083⟩,Z3531⟩,⟨⟨(R u7 Z335 7),(R (R Z4973 u78 78) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5830,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7608 u108 108),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3806⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5231 u86 86) u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1600,Z6815,Z1600,Z1600⟩,Z2662,(R Z4206 u86 86)⟩,⟨⟨(R u1 Z819 1),(R Z5413 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1829,(R Z7027 u108 108),Z1829,Z1829⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z4388⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4698 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),Z5636,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z7322 u28 28),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3596⟩,⟨⟨(R u71 Z367 71),(R Z4997 u78 78),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1379,(R Z5866 u120 120),Z1379,Z1379⟩,⟨(R u127 Z2441 127),Z7705,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3859⟩,⟨⟨Z657,(R (R Z5288 u86 86) u117 117),Z657,Z657⟩,⟨(R u1 Z1663 1),(R Z6845 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2829,Z4256⟩,⟨⟨(R Z885 u20 20),Z5473,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1871,Z7070,Z1871,Z1871⟩,Z3321,Z4442⟩⟩,⟨⟨⟨Z194,(R (R (R Z4931 u78 78) u86 86) u114 114),Z194,Z194⟩,⟨(R Z1203 u20 20),(R Z5687 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2228,(R Z7464 u108 108),Z2228,Z2228⟩,Z3649⟩,⟨⟨(R u65 Z431 65),(R (R Z5036 u78 78) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z6746 u52 52),Z1447,Z1447⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R Z7759 u28 28) u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,(R Z4059 u78 78)⟩,⟨⟨(R u7 Z725 7),(R Z5321 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6878 u108 108),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R u57 Z2945 57),(R Z4291 u114 114)⟩,⟨⟨(R u84 Z997 84),(R Z5494 u114 114),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1986 7),(R Z7156 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3373,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4628 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1021 84),(R Z5566 u114 114),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2048,(R Z7244 u108 108),Z2048,Z2048⟩,Z3475⟩,⟨⟨(R u71 Z322 71),(R Z4957 u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),(R Z5808 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 Z2297 46),(R Z7578 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3757⟩,⟨⟨Z545,(R Z5209 u86 86),Z545,Z545⟩,⟨(R Z1579 u63 63),Z6790,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2632,(R (R Z7828 u52 52) u108 108),Z2632,Z2632⟩,(R (R Z4110 u78 78) u120 120)⟩,⟨⟨(R u12 Z777 12),(R Z5391 u114 114),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1813,Z6971,Z1813,Z1813⟩,(R u121 Z3047 121),Z4344⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4664 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5621 u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z2105 u42 42),(R Z7283 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3563⟩,⟨⟨(R u7 Z339 7),(R Z4982 u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1341,(R (R Z5839 u114 114) u117 117),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7627 u108 108),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3824⟩,⟨⟨Z609,(R (R Z5244 u86 86) u120 120),Z609,Z609⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6824,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2700,(R Z4228 u86 86)⟩,⟨⟨(R u65 Z845 65),Z5435,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1845,Z7039,Z1845,Z1845⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z4399 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4710 u117 117) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5641 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2189,(R (R Z7358 u28 28) u108 108),Z2189,Z2189⟩,Z3614⟩,⟨⟨Z387,(R Z5021 u78 78),Z387,Z387⟩,⟨Z1391,Z6723,Z1391,Z1391⟩,⟨Z2449,(R Z7714 u108 108),Z2449,Z2449⟩,Z3863⟩,⟨⟨(R u46 Z667 46),(R (R Z5294 u86 86) u117 117),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u65 Z1692 65),Z6858,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2838,Z4263⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R Z5477 u117 117),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨(R u102 Z1902 102),Z7083,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z3328,Z4450⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4935 u78 78) u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1232 u86 86) u120 120),(R Z5703 u117 117),(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,⟨(R Z2237 u108 108),(R Z7479 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3670⟩,⟨⟨Z446,(R Z5040 u78 78),Z446,Z446⟩,⟨(R (R Z1471 u30 30) u61 61),Z6751,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2507,(R (R Z7765 u28 28) u108 108),Z2507,Z2507⟩,(R Z4071 u78 78)⟩,⟨⟨(R u71 Z740 71),Z5333,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z6884,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u121 Z2955 121),(R Z4300 u117 117)⟩,⟨⟨(R u84 Z1001 84),(R Z5500 u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1993 7),Z7176,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3382,(R Z4502 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4636 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z5574 u114 114) u120 120),Z1044,Z1044⟩,⟨(R Z2054 u38 38),(R (R Z7253 u28 28) u108 108),(R Z2054 u38 38),(R Z2054 u38 38)⟩,Z3500⟩,⟨⟨(R u71 Z327 71),(R Z4961 u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5818,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z7591 u28 28),Z2310,Z2310⟩,Z3776⟩,⟨⟨(R u12 Z551 12),(R Z5215 u86 86),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u127 Z1586 127),Z6799,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2640,(R (R Z7851 u52 52) u108 108),Z2640,Z2640⟩,(R Z4191 u86 86)⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z5395,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1817,(R Z6982 u28 28),Z1817,Z1817⟩,(R u127 (R u121 Z3057 121) 127),(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4679 u114 114) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R Z5626 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7289 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3570⟩,⟨⟨(R u7 Z343 7),(R Z4986 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1363 u28 28),(R (R Z5847 u117 117) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2425 u63 63),(R Z7646 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3830⟩,⟨⟨Z644,(R Z5277 u86 86),Z644,Z644⟩,⟨Z1640,Z6832,Z1640,Z1640⟩,(R (R Z2713 u114 114) u120 120),(R Z4235 u86 86)⟩,⟨⟨(R u65 Z856 65),(R Z5439 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1856,Z7044,Z1856,Z1856⟩,(R u127 Z3257 127),(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4921 u78 78) u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1174 71),Z5673,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2204,(R Z7413 u28 28),Z2204,Z2204⟩,Z3619⟩,⟨⟨(R u65 Z415 65),(R (R Z5025 u78 78) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1422 84),Z6731,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2463,(R (R Z7728 u52 52) u108 108),Z2463,Z2463⟩,Z3875⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5299 u86 86) u114 114) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),Z6863,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2874 u117 117) u120 120),Z4279⟩,⟨⟨(R Z938 u20 20),Z5483,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z7107,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,Z3339,(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4940 u78 78),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1244 57),Z5791,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2241,(R Z7508 u108 108),Z2241,Z2241⟩,Z3692⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z5045 u78 78) u114 114),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨Z1487,Z6757,Z1487,Z1487⟩,⟨(R u57 Z2516 57),Z7800,(R u57 Z2516 57),(R u57 Z2516 57)⟩,(R Z4088 u78 78)⟩,⟨⟨(R u71 Z748 71),(R Z5346 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,Z6901,Z1768,Z1768⟩,(R u121 Z2962 121),Z4307⟩,⟨⟨(R u84 Z1009 84),Z5513,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u71 Z2012 71),Z7188,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3390,Z4592⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4606 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1014 84),Z5551,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2021 71),(R Z7198 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3443⟩,⟨⟨(R Z271 u38 38),(R Z4947 u78 78),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u121 Z1265 121),(R Z5798 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u12 Z2251 12),(R Z7542 u108 108),(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3722⟩,⟨⟨(R u12 Z503 12),(R (R Z5052 u78 78) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6762 u52 52),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z7812 u108 108),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,(R (R Z4099 u78 78) u114 114)⟩,⟨⟨(R u12 Z764 12),(R Z5359 u117 117),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1787,Z6920,Z1787,Z1787⟩,(R u57 Z3021 57),Z4318⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4651 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1073 u86 86) u117 117),Z5590,(R (R Z1073 u86 86) u117 117),(R (R Z1073 u86 86) u117 117)⟩,⟨(R u102 Z2071 102),Z7265,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3524⟩,⟨⟨(R u71 Z332 71),(R Z4967 u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1322,(R (R Z5825 u114 114) u120 120),Z1322,Z1322⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7596 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3789⟩,⟨⟨(R u12 Z561 12),(R Z5223 u86 86),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u127 Z1595 127),Z6810,(R u127 Z1595 127),(R u127 Z1595 127)⟩,Z2651,(R Z4196 u86 86)⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z5401,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1823,Z7009,Z1823,Z1823⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),Z4362⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4687 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),(R Z5632 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z7308,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3591⟩,⟨⟨(R u71 Z364 71),(R Z4994 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,(R (R (R Z5857 u114 114) u117 117) u120 120),Z1373,Z1373⟩,⟨(R u127 Z2435 127),(R (R Z7683 u52 52) u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3841⟩,⟨⟨Z653,(R Z5285 u86 86),Z653,Z653⟩,⟨(R Z1657 u128 128),(R Z6841 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2825,(R Z4248 u86 86)⟩,⟨⟨Z882,Z5447,Z882,Z882⟩,⟨(R Z1868 u108 108),Z7054,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u127 (R Z3263 u125 125) 127),Z4422⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4928 u78 78) u86 86),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1196,(R Z5683 u117 117),Z1196,Z1196⟩,⟨Z2213,(R (R Z7449 u28 28) u108 108),Z2213,Z2213⟩,Z3642⟩,⟨⟨(R u65 Z427 65),(R (R Z5032 u78 78) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1435 84),Z6743,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2479 u64 64),(R (R Z7750 u28 28) u108 108),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3967⟩,⟨⟨(R u7 Z720 7),Z5318,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z6870 u108 108),Z1712,Z1712⟩,(R u57 Z2939 57),Z4286⟩,⟨⟨(R u84 Z948 84),Z5489,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z7126 u52 52),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,Z3357,Z4484⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4621,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1018 84),Z5561,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2035,Z7220,Z2035,Z2035⟩,Z3454⟩,⟨⟨(R u71 Z319 71),(R Z4952 u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1274 121),(R (R Z5804 u114 114) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u12 Z2261 12),(R Z7559 u52 52),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3739⟩,⟨⟨(R Z541 u76 76),(R Z5200 u86 86),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1558,Z6785,Z1558,Z1558⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7824,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z4105 u78 78) u117 117)⟩,⟨⟨(R u12 Z771 12),(R Z5384 u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1797,(R Z6955 u108 108),Z1797,Z1797⟩,(R u57 Z3034 57),Z4339⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4658 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,Z5617,Z1082,Z1082⟩,⟨(R u57 Z2095 57),(R Z7274 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3534⟩,⟨⟨(R u7 Z336 7),(R (R Z4976 u78 78) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1338 u122 122),(R (R Z5832 u117 117) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2347 u125 125),Z7613,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3808⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5232 u86 86) u120 120),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1606,(R Z6816 u52 52),Z1606,Z1606⟩,Z2663,(R Z4218 u86 86)⟩,⟨⟨(R u1 Z823 1),(R Z5415 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1831,(R (R Z7032 u52 52) u108 108),Z1831,Z1831⟩,Z3106,Z4391⟩⟩,⟨⟨⟨Z88,(R Z4699 u120 120),Z88,Z88⟩,⟨(R u71 Z1161 71),(R Z5638 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z7332,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3609⟩,⟨⟨(R u71 Z368 71),(R (R Z4998 u78 78) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,Z6716,Z1384,Z1384⟩,⟨(R u127 Z2443 127),(R Z7708 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3860⟩,⟨⟨(R u46 Z659 46),(R (R Z5289 u86 86) u120 120),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u1 Z1666 1),(R Z6852 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2831,Z4259⟩,⟨⟨(R Z887 u20 20),Z5474,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R Z7072 u28 28),Z1885,Z1885⟩,Z3325,Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4932 u78 78) u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5689 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2233,(R Z7470 u108 108),Z2233,Z2233⟩,Z3651⟩,⟨⟨Z436,(R Z5037 u78 78),Z436,Z436⟩,⟨Z1461,Z6748,Z1461,Z1461⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z7761 u28 28) u52 52),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,(R Z4062 u78 78)⟩,⟨⟨(R u71 Z733 71),(R Z5323 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1739 102),(R (R Z6879 u52 52) u108 108),(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u57 Z2946 57),Z4294⟩,⟨⟨(R u84 Z998 84),(R (R Z5495 u114 114) u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1987 7),(R Z7163 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3375,(R Z4490 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4631,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1022 84),Z5567,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z2049,(R Z7246 u52 52),Z2049,Z2049⟩,Z3489⟩,⟨⟨(R u71 Z324 71),(R Z4958 u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R (R Z5811 u117 117) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u46 Z2299 46),(R Z7588 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3762⟩,⟨⟨(R u12 Z547 12),(R Z5210 u86 86),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1580,(R Z6791 u52 52),Z1580,Z1580⟩,⟨(R Z2634 u52 52),(R (R Z7838 u52 52) u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R Z4112 u78 78) u120 120)⟩,⟨⟨Z782,Z5392,Z782,Z782⟩,⟨Z1814,(R Z6972 u28 28),Z1814,Z1814⟩,(R u121 Z3048 121),(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4666,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5622 u120 120),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7285 u52 52),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3564⟩,⟨⟨(R u7 Z340 7),(R Z4983 u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1355,(R (R Z5840 u114 114) u120 120),Z1355,Z1355⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R (R Z7628 u52 52) u108 108),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,Z3827⟩,⟨⟨Z620,(R Z5250 u86 86),Z620,Z620⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z6825 u108 108),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u84 Z2701 84),(R (R Z4230 u86 86) u114 114)⟩,⟨⟨(R u65 Z847 65),Z5436,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1847,Z7040,Z1847,Z1847⟩,(R (R Z3121 u108 108) u122 122),Z4402⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4712 u117 117) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5643 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R Z7381 u52 52),Z2194,Z2194⟩,Z3615⟩,⟨⟨(R u1 Z392 1),(R Z5022 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,Z6724,Z1392,Z1392⟩,⟨Z2454,(R Z7716 u52 52),Z2454,Z2454⟩,Z3864⟩,⟨⟨(R u46 Z670 46),(R (R Z5295 u86 86) u120 120),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1694 65),(R Z6859 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2850 u63 63),Z4266⟩,⟨⟨Z917,(R Z5478 u120 120),Z917,Z917⟩,⟨(R Z1923 u117 117),Z7095,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3333,Z4451⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4937 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1235,(R Z5705 u120 120),Z1235,Z1235⟩,⟨(R Z2238 u108 108),(R Z7483 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3689⟩,⟨⟨(R u12 Z452 12),(R (R Z5042 u78 78) u114 114),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6753,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R (R Z7792 u52 52) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4074 u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z5336 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1753 106),Z6885,(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u121 Z2956 121),(R Z4302 u120 120)⟩,⟨⟨(R u84 Z1005 84),(R (R Z5503 u117 117) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1995 7),Z7181,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3384,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5575 u114 114),Z1046,Z1046⟩,⟨Z2055,(R Z7254 u28 28),Z2055,Z2055⟩,Z3501⟩,⟨⟨(R u71 Z328 71),(R (R Z4962 u78 78) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5819 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2321 u61 61),(R Z7592 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3778⟩,⟨⟨(R u12 Z553 12),(R (R Z5216 u86 86) u114 114),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u127 Z1588 127),Z6801,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2642,(R Z4192 u86 86)⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5397 u114 114),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1818,(R Z6988 u108 108),Z1818,Z1818⟩,(R u121 Z3058 121),(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4682 u114 114) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),Z5627,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),(R Z7290 u52 52),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3572⟩,⟨⟨(R u7 Z344 7),(R (R Z4987 u78 78) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1364 u28 28),(R Z5848 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2428,(R (R Z7648 u28 28) u108 108),Z2428,Z2428⟩,Z3832⟩,⟨⟨(R Z646 u78 78),(R (R Z5279 u86 86) u114 114),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1649,Z6834,Z1649,Z1649⟩,(R (R Z2740 u54 54) u61 61),(R Z4236 u86 86)⟩,⟨⟨Z859,(R Z5440 u120 120),Z859,Z859⟩,⟨Z1857,Z7046,Z1857,Z1857⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z4410 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4922 u78 78) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1175 71),Z5678,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z7419 u108 108),Z2207,Z2207⟩,Z3620⟩,⟨⟨(R u65 Z418 65),(R (R Z5026 u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1425 84),Z6733,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u46 Z2465 46),(R (R Z7737 u28 28) u108 108),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3881⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5300 u86 86) u114 114) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),Z6864,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2888,Z4281⟩,⟨⟨(R Z940 u20 20),(R Z5484 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1957 102),(R Z7108 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3341,Z4462⟩⟩,⟨⟨⟨Z247,(R Z4943 u78 78),Z247,Z247⟩,⟨(R u57 Z1245 57),(R Z5792 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2247,(R Z7510 u52 52),Z2247,Z2247⟩,Z3694⟩,⟨⟨(R u12 Z496 12),(R (R Z5047 u78 78) u117 117),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1490,Z6758,Z1490,Z1490⟩,⟨(R u57 Z2518 57),(R Z7801 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4090 u78 78)⟩,⟨⟨(R u71 Z749 71),(R Z5348 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,(R Z6907 u28 28),Z1770,Z1770⟩,(R u121 Z2963 121),Z4308⟩,⟨⟨(R u84 Z1010 84),Z5519,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2013 71),Z7190,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3424,Z4594⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4607 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1015 84),(R Z5555 u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2022 71),(R Z7200 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3445⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4948 u78 78) u117 117),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u121 Z1268 121),(R Z5799 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u12 Z2252 12),Z7547,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3735⟩,⟨⟨Z519,(R (R Z5054 u78 78) u120 120),Z519,Z519⟩,⟨(R Z1499 u125 125),(R Z6775 u108 108),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7813 u52 52) u108 108),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,(R (R Z4100 u78 78) u114 114)⟩,⟨⟨(R u12 Z765 12),Z5361,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1788,Z6921,Z1788,Z1788⟩,(R u57 Z3022 57),Z4322⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4652 u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1074 u86 86) u117 117),Z5591,(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨Z2074,(R Z7268 u108 108),Z2074,Z2074⟩,Z3528⟩,⟨⟨(R u71 Z333 71),(R Z4971 u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1328,(R Z5826 u114 114),Z1328,Z1328⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7601 u108 108),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3803⟩,⟨⟨(R u12 Z564 12),(R Z5227 u86 86),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u127 Z1597 127),Z6811,(R u127 Z1597 127),(R u127 Z1597 127)⟩,Z2656,(R Z4199 u86 86)⟩,⟨⟨(R u1 Z814 1),(R (R Z5405 u114 114) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R Z7012 u108 108),Z1825,Z1825⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4374⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4695 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z5634 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u106 Z2171 106),Z7309,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3593⟩,⟨⟨(R u71 Z365 71),(R Z4995 u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1375,(R (R Z5863 u117 117) u120 120),Z1375,Z1375⟩,⟨(R u127 Z2437 127),(R Z7692 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3854⟩,⟨⟨Z654,(R (R Z5286 u86 86) u114 114),Z654,Z654⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6843 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2826,Z4254⟩,⟨⟨Z883,(R Z5450 u117 117),Z883,Z883⟩,⟨(R Z1869 u108 108),Z7056,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3318,Z4434⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4929 u78 78) u86 86),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1197,(R Z5684 u120 120),Z1197,Z1197⟩,⟨Z2214,(R Z7459 u52 52),Z2214,Z2214⟩,Z3644⟩,⟨⟨(R u65 Z428 65),(R (R Z5033 u78 78) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1438 84),(R Z6744 u108 108),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2489,(R Z7751 u28 28),Z2489,Z2489⟩,(R (R Z4055 u78 78) u86 86)⟩,⟨⟨(R u7 Z722 7),Z5319,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1715,(R Z6874 u108 108),Z1715,Z1715⟩,(R u57 Z2940 57),Z4287⟩,⟨⟨(R u84 Z952 84),(R Z5490 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1981 7),(R (R Z7133 u28 28) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3359,Z4485⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4624,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1019 84),(R Z5563 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2036,(R Z7223 u108 108),Z2036,Z2036⟩,Z3469⟩,⟨⟨(R u71 Z320 71),(R Z4953 u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1276 121),(R Z5805 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2262 12),(R (R Z7562 u52 52) u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3742⟩,⟨⟨(R Z543 u76 76),(R Z5201 u86 86),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1559,Z6786,Z1559,Z1559⟩,⟨Z2613,(R Z7825 u52 52),Z2613,Z2613⟩,(R (R Z4107 u78 78) u117 117)⟩,⟨⟨Z774,(R Z5386 u117 117),Z774,Z774⟩,⟨Z1799,(R Z6957 u52 52),Z1799,Z1799⟩,(R u127 (R u121 Z3045 121) 127),Z4340⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4659 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R Z5619 u114 114),Z1088,Z1088⟩,⟨(R u57 Z2097 57),(R Z7276 u52 52),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3546⟩,⟨⟨(R u7 Z337 7),(R Z4977 u78 78),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5833 u117 117),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7614 u108 108),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3809⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5235 u86 86),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1614,Z6821,Z1614,Z1614⟩,Z2664,(R Z4220 u86 86)⟩,⟨⟨(R u65 Z840 65),Z5424,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1833,Z7037,Z1833,Z1833⟩,(R (R (R Z3118 u108 108) u122 122) u128 128),Z4392⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4702,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5639 u114 114) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z7333 u28 28),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3611⟩,⟨⟨(R u71 Z369 71),(R (R Z4999 u78 78) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1388,Z6717,Z1388,Z1388⟩,⟨(R u127 Z2444 127),(R Z7710 u52 52),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3861⟩,⟨⟨Z663,(R Z5290 u86 86),Z663,Z663⟩,⟨(R u1 Z1672 1),Z6853,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2832,Z4260⟩,⟨⟨(R u84 Z892 84),(R Z5475 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1893 u38 38),(R Z7078 u108 108),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3326,(R Z4446 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4933 u78 78) u86 86) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1213 84),(R Z5690 u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2234,(R Z7472 u52 52),Z2234,Z2234⟩,Z3661⟩,⟨⟨Z440,(R (R Z5038 u78 78) u117 117),Z440,Z440⟩,⟨(R (R Z1469 u30 30) u61 61),Z6749,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7763 u28 28) u108 108),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,(R Z4064 u78 78)⟩,⟨⟨(R u71 Z736 71),(R Z5324 u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1740 106),(R Z6880 u108 108),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u57 Z2947 57),(R Z4298 u117 117)⟩,⟨⟨(R u84 Z999 84),(R (R Z5496 u114 114) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),(R Z7167 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3378,Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4632,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R Z5569 u120 120),Z1023,Z1023⟩,⟨(R Z2052 u38 38),(R Z7249 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3491⟩,⟨⟨(R u71 Z325 71),(R Z4959 u78 78),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1288,(R Z5814 u120 120),Z1288,Z1288⟩,⟨(R u46 Z2302 46),(R Z7589 u28 28),(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3763⟩,⟨⟨(R u12 Z548 12),(R Z5213 u86 86),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u127 Z1583 127),Z6794,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2635 u52 52),(R (R Z7844 u52 52) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4114 u78 78)⟩,⟨⟨Z794,(R Z5393 u117 117),Z794,Z794⟩,⟨Z1815,(R Z6978 u108 108),Z1815,Z1815⟩,(R u127 (R u121 Z3055 121) 127),(R Z4347 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4674 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5623,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7287 u108 108),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3566⟩,⟨⟨(R u7 Z341 7),(R Z4984 u78 78),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1358,(R Z5841 u114 114),Z1358,Z1358⟩,⟨Z2401,(R Z7639 u108 108),Z2401,Z2401⟩,Z3828⟩,⟨⟨Z625,(R Z5251 u86 86),Z625,Z625⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6827 u52 52),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u84 Z2702 84),(R (R Z4231 u86 86) u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z5437 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1848,Z7041,Z1848,Z1848⟩,(R u127 Z3254 127),Z4403⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4715 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1171 71),Z5645,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R (R Z7393 u52 52) u108 108),Z2196,Z2196⟩,Z3616⟩,⟨⟨(R u1 Z398 1),(R (R Z5023 u78 78) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,Z6726,Z1393,Z1393⟩,⟨Z2459,(R Z7723 u108 108),Z2459,Z2459⟩,Z3866⟩,⟨⟨(R Z673 u30 30),(R Z5296 u86 86),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1695 65),Z6860,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u127 Z2868 127),Z4267⟩,⟨⟨Z932,Z5481,Z932,Z932⟩,⟨(R u102 Z1951 102),(R Z7097 u28 28),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3335,(R Z4454 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4938 u78 78),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1239 57),Z5789,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2239 u108 108),(R (R Z7484 u52 52) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3690⟩,⟨⟨(R u106 Z476 106),(R (R (R Z5043 u78 78) u114 114) u117 117),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1484,(R Z6754 u28 28),Z1484,Z1484⟩,⟨(R u57 Z2512 57),Z7798,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4076 u78 78)⟩,⟨⟨(R u71 Z745 71),Z5344,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z6889,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u121 Z2957 121),(R Z4303 u120 120)⟩,⟨⟨(R u84 Z1007 84),(R Z5504 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1996 7),(R Z7184 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3385,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1060,(R Z5577 u117 117),Z1060,Z1060⟩,⟨(R u102 Z2058 102),(R (R Z7255 u28 28) u52 52),(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3505⟩,⟨⟨(R u71 Z329 71),(R (R Z4963 u78 78) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5820 u120 120),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2332,(R (R Z7593 u28 28) u108 108),Z2332,Z2332⟩,Z3780⟩,⟨⟨(R u12 Z555 12),(R Z5217 u86 86),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u127 Z1589 127),(R Z6802 u108 108),(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2645,(R Z4193 u86 86)⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z5398,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1819,(R Z6990 u52 52),Z1819,Z1819⟩,(R u121 Z3059 121),(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4683 u114 114) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),(R Z5628 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2123 121),Z7293,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3574⟩,⟨⟨(R u71 Z361 71),(R (R Z4988 u78 78) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1365 u28 28),(R (R Z5853 u114 114) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2429,Z7660,Z2429,Z2429⟩,Z3833⟩,⟨⟨(R Z647 u78 78),(R Z5280 u86 86),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6835 u108 108),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4240 u86 86) u117 117)⟩,⟨⟨Z864,Z5441,Z864,Z864⟩,⟨Z1860,Z7047,Z1860,Z1860⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z4411 u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z4923 u78 78) u86 86),Z141,Z141⟩,⟨Z1182,Z5680,Z1182,Z1182⟩,⟨Z2209,(R Z7421 u52 52),Z2209,Z2209⟩,Z3632⟩,⟨⟨(R u65 Z421 65),(R Z5027 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1427,Z6735,Z1427,Z1427⟩,⟨(R u46 Z2467 46),(R (R Z7739 u28 28) u52 52),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3927⟩,⟨⟨(R u7 Z714 7),(R (R Z5303 u86 86) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R Z6865 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4282⟩,⟨⟨(R Z941 u20 20),(R Z5485 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u118 (R u102 Z1962 102) 118),Z7109,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,Z3351,Z4478⟩⟩,⟨⟨⟨Z268,(R Z4944 u78 78),Z268,Z268⟩,⟨(R u57 Z1248 57),(R Z5793 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R Z7518 u108 108),Z2248,Z2248⟩,Z3696⟩,⟨⟨(R u12 Z497 12),(R (R Z5048 u78 78) u120 120),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6759,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u57 Z2524 57),(R Z7804 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4092 u78 78)⟩,⟨⟨(R u71 Z751 71),(R Z5349 u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1771,(R Z6913 u108 108),Z1771,Z1771⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4314⟩,⟨⟨(R u84 Z1011 84),Z5524,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u71 Z2016 71),(R Z7192 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3425,(R Z4598 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21036 ok21036)
