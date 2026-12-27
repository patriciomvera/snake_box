import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s30696 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112159246647372) (lf 57349) (lf 57349)) (node (lf 1335331) (lf 119853881704500) (lf 1335331) (lf 1335331)) (node (lf 120410416439491) (lf 1130512367248523272) (lf 120410416439491) (lf 120410416439491)) (node (lf 8121147479) (lf 7674521155976508391444) (lf 8121147479) (lf 8121147479))) (node (node (lf 106507) (lf 918817891967991832) (lf 106507) (lf 106507)) (node (lf 3020251173) (lf 7896161328929044070458) (lf 3020251173) (lf 3020251173)) (node (lf 6107603027) (lf 1130517865746268182) (lf 6107603027) (lf 6107603027)) (lf 3195157)) (node (node (lf 1220629) (lf 83570400772120) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 112158239965260) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272279) (lf 1130517866820010022) (lf 15101272279) (lf 15101272279)) (lf 3490125)) (node (node (lf 7969822190145161576584) (lf 1008900881242652716) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 13624713411) (lf 119854284488794) (lf 13624713411) (lf 13624713411)) (node (lf 195719848296484) (lf 1130534361910591562) (lf 195719848296484) (lf 195719848296484)) (lf 3383707))) (node (node (node (lf 1335429) (lf 119853881704459) (lf 1335429) (lf 1335429)) (node (lf 55528357404707) (lf 7517028404) (lf 55528357404707) (lf 55528357404707)) (node (lf 114912724082885) (lf 1130494775330652172) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056429) (lf 972878684648833046) (lf 2056429) (lf 2056429))) (node (node (lf 253969) (lf 837753100688637976) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 981886981401952314) (lf 3288719399) (lf 3288719399)) (node (lf 8043744303020015894674) (lf 1130517866014703642) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3277089)) (node (node (lf 47832447000599) (lf 94565516607532) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 1008922871877861460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698504347) (lf 1103512761998884906) (lf 14698504347) (lf 14698504347)) (lf 3359067)) (node (node (lf 10805797013) (lf 94566456573996) (lf 10805797013) (lf 10805797013)) (node (lf 11953940561512599404548) (lf 123153758896224) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129856929895) (lf 5682272789415183171592) (lf 62129856929895) (lf 62129856929895)) (lf 954857688062918700))) (node (node (node (lf 4630618117) (lf 9060728932) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 918834387595395126) (lf 12282355879) (lf 12282355879)) (node (lf 5436465223) (lf 1103464382010146836) (lf 5436465223) (lf 5436465223)) (node (lf 3195139) (lf 1071957877390688292) (lf 3195139) (lf 3195139))) (node (node (lf 927837191354318982) (lf 954846690732048408) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 62125695672337) (lf 102262098444346) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834291348) (lf 1130534359092019232) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3244337)) (node (node (lf 13745439023113) (lf 837764095402262572) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998013082) (lf 116556286525524) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14698602655) (lf 134706147213360) (lf 14698602655) (lf 14698602655)) (lf 3539301)) (node (node (lf 4228112411) (lf 102261426962484) (lf 4228112411) (lf 4228112411)) (node (lf 963883583311200390) (lf 8053981286) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040706222) (lf 765686706665242632) (lf 16040706222) (lf 16040706222)) (lf 9060515892))) (node (node (node (lf 319495) (lf 8456634375) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 100064014680118) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 1130517865612050452) (lf 62128917192783) (lf 62128917192783)) (node (lf 3260681) (lf 972881985465417790) (lf 3260681) (lf 3260681))) (node (node (lf 14026940553) (lf 981868290106933272) (lf 14026940553) (lf 14026940553)) (node (lf 12282388627) (lf 963882478497087564) (lf 12282388627) (lf 12282388627)) (node (lf 1777753) (lf 1103500666968145956) (lf 1777753) (lf 1777753)) (lf 3195205)) (node (node (lf 88520954929289) (lf 954857686519414828) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015911309487) (lf 117656200724566) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101206689) (lf 1130517868430622782) (lf 15101206689) (lf 15101206689)) (lf 3359091)) (node (node (lf 10625756950164884619280) (lf 116554944118836) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1613961) (lf 1130491476527284232) (lf 1613961) (lf 1613961)) (node (lf 2007219) (lf 7305577262904345001996) (lf 2007219) (lf 2007219)) (lf 100062672109579)))) (node (node (node (node (lf 548869) (lf 112158642372615) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 123152013983796) (lf 6644097059) (lf 6644097059)) (node (lf 119860593524939) (lf 1130517864806744072) (lf 119860593524939) (lf 119860593524939)) (node (lf 8523800631) (lf 7969714097152671875092) (lf 8523800631) (lf 8523800631))) (node (node (lf 1155085) (lf 1008889885857579032) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 954865382698156090) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151123) (lf 1130491477735243802) (lf 5839151123) (lf 5839151123)) (lf 3227927)) (node (node (lf 10182981044251920580612) (lf 83571340345368) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107859607) (lf 8265105231896812109908) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101272217) (lf 1130534359494672422) (lf 15101272217) (lf 15101272217)) (lf 3293521)) (node (node (lf 10404224882845061103626) (lf 1008900882584829996) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 14161600707) (lf 119855224062042) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219142) (lf 1130534362850115672) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3506559))) (node (node (node (lf 1597575) (lf 123154362843232) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 8053932084) (lf 55528894275589) (lf 55528894275589)) (node (lf 130305886871693) (lf 134702523580428) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105565) (lf 8781623039076013375510) (lf 2105565) (lf 2105565))) (node (node (lf 647215) (lf 7822338305145354944536) (lf 647215) (lf 647215)) (node (lf 4228243499) (lf 1008908578629353530) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 1130494776672829472) (lf 48933972254741) (lf 48933972254741)) (lf 3211559)) (node (node (lf 84023517546408279848181766) (lf 7527091331768779194412) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515673) (lf 116555078467668) (lf 1515673) (lf 1515673)) (node (lf 14832853197) (lf 134702925594672) (lf 14832853197) (lf 14832853197)) (lf 3490139)) (node (node (lf 14832378005) (lf 837769590141796404) (lf 14832378005) (lf 14832378005)) (node (lf 14295867589) (lf 7517028452) (lf 14295867589) (lf 14295867589)) (node (lf 69826572574823) (lf 7674521149379438624776) (lf 69826572574823) (lf 69826572574823)) (lf 94565113888775))) (node (node (node (lf 10000343173) (lf 7517028363) (lf 10000343173) (lf 10000343173)) (node (lf 1368229) (lf 954863185017077814) (lf 1368229) (lf 1368229)) (node (lf 7449731143) (lf 1103472078591655956) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 882806693175001126) (lf 3260675) (lf 3260675))) (node (node (lf 3288473613) (lf 954846692342661144) (lf 3288473613) (lf 3288473613)) (node (lf 11216124826914795126800) (lf 102263038017594) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419557713788950) (lf 1130496975964553252) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3375413)) (node (node (lf 48929945346057) (lf 837764096744439852) (lf 48929945346057) (lf 48929945346057)) (node (lf 434221) (lf 981902374564741206) (lf 434221) (lf 434221)) (node (lf 123159933730974) (lf 134703463465030) (lf 123159933730974) (lf 123159933730974)) (lf 3359083)) (node (node (lf 12819112095) (lf 102263037575220) (lf 12819112095) (lf 12819112095)) (node (lf 13356277897) (lf 8456634474) (lf 13356277897) (lf 13356277897)) (node (lf 202317723713584) (lf 8781559980984648679432) (lf 202317723713584) (lf 202317723713584)) (lf 7113965579))) (node (node (node (lf 1368199) (lf 6715389545532692463640) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 100063612108854) (lf 102816082665643) (lf 102816082665643)) (node (lf 12396644407632502292496) (lf 1130491477466808342) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3195149) (lf 972885284000301124) (lf 3195149) (lf 3195149))) (node (node (lf 1543675923) (lf 1008889886931681304) (lf 1543675923) (lf 1543675923)) (node (lf 29140480991253) (lf 981896877006602316) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526963769431) (lf 1130496976098770982) (lf 66526963769431) (lf 66526963769431)) (lf 3162439)) (node (node (lf 119307280507017) (lf 8265105209906579554348) (lf 119307280507017) (lf 119307280507017)) (node (lf 17248542881) (lf 117655798153302) (lf 17248542881) (lf 17248542881)) (node (lf 1859683) (lf 1130512371275055172) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 1297089471455625232) (lf 116556286296116) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1777801) (lf 1130494775062216712) (lf 1777801) (lf 1777801)) (node (lf 2023603) (lf 8781316788803793485836) (lf 2023603) (lf 2023603)) (lf 981886982408585274)))) (node (node (node (node (lf 286731) (lf 116557293076564) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 123153356161076) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921925) (lf 1103463281961631756) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577650871) (lf 6125012669280108625942) (lf 16577650871) (lf 16577650871))) (node (node (lf 11611021453) (lf 83570400329752) (lf 11611021453) (lf 11611021453)) (node (lf 130303739125901) (lf 8265105217603160948794) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698586323) (lf 134700509560858) (lf 14698586323) (lf 14698586323)) (lf 3162395)) (node (node (lf 10268876933) (lf 918828887084269612) (lf 10268876933) (lf 10268876933)) (node (lf 105015642742935) (lf 963886876006727764) (lf 105015642742935) (lf 105015642742935)) (node (lf 190221619183690) (lf 138001058709546) (lf 190221619183690) (lf 190221619183690)) (lf 3424597)) (node (node (lf 12550660251) (lf 94566053871660) (lf 12550660251) (lf 12550660251)) (node (lf 8338874188302428700867) (lf 123153356193888) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830516477995) (lf 630578717843881992) (lf 58830516477995) (lf 58830516477995)) (lf 963853888912556039))) (node (node (node (lf 873787397950718084) (lf 123153356161035) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185285) (lf 8456699956) (lf 11611185285) (lf 11611185285)) (node (lf 8707854109071898132676) (lf 1103489670241091596) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1153058959936815324) (lf 828753601639006240) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1433745) (lf 918817893981454360) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 102261695742010) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 134702523744288) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3326247)) (node (node (lf 118209782161559) (lf 819749697295401004) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959775259) (lf 116556689080404) (lf 3959775259) (lf 3959775259)) (node (lf 1843421) (lf 134703462531120) (lf 1843421) (lf 1843421)) (lf 3440993)) (node (node (lf 120957017735308) (lf 100062672109620) (lf 120957017735308) (lf 120957017735308)) (node (lf 954875284410613892) (lf 8053932132) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438324327) (lf 720650710391455752) (lf 69826438324327) (lf 69826438324327)) (lf 94567060668460))) (node (node (node (lf 13221601413) (lf 8456552459) (lf 13221601413) (lf 13221601413)) (node (lf 12416491657) (lf 1008906378800791606) (lf 12416491657) (lf 12416491657)) (node (lf 16040730831) (lf 137998641790996) (lf 16040730831) (lf 16040730831)) (node (lf 3449251) (lf 972878685722574886) (lf 3449251) (lf 3449251))) (node (node (lf 5435957257) (lf 963853889986805784) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 954875278302806092) (lf 3691421747) (lf 3691421747)) (node (lf 14564384919) (lf 138001058660388) (lf 14564384919) (lf 14564384919)) (lf 3359031)) (node (node (lf 48930482233353) (lf 918828890037256236) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216672815) (lf 1008923971792142422) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332287299617) (lf 138002669437008) (lf 53332287299617) (lf 53332287299617)) (lf 3506539)) (node (node (lf 1302683) (lf 112156897542196) (lf 1302683) (lf 1302683)) (node (lf 1777863) (lf 1130480481410842632) (lf 1777863) (lf 1777863)) (node (lf 974899) (lf 5903624713299868942348) (lf 974899) (lf 974899)) (lf 9060679732))) (node (node (node (lf 9739988966106397196292) (lf 8043555118842196099096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95669055742114) (lf 8043699252721969889338) (lf 95669055742114) (lf 95669055742114)) (node (lf 123709085573325) (lf 134700241125398) (lf 123709085573325) (lf 123709085573325)) (node (lf 3326221) (lf 972888582535184458) (lf 3326221) (lf 3326221))) (node (node (lf 10403094675) (lf 83569998069784) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 1008918474234003532) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332377) (lf 138001058676774) (lf 53332287332377) (lf 53332287332377)) (lf 3293511)) (node (node (lf 119307817394325) (lf 963864886713696300) (lf 119307817394325) (lf 119307817394325)) (node (lf 17181425824) (lf 119853613351002) (lf 17181425824) (lf 17181425824)) (node (lf 6778806307) (lf 1130534361507938372) (lf 6778806307) (lf 6778806307)) (lf 3449251)) (node (node (lf 1319065) (lf 117654455762996) (lf 1319065) (lf 1319065)) (node (lf 50033081278531) (lf 137997836484616) (lf 50033081278531) (lf 50033081278531)) (node (lf 1859795) (lf 882806691430170636) (lf 1859795) (lf 1859795)) (lf 102261695397899)))) (node (node (node (node (lf 548899) (lf 116557293224020) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 7517012020) (lf 12013887651) (lf 12013887651)) (node (lf 1495239061920104516) (lf 1130491476795719692) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 25233924184) (lf 7674566193072293806102) (lf 25233924184) (lf 25233924184))) (node (node (lf 13758472325) (lf 7527109335172172431384) (lf 13758472325) (lf 13758472325)) (node (lf 129753983303820) (lf 963872583295090746) (lf 129753983303820) (lf 129753983303820)) (node (lf 14430134467) (lf 1130511268944838682) (lf 14430134467) (lf 14430134467)) (lf 3293467)) (node (node (lf 1237015) (lf 1008900880973856812) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 981901275053113428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853195) (lf 1130512369530224682) (lf 14832853195) (lf 14832853195)) (lf 3408215)) (node (node (lf 14698373275) (lf 94566053888044) (lf 14698373275) (lf 14698373275)) (node (lf 55531042086981) (lf 123153356210272) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630361895557480490) (lf 666607514862911496) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 83571944275992))) (node (node (node (lf 2483101701) (lf 7114358795) (lf 2483101701) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 8265060179407863906358) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8707854107422429315212) (lf 1103496267310956556) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 210015244632126) (lf 8781532972581023940640) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1695879) (lf 7896161310237346398232) (lf 1695879) (lf 1695879)) (node (lf 12819226791) (lf 102261695758394) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 1130514567882424352) (lf 119311307415701) (lf 119311307415701)) (lf 3260715)) (node (node (lf 7896026205551489900678) (lf 7527109346167288709164) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 105015911276699) (lf 116556689096788) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101288663) (lf 134704133701680) (lf 15101288663) (lf 15101288663)) (lf 3391845)) (node (node (lf 2214846491) (lf 918836583665713204) (lf 2214846491) (lf 2214846491)) (node (lf 12027736550504384708614) (lf 8456700004) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1958094) (lf 8781370829800298774536) (lf 1958094) (lf 1958094)) (lf 100064618266676))) (node (node (node (lf 7231862348606289805445) (lf 8053932043) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101166211170440) (lf 100063612010550) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695943) (lf 1130507970007253012) (lf 1695943) (lf 1695943)) (node (lf 3383707) (lf 972878685991010346) (lf 3383707) (lf 3383707))) (node (node (lf 9731940489) (lf 963853891597418520) (lf 9731940489) (lf 9731940489)) (node (lf 3691405347) (lf 8265105227498765598796) (lf 3691405347) (lf 3691405347)) (node (lf 16577650887) (lf 1130512369127571492) (lf 16577650887) (lf 16577650887)) (lf 3309887)) (node (node (lf 88520954929301) (lf 8265096202707324796972) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819325103) (lf 117655261184086) (lf 12819325103) (lf 12819325103)) (node (lf 15101305049) (lf 138004682702958) (lf 15101305049) (lf 15101305049)) (lf 3408241)) (node (node (lf 1318945) (lf 112158642372660) (lf 1318945) (lf 1318945)) (node (lf 1712325) (lf 1130485978969063432) (lf 1712325) (lf 1712325)) (node (lf 1666396739890462770) (lf 666609713886167052) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 8456142859))) (node (node (node (lf 1122437) (lf 774702705905336344) (lf 1122437) (lf 1122437)) (node (lf 1417261) (lf 918836585679126586) (lf 1417261) (lf 1417261)) (node (lf 15101206673) (lf 1130507970141470742) (lf 15101206673) (lf 15101206673)) (node (lf 3260687) (lf 8781560015069509140550) (lf 3260687) (lf 3260687))) (node (node (lf 12013723795) (lf 83569998086168) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578662) (lf 112158239916108) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12691900403601495457816) (lf 1103490771497566246) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3342667)) (node (node (lf 6789122479188201341064) (lf 981879283881033772) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5033730115) (lf 119853881802842) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 1130534361642156102) (lf 195719848542276) (lf 195719848542276)) (lf 3187075)) (node (node (lf 1843361) (lf 117656200593460) (lf 1843361) (lf 1843361)) (node (lf 99740291179273090748661770) (lf 1130507969201946632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007253) (lf 1071957875780075532) (lf 2007253) (lf 2007253)) (lf 112159246549068))))) (node (node (node (node (node (lf 90117) (lf 112157702848523) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 119854284357684) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300482) (lf 1103492968507588616) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8121147447) (lf 7969669061156398088212) (lf 8121147447) (lf 8121147447))) (node (node (lf 221195) (lf 954846689523826712) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 8043735281518988918842) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 1130522263792844822) (lf 5704933395) (lf 5704933395)) (lf 3227925)) (node (node (lf 46732801122323) (lf 83570937643032) (lf 46732801122323) (lf 46732801122323)) (node (lf 101717107957911) (lf 112158642618444) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384921) (lf 1103500667102363686) (lf 14564384921) (lf 14564384921)) (lf 3178833)) (node (node (lf 7969822190145161560200) (lf 1008900881376870444) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 14161584323) (lf 119854821359706) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 1130522267685158992) (lf 61029808365607) (lf 61029808365607)) (lf 3408255))) (node (node (node (lf 1597573) (lf 119855828107354) (lf 1597573) (lf 1597573)) (node (lf 55528894275619) (lf 8053899316) (lf 55528894275619) (lf 55528894275619)) (node (lf 114912724082829) (lf 1130496974353940492) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056413) (lf 1071957876451164182) (lf 2056413) (lf 2056413))) (node (node (lf 647185) (lf 837753101091291160) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 981886981804605498) (lf 4228259887) (lf 4228259887)) (node (lf 1744981) (lf 1130534358689366042) (lf 1744981) (lf 1744981)) (lf 3195173)) (node (node (lf 84022336846697872777953286) (lf 94566053478444) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515703) (lf 1008922872280514644) (lf 1515703) (lf 1515703)) (node (lf 9224362949183415074970) (lf 1130534359763107882) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391835)) (node (node (lf 10805797005) (lf 94566053969964) (lf 10805797005) (lf 10805797005)) (node (lf 11953940565910645915652) (lf 123153356292192) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 69826572574827) (lf 5903633718300100444168) (lf 69826572574827) (lf 69826572574827)) (lf 1008900883591462956))) (node (node (node (lf 4630683653) (lf 8456536075) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 918834387998048310) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449747535) (lf 1130485979774369812) (lf 7449747535) (lf 7449747535)) (node (lf 3219847) (lf 828755801064947750) (lf 3219847) (lf 3219847))) (node (node (lf 1187857) (lf 954846691000483864) (lf 1187857) (lf 1187857)) (node (lf 1369121227842879504) (lf 102262635315258) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1761367) (lf 1103473179177041956) (lf 1761367) (lf 1761367)) (lf 3260721)) (node (node (lf 48929945346069) (lf 837764095536480300) (lf 48929945346069) (lf 48929945346069)) (node (lf 1126002723126591642) (lf 116556689178708) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123159933796558) (lf 138004682096688) (lf 123159933796558) (lf 123159933796558)) (lf 3359079)) (node (node (lf 4228112407) (lf 102261695397940) (lf 4228112407) (lf 4228112407)) (node (lf 14027382981) (lf 8456634470) (lf 14027382981) (lf 14027382981)) (node (lf 16040706222) (lf 972878683709308936) (lf 16040706222) (lf 16040706222)) (lf 9060532276))) (node (node (node (lf 581639) (lf 9060728952) (lf 581639) (lf 581639)) (node (lf 90068884478223274941366282) (lf 100063075188790) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 1103512760522489876) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293449) (lf 1071961177267748926) (lf 3293449) (lf 3293449))) (node (node (lf 14027071633) (lf 1008889886126374936) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 963882478899740748) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348821) (lf 1103512761596231716) (lf 53332287348821) (lf 53332287348821)) (lf 3227973)) (node (node (lf 101715631349911) (lf 954857687056285740) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015911309471) (lf 117655261233238) (lf 105015911309471) (lf 105015911309471)) (node (lf 17248821409) (lf 1130522266477199422) (lf 17248821409) (lf 17248821409)) (lf 3391859)) (node (node (lf 1297089471455674392) (lf 116555078336564) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1777873) (lf 1103472077786349576) (lf 1777873) (lf 1777873)) (node (lf 2056439) (lf 7453151215494289850380) (lf 2056439) (lf 2056439)) (lf 100064618741814)))) (node (node (node (node (lf 155655) (lf 112158642372619) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 123152148201524) (lf 11208532131) (lf 11208532131)) (node (lf 119860459299010) (lf 1103500665089097736) (lf 119860459299010) (lf 119860459299010)) (node (lf 7986798679) (lf 828753600833699860) (lf 7986798679) (lf 7986798679))) (node (node (lf 9887652990688889487364) (lf 83569595023384) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288702989) (lf 954865383100809274) (lf 3288702989) (lf 3288702989)) (node (lf 6107586627) (lf 1130493676758532122) (lf 6107586627) (lf 6107586627)) (lf 3277079)) (node (node (lf 10182981059645083369476) (lf 83571340410904) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 963886875201421396) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008925627905638552) (lf 134701583302698) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3342673)) (node (node (lf 10404368998033136959498) (lf 1008900882987483180) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15235342531) (lf 119855224127578) (lf 15235342531) (lf 15235342531)) (node (lf 13208400242012121219110) (lf 5460866824533992112136) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9060122635))) (node (node (node (lf 1335443) (lf 123154362925152) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 8456585268) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 130306155323589) (lf 138001058463756) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007277) (lf 6125039693076896153626) (lf 2007277) (lf 2007277))) (node (node (lf 81605370723245044590002182) (lf 7896125281440327368728) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449468971) (lf 1008908579166224442) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 1130496975696117792) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3227943)) (node (node (lf 84023517546408279781031942) (lf 7822239236948668891180) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 116555346903124) (lf 1531963) (lf 1531963)) (node (lf 1810651) (lf 138001460478000) (lf 1810651) (lf 1810651)) (lf 3318163)) (node (node (lf 14832377997) (lf 981884780365135924) (lf 14832377997) (lf 14832377997)) (node (lf 13758931077) (lf 8053899364) (lf 13758931077) (lf 13758931077)) (node (lf 62129856897071) (lf 7969669054559328321544) (lf 62129856897071) (lf 62129856897071)) (lf 94567060553772))) (node (node (node (lf 13221568645) (lf 9060679782) (lf 13221568645) (lf 13221568645)) (node (lf 12416508041) (lf 963870383869182006) (lf 12416508041) (lf 12416508041)) (node (lf 14027448523) (lf 1103473178103300116) (lf 14027448523) (lf 14027448523)) (node (lf 3285391) (lf 891813892429758502) (lf 3285391) (lf 3285391))) (node (node (lf 5435957261) (lf 8043744270026546003992) (lf 5435957261) (lf 5435957261)) (node (lf 1369155862660497424) (lf 102263038083130) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 12618104419557713690646) (lf 134701180649508) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3391797)) (node (node (lf 18143619751945) (lf 837764097147093036) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 981902374967394390) (lf 1564735) (lf 1564735)) (node (lf 123159665295518) (lf 138001998348358) (lf 123159665295518) (lf 123159665295518)) (lf 3391851)) (node (node (lf 1319071) (lf 954875276826345524) (lf 1319071) (lf 1319071)) (node (lf 14564335815) (lf 8456700010) (lf 14564335815) (lf 14564335815)) (node (lf 202317723467824) (lf 8781623031379431981064) (lf 202317723467824) (lf 202317723467824)) (lf 7516618759))) (node (node (node (lf 1630343) (lf 6862963498122637312024) (lf 1630343) (lf 1630343)) (node (lf 102815948431523) (lf 100064014762038) (lf 102815948431523) (lf 102815948431523)) (node (lf 12396716465226540220432) (lf 1130493676490096662) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3244301) (lf 1071964475802632260) (lf 3244301) (lf 3244301))) (node (node (lf 1812111379) (lf 1008889887468552216) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 981896877409255500) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348761) (lf 134701314867238) (lf 53332287348761) (lf 53332287348761)) (lf 3211591)) (node (node (lf 119309428007063) (lf 963864884968865836) (lf 119309428007063) (lf 119309428007063)) (node (lf 12752191648) (lf 117656200806486) (lf 12752191648) (lf 12752191648)) (node (lf 6913040483) (lf 1130514570298343492) (lf 6913040483) (lf 6913040483)) (lf 3375481)) (node (node (lf 10805829785) (lf 116556688949300) (lf 10805829785) (lf 10805829785)) (node (lf 972891882010476680) (lf 1103475376321282056) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 2056419) (lf 8781343810401557757964) (lf 2056419) (lf 2056419)) (lf 102263641899066)))) (node (node (node (node (lf 548875) (lf 116557293109332) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 123153758814260) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 1130484879725854732) (lf 44535388921869) (lf 44535388921869)) (node (lf 206716307161176) (lf 6125039690877872898070) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 13758505101) (lf 83570937200664) (lf 13758505101) (lf 13758505101)) (node (lf 130303739076749) (lf 963872581550260282) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 137999044444186) (lf 14295916739) (lf 14295916739)) (lf 3195163)) (node (node (lf 14295441557) (lf 954857684640104492) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322663) (lf 963886876543598676) (lf 135802505322663) (lf 135802505322663)) (node (lf 190221619183642) (lf 1130507971483648042) (lf 190221619183642) (lf 190221619183642)) (lf 3473749)) (node (node (lf 14698143899) (lf 94566456524844) (lf 14698143899) (lf 14698143899)) (node (lf 1613893) (lf 123153758847072) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 7231754255613330292744) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 963853892201398296))) (node (node (node (lf 1089541) (lf 123154363039840) (lf 1089541) (lf 1089541)) (node (lf 94569074278532) (lf 8043618185729653817398) (lf 94569074278532) (lf 94569074278532)) (node (lf 8117504253868195217548) (lf 1103490769752735756) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 210015244697710) (lf 7674593220167616217120) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1695889) (lf 918817894384107544) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 102262098395194) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 1130507970812559392) (lf 119311307530389) (lf 119311307530389)) (lf 3162411)) (node (node (lf 118209782145171) (lf 819749697698054188) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 116555346919508) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 138001997414448) (lf 14832804045) (lf 14832804045)) (lf 3490145)) (node (node (lf 120956615032972) (lf 100063074762804) (lf 120956615032972) (lf 120956615032972)) (node (lf 1630279) (lf 8456585316) (lf 1630279) (lf 1630279)) (node (lf 61030076833871) (lf 828750301493461000) (lf 61030076833871) (lf 61030076833871)) (lf 94566456066055))) (node (node (node (lf 11074183301) (lf 7517061131) (lf 11074183301) (lf 11074183301)) (node (lf 1515685) (lf 1008906379606097974) (lf 1515685) (lf 1515685)) (node (lf 13893198023) (lf 134702523645972) (lf 13893198023) (lf 13893198023)) (node (lf 3482023) (lf 1071957877524906022) (lf 3482023) (lf 3482023))) (node (node (lf 3288604689) (lf 963853890255241240) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 954875278705459276) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 1130507971080994852) (lf 119311441649815) (lf 119311441649815)) (lf 3424567)) (node (node (lf 10330573015638421454868) (lf 918828890439909420) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 69823216672799) (lf 1008923972329013334) (lf 69823216672799) (lf 69823216672799)) (node (lf 193520556769360) (lf 134704671424600) (lf 193520556769360) (lf 193520556769360)) (lf 3285391)) (node (node (lf 12819095703) (lf 112157300195380) (lf 12819095703) (lf 12819095703)) (node (lf 14564253833) (lf 1103463281693196296) (lf 14564253833) (lf 14564253833)) (node (lf 811091) (lf 6051198665889813790732) (lf 811091) (lf 811091)) (lf 8053489675))) (node (node (node (lf 1188959098322862084) (lf 8264916047727113371672) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 102266259734699) (lf 8265060181606887161914) (lf 102266259734699) (lf 102266259734699)) (node (lf 15101206735) (lf 137998776008726) (lf 15101206735) (lf 15101206735)) (node (lf 3162383) (lf 972891881070067792) (lf 3162383) (lf 3162383))) (node (node (lf 12013707411) (lf 83570400722968) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 1008918475173527628) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 1103486373450989606) (lf 66526426865689) (lf 66526426865689)) (lf 3342663)) (node (node (lf 119307280490633) (lf 8265123224305089069100) (lf 119307280490633) (lf 119307280490633)) (node (lf 17181376672) (lf 119853881786458) (lf 17181376672) (lf 17181376672)) (node (lf 7181492323) (lf 1130514570432561222) (lf 7181492323) (lf 7181492323)) (lf 3473785)) (node (node (lf 15100813465) (lf 117654858416180) (lf 15100813465) (lf 15100813465)) (node (lf 58829979639883) (lf 134702523547656) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859763) (lf 909828289194442764) (lf 1859763) (lf 1859763)) (lf 102263642062906)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116556688949255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 8053882932) (lf 15235113123) (lf 15235113123)) (node (lf 1495239061920104460) (lf 1103472078054785036) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056411) (lf 7969714098252183502870) (lf 2056411) (lf 2056411))) (node (node (lf 13758734477) (lf 7822257240352062128152) (lf 13758734477) (lf 13758734477)) (node (lf 129753983254668) (lf 981886980059775034) (lf 129753983254668) (lf 129753983254668)) (node (lf 14430134419) (lf 1130512368456482842) (lf 14430134419) (lf 14430134419)) (lf 3178785)) (node (node (lf 30238247673875) (lf 94564711301164) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653869361651925142) (lf 981901275455766612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853147) (lf 1130514568553513002) (lf 14832853147) (lf 14832853147)) (lf 3424599)) (node (node (lf 120409073901723) (lf 94566456541228) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505150469) (lf 123153758863456) (lf 55530505150469) (lf 55530505150469)) (node (lf 15906480301) (lf 828743704423596040) (lf 15906480301) (lf 15906480301)) (lf 83571944325144))) (node (node (node (lf 4630585349) (lf 9060614244) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109417990) (lf 918834386253217846) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8707854109071898083468) (lf 1130517865075179532) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2105569) (lf 8781623044573571514400) (lf 2105569) (lf 2105569))) (node (node (lf 1433759) (lf 8043735262827291246616) (lf 1433759) (lf 1433759)) (node (lf 16040452263) (lf 102262098411578) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 1103496268653133856) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3309867)) (node (node (lf 7896026205551422750854) (lf 7822257251347178405932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015911211163) (lf 116555749605460) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101288655) (lf 138002668585008) (lf 15101288655) (lf 15101288655)) (lf 3424613)) (node (node (lf 2214846487) (lf 954865381221548084) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504854511622) (lf 7517061222) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1958062) (lf 6272631650169745866760) (lf 1958062) (lf 1958062)) (lf 102263641554996))) (node (node (node (lf 1105927) (lf 9060728938) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 100064014663734) (lf 1400875) (lf 1400875)) (node (lf 1958095) (lf 1130512368053829652) (lf 1958095) (lf 1958095)) (node (lf 3178761) (lf 1071957877793341482) (lf 3178761) (lf 3178761))) (node (node (lf 10805715085) (lf 981868288764755992) (lf 10805715085) (lf 10805715085)) (node (lf 3691405331) (lf 963882477154910284) (lf 3691405331) (lf 3691405331)) (node (lf 14430036119) (lf 1130514568150859812) (lf 14430036119) (lf 14430036119)) (lf 3350935)) (node (node (lf 84122774184073) (lf 954857685714108460) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325087) (lf 117655798054998) (lf 12819325087) (lf 12819325087)) (node (lf 15101272273) (lf 1130512370872401982) (lf 15101272273) (lf 15101272273)) (lf 3441009)) (node (node (lf 53328528793625) (lf 963886874261880884) (lf 53328528793625) (lf 53328528793625)) (node (lf 14027366537) (lf 1103466580228128776) (lf 14027366537) (lf 14027366537)) (node (lf 2023669) (lf 828743704692031500) (lf 2023669) (lf 2023669)) (lf 100064618643510))) (node (node (node (lf 10268844169) (lf 774702706307989528) (lf 10268844169) (lf 10268844169)) (node (lf 26941055131685) (lf 918836586081779770) (lf 26941055131685) (lf 26941055131685)) (node (lf 1008921229322190992) (lf 1130512368188047382) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3293455) (lf 8781623070961850581072) (lf 3293455) (lf 3293455))) (node (node (lf 14161207443) (lf 83570400739352) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 112158642569292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709622509781) (lf 1130512369261789222) (lf 123709622509781) (lf 123709622509781)) (lf 3375437)) (node (node (lf 7969714099905612644488) (lf 981879284283686956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5570601027) (lf 119854284456026) (lf 5570601027) (lf 5570601027)) (node (lf 195719848542244) (lf 1130517869235929162) (lf 195719848542244) (lf 195719848542244)) (lf 3219847)) (node (node (lf 10805780625) (lf 1008926169741606964) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233317385788735498) (lf 1103489669972656136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 5903633724897170210836) (lf 2023543) (lf 2023543)) (lf 112159246565452))))) (node (node (node (node (node (lf 155653) (lf 112159246712908) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 119854821228596) (lf 2885984291) (lf 2885984291)) (node (lf 981897982156300482) (lf 1130514566271811592) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8523800679) (lf 720657307461222420) (lf 8523800679) (lf 8523800679))) (node (node (lf 352267) (lf 963853888912785432) (lf 352267) (lf 352267)) (node (lf 3020251149) (lf 8265096210403906191418) (lf 3020251149) (lf 3020251149)) (node (lf 6107619411) (lf 1103512760656707606) (lf 6107619411) (lf 6107619411)) (lf 3277077)) (node (node (lf 46732801155093) (lf 83571340296216) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 112158240014412) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272277) (lf 1130522264866586662) (lf 15101272277) (lf 15101272277)) (lf 3211601)) (node (node (lf 1269787) (lf 1008900881645305900) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 119855224012890) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780391) (lf 1130534362313244752) (lf 65428391780391) (lf 65428391780391)) (lf 3441023))) (node (node (node (lf 1204359) (lf 119854821228555) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 8456552500) (lf 55528894341157) (lf 55528894341157)) (node (lf 112713566560397) (lf 134699570036748) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105589) (lf 8781532967083465801750) (lf 2105589) (lf 2105589))) (node (node (lf 385055) (lf 837753101628162072) (lf 385055) (lf 385055)) (node (lf 7449485359) (lf 1008908577824047162) (lf 7449485359) (lf 7449485359)) (node (lf 48933972369429) (lf 1103472079396962336) (lf 48933972369429) (lf 48933972369429)) (lf 3309861)) (node (node (lf 84023517438318590189256710) (lf 94566456131628) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416639129) (lf 1008922872817385556) (lf 12416639129) (lf 12416639129)) (node (lf 15101305051) (lf 16443179056) (lf 15101305051) (lf 15101305051)) (lf 3440987)) (node (node (lf 10403094669) (lf 94566456623148) (lf 10403094669) (lf 10403094669)) (node (lf 13758931139) (lf 123153758945376) (lf 13758931139) (lf 13758931139)) (node (lf 62129856929871) (lf 675614714117668872) (lf 62129856929871) (lf 62129856929871)) (lf 94567060504620))) (node (node (node (lf 4630814725) (lf 9060565094) (lf 4630814725) (lf 4630814725)) (node (lf 12416508069) (lf 954863184077553718) (lf 12416508069) (lf 12416508069)) (node (lf 5302214727) (lf 1103469879568367636) (lf 5302214727) (lf 5302214727)) (node (lf 3227907) (lf 101166210220070) (lf 3227907) (lf 3227907))) (node (node (lf 1140957193) (lf 954846691403137048) (lf 1140957193) (lf 1140957193)) (node (lf 1369155862660497452) (lf 102263037968442) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48934106488855) (lf 1130494776941264932) (lf 48934106488855) (lf 48934106488855)) (lf 3309873)) (node (node (lf 18143619768329) (lf 837764095804915756) (lf 18143619768329) (lf 18143619768329)) (node (lf 483381) (lf 116556689244244) (lf 483381) (lf 483381)) (node (lf 1008926177661403294) (lf 138001461477438) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3424615)) (node (node (lf 10805829787) (lf 102262098051124) (lf 10805829787) (lf 10805829787)) (node (lf 14564253893) (lf 8456700006) (lf 14564253893) (lf 14564253893)) (node (lf 62129856716849) (lf 1071957875511640072) (lf 62129856716849) (lf 62129856716849)) (lf 7113965575))) (node (node (node (lf 1122439) (lf 8456699915) (lf 1122439) (lf 1122439)) (node (lf 90068884532267570048622602) (lf 100063612059702) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 53331750395921) (lf 1130534358286712852) (lf 53331750395921) (lf 53331750395921)) (node (lf 3326217) (lf 909834889216999492) (lf 3326217) (lf 3326217))) (node (node (lf 936836693155217544) (lf 1008889886260592664) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12550824083) (lf 981896876067078220) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882133) (lf 1130534359360454692) (lf 66526426882133) (lf 66526426882133)) (lf 3260741)) (node (node (lf 119307817394327) (lf 954857687458938924) (lf 119307817394327) (lf 119307817394327)) (node (lf 860289795624386718) (lf 117655798104150) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 123709622460577) (lf 1103512763341062206) (lf 123709622460577) (lf 123709622460577)) (lf 3424627)) (node (node (lf 1297089471455674384) (lf 116555346772020) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 14564335753) (lf 1130493675550572552) (lf 14564335753) (lf 14564335753)) (node (lf 2023651) (lf 7674512144379207122956) (lf 2023651) (lf 2023651)) (lf 100064618807350)))) (node (node (node (node (lf 286727) (lf 963886877550231636) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 123152416636980) (lf 11476967587) (lf 11476967587)) (node (lf 119860593516738) (lf 1103512759717183496) (lf 119860593516738) (lf 119860593516738)) (node (lf 7986798647) (lf 972878684514615316) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887797105876965343236) (lf 83569729241112) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3020201997) (lf 954865383637680186) (lf 3020201997) (lf 3020201997)) (node (lf 6107586579) (lf 1130494776270176282) (lf 6107586579) (lf 6107586579)) (lf 3293463)) (node (node (lf 10268876947) (lf 819749693805723692) (lf 10268876947) (lf 10268876947)) (node (lf 135802102669463) (lf 963886875335639124) (lf 135802102669463) (lf 135802102669463)) (node (lf 1794139) (lf 138000118186026) (lf 1794139) (lf 1794139)) (lf 3375445)) (node (node (lf 10404369013426501148682) (lf 94565114347564) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14161633475) (lf 123152416669792) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801099) (lf 6051162634893771505672) (lf 61030076801099) (lf 61030076801099)) (lf 83571943833624))) (node (node (node (lf 1597587) (lf 123152819290123) (lf 1597587) (lf 1597587)) (node (lf 10773348923200854310916) (lf 8053981236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912724033677) (lf 1103486371706159116) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007261) (lf 828753601236353050) (lf 2007261) (lf 2007261))) (node (node (lf 1187975) (lf 8265060162915189489688) (lf 1187975) (lf 1187975)) (node (lf 4228243495) (lf 1008908579568877626) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 134700912214048) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3260711)) (node (node (lf 100615582834835) (lf 8043600165833586163756) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341803) (lf 116555749556308) (lf 4228341803) (lf 4228341803)) (node (lf 15101305045) (lf 134703328297008) (lf 15101305045) (lf 15101305045)) (lf 3375457)) (node (node (lf 14832279693) (lf 100062269456436) (lf 14832279693) (lf 14832279693)) (node (lf 14295801989) (lf 8456552548) (lf 14295801989) (lf 14295801989)) (node (lf 69826572574799) (lf 8781325793804024987656) (lf 69826572574799) (lf 69826572574799)) (lf 94565113888779))) (node (node (node (lf 10000375941) (lf 8053899275) (lf 10000375941) (lf 10000375941)) (node (lf 1515687) (lf 963870384271835190) (lf 1515687) (lf 1515687)) (node (lf 14027448519) (lf 1130496974890811412) (lf 14027448519) (lf 14027448519)) (node (lf 3318163) (lf 909828290939273254) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 8265105198911463276568) (lf 2214731785) (lf 2214731785)) (node (lf 1369155862660481040) (lf 8265096220299510841420) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14564384967) (lf 137999715532836) (lf 14564384967) (lf 14564384967)) (lf 3473717)) (node (node (lf 48930482233365) (lf 918828888695078956) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823216705591) (lf 1008923970986836054) (lf 69823216705591) (lf 69823216705591)) (node (lf 119861130412190) (lf 138002266783818) (lf 119861130412190) (lf 119861130412190)) (lf 3441003)) (node (node (lf 10671579287) (lf 981896874993221684) (lf 10671579287) (lf 10671579287)) (node (lf 1712327) (lf 8456700016) (lf 1712327) (lf 1712327)) (node (lf 974947) (lf 5534689831825006821388) (lf 974947) (lf 974947)) (lf 9060614196))) (node (node (node (lf 1122313) (lf 7822194189957278826520) (lf 1122313) (lf 1122313)) (node (lf 102816082649251) (lf 100064014827574) (lf 102816082649251) (lf 102816082649251)) (node (lf 12396716473473078771728) (lf 1130494776001740822) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3260685) (lf 972886383511928902) (lf 3260685) (lf 3260685))) (node (node (lf 1812127763) (lf 1008889887871205400) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 1008918473562914892) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526426882073) (lf 137999849750566) (lf 66526426882073) (lf 66526426882073)) (lf 3227975)) (node (node (lf 88520954912905) (lf 963864885371519020) (lf 88520954912905) (lf 88520954912905)) (node (lf 17181425848) (lf 117656200872022) (lf 17181425848) (lf 17181425848)) (node (lf 7181475939) (lf 1130517868833275972) (lf 7181475939) (lf 7181475939)) (lf 3408249)) (node (node (lf 1319071) (lf 981902372551442484) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 1130496974085505032) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 7231844329804901122060) (lf 2056403) (lf 2056403)) (lf 102263641915450)))) (node (node (node (node (lf 286739) (lf 116555346771979) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 6845923380) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1103464381473275916) (lf 42336231399437) (lf 42336231399437)) (node (lf 25233924214) (lf 720658406972850198) (lf 25233924214) (lf 25233924214))) (node (node (lf 112711552868493) (lf 83571339853848) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119165653132) (lf 963872581952913466) (lf 95119165653132) (lf 95119165653132)) (node (lf 14295916691) (lf 138001058578458) (lf 14295916691) (lf 14295916691)) (lf 3244315)) (node (node (lf 14295408773) (lf 963864884029063212) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322647) (lf 963886876946251860) (lf 135802505322647) (lf 135802505322647)) (node (lf 190221619118106) (lf 1103489672254357546) (lf 190221619118106) (lf 190221619118106)) (lf 3490133)) (node (node (lf 12550627475) (lf 94565114363948) (lf 12550627475) (lf 12550627475)) (node (lf 55530505150531) (lf 123152416686176) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630363545429098538) (lf 5534689829625983565832) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 963853888912556043))) (node (node (node (lf 872488965) (lf 9060532324) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 837769593363054646) (lf 1368103) (lf 1368103)) (node (lf 8707800064226900869260) (lf 1130512367516958732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1720444884563640382) (lf 972878685319921696) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1302663) (lf 918817894920978456) (lf 1302663) (lf 1302663)) (node (lf 12819226795) (lf 102262635266106) (lf 12819226795) (lf 12819226795)) (node (lf 117112149942421) (lf 1103489671583268896) (lf 117112149942421) (lf 117112149942421)) (lf 3195179)) (node (node (lf 6715326495144419672198) (lf 819749698234925100) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 32439015923739) (lf 116555749572692) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810645) (lf 134703730999344) (lf 1810645) (lf 1810645)) (lf 3514795)) (node (node (lf 120957017686156) (lf 100063611633716) (lf 120957017686156) (lf 120957017686156)) (node (lf 12027664488512300269574) (lf 8053981284) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 69826438291535) (lf 7674566185375712411656) (lf 69826438291535) (lf 69826438291535)) (lf 94567060717612))) (node (node (node (lf 13221666949) (lf 8053932039) (lf 13221666949) (lf 13221666949)) (node (lf 1351817) (lf 1008906380545622070) (lf 1351817) (lf 1351817)) (node (lf 1695947) (lf 138001058529300) (lf 1695947) (lf 1695947)) (node (lf 3514795) (lf 8781587019075087368230) (lf 3514795) (lf 3514795))) (node (node (lf 5436088337) (lf 963853890657894424) (lf 5436088337) (lf 5436088337)) (node (lf 3557187619) (lf 954875279242330188) (lf 3557187619) (lf 3557187619)) (node (lf 14430134471) (lf 1103489671851704356) (lf 14430134471) (lf 14430134471)) (lf 3522871)) (node (node (lf 10330573011789929414664) (lf 7896161321232462676012) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11732412989545260630046) (lf 1008923972731666518) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 193520556769312) (lf 138003206307928) (lf 193520556769312) (lf 193520556769312)) (lf 3342703)) (node (node (lf 1302679) (lf 112157702848564) (lf 1302679) (lf 1302679)) (node (lf 1630345) (lf 1130484879457419272) (lf 1630345) (lf 1630345)) (node (lf 811059) (lf 6124985642184786214924) (lf 811059) (lf 811059)) (lf 8456142855))) (node (node (node (lf 1188963496369373188) (lf 774702705502683160) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 102266125508770) (lf 918836585276473402) (lf 102266125508770) (lf 102266125508770)) (node (lf 15101206733) (lf 134702523662358) (lf 15101206733) (lf 15101206733)) (node (lf 3211535) (lf 1071975470918910040) (lf 3211535) (lf 3211535))) (node (node (lf 14161191059) (lf 83570937593880) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 112157300392012) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526963769369) (lf 1130507971215212582) (lf 66526963769369) (lf 66526963769369)) (lf 3162443)) (node (node (lf 119309428007061) (lf 981879283478380588) (lf 119309428007061) (lf 119309428007061)) (node (lf 1597507) (lf 119854821310554) (lf 1597507) (lf 1597507)) (node (lf 6913024067) (lf 1130517868967493702) (lf 6913024067) (lf 6913024067)) (lf 3506553)) (node (node (lf 1319057) (lf 117655261069364) (lf 1319057) (lf 1319057)) (node (lf 58829979607107) (lf 138001058430984) (lf 58829979607107) (lf 58829979607107)) (node (lf 1728691) (lf 936849886958714892) (lf 1728691) (lf 1728691)) (lf 102262634921995)))) (node (node (node (node (lf 1106053) (lf 116557293273172) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 8456536116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1495237412451287052) (lf 1130493675819008012) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056379) (lf 8781370837496880168982) (lf 2056379) (lf 2056379))) (node (node (lf 918828891648401540) (lf 7896044216647034552344) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 981886980462428218) (lf 1433647) (lf 1433647)) (node (lf 14698569923) (lf 1130514567479771162) (lf 14698569923) (lf 14698569923)) (lf 3211553)) (node (node (lf 30238650343447) (lf 94564845518892) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 1008922871475208276) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569931) (lf 1130517867088445482) (lf 14698569931) (lf 14698569931)) (lf 3490135)) (node (node (lf 120409073868947) (lf 94565517049900) (lf 120409073868947) (lf 120409073868947)) (node (lf 55531042021381) (lf 123152819372128) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906472108) (lf 7674512142180183867400) (lf 15906472108) (lf 15906472108)) (lf 83571944390680))) (node (node (node (lf 1409392645) (lf 7517011979) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 918834386655871030) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 1103500665357533196) (lf 1695823) (lf 1695823)) (node (lf 3162371) (lf 828753601907441700) (lf 3162371) (lf 3162371))) (node (node (lf 1695903) (lf 8265096191712208519192) (lf 1695903) (lf 1695903)) (node (lf 16040583343) (lf 102262635282490) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 1130517866417356832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3178801)) (node (node (lf 1253401) (lf 8043618180232095678508) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 116556286476372) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101255887) (lf 134704670638128) (lf 15101255887) (lf 15101255887)) (lf 3457381)) (node (node (lf 4228128799) (lf 1008908577555300404) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 8053932134) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040706222) (lf 738665108900970504) (lf 16040706222) (lf 16040706222)) (lf 116557292929076))) (node (node (node (lf 73735) (lf 9060679792) (lf 73735) (lf 73735)) (node (lf 58827831877675) (lf 100062672502838) (lf 58827831877675) (lf 58827831877675)) (node (lf 1712209) (lf 1130514567077117972) (lf 1712209) (lf 1712209)) (node (lf 3211529) (lf 118759604551728) (lf 3211529) (lf 3211529))) (node (node (lf 14026940557) (lf 981868289167409176) (lf 14026940557) (lf 14026940557)) (node (lf 12550856883) (lf 963882477557563468) (lf 12550856883) (lf 12550856883)) (node (lf 16577650839) (lf 1103496268921569316) (lf 16577650839) (lf 16577650839)) (lf 3547567)) (node (node (lf 101715094462613) (lf 954857685848326188) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292335) (lf 117656200708182) (lf 12819292335) (lf 12819292335)) (node (lf 17248821465) (lf 1130514569895690302) (lf 17248821465) (lf 17248821465)) (lf 3457393)) (node (node (lf 53328528744465) (lf 981901273039798324) (lf 53328528744465) (lf 53328528744465)) (node (lf 1777861) (lf 1130488177992351752) (lf 1777861) (lf 1777861)) (node (lf 2056437) (lf 7010429357724455305228) (lf 2056437) (lf 2056437)) (lf 100064618659894))) (node (node (node (lf 1187977) (lf 774702706844860440) (lf 1187977) (lf 1187977)) (node (lf 3288703019) (lf 918836586618650682) (lf 3288703019) (lf 3288703019)) (node (lf 1728595) (lf 1130514567211335702) (lf 1728595) (lf 1728595)) (lf 3326223)) (node (node (lf 12013756563) (lf 83570937610264) (lf 12013756563) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 112158239932492) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384981) (lf 1130514568285077542) (lf 14564384981) (lf 14564384981)) (lf 3391821)) (node (node (lf 7969822190145161576596) (lf 981879284820557868) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 5033746499) (lf 119854821326938) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1103500669518282826) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3416479)) (node (node (lf 15100813465) (lf 119853479051316) (lf 15100813465) (lf 15100813465)) (node (lf 120410416455883) (lf 1130511267736879112) (lf 120410416455883) (lf 120410416455883)) (node (lf 8523817079) (lf 675621311187435540) (lf 8523817079) (lf 8523817079)) (lf 112159246598220))))) (node (node (node (node (node (lf 286725) (lf 112158239719435) (lf 286725) (lf 286725)) (node (lf 2886000675) (lf 119855223881780) (lf 2886000675) (lf 2886000675)) (node (lf 113263389532354) (lf 1103496267042521096) (lf 113263389532354) (lf 113263389532354)) (node (lf 8523800663) (lf 7674566191972782178324) (lf 8523800663) (lf 8523800663))) (node (node (lf 614411) (lf 981868287690702872) (lf 614411) (lf 614411)) (node (lf 3288703013) (lf 954865382295502906) (lf 3288703013) (lf 3288703013)) (node (lf 5839151171) (lf 1130534358420930582) (lf 5839151171) (lf 5839151171)) (lf 3162391)) (node (node (lf 10182836929063844724740) (lf 83570937692184) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 105015777091735) (lf 112158642733132) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564368537) (lf 1103512761730449446) (lf 14564368537) (lf 14564368537)) (lf 3244369)) (node (node (lf 50031738740763) (lf 1008900882047959084) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624729795) (lf 119854821408858) (lf 13624729795) (lf 13624729795)) (node (lf 61029808136231) (lf 1103512765085892696) (lf 61029808136231) (lf 61029808136231)) (lf 3473791))) (node (node (node (lf 1335431) (lf 119855828156506) (lf 1335431) (lf 1335431)) (node (lf 55528357404677) (lf 7517061172) (lf 55528357404677) (lf 55528357404677)) (node (lf 121509793849485) (lf 137998104920076) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105581) (lf 8781587010278994346006) (lf 2105581) (lf 2105581))) (node (node (lf 647199) (lf 837753102030815256) (lf 647199) (lf 647199)) (node (lf 3154468903) (lf 1008908578226700346) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 1130493677161185312) (lf 46734814781461) (lf 46734814781461)) (lf 3162407)) (node (node (lf 84023517546404981246148614) (lf 6863008545114027376684) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 1008922873220038740) (lf 12416639129) (lf 12416639129)) (node (lf 14832853205) (lf 16845832240) (lf 14832853205) (lf 14832853205)) (lf 3473755)) (node (node (lf 10805747853) (lf 94566456688684) (lf 10805747853) (lf 10805747853)) (node (lf 14295802051) (lf 123153759010912) (lf 14295802051) (lf 14295802051)) (node (lf 62129856929839) (lf 828744803935240200) (lf 62129856929839) (lf 62129856929839)) (lf 94567060521004))) (node (node (node (lf 9463472261) (lf 7114375179) (lf 9463472261) (lf 9463472261)) (node (lf 11208532105) (lf 954863184614424630) (lf 11208532105) (lf 11208532105)) (node (lf 7449731147) (lf 1130491477332590612) (lf 7449731147) (lf 7449731147)) (node (lf 3252619) (lf 855785095410728998) (lf 3252619) (lf 3252619))) (node (node (lf 2214731789) (lf 954846691940007960) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 102262635364410) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104419557713788998) (lf 1103475378200330276) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326257)) (node (node (lf 48930482233367) (lf 837764096207568940) (lf 48930482233367) (lf 48930482233367)) (node (lf 483373) (lf 981902373625217110) (lf 483373) (lf 483373)) (node (lf 123159933796510) (lf 134703329247300) (lf 123159933796510) (lf 123159933796510)) (lf 3457383)) (node (node (lf 10805829783) (lf 102262634922036) (lf 10805829783) (lf 10805829783)) (node (lf 1630405) (lf 8053981290) (lf 1630405) (lf 1630405)) (node (lf 202317723713616) (lf 8781532959386884407304) (lf 202317723713616) (lf 202317723713616)) (lf 9060565044))) (node (node (node (lf 1237127) (lf 774702702281457688) (lf 1237127) (lf 1237127)) (node (lf 90068884532267569981440010) (lf 100064014712886) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192721) (lf 1130488178931875862) (lf 62128917192721) (lf 62128917192721)) (node (lf 3178765) (lf 936856486981271620) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 1008889886529028120) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 981896876469731404) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603545) (lf 1103475378334548006) (lf 48934106603545) (lf 48934106603545)) (lf 3342661)) (node (node (lf 101715094462601) (lf 8043744281021662281772) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819308705) (lf 117656200757334) (lf 12819308705) (lf 12819308705)) (node (lf 9445746396616225063072) (lf 1130534361105285182) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3506547)) (node (node (lf 10625756950164884619280) (lf 116555749425204) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1712265) (lf 1103473177297993736) (lf 1712265) (lf 1712265)) (node (lf 2023635) (lf 7969660049559096819724) (lf 2023635) (lf 2023635)) (lf 100063611633675)))) (node (node (node (node (lf 155659) (lf 116557293060180) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 123152819290164) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 1130534357481406472) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 7674755343157132083220) (lf 7986667575) (lf 7986667575))) (node (node (lf 81000834017446539126980612) (lf 83569997676568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 954865384040333370) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 1130496975293464602) (lf 14430150867) (lf 14430150867)) (lf 3490073)) (node (node (lf 14295408787) (lf 837764092583641132) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 963886875604074580) (lf 105015642841239) (lf 105015642841239)) (node (lf 50033349713947) (lf 134702523826218) (lf 50033349713947) (lf 50033349713947)) (lf 3391829)) (node (node (lf 85232590957989897410068490) (lf 94565517000748) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235375299) (lf 123152819322976) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 6272523563778688778248) (lf 61030076604459) (lf 61030076604459)) (lf 954846692946640920))) (node (node (node (lf 1597603) (lf 123154362990688) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 8456634420) (lf 11611185315) (lf 11611185315)) (node (lf 130305886822541) (lf 1130507969470382092) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941725) (lf 972878684917268506) (lf 1941725) (lf 1941725))) (node (node (lf 1302673) (lf 918817893578801176) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 102261427306554) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 137999447097376) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3309863)) (node (node (lf 100615985504407) (lf 8264961094718503436332) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341787) (lf 116556286427220) (lf 4228341787) (lf 4228341787)) (node (lf 15101305037) (lf 138001863180336) (lf 15101305037) (lf 15101305037)) (lf 3408225)) (node (node (lf 120957017735316) (lf 100062403674164) (lf 120957017735316) (lf 120957017735316)) (node (lf 117111747289221) (lf 7517061220) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826572574767) (lf 5903651732698609958920) (lf 69826572574767) (lf 69826572574767)) (lf 94567060602924))) (node (node (node (lf 11074117765) (lf 9060728934) (lf 11074117765) (lf 11074117765)) (node (lf 1368201) (lf 981884782378696758) (lf 1368201) (lf 1368201)) (node (lf 1712335) (lf 134700106907668) (lf 1712335) (lf 1712335)) (node (lf 3350935) (lf 936849888703545382) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 963853889852588056) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 954875277900152908) (lf 1466419) (lf 1466419)) (node (lf 16577667287) (lf 134702523777060) (lf 16577667287) (lf 16577667287)) (lf 3522869)) (node (node (lf 48929945329673) (lf 918828889097732140) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823216705567) (lf 1008923971389489238) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 134704134553680) (lf 1843297) (lf 1843297)) (lf 3457387)) (node (node (lf 12819095707) (lf 1008918473160097844) (lf 12819095707) (lf 12819095707)) (node (lf 14027382921) (lf 1103458883646619656) (lf 14027382921) (lf 14027382921)) (node (lf 974931) (lf 5682263784414951669772) (lf 974931) (lf 974931)) (lf 7516618763))) (node (node (node (lf 9739988966106397196292) (lf 7895981166252251250712) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654370) (lf 7822338323837052616762) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14027448525) (lf 1130496975025029142) (lf 14027448525) (lf 14027448525)) (node (lf 3293453) (lf 936859785516154954) (lf 3293453) (lf 3293453))) (node (node (lf 10134659219) (lf 83569729634328) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1008918473831350348) (lf 1499191) (lf 1499191)) (node (lf 66526963769429) (lf 134702523793446) (lf 66526963769429) (lf 66526963769429)) (lf 3260743)) (node (node (lf 101715631349909) (lf 963864886311043116) (lf 101715631349909) (lf 101715631349909)) (node (lf 140750240546976) (lf 1008926171352268890) (lf 140750240546976) (lf 140750240546976)) (node (lf 6778806339) (lf 1103500669115629636) (lf 6778806339) (lf 6778806339)) (lf 3424633)) (node (node (lf 10805780625) (lf 1008923970718318644) (lf 10805780625) (lf 10805780625)) (node (lf 58829979623499) (lf 134699301601288) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056371) (lf 828753600296828940) (lf 2056371) (lf 2056371)) (lf 102263641948218)))) (node (node (node (node (lf 548883) (lf 116557293158484) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 7114358836) (lf 15235080355) (lf 15235080355)) (node (lf 44535388872717) (lf 1130485979237498892) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161176) (lf 828750302432985110) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11610988677) (lf 819738703118647320) (lf 11610988677) (lf 11610988677)) (node (lf 129753983303844) (lf 963872582355566650) (lf 129753983303844) (lf 129753983303844)) (node (lf 14698602707) (lf 1130507970409906202) (lf 14698602707) (lf 14698602707)) (lf 3277083)) (node (node (lf 954846693886673028) (lf 981879282806980652) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7010591510958326464662) (lf 981901274113589332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 1103490771766001706) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3359063)) (node (node (lf 14698111123) (lf 94565517017132) (lf 14698111123) (lf 14698111123)) (node (lf 55531042021443) (lf 123152819339360) (lf 55531042021443) (lf 55531042021443)) (node (lf 1630363545428901930) (lf 5903624711100845686792) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 83571944226840))) (node (node (node (lf 1409359877) (lf 9060565092) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 837769593765707830) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8707854109071898132620) (lf 1130514566540247052) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 210015244697662) (lf 1071957877122252832) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1433735) (lf 918817895323631640) (lf 1433735) (lf 1433735)) (node (lf 16040452267) (lf 102263037919290) (lf 16040452267) (lf 16040452267)) (node (lf 121510599237781) (lf 1130512368859136032) (lf 121510599237781) (lf 121510599237781)) (lf 3244331)) (node (node (lf 7895918115861830975622) (lf 819749698637578284) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015911276715) (lf 116556286443604) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810637) (lf 138002265882672) (lf 1810637) (lf 1810637)) (lf 3375461)) (node (node (lf 1302559) (lf 100064014286900) (lf 1302559) (lf 1302559)) (node (lf 12027736546106338197510) (lf 8456634468) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110620845065368920025317422) (lf 7969714090555602108424) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 94566456066059))) (node (node (node (lf 13221798021) (lf 9060679786) (lf 13221798021) (lf 13221798021)) (node (lf 1515657) (lf 100063075139638) (lf 1515657) (lf 1515657)) (node (lf 16040714443) (lf 1103486372243030036) (lf 16040714443) (lf 16040714443)) (node (lf 3547567) (lf 936842186350526506) (lf 3547567) (lf 3547567))) (node (node (lf 5436219409) (lf 963853891194765336) (lf 5436219409) (lf 5436219409)) (node (lf 3959873587) (lf 954875279644983372) (lf 3959873587) (lf 3959873587)) (node (lf 14430134423) (lf 1103490771363348516) (lf 14430134423) (lf 14430134423)) (lf 3277119)) (node (node (lf 10330573015638421454856) (lf 8043735273822407524396) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12819325111) (lf 117654858530902) (lf 12819325111) (lf 12819325111)) (node (lf 193520556703776) (lf 134706147819630) (lf 193520556703776) (lf 193520556703776)) (lf 3375473)) (node (node (lf 1564831) (lf 112158239719476) (lf 1564831) (lf 1564831)) (node (lf 14564335813) (lf 1103464381204840456) (lf 14564335813) (lf 14564335813)) (node (lf 679987) (lf 6272559594774731063308) (lf 679987) (lf 679987)) (lf 9060728884))) (node (node (node (lf 1188963496839159814) (lf 774702705636900888) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 102266259726498) (lf 918836585410691130) (lf 102266259726498) (lf 102266259726498)) (node (lf 14027432081) (lf 138001058545686) (lf 14027432081) (lf 14027432081)) (node (lf 3244303) (lf 8781587032269226901566) (lf 3244303) (lf 3244303))) (node (node (lf 10403111059) (lf 83571340247064) (lf 10403111059) (lf 10403111059)) (node (lf 11437260579116744491030) (lf 112157703045196) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12691792317210438565912) (lf 1103489671985922086) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3195211)) (node (node (lf 119309428072601) (lf 981879283612598316) (lf 119309428072601) (lf 119309428072601)) (node (lf 4765294659) (lf 119855223963738) (lf 4765294659) (lf 4765294659)) (node (lf 15235301538) (lf 1103500669249847366) (lf 15235301538) (lf 15235301538)) (lf 3539321)) (node (node (lf 15100813457) (lf 117655797940276) (lf 15100813457) (lf 15100813457)) (node (lf 99739700883462732043010058) (lf 1103486371437723656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9224480056518695862450) (lf 972878683977744396) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 954875280248963148)))) (node (node (node (node (lf 1204357) (lf 117654858416139) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 7114375220) (lf 1351717) (lf 1351717)) (node (lf 1495239061920055308) (lf 1103473177566429196) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2105595) (lf 828753600967917590) (lf 2105595) (lf 2105595))) (node (node (lf 139271) (lf 837753100285984792) (lf 139271) (lf 139271)) (node (lf 3288719403) (lf 981886980865081402) (lf 3288719403) (lf 3288719403)) (node (lf 14698569875) (lf 1103496268250480666) (lf 14698569875) (lf 14698569875)) (lf 3244321)) (node (node (lf 47830836387863) (lf 94565113954348) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 1008922871609426004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569883) (lf 1130522265135022122) (lf 14698569883) (lf 14698569883)) (lf 3277145)) (node (node (lf 981886983952621714) (lf 94566053920812) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11953868503918561476612) (lf 123153356243040) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1957999) (lf 7969660047360073564168) (lf 1957999) (lf 1957999)) (lf 83571944439832))) (node (node (node (lf 2483134469) (lf 9060679780) (lf 2483134469) (lf 2483134469)) (node (lf 12282290339) (lf 918834387058524214) (lf 12282290339) (lf 12282290339)) (node (lf 5436465227) (lf 1130534357749841932) (lf 5436465227) (lf 5436465227)) (node (lf 3187075) (lf 972878685588357156) (lf 3187075) (lf 3187075))) (node (node (lf 1695919) (lf 954846690597830680) (lf 1695919) (lf 1695919)) (node (lf 1071961176664260774) (lf 102263037935674) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9003002017000365523092) (lf 1103512761327796256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3211569)) (node (node (lf 18143619768341) (lf 8264979109117012951084) (lf 18143619768341) (lf 18143619768341)) (node (lf 1126004372998078618) (lf 116556689129556) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14698602703) (lf 138003205521456) (lf 14698602703) (lf 14698602703)) (lf 3506533)) (node (node (lf 2080595991) (lf 102261292744756) (lf 2080595991) (lf 2080595991)) (node (lf 14430036163) (lf 8456585318) (lf 14430036163) (lf 14430036163)) (node (lf 16040706222) (lf 828753600028393480) (lf 16040706222) (lf 16040706222)) (lf 117656804573236))) (node (node (node (lf 188423) (lf 8053981195) (lf 188423) (lf 188423)) (node (lf 58827831894059) (lf 100063612026934) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412365) (lf 1103496267847827476) (lf 53331750412365) (lf 53331750412365)) (node (lf 3227913) (lf 130854232637488) (lf 3227913) (lf 3227913))) (node (node (lf 10805715081) (lf 981868289704280088) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 963882477960216652) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 1130517866685792292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3178821)) (node (node (lf 119307280507029) (lf 954857686116761644) (lf 119307280507029) (lf 119307280507029)) (node (lf 12819292319) (lf 117655798071382) (lf 12819292319) (lf 12819292319)) (node (lf 15101272225) (lf 1103496270666399806) (lf 15101272225) (lf 15101272225)) (lf 3482023)) (node (node (lf 1297054836638023696) (lf 1008922871206674484) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14564237449) (lf 1103469878763061256) (lf 14564237449) (lf 14564237449)) (node (lf 2007251) (lf 7231790286609372577804) (lf 2007251) (lf 2007251)) (lf 100064618692662))) (node (node (node (lf 1253513) (lf 774702707247513624) (lf 1253513) (lf 1253513)) (node (lf 26941055131661) (lf 918836587021303866) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 1103496267982045206) (lf 5839167571) (lf 5839167571)) (lf 3178773)) (node (node (lf 7748434236364146507923) (lf 83571340263448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503480342) (lf 112157703094348) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441764505) (lf 1103496269055787046) (lf 119311441764505) (lf 119311441764505)) (lf 3457357)) (node (node (lf 7969822186296669536392) (lf 981879285223211052) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 13356277955) (lf 119855223980122) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 1130522267282505802) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3359103)) (node (node (lf 15100813457) (lf 119853613269044) (lf 15100813457) (lf 15100813457)) (node (lf 120410282221763) (lf 1103490769484300296) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 828744804740546580) (lf 8121147495) (lf 8121147495)) (lf 112157702848519))))))
set_option maxRecDepth 524288 in
private def p30696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18746888f7f860a3bfa7bec06f000a048a7bdc0d708863d92164c2c901553de6064803f1eef022c1618f758cd23dce3bd86be9ee3112c0604f699ed202aa7b7c7690d113db63448f6b8ed219da7b4c6791ecf3acc09145eb849217aa7b2c0ab0b8a0b2633d82c90d8b19343624f5980120eda006c2a50c360b0c78a86bd001a017c031863f18de31ec3598ebb04c6163c63e4eb1810602146474cd181ae033c6044c77809e08ca2f5c2b91ab201a40f286210c3e18742f785ed052e3d640eb8365060a0c447aa83730182068c0d380ff19a2344463b8d27192a0aac0df8083087a17b42f5805f1e2a035c0678d5117ea011c225844d013a3ac421683909ec7324c0df8c7299a3349c668827b1a213d863bc86869ebf017c01c80cd028a3d760378f5b81563c46788865a8d2f1d4c34b4f598572187411f8efe9eab187c06d83729ab318747aa41e58c4218740f28d59012a0ae414b8f55842609da04acd5919ca3424101806103ca09e4310861d012a028405281b71a860a5c15a836505de3d6278eceb9058502566a18d591a12079413c86210c3a0a5c15a827700563d1c6518083012a3d340698f1c812b187415a8277004e025421e81d701813d361508f4580c23c526acc1d71ab13cfe13c82c29e6b3cd43534f038d7a0b0a6accf1d1e0635646074f039eaa0ae468480b71a863d147a681e51a860a3c6918207053e0bbc79f8f029ab309446ac4f5985863ae411b4f578ef21a9a7aac1d90c3e3d4e30e83651ea30c8c1b94f4f8ef61a4a7a6c1e51e33188430e829905360ad4784409583ca188430e80b1012a0a6414d8f09841a09da04ac1e51a863c2405982790c3e186c04a80dd01b603642048d8519820dcc6078d811e320c1402e80871a120a843254f4b8ef21ba27a4c18b01561a4c7a0c77b0ce907960f28d589e771a6c0f04f0b8bde178c0338069063a3c2a0f2c1e500ca02dc607836719823d046a141e586ce350c7908d2303ca09ec6728f3b198209446078f4183ae18741b28307060a321c68481451e813d1e0e78f049e7707947908d2301760ae46848d4304f6339479d836719823d141288c0e9e8b3d0409e814b028a31946438f4381de04d27a0c0d31e3201840ef869f0c8e197c03b4f3b9e42348c0f28d4304f6339413f8c3f05723424103829d05de0c1c6438251181e3cfc66081a3034e3cea79fc061046e1a9c31f865b019e3c6479f8145000a01ba79fc061028a048c11b8f3d8d161d4c3564f3b994603b40df806118ca09446078141006e033c79cc12300de3cde3438f358ef2196a799c77b0d013cbe3c0876083cb3c840f28d229e3f3a6c1b941e59e5e075c78f861b010a3ccc05f829d057234246a1806103c93cce0428f1f0c3a0d9417783111a12018410382a7046e1a9c31f86bd1a860b0c06180671a86192c06480cf1b0a30fc6078047018211bc04e4f3188461022797cc8700be075c78f861b1e5e02fc14e82b51a86348c04281e49e5f075c30e836506463562796c68d040e08dc795c64d0d5d3ca63c1874b8efa1d2a793c0d503bd3c9635780ab0c9a19ea791c61d0c363c5a790c61d056a09ca78fcf191e3b33041b38d589e3306dc30e861b037206ec78c4f1b840e08da781cf03190d3c666438ca31e2f03dc0cf41e583ca33043258e9b1b093c5616180ab1e271af4788c7790ce5192e30d80d705861af431f8673015610fc2208f0c83cb186c06982c30d86192c35085490a9e0792787c61d1dfd3c366bc8ebb1b013c2e30e80b5016e0d92784c61d0ebb02bc05883648ca7194c3ae4f078bfa196431a4f058c3a186c0cf4e8b8bfa3a2a781c3071ab13c0605f85489dff075c1b246d58bf20ea429984ba8caf195c36a4215842a085c2fb4edb8a6e3b6a77ec4ad0e2a185c32ac6550ee93bee77786598cb21dfa77cc5fd0c6d3bde3b686cb8efa1b2a32cc6590ed6185a73dc5a31cf53bd62fe86169de73abc0184ef18e2212b2777c6090c6d1b463c086d09ddb154c387877d0e5d3bae08981ae9dd312142894ee78bf2123c27f8535022612f2772c12105f51d963b285d88e231dc4388468f8caa1a3a771c70d0e431e043904ee183f2159a328c6510da60bea76fc70d0e2f1e0438b4edd8c3a0cfc1a082e304e115de015802d0aed07de29b809303ee06c276dc1f5012606c276cc60f09d63b5e09084c89dab0acc1384ed389021234768c39f00361b7c3bc863c9d9f18cc2e3877f0f021d5a766c6131d97154c764c76f0ee21cc2763c47f09553b16107820d06853b0e19f8343041a3b0615a82709d7b116475e4ebf89b6135407f4e99870e3a6275ec4cd1d4d3aee229838708193ae635387790d790d0e30e83429d6f11640ea84db0a89000600480050002110426283b5024a3ad63778eb38ea61a2a758c0b900613abe10782110bed3ab622a840c9d57116c0604ea9889e3a9e0e585449d4b143474d4ea38a5e10ea750c61d15893a7e3748e9d8ef21c0a74cc4530809151e1c08e988a87151c05e85429d37072c2b0844f0a913a66210844b08093a5e30184f50c2d3a5629b86309d2718542bd8e918eda1ce63be87389d1f0fbc28b4e8d88e611e40604e8b8c2a18d43b58e898f021dfa743c60109da185a742ce85164613945a84e8589d213bc5884e838c06185a740c493092a00c273fc2130566090a73ec4850a21) (ReplayFast.packedGroup 6 0x3c8c758809f0bd609f419a4fb38ce61acc055818704cd3a8630d8b850b522e022c2ce890e6d160e3218d748a1f190c61a43358b061614103858f054a188430d82630d6618fc35e82c50b5226845c28ea1052e143c19a821f17663ec62bd8f2f8bb23cbc39b4fa983a6027c0f281ff19d2161c3218d18813f074c321809e9e170f547854f79810a01841038f7904c61aa47c9c77b0d693dae0e986429eab3dac3554f1f83f20dca5dfc0611ef1190e22c8f92858309ec13c80851f2a0a9430f861b0b8a2afc160825d177e2de47d485ad01ba3a9432180ab030e322c1298f1e8c8702147ca86750cee190c32386f70d563de467d8cfd198a0df41fc804f1ea93ea60428f951a0235d46508f7908923ecc3554fa38b462dfa7bfc5a31efd3e2e028809c9e17187415a82731f523c6255fc61d157e168c55c464d808e01240d9409f83fe3e540e98f2303ca17ac15286230c3a186c04f8f191e423ac43268c2319d23464064844918322fb41f38d1d0b8a2dec55d8f8b1f4a0d9c0d84c19806a23ec03982390cb6006431f86e9076d19360e98f23013e3c640ff81e50bd60a943268c191f463c2c13f89951f3b266c2d189969e173e546108c3517a23de422488fa9833186c06980c91d363062326cf9d01ae032461d409f83fe074c79185eb03ca027c7d48eb11f6219346688f9c8c9b1934752c44b1e151936152861b1f6a193406980cf17c23014752858f16f13ed622384491ae519367ca861d0c36193467d8c9b1ae63de42c786ab15722de47d9c647030e3eaa326cfb31ef21abc47d864d180a1bc47b14fb38c3a186c6468cfd0b1e0df455c8b79076e061c327c6f30156193c33e48fb8d4e1abc31f864d0cb61bc447d4fb183fe3ea47ca81d31e4607942f582a519d234645f68449019e3e1406e8fb1017e3c2c68d837d076e1ba4378863f0c9a196c3578073000e08e27d8c1d300ce3ebe22780c09f5b191c7d5c67701553ea60e9861d056a09cc1b2828f060e09627c2ccd1054a187430d8eb1191e346468e8bed089217145bd8abb030e3d6605586730cee18fc323865b0dda23ee7ac8072813f07fc0e98f2303ca17ac06c809f1f460f9c7c288fa9f4f1da43764fa5856a34427c5c1d31e4618741b282ef05961af431f86730d4e02ac11d8f8a966b0a3c13948fb80fe23ec31185ed0bba095c1f083e909762f0459a84f31aa93e167ca82a50b8a35d42248f849f470f9c7ce4fa19ef20edc7cfc6af0e561bc27cecf951f113e6e30e8bbb157609741634f9580c2018c67d4f89810a0a9430e861b1f12110c2e28bbb16f62aec12e82c70d7a18fc33986a701563de47c5c18719193e2630d8d011aea3de42248f8a813f03640ff81d303ca17ac152861b013e028c06980d71f120f9c6808d751ef23e2e357864d0de20edc1dd837d098635ec22a854c9f13074c033861b1f0a113c74d80c1056a32aa7c2c1d300ce187468e8d011aea0ad41b280c105de115411d8d7b0d5e0df432686f1076d3e0e10082769ef3081c11c4f6386fa0eda657ccaf1d3634ea7aac40f01393c2e30d8f308bd717ac7858bf1019a3e2a785c2571a4d34be30f83728bd707947c481ff19da0abc2f581b703a6073c0e48c9301063e0a2f5c5eb03fe33b40f28f9b1a5e343478580bf1eaa3d8c7c24f55840e0abc0308f550472161c7c98d329eab3e2415780610c361aac35786470c9a19dc37880ab1f2a32bc74d8f791a753c2e0ff8ced03ca17ac6978d0d040e3e6c7c482af00c2187430d85ef0bc60d9419182ef1e163d5418e823701823c8c3558c930c8e19dc055845908aa34cc69b85870b1e2ae40c38b789a5f3e2467682af00c2187415a8273051e0d9413b832305de080412c82370d5e19341f083d50de234bc69983770b0e0eda7cdc61d010602146498d0d1e0a0ad47ccc02b04ed3e167c482af1f0a3e0e693825304ae3e0a7c7c0610c3a08dc78d82011a1a3e3615a82769ec73e547b18f81834632ba2f5c1e51f1207fc67682af00c2187430d8f19184e3c840408d0d0bd63e347c78f8101560d9405f8f95195e3e5e0fc85489f2b06e40dd8c931e4631ca7c9c61b1f23136c2a64f8f840e020415780610c3619d433b86430c8e1ad435582390b0e34cc75d8d370b1e098c1418ccd04a6349a7c6cc27018e3e2e6578f8586ce349a2f5c1ff19da3c647908d0d040e309c0f28f89055e018417782370d56191c33b85eb1f0302040db81c90156031c65745eb9f0234ec6768f191e42343410382af00c20bbc11b86ab0c8e19dc61380811f1217ac05580c71f0a32ba7c4c61b088e11247c3cd371d7634ca7c2c61b1d3517ae30d85eb1e46324c0dc8e9b195d3e066768f191e42343410382af00c20bbc11b8c270bd601840408443055e1aac3238677019602ac0db86af0c9a1bc435486430dee3de422a84591a6e34cc2c7841306fa0fe27bcc44300c2186c2a684c309b634cc2c383ba8bd717bc2f18323063907fe0f2861d057217ac78c8f8103fe06dc1b283231a4e187c1b982ab010a186c615827f1d363dfc2e282491ef2337a7bfc9971f0a26720ffc1e51f0217ac78c8f21057201a430e8f7f03920d9c1b283111a4e30ac30d800d087a03040ff85489f0b16c44d24f7f8c3e0dcc15c861d1efd3e0e6578ccd17e23d7c639400d810a09fc064800c9f0317ac78c8f210572)) (q (ReplayFast.packedGroup 6 0x4d401582771f753e0e030861d1e3608dc7c18c8e9f2f26841a689309f2b0d1c30e834913853de630f836c9ed707e41b84f678c0e18da7a6cd5d088e359a791c61d1e453d1e0e783649e4709d4139802b01763c12790c03b00e53c3e0e68f229e1700d401b8c2f034a3162623c1450282311c0d18c12885b10b404e477f8f021dfc77c46818d021dec32e4d6b991e163c64e4d4b800e01ca697c0e308a20302688c45b0a91337e0068cc9857a32de22d85c28d5b019c0e98307026916d67b380610cf21ab405585b5047932a63bc86b29857156c26f4c1d8c36346c75d8d1898331da43554c0198de31345f68bfd8282048a5f2c0cf01922f425ddc69f0c8f1da432f463f80c23e522f5c58f19f90bd60a281de858b186c223844919fa3aec67d420980be02ac7b6812a813f130c2a6400d801a07fc6648cfd03ca17ac04f8f6b05ea33a4042861b1d7633ec2248c6d054a0d9c7858ca8801b027c0f285eb054a07fc30d8061041234bc16280bf056a18fc75d840d005a0dd47a3800d18f631bc22485871f410036758861b1d7601841528d111a96325410384490b0e06fc11c800d0d5630ac3238ea50cee354452ec0d7015518fe1048cc91a990826129820885eb187430d82b504ee00bc78742c1879235aa104ccc9013e07942f582a50c36095c1048ebb18fa336c60280cf00720b0416180610d82191c32f806f028a0d9c65c42c184f209ec7908d1a8413095c0308cc9013e07942f582a517760b0466d8cd917ca3d3422485870c7e337c2e288fb047208ec5d48bc104120bd4749463f97ca33640308ea518323072160c1e50bd6332403082a503fe080c1608c05066a3ed46b980cf14b90b060f285eb013e2eec19482c10c7e161c2d085b1180232dc484463f8bd63d34101806103ca0a9411c86a70c7e196c5fe8c01007201bc65bc14506ce32da7a6c0cf019233447528bd097fb079422486a70c7e1af433385eb0c3623ec7bc8ea50896151c5e8840917fa020414480411e993de60f285eb054a30242e282c71f3609e47908bec9e9b103c0474bbb80c20a946358bd918f6080c06784490b0e297647d82388583332404f81ff0c3a186c1608a5d18fa3d346374a5d8582332404f85eb03fe079430e861b177629746748f4d856a09dc162802f1a5e3c3e2068323194f02f41b24a5d8bde178c52e831d1f4a3c3a52ec61b1d76017c152832906460d9c78780bf056a103468c8cab005a0dd4224858701a606ec7a38a5d11f204841de86ed1d623eb25ddc61d1a360ad41628d2f06463bfa160ccc9194e35340ff809f194e34bc16280bf03ca17ac30d840d005a3d1c678861b1d760a947a68c7b0b0e2eec7bc82c104fe305a7a6c25b054a352c64a84490b0e06fc0068bbb1ef20b046154ca786ce329a61ac61b1d76102461a84231ae9329e0428cc9013e07942f582a503fe186c6538cfd18da32a475d8f0b089233ea653c5eb04ae3c6412980851992027c0f282a50c363ecc13d8c6b19b6329c75d81bb19b211247a64f1981a6033c5f04cc98bd63e5c66480d3019e0d9c7dc4cc983ca33242c78fa91f2e3c6422380870bd60a947a681bb1f6609ec1b38ca784a6329a7d9c20704c63c0e359863f1e053d3613e8f4c99933ea47cb81e5088e021c2f582a51f663c847de8cab1992095c5f64cc983763d7c1298cc89f7b0d9c7cb4fb39f2e18847d98fbb84a60a5a7d9c2791f523e5c78c81e5088e021c04f85eb03fe187415a8277058a00ac7a38fb31e9a034c0678fb984ae2f827d9c1bb037e32227d4cf971e3207942238087013e17ac0ff861d1f5231bc15a827304ee0b1413c802b18d23d1c0698c6703723d327d4c087054a188412d858f040e095c1298bd918d60a5c067827b1ef2098c4d085a90d6a3dcc1634f9783fe027c7b5cd2f058a02fc0e48f6a9e3307fc78c8cf09f2b00dc0374f6b8c363e5a78cc1ff1e320d9c6544f1983ca07fc2f5809f18da111c04382a51e1706ec12b825317d23d7c66242c58c3a17bc2f181c906ce0c741b2409f83fe079430e81d3013e0b1415a8f0b06ca0c1c6a5858719e10cd667e85871ae50b1604f81d31e4607942f582a503fe186c7588fa9066a3a841628cfd1d763e5467d84491f663c642d085b11ed53dd67ba808e9f6f1dec3344f6b8c3a186c5c48ac904ba061c1644f1983fe17ac7d981e51e323daa7d9c0d7019234047528c209ed707940ff861b1d7633ec2248f950bd60a947b582c70d7a18fc7db8b809ed709ec662825319e13c662e285a91a023a9478c8c2104fe2682162c1e503fe074c791809f066a3a847d48eb11ed60b122d9c2531a990b160f28587040e17ac1528d731f6616cc13186b30c7e1af416282c30b8a03246ba8ea5186916ce0f285870bd6187430d85b30b4216c47dd8ea51e3230d44bf894b01923ee27ddc5eb0c3a186c6ba8b891592035c7dcc1871e993ece0f285870bd60a9430e827b04fe336461a82551d4a35d466884430b8a3ecc2d8825d15913ece10380610c362e047d9863f0d7a0b2a750c61b191a32742c38ebb19350cd60e98f23013e07fc0f28335191a161c3218c9a866b07947d481d3013e17ac0ff83351e463ac43218f950b1e111c152861d1d4209f41988fb7158a18fc2d486bd05893ede33986b304c609941028187198a02ac12a80cf17d10cd60f28fa903a6) (ReplayFast.packedGroup 6 0x1bc63e80b7098640d2662c08300ba02ac33b87690dda3f8c30d837d209a331405f904f8a9a130c1da4cc58ce61de432d805d0c3a09dc1068ff1198941361be805d015619dc3b486ed1fc6186c30e8587077a130c2a680bf04ee0804792503980ba40e2823c2b10106070402e80ab0cee1da43768fe30c36346c674904d1a32190c22c904718dd41367f1805d0c360df42c383bd1ec6130c68e904b889e1532824cfeb1fc6186c6918d811f4234248248fb5087e190c6c28c871d3603b41798f9b198141266918fa11a120d2c7fa81c101063f8c02e861b015619cc33b87790ed2196c3768b351af2190c22c8c87208f153407682f30986082259ac37d1fc6017430d861d076a01cc26180350072153461f8ce5017e2cd27f5c45b1fd6407e15d85c29fd7186c7f1845b0a9a07048208feb203e190c266901d19d2347c6378149208b0bcc346501fa08635cc68c843f203e35d2821c4450882346c80f8d7aa0830a8c1568cec9fd73f8c22d81c10106017405586770ed21bb47f5903f203a346281fc61b08b6153426181c10106190c80e8ce9207a31ba7f5c61b1fc6116c2a684c300ba3fac1be83b49fd7346c80f8feaa07b03b481dc2f3041140e62c38f24a06f18742e28ac90b622b0281ac13d02713d6613f8f58a06711dc0604f59a01640c26b3c0cf1eb107960f28d669e4301747908d70a06300d4047502f88ae16fa816c2cb1d723c6a7b1c43f00ba3d8a815c0cf018a309a359c0730cb61de4359827d04c140a605586730ef21c0c23550238c3a09dc01386210c3a09cc13b80c1041a408a813c4c3027a04da812c05d1a95408e06e829aa043187415b8277005e186c22b840c9fd7017430e8d1b1af63e8415b80d11fd5407e228901d856e16fa80dc2b704ed3fae13b8cfd041a0ab466d80ab00723faa80ccc3f1d4a361280bc3f52005405602e800900e1404e33e80aaa023321c2238c7ca01f30742238d22a01b3df48064ff380ba3fca786c61b1e19403668982ab1acd402e2078408a0130504038500780ba0514092500580ba00cc0394d6b857e35ac65150038b1e0fea7bec2a91ef9400632387069fff163c133801503110fd61548333002e00640c783f504cd3d6602e8f589ffb07641b84f9b828a3e6a7dacfb51af211146c04ffb8ce602aa32fc65f0ed21b041654ff99f9e0a8c6894ff78d7a0b2c69b4f139e260b2a7facff5055e0ac467a4ff59a120ab46b34ff381563fae33987790cb601ca792cf2504713f8e7f58fe29fe300e40394feb86963e5e30f8f969fc73f8c7f54fef817a02ec2e14fed8b3e00327f5c1cb03ae32ca7f4c00900e51d8e3be87630bb13f8e0eb8fe29fab01747ea4fe786660d527f2c6470d813f8e0ec8f389fc33d6c03b4fdf828a3f760668fdb80ba01da7ecc4c30a9e150a7ebc4750acd3f5601c806e9fa7051406682a10d193f4602e8f5c9f9f0aa414f8d2a9e2301747884fcd80ba00ec0384f7d8562348a79cc61f06e11a3602e868d0e561abc11b8015000e3ce2346c05d0cc61a347be4f559eaa08ea7e5cd2b05e631ca7a0c01b01563d043204f098e561aea666c61d199a3c246864fc59f8a328a7e4c6ed07693f1e03381d509a204da7e2c3331a451b8e3b486e29f87083414c4fc181de1ab2379c6db0de53efe33a80aa9f7b02ac2348e9d0ce53eee68683331a553ee65dd81de9f670174062808b00e23eb6323866a9f530ccc1304fa5810a0982621c14f0292310a7d0c61d1ebd3e6e02e80cd0376077c0918f6f0d3d3c163118f0501e206d40448f0f188e310c0a58c689f2b1c2c36d86709f071aec395866e9ef707c40d74f5f84260acc13b4f119e2201c2781cf0318d205445ec4f038292051c5f04efd890213cc77e46558caa1c52669c5fd0c2928d63c187238efa1c8a3b7c7710edd216e33d80aa8fc3325c7878c788e1f1df438742bf9f2a337c3f081d11e1e216c63c8a35196606ec02f8d2b0c46186c30e819f005600b407881b519a6344c15f8cb71ace3c0c21e8447081a3572781c29f010a034c05586751a8a1dec35a824d04c6081c67a42bf817e16e415f824d1a89334e7878c790376186c30e8f2304ee0a3c04d80bf053a0adc66984091ace357404384471ebe3514647c25717f128d642d8d2b0c3618740e2819f034600ac0788c2f18b20204064803d011619a4333877b0ef21afc3598a3504ee0a7415b82c71ace171474d8d60946b30bc0408d2b1a260a7c1318207040a33d466982451a89216e787861b0c3e188430e885b146a0dc40e2819f034600ac0fc82991e0209da42dc5ef0bc61fbe191831a8fc33e5466f8c971f4228d464982a30c3e18841b687e1191e3ac47c18297191a09441038bdd04c6033c78147e18c3e337c64b8fa106e21fbc6498f9505660adc6468ca300c23e6c3f0834514551f86151861b069a0d3c3f08f7b10b53e863f78cdf0bde178c120832306313e6e6518c930c36187474d8ca11ab3171456047ef99be3e5430f8d59191a1fbc7cbc1cb06e1356630f8d591f060c8c1b64f83992e188451a8297048a325251ac61d1f2e25123f7ccdf0c3e0db41b883230652324c66f8c9705463e5430d87ef1f061a9c3bc86bd0586035c42dce9b19411fbe3f78cdf192e3e54310861d069a0bcc4d0885b1f351fbe66f8c971f2a188430e89450fde28d41798f9b98ce))) (q (q (ReplayFast.packedGroup 6 0x3a6c65941878c363f8c56085490a9e153426182670106017422084031f42407c0f281ff1a2634ac15585c508da1c1c38587690db61bb433e83bb0156061c81b44038882186c7f18ac10a92153c2a684c304ce020c02e85b903ca318455f8187015635a42014abf99722afa6b6c31106c9331622483b30c363f8c2a684c300ba33141ba837d1a0a0cd41dd4d058c361032662c4491a092afe2248abf07763a7c236440388920ecc30d86730cee1de43b487030dda11a41da83bb081e0dd420183349583099c22c845b158200346ad4ac184ce116c2278ac1001a3582560c26708b6079422a861d198a35b40ff8d5d1a56163c2e28331158135b622d844f04ce079466282ab08aa116421e8083030a017430e8d6d0b1e35a40558187195e2b142d48ac09adb3f8c02e8d37066a3e226b4c6770ed21bb433987790e06017430d837d1ec60ed42c384c319da150c2e28f74998b116c1338cc51f4207fc6894cc588b6113c13381e508aa116421e80bf030a187461a827304f231ac0c38caf1973161c81b8cec995f187455f8aba98d73184041805d198a3d9469b4c61854a0abc6764c3580ba01b46868ce90b0e3e12359c03506fa104c046866b0cd21da43bd86ed0e0a31aa133c267058b033406780d10c3632ba133c61b058a0aa4199826707da3aec22a8c3518c21acc6c48c6d8886407c78646b38c36115420683811d7635a40418cfb1a66081c01d805d0d65318661a826708aa0b14224844118da407c353c61b08aa10341c08375005a00a47f18549081211d415480831fc601746808d6d040e00ec039865b0ef218f4353801b1e3603ac07682ef18c2320409a815d1aa131b630d84551fc6152420484751b0930d630d8fe304ce11542a4854f0a9a130c206838106ea10242078ebb058a0aa40e0808300ba02ac33986770ef21da433387030dda3f2c6b4803b1a6611a461a827f011d099e16281c11fc6017430d8267087a15342a484c30a9e31b46c18d730c86133463e8d7f01da052409286870ef21a6c7ec901f1b02110c6bd8e9b03ce32e27eccc7d0552411467e4d83858a099c6368333087e0fcc30d8fe3087a15242a6834b1fc6186c30f861d1b1213341b881fd1d36228480281491b0536261a5861b0c3e403c6ba4c6d8c363f8c21e85490a9e070402e8445088235ec74d855b197235fc0a88bbb80ee0fd65dd81e684cf0b1415481c101063f8c02e861b015619d433b877b0ed21a4c35a868904ce31b41fa8d730c86116463e854d01da130c2668125029235fa636c267058a0aa404181c100ba02ac33b87690d123f646c4901f18d9362630d8fe31fb21534261805d1af23ffc26680ed024a05246c44c6d8c363f8c7ec854d09860b1415480830382017405586770ed21a246368ff10b723ffa807ce9b06e140162c18c809fff35e43218c869fe30704041903c9fb3116422d8d7884cf0b1415480830382017405586750ef61a4c35a826707ea19cc3bc865b06664094130827d1a6d0fd619982a90382020c7ff426784ce0fd46c085b388b6407a133c2c50552020c0e0805d015619d43bd86b50666099c67e8d37040e098413d85b319b53dd62a7846c87eb0b1415480830382017405586770ed21bb433a877b0d6a1a4c33987790e06196c1998fe30c360fd47ba8c6b076a103c1f7841309864014132854d04f202cc22d809d187d099e16282a90106070402e80ab0cee1da437686750ef61ad434986730ef21c0c19983f51eea3f8c02e861b18d60ed41f784c304ce1534103845b1a113dd67f1805d0c36413c6b8c44f08b63612635c05d0c360ed47ec8468858b0704041861b0c3a0b141f68ebb08aa1024206840f005e0e046358cd9204209d413c8d711e1a34cc6b48443007630d47ba904c9ae311242208d7120323c8401d8fad011d336630d84551fc6152420483ed183a110423a8d1c98d7186c7f184550a9a130c206838106ea00a475d834b00ba31ac7d090211fea02ac33986770ef21da432d86ed1e423f2c66c8cfa9f9701741da4c6b8c361154206837507da017460e8d050dda1da433b80ab053a40bc7be42c583823f8c30d8feb209231ac2248fb50886111c80786431af63e848088e9b058a0bcc65c8fd31a6d31ae82482b10382020c7f1805d0c3602ac33986770ef21da438186ed0d1231ac7d08d1b1f963464321845918de153407684c3099a04940a48d1e9f973e8402e861b06fa34142278d1d1a1a17142368fd9076934167f1805d0c36413a635d049208e40d40e082b10106017405586770ed21a246358c6d9fc6017430d8cfb0c861164636854d01da130c266812502923412635c2b100ba02ac33b87690d1219cc3bc86bd06963f8c30d861d204602dc05f854d0986336432184cd1a7e31ac79fcf3f04e931ae33b87690d5619cc3bc865b00ba0804106823705e63fc46354d3f80ba3f2c69f8c73029204a266cc6770ed21aac33987790d7a196c1588fe300ba1874699904d04f209d40158201041a08dc66c82ef05e63f5463d813d0269413615882c2a0473f8c311861b0c3e188430e827304ee09e4013820d0536413422c854d0a92030481184cd01b6159a826c6730ef21af415882c31a6540d615880830382017405586770ed21aac37686730ef2196c7f1861d0766331467e8335047208ec1008019000e0bbc1798277077a) (ReplayFast.packedGroup 6 0xccc68085c3200a160c17983211465170e0c6843d203e025422286a71af50cd619a8b35089b063404a861b1b0a11242238d751d7635ea19ac18d0662344c19a8c1d07da3faa19accd920850cc621e901c831b06340068cc9031b0cc404a81870106017430d83350e063e847fc80ab0cea1dec34986f70b862de4226818d03ca356c75d8d5d2006005c0c5418d866a0632226cb790b86025419a808300ba0cc43818fa11ff202ac33a877b0dee19cc3bc8667030e186c2268d6103ca3cec6ae8ea508963d64617444d96f2025419a808300ba0cc43818fa11ff211325bcc7031f42025468e8b358c361fa630f900e8b87025419a808300ba0cc43818fa11ff202ac33a877b0d260aec3f48b350b86358259ac187031b020c0c647e985763e8468e85c388a2170a2f5c5eb1a111c0e04a833518690b2613a82790591113605586750ef61a4c0c3818c866b07040dc8402831b0ccc0c6433186620034198834b012a34ec2cf8cb88663025469d81870106017469581c10e06350c15880ab0cea19dc3bd87690d261ad437b8689066a34cc13383311f42405c6864331889a34ac0e0833119d90cd669581c1010601743818d43056202ac33b87690dda02543f48fa106691fa66a18d3b089e3312381c0951a76114480f80951a76114469581c1030e020c02e9041015619d43bd8693203a3eec0c643358fd2343204ac095087e11042218f0d087a16e2133c61b1f0d02560ff800d03fe02540c380831fc6017430d861d066a2e041338fa1201a2cd40e080ab0cee1da434487030b8a2a7c1998d1f0a991c0e0ff82671f424034041805d030e025419a8b35038202ac33a877b0d2619cc3bc865b030a2de2133cb81066a07fc04a81871fc6186c3818c35038206fc1334c618b8a0b2a61ac1ff1fea020c02e80ab0ce61de432d80730106017405586750ef61a4c0c3800503152cd630d81e51ab6344c2e28ebb16692e0619a81ff012a061c22c870296f7017478a4b799f8a3182381cb811af10cd60ff8095030e020c02e8d2b1a66350c61a81c105623e840558ced0cee1da4344845906633f8c30d854d09b6130c2668d3e84cf3e4463c41ff88b616e204ac1870c360cd413381ff012a2e045bd8ced0b0e3e8c5bc4267866a061c1338fa1186a0cc40e08b8103c90cc619a82671f4240340c38c350662020c02e861b015619cc33a87790ef61c0c37b8c6b03ca344c2e28f3b08d6402c6ae4c6b866a099c7d0900d0106017405586750ef61a4c33987790e06196c0c38c3506623f8c635833318c131ae30d8d230b8a11b42a7854884cf0cd41988187010601747fa8267015607040f28b811a55099e7f1861b0cee1da4376809f04cd2e062e28b7a8fd3020c02e8fcf015619dc3b486ed0cea1dec34986730ef2196c12d81871fc6186c30e8fbb0fd2063c0738017000a03b41da8071204e31ca19ac5b90663061c30d83351f42116c0ff8c35066207040f28d1308aa171459acd5d0b1e2e02198c187066a3e8422d81ff201a020c02e80ab0ce619d433b87790ef61da432d86930dda2cd41988c61830e020c02e8f02986b186c30e8fbb1a862a7455185a3153d2cd630d8d0d1a4617145c48b810b623d8c22a8d1a866b061c22d8c35066a07040f28b7b0b8a2cd46954b7b8c362e245c085b116f52cd602e8ced1ea6161c47d433588b6003422d8c35166a096c041805d01560ecc6308cf51a1211541998d69066a32ba630c08300ba02ac33a877b0d2619cc3bc865b030e06141dd80730b0e00140f28fc5031d30d67fa8c6101292cd631080bf0c3a061422e845b186a09cc13b820d053609e4017808300ba02ac33986770ef21da432d87030dda33347908c6b166a3602790c61b0816103c212846b0b8a3c8261ac3b3186a348a666cced199a350c10190389ea73f8c05f861d06ca0bbc7c78cec9e9b15342a4850109bd347e261805d1a32136c2668c6f1a3e03b40a481249e770df48014f03831e00140394e9f9eaa02aa6c1c2a71e3535d630d843d1fc615247da8d831ae92b06375867d8ef61bda133c05d04cd0eee02e80ab0ce61de432d8073000e3c92133c3b3076a0eec1ba837d1a0a0cd46c04187858a2b040c3867d0572170c0ff41879d3e3fb474f859f030e099c30d8d5b1eea3aec7a64e9f9582099c0f28d630cf932e60f282bd1fc6186c30f8e9b1ea519f61338ac10c363f8c2a685490cfa061c2a784c300da356c6b08cb90806190c74d8f03037231e407690070d0e1de479d467d9582099c74f901f03ca110c0ff8d2b054a19f274fc2671d3e0794221800d1eeb3fd433e4f6581563db40924e9f958235fc1338ac1030e186c6b18d5b0cfa3aec21f8d5c9ac70af42df467d830e186c7f18ac10a9a099c041805d1ab6190c2668c791ac606fc0a48fe0830f186c7f18ac10a9a130c2a48267010601740c3867d203e07940ff84491a5632e420182a5037205446c4c0ab0ce619dc3bc87690cb61bb40388009076919f60c38ac104ce020c02e867d03ca11246628c610dda1da433b80ab03720034201c61b080519f656081871afe19f4222861b1fc6152413385bf057a35846ae8d8388ea10226bfc29d0b7d32e66b0855b1ac519f60c3861b1fc62b042a684c30106017433e8abf815619cc33b87790ed2196c3768fe9076919f6133861b0372170c15e84039ac2)) (q (ReplayFast.packedGroup 6 0xa5c1288d268593116c30d854d098641040e080831a1a347406b82c8858b116c30d854d098615242a780612082188c310861d053210dc1dd8333058a34ec61d827f128a24f41f78938858b01840e08083087e100c61380d701563fc433b8c170ed20b142874403887e01840e080830196104c7de43bb88b6186c2a684c3208207040418d0d1846347406482c9887e02ac81f86771a321da4162c37d1f910afe2808566840341040e08083012a2fa46048bed17e2018406b843f0666081c05586750cf21dec3a986930d6a1b5c130827f17a208040d38bd504cf03ac0c4420183820254311861b0c3e116c2a4854d1fce159c17984d117b107962848566831b1d4c342409599be02547f1861b0c3a063464b819f005a300404a818d057e080467a8fa11a26163c2d981e48403021c04a818d0fc2325c30d861d1fc6067c0788c59028230d4785863f0cba1dec3348201037632cc20181a3185e104c0464201831a34ac04a87e1192e186c30e8fe3033e03c462c8141186a18fc32d87790d0e19cc150808701ce01740558125087a027a0c6c0951fc6017430d818d1d7608047d08c1d04ce0b1405080a7037a11542a685491a0a102463584c306ea103c7878c931936328c6448561076a32843748e9d069d0b1630d8ebb012a3f8c30e82c9058a326a164c61b1fc6187416282c8869f171423542c9812a3f8c02e861b19263ac465180cf089202ac33b87690dda11546828375209d099e22b901e8403186c0c68ebb012a3f8c02e82010142029c22a854d1a0a31ac261837507023c3c64c8c9b0076160c0394201a082186c0c68ebb07da02547f1861d0402099c64d8cfb019e3c3c0cf80f10d1908060c6861b1fc6187410082c5833e00b47564201a08208041f6809500ba328c6498c8d1d42112406783bb11f6004411c420188ae16e20c6c095057e07fc1008fa117fa3c3c35381ff04023e845fe861b0c3a3f8c0cf80f1186a3c3c7be818d00ba187c1628c7d18ba346c01b8141010a3c44055843d18da403c6bd42c583fe08047d08bfd0c3618747f1819f01e230d47878f7d00ba187c04382c50156111c21f900f1b090b1604a82bf1f420b1402e86730ef2196c164858f0b863132164c6730ef2196c02e85c318c908060c681ff1fc6188c30d86210c3a3fd41008f0f033e03c416481c3037a31cc6438c7b18fa31a422c854d0a923a6c0d184cd03e6320421b8c17190617142098c4311650b260ff818d1fea080430d861d1fc6067c0788c351e1e31bc0ff8ff5031a0804164834f088e10fc59a8d84869f3c8c043861b0c3a3f8c0cf80f101ce30d4787805d015619dc3b48689069e021c5bd434f80ba31cc62885b519d90b2630d861d1fc6067c07880e71e1e1a2c5194201812a3f8c6518bfd1926327464d8c8d010e111c10081c30c86319a100c0cf012a0afc02e861d015619cc33b87790ed2196c35e86ab069e319c1798e9f046e168410082c8869f033c30e834f00563cfa1a7c06b012a01741a78fd500de322c019803b041a00c41bf8c98869f3f8c035805d027a04d41778d4b046d06360ff8095057e06347d08bfd1e1e30d43538bfd0c3618747f1819f01e23c3c7be83b31f6a01741a787031a350d3e30d861d1fc6067c0738f0f1efa0ecc04a82bf00ba178c2f68087058a02ac33b87690d120d3c2a685490986137c2af8f0502490d3e7be805d010e02ac33987790d36196c04a82bf1e1e0b1430d861d1fc6067c078844f16f2193c359858f188e077c37b42c58bd6321a0c6c3b303fe3fd41a78f0f058a31ac0c68b78858b07fc7fa834f0c3618747f1819f01e2039c01585e31e1e30d41d985ed058a3d325bdc27916f50b1630e80bf04ee0b121a7c3b31f6a025430d8ca319263274646858718b606f46448e9b194232bc2e2834f1785316e2c38087012a359c649468d98f61a3462d4c6f99fa31f462e868d85e605043464c6b9fc6186c2f185ed038606f4634854d0a9230fe2af84de986b03340678f81205530767e78ff91a19193e327805d189a170c6374c019d5a3572519c05d190e348c68481c305e63cb4519468b8c3618747f1819f01e2039c7878095057e017404384470b1e33a46268c6f02820bcc091868b0ea619e405580cd018a32ac0d18c2297fb02546b54b81810a08225bcc0bf012a0afc7f1861b0c3a113c6b88455194235ec0cf858f005609dc68e42c5887a025415f805d058a021405586770ed21a24519858f19fa31f42da8c5c946701746438c650b6a3422162c43d017e017403682c519d231bc04382f301563db4600470398fa3174042803702823d720c6c61d017e186c7f1819f005609dc07880e71e1e025415f85ef0bc60c8422a818d0d4f070c6438c7d0bd7163c637418d9efa034421e8095057e01740c686a7010a02ac33b87690d1217ac02e8587190e31942dac2f317f90636068843d017e01740c68d8119fa0b1463e8c5d040e02142da46f79982068c61f45b585e605042da8a608d4f348c2c38ce88c9f025406680c501a232f461d81a31941170e01b90088b070ed4226cf4b0cb50b1604a8fe30c36187464e8d1b1f32067a0c6c05d010e193c7b14095858a02540c6800c866b0174816418d831a02540c3c43d1ac5025630d861f012a403c2264095966a0cd40c6843d012a061c7f1861b0bde178c30e8d61203e) (ReplayFast.packedGroup 6 0x44c25e4c8d86520dca645c175035d322635a8726990f08341384c83810e02146374c818ede1d3263ec463083531ee7748c798e4a31ce3b7861698df15b42cc4c6d8c7618c228bc4810a2d31ae15a833b1e8d1bc603086f11f4e3cac7d58011047131a606d80c098cf14a42914c65876e11340394c5d8396038c7d74c5b9ec2199a62cc03b18a3033c0394c4d8a6206d2623c03b076e310e22680709877166c21c45bf816602c42df4c37837a01ba61ac327027530be09a813b09a2060a1c5c5350c610e261c583890bed309e37983b498471bf43928510984312042884c1d9e6a08da60bc4590781303e01a8417181301c4602cfad0119300633286a508d92ff60ea813484c3019c1304bf9818a00d40384bf585563eaa5f8c333038206225f6c35b01812fa60eb8bd097cb13f424786d497c315442344bdd86ee0ed25ecc0ef02752f5618a830f0bed2f4615e8eaa978700ec0374bbb882e02325bdc65b00e52de62a881e0966b0a4c318465f8cbe3f6a52ec62706e528ce015823291f712a408447e98d8a0b2a3f0c37f07811e0675782328efb00e4039477b9e56198c7ed477986ee0eda3b8c0ef02691da63238070885b037421647678c8e3f6a1c2c14500dd0e0e1c283830bed1d960278293085e02723b0c3690c611d7e37385528eab0a843a1c0c9007e0a243a1475381161d14335474f868a041a3a4cf2b0cc601ca18fc13d1fb50c5e18b85e9063d1d1e7cf83b68e8b191c039407780ba01da1ddc0610775190e02e86428e8702047bb473d80c23c9239dc0611d3d1cd62458ed2869f035c1a7433585420cd2399c06311f51cae0428fa88e530344234471f85460b2a38ec08720051c6e0438f3a8e2b02047d9470b8c3a3b0a381c1bb200d1c060dd8fd28dff0204818407380ba01ca03ac05d00e901c602e80708313020c0c4423780c208da047c081011d098e04282628317020c0c5418f8106063a1dcc06307710ede03183b68117020404543f9810e0fe21dac06307690ef603183bc847b018411e423b80c208ea095c05f0255049602f8124824f017c093412980be04a2091c05f02450fde04383f6811b0204046441988c610621fdc08707f5099604282648583058c16046fd8ee21d9237cc7710e891bde3b8871a8da71dc436946f58ee21cea376c77d0df919163b486448d071da434146e98ef23fea31ec7790c791b763bc86f48d9f1b7436746e78e6a1cca370c7350e511b6e39a871c8db31cd438a46d78e6a1c0235fc75f0e9d1aee3af87468d6b1d7c37f46b38ebe1cf2324c7810c911abe3c087488d571e043a146a78db61d52352c6db0e151a8e36d86e68d431cac35246938ea61c7a348c7530d4119063bd86408d1b1dec370468b8ef61a8a2ecc7670bb119263b085d88037192400d46458c8a006a320c641003518f631e801a80df033402e806e8d130ccc0e082a906a91a1e0308d8284cf06e413346858abe3af2121c06904850cfe30e833e897b17e425e45238c36148a09ac067026904e603381388277019c09d413780ce04da260c5f9098112ee2fc84ba897f17e425f43418c3a0d0219ec61d067919ee0ae8fc08cf301a473f4095812a2fc233bc09517d119d604a8be08ce702545ec4669812a2f72327c067038e058c09a406f9f7201ba325c1c700ce05647a142678106099a321c551177518fe03381c702c204d22f5c59b052d178e15180d30585170e7b986b48b7715847544077819e01da2dcc6bf05850f0603583c08b6b15242a584970a4516ce39586d88b0718a41b6450f8db61be2201c7790d210eee78d825d1e3902ae7bc80ab1e1e02541dd8c051aba34dc63e824b04a2410402f8cfd19b60bcc10182370d5e1cac3378f39034630dc04080c9051200fc04543bb84ae025430f8bf906e2021c0d081a31e1e025430d8bf117b22f945e88bd50546017c0e1803d0776022c334877b0cea143c74d8c088777025413c827f1e462fb2139c02d0761080604a8bf481570254055820117ba092c64a42018156025410080ab0c3e09cc125836c84e73ce40558fa10b6609ca160c069038e0c2409a4273812a2fc4602861b181e3a6c1394261838e0302100cbf904963512055c0ab192a025412b8bdc815702ac6a28095191d02ae041861b038241041008f391d36098467e8d371b0235ec030844301ae171405586730ef23fda130c2011e72187c30d8e9b20820704041836d04c2111c1608257012a2fa46688c0900c20b2605585c51e250b0604a825717e109ce04a861d17da3024199858f1ab1098630d8e9b039602546078d431a123614128843f01ae3394139827b1a4607e4130854884e73d14684426180c2187405f8d7104e609e4325423980c208e2100c201056e16ea100cf972082070404180950c3618841008c0519fa346c030820706663ce41308e9b08060a5c1288d4c84c3346c69b8095180a188c30d86210c3a0a6461b827f0192098435a877b0cea02ac74d8d7b086e110449c8d73082e0b02100c61b0fd20802162c679015508063108201058a33a41998f390592100c14b825119e10b266768ce91a02188c310861d053210dc610841304fe24e2162c20120820704041862100c23ce416282c90666081c2018279052e0eec13082510d761cac33d8d510a1f10fc52e4403808e037c3118621013a0f8421843bb8c42)))) (q (q (q (ReplayFast.packedGroup 6 0x26da82cc6e70ea13e5e2988f968d330a8c34c4d2b8c1234aa617c1d5185d190e06886428b1318142c44fb381a23eca395c0810e55318606b8c60a0ab110c1a74335819e0cd2047c03f011d3de62d18f789f0717e47c14bbb81962eea764c1cb1d91303e0658c0e8e3f034c38f471d888e1c7238dc4450e353cd62968f34a05710fc815502783a2409a808c03d20213fae29b8fea9f3f071c7cf4d6d83a635b2269c0f709a51bfe06286fea0a3414482a809ca0af10242038491070212fa82ac021004609c405f8406a0a7161c3995051816202cc138802f080d413e22d82b7018141362318552903f021c40f8e7d1041195682386551d0d412616e8318a08f041479050438c0e18ca820c4fd097536266c480030026310a81fc1451fe140f61bb83b8a03b04e45ec81828bc709ec2f14c6588ae4072399cc650e6540e60eb8548a06f0e6474e50358a5a12f238ac0350e292f4603280d917a140c610182ad046d40be50d902d868a2ad280cc5fd203140ae1bc841107ed3b561098ed4a04f115429085488d5b03dc3564d5d806e3572812c20b0485344e2b58d1b0b52344a64cc4170082032c220837719322f743758fa70d1a1c1c1cf84f108d1326620b80410196139c275839f193211a2811c4e709d613b45924f878bfe15ac7c386149fef15ac7fb86149f53161c7d45021890212aa80cc6590c65405e2868544a02b070c7f847698ed21a7a808c0c70119403e084900d8d061a526c0cd810b8d402e1798700811f0a24047500985de1cea803c203046d16262d48588a00b180430b5003840e1cf25dfc2a7177d3ffe3bf8cd29ff706ec0f34ff9868a1fca7fbc6490ed53fd63778fa71d663eac00781249fe30ab48224e2b837638aa7f6c5fd0c653fae2cd809b08753fa61018fb09fcf0df41fb4eb1837e3ac27f1c74f04cd3f863d887d1044a20fa7ecc77503b21b9c2aa4c658032001c6324fd38d1a19727a0c56b0af1046e08e811b1e813f3e32d8f4b0769311e1bb8c469f973f941634fc1817202d403580670a963f042a44fc980d6019c24784de9f8b1a341cf4fc1892e137a79ecdc3028e369a6d4c23d1e7a04aa6cecda9027e36727dec6371f771d7c3c44fb98a5606640d74fb59f6a3b62700c145029638027dac7170e593b7e23f8fb51dbe3b627dac1051a313ece33086ef202a0ed27d8c2a10e791cce39982389f5f0b7419f44d3839a134c0b481369f530abc11c4fa3876e02a411c47458e8a1c1a6b6c2b91ad93c262128d6b87021012395c2a501923eaa34cc33304fe1a640c48005002a35aa34cc6990d2e3c24336872b000e022a6b5c29f1ad53e7e0ac81369f33148474c4f919f2217da7cbc1b1189a03c40cf4f9188ae0e3c2034f8f8d7e1c9a7c4c32306dd3e1e3b687390af13e1630e86309f07123c7c0c6110bed17562ea82ec9def15b42bc46cd8d9a1acc2bd85cd0baa185477b82ec8d9b1b343b982ed0ba218527bec1c91ac13de67bc85d30b9e32ce65985929ef334ec2884f778ba6129c2bf4f75836206bc026809c9ee71b5c39f4f6d8b463d962b68ced0b253d8e2d085730b253d662cd809b053109ce00f82729eab390c726858f1ca51d6e37a875a9ea704042564f4d80fe06027a3ce890c693d162ec8f438db212aa79fc6d90bb13cee1f78e7c9e7314dc21b4f358a0a12ea796c56d0af53c962788f23890212b2772c60f1dc93c8623f84e709593c6e1f785989e2712442914f118c5e06c2786c11905f51dde35985788ca319443c2465785f6195c3bb4f0b892e148a782c03500e23eb437f4f038dfa1e1277dcf3702453bc610c821b0bed3b4e2fb821b06852b06391872f0aa90fee222837d077a2b041fd4ec98abe152a761c061040618f275ec44706fa161c1de4eb181da3532755c6050c693aa60e580c09d4b0834137477f8efe1daa750c4810a253a7e74886149d3b15b42bf4e7f882610446ef4d85990216526c1c5c91b03194c3b94c4398860ed26bdcde7029237326bcca350a250bfe07180db1bc90bde17b85d105fd35d613d8fa49ae700d4209808c9ad709fc6b54d7180a6045a6b5c08b1f063e926b4c1bf01da06226b3c54f08d123ee02188fa9ac30ad40604d5d819e01c26adc0d100e11a0625480710d020422600cc0100e13566320865c9aa300dc0384d4d80be3d926a5c0570061170e14f82c30b863e926a2c1cd01ee04ea6a1c5951a7f0d2c12d833c9a771b843c487270d7e168c2c98d378b9a18ca699c35705ba0cf2695c34d1df5349e29b809b0369348e7448632939327241a4894a9a3f07f41b94d1d83b2155268dc56b0af5346623f84e30959344e2c586ab0e6d341623f8d049a1b15ac7d84d0989c63d9c2aa86e70f1134162718f67095a1c443c24d018a5a12ea426c5a30c69211e423884c99fb124436a4cfb892212ea67ac0dd08f533b62bc8ce98dea1d32672c0dd0139336e39386b50839336629384910979334631d8566999b1c3c39c85790ba612aa662c47f0e1e12aa660c491097d32f60cc81b2995732ac2cb4cb980fe060a428c48f0979212630881310635211e42488510bfa021c04288470b46165c659c6bf0f0e18ca2cbc5a30b2d32be0fc836e99571abc37d4ca38e5e154a650c4f51d993276764861699371204778872499331a343824c978eda185a64ac115097d324e22e8552991f) (ReplayFast.packedGroup 6 0x13cc27288cca3373a5c76c87170ed5466630781210ded424e84990369e8f3d0c81b498193020d2450447579e8e1d5a4c2c9850692283279fcf3f095d0a16142857ea32f0d2450749fba1be27ea8c5c607090a35e431b513f805644fa8bac7230a252e96295819907fe462c89c4b97972e45d45d2519585a2183c37e5193830a06ba4bac97513f9264e4c98349143928ce0298a32a22f16147964d059a12445c6825097a3223ca431c5069a12e41a48785097945e0d244d250698ada425c1a4899b126e18342d082d120d2464284bc925144a168413e9097232134de69b8594a1a315b42d1863921a218ca674c1850a2509f62b685c904fa0a1c67491908c6b18d48c8c56d0b293b4e30e8ed31d81463e0ad83eaa2b314ac0cc91590a4546361ff9138a317044404c81b2a31310a40d851878692263a859c15d02c606ba37bcee90dee1322819c4550a8911be23790329f1f3e3c2c944a1805e1282789c53503323c4a83dc3ef0732408483d8713030a1afc859834287130e241e05145804200ac8a25185835e06c48c1c04d022d46064d38d0512dd45fe3008c7a9f6b116c2a244999f6a154a1c8c499077e0e428bec455081145ee2258408a23b168c88e5145822e45128bcc7250e2240828bbc051036543ae37090ea991705dc64551758b422e6a8b9c9cb13ca27ac4f391718b4617f42318ecea2df168c3048632929f299c4ce894f22db118c766516b88aa101a8b4c101035d1d7e3ba84630ebd433e3b986bb0b1531e60c28c789e4b04147924ffd9ffa1552848c2050c8a1adc7d24c7384b6433a35ac6b50e2506268488c730c2e1e143b686330b1a1d8a00dc1890d2e006a8a2c1af228a06ca8b3c4811d1d459623185a30b8d31e663c8ea09b0b361430a5163869225628b0cb2709ea23228afc5a31d154576168860305f1456e7b38eef14953ec62c38fb0a2b344648abc4550a95455689c833c84db009c10e826d0181454e0f881af1a8a05f28a8c349227529862fe86030bfe29828a7d0b506ae064409b831693db281427489eca29b27cc44789b12297121476c5149a292222427689eea29313d42748884a28f3b040d781b3004245160fa809ca11328a450289d707de42228a1d139067d450646f84eb169144fe0ca8ec0a27b02cc2a2513b92fa3ba44b7513985c60b94018513783a2446289ac25b068144ce1c88030a2630e04203512f8bfa43d430b876b06923a244c3912d8b463fb2895c3ef1ef20d244d15129891e14d48204eab87de3de2651cca31cf936066c08ef49a8715cc2d88d431d5543462e7834b0b2a144c12d90d0a24f123c82051258a6a044c28384c0a1f3044c87c512387de4402190c35705ba0c848248325026d44860c28e8ea23f11f425d511d9b06334a88dc5a90b8d446605d81d71db9443612d910ca1870d5c69986112185445e080911583b206ba862cd3306ae4312205c3810815348e30285a91a451bde37b8724a227061485a4a678bfa180c533511182021b3285cc34912cd33b62b68ced2171443e0d284be9d830d0c760833ea21b0d2c1a0510b8a0e12f2884c7250f0a1454841d0831df1441e2d890b91e523aaa882c34912c9440e1a489629d973b2c77a4e9f9d3e3bda880d0b91e5243a287fcef71e873d0c39f50fd88fe2d2287dc34910e943e60f881b494730b4451c50f7820a12b287ac349130943ce4bc8349140143c651590ef86922682876c349133d3a5630e8e94a1d71e24874c5b10c0a18ca873c34912f943961a48990a1c70b44870c763192d437e1a48972a1bb0e646664975869225d286dc4810ada17f461087250e4e1b8437e86bf0f120b3c6378d3f1df143662b68ef50eda1ce43a5857b050231ba86bc349134d43561a4898aa1a70d244bf50d1830a0d02867c2cf068542ce12d8c6e9eef42cc39f4f2f873215b41758f77206e1294797428d87320a32866c6ab0ed5432e2b585ff1d2543264cf90c7869228a2862ced52091430e76a83232091430651885b1144515fe20e8f730afd42fe2ff8614a17b257c1a489e4a17713942778b4ca17315cc2d88592a16f0d244ad428d8e9a1d4437a86d7206e0a3420e50b585ba0d5c19f50b38db212c27bbc6170eda1ce43878f77095542c65c884e316b542be1c38453080d42b62fa833ea15713945a750a99d0212ec25e8381021e00c264ec8951d2e26da64acc9d0aa90ebe29983af1929429e2fe8c72a14b0c8c18b50a38e9a428637a8ef6a13f00ac0168277017e10327cbc1f91f2d42760f88d26a1370d145534ca38e46328a011c02d0046045a546c34515192a8e1a28aa2a1330b441764efd820a3bf2844d0891459425e3578756a12b06440d850938db21cfa848c5fd09de31e4610508fa0fa41ae8358784a11b175c256508b8eda1852844ca051ef228c2843c76d0c3142162778e82a1070d2c0c2833e9937326c61050818e9641fe3ac85c6a0fb18142d48632972f168c2d88b96a0f7120428b8ee3095541e6666876ca0ef40740c05075820a22823bfc77f0c2d41ce2d19018a0e3168c78343ab875610ea32cc6591ecd41be23b80e4a0db165c2d186358d7e1e1c31a506b8ede334a834c6fd0e99419e2d48eaaa0cb1db46694ce999d215ea831c5fd1d2532066408596917313a445c506186960dc282fc5fd0c0626da82ec4ef09c627da82dcef51d06)) (q (ReplayFast.packedGroup 6 0x1ecc2b689371a123a5c245848d0eda1dac39c874b0da219141f78be512a519162b6832b0b2631bc12d82ab067a0d2c8ae82071f4a1adc60c8645177e08a468d43f38ada046c3858467069225c42428d0922260b6208dc467023613a427a84ef07e627cc4478ee713c90fce38583f308ce046c27484f509de21c4270888718f23b9c676c9e704fb168c13e4c79910614d42478be5097622041c983ef19da22321f9c467023613d408c83f313573b9c44a43f389d227e208dc70b08ce0fcc4d58c790236223c77389e51db73bd4353c48118f5046e2fe87c50f923b4c3b587750ede31ec74486e72212122c77c86330aaa154c21f82b103ba076c809850f0d4e046a769ce97218626c263dc76d0ed61c8c74490830a2531e61f98a2a93570cac4f98a2b133e04f40f88ef513561db44f287230a6a044c8c98ee89357121477a876d0eea1c3c3918ccd0dce12b4774839d0aaa03ac083900d04cd267e4f986010c2e27cc3b6876b0e461c5c774911322990fce1f9846712ef249448ad07312410fce385846707e614d448a81131dce07c40d7818512ee41cc16c89f492ef14d40f88113035e0614773899e922b1c2c233897720e624548619073136641cc4488e970eda1dac3a58e891a86288248ad13f135634cc76a8914935726cc4fa8891090a466a4cfc2d913f125de517827d12af168451245b784b61d2c8c843f38e16119c08c90730b6e430c4d9907313ce1f3c3e590db20f60fcc82d876d0ed61dd43918e890dce3a8477c85550aa606e41a880d520512456191914e9177061463d48878a1a150a438c91512263b9c43347598b4e0d2c63c833e8e171c2c10d90f30e16430c3ac870b043622ec773846721a60d24496887112ee3a5a3acc70b21861c2c10d8a011176281c773888708ce26ac3ac8e9691771c2c10d84670232267c76984e109ea13bc45d895703e20894194807f2222060a769c70b043643cc23381190bfa1c2c4cf821b0692185c4bbc76d0ed61d2c7448d4312ed27fe30b876d0e1e0e6479784b0933f086c4ee84ef0436280477a87598eda1dac3a58e891a8627fa385c4670b6e0b6c38587590efe13a485c48cb864643123bfd0f3069241cc4bd475988ce16dc16d90d30e1727b450085cb8b96281a2dbc5b70a85172e4ff85b1203116de233811903320cfc2e585b70692169237bcf67214e1e122e5c5b709d241744ed45b78696169e2fe877e8b4b13a4277895488cf09b423385a7218617e424785a50b6e172c0c28349133e24d42b686090dee096c19e834b0c6e1e0c391851507de2f944a846f7a35e268a2e5c33f06863b4c1a5825b0bf618dc3c183490e96267c4cc85b1232116de2d28a29136a18242e581850b6e096c19e834b0c6e1e0c391851507de2f944eb46a987de14522e5ca29067e0d0c1a5825b2182425a2d3c4670a1a169c85a81850b4a172c35486e122a11aa63c48349133e43a44cc45cb945227dc51190eb1dd1169e23385a50b9606142d389f723160d2c19e825b0b6d172e19f83430696096c8ad87850b6e0d244cf893512de15b42428eda8b6f28a44da856d2369169e8d1850d090a46822d2d0d71461119e23382f7043706643858ec106863b5410d446784da0b6c17bc75912f90b6e248915885b313a48bf428589d213d4465415789fa214208dc3f908c610447c385b6823309b41429069023642d40c881851a663b541ab84ef227e055c4bf848121864294190811912e1055e08d90b5032206146998ed506ae13bc89f8349140e120486190a5064227e408cc1190bf61bda08dd0f109de15b48638349140e1f543ec89b720b61204301876d0ee61dac3ba90ff0c923a44387874b0ca61b443478397073a0b6416d8287050212b4320863d232228bc32e86a90cfe16942d385a10b96119c0398239020e046c7df8157037a0bda863c97f09023422834c19906861c2c7608ed50436456423e825b033242d48344d09924a438c49b4285a20a27aa136d1a9234a467c14289a71246267c2b6826d0bea0b7449a8d0912fa120476d87250e9a1e1486889a29a13267c4d381990a56148c1f69101133109b64cf89a704da25f42408d09030a3a8439386e10d7e1e246a189989db70b4430486fc9a1342d419f893506960b443048f031ddd09b60cc852b067e0d0c3858ec106963b54684821b83320d0c10d802f067e0d6c29584970a7e148c1368edb080d34264d3918112de040488a8d08850b467c86382dd059e17d48d98349145226d42b68609050a281424086fd0e4a1d343c290d114590a16514856d033214ac8ac8523223214fc1f69135050a275a89ac7d11db603045168359226a46ba863d19f2372431c2b691b7069242d40c28d3304b6281475087270d7e43042ca51b7a3660d244da8a05236e061475087270dc21afc3c48d43144546de2b691b6a37346cc863856d0692066485a89b5236f0d0c12d91b5a35e28b28d9c349146140de1cc8f77206d46c67508a351ddd46be2d1916f1e533ca42ca51ad869227c28d5c95b069227828d4c9910692286a8d3c0d70b851d661a48a04851b43743b6428587320a342cc8281050909f613e87590e721d2c79682812321428e8519190a34b26241a48a10a1c7180c87151a3869225ba8d0d1a10ada43b28d0c349227624d48ca8724a33f258c1a489e89d23184c7488f2ca33b) (ReplayFast.packedGroup 6 0x2f948a5896c82370b742fa81990a6a148c22a811b022a0b9417183490f56253c1ff8030844f040c11090ec8207006c11081191452040c1138ee7111e3b4c3ba86e7144e154c5f2846313a5089e50082dd1362180c29a89f3133e044c0f888bb035d040e08c82210f8e006c29a82e30bea06648ac85230a7e046c08a846680370884136801b09de42f200dc11905ba09b41108a670656089c146834912f226843d687a912be24c424090e30c2e15bc2b8876d0ed61c3c3918e89204212b47508ef9073a040c00d428d8232088413682270bea0664295852305ba299c172834913421eac30b876b0eea3a243738ef90aaa0d2c0ec8341230a06c4140cba520a1089e08c82dd04da088453382cf06561f243e28a2b13ca089c500848120b61db43b5870f0e461d8c6668e89095a3a842b78571073a3be4075801b8382006a113c1190442279413682dd0f8e17d40cc852b22b2148c1138ba513a60a3482d422785ca223c8c28fd91da5088608c82dd05ca0b8c2f485f50642172c11082270a6a1ec41a482810bfa185c3b58e891efe3fb2140c535126e180c74f83932081089e110832102320b7411384ef06922594495896120d645ba113c22105020c842b6811905ba0d2437e822712651cc6496892b1dfa21a2113c56d21c641cc4bd848112c108862e5811905ca0b8c2f485f50e6221c408c82dd0642172c1408731044224944869073044d08862e5873105020c8408c82dd059e088451789b3044f280c113876b1d1243a451042279dce128c74b84fd18f108862b6827d20b61f6450387d5136e1db43ba86030ec61b9c7488e9f0aa6088411384630e691cc6190873109de244c3dacced13d51cc6140832102320b7416789770ada1cc42b68a07136e27ac24086030ec61db482d47318bfa09f430b85fd0eda1d8c4f3848114050a062e5832102320b8c2f485f5033214ac291853f0502046c08a89830e6213847e490a88e630664295852307da0d24398852b0f6a119a4c1c5f50a7e066429585230236045477383ed05c6260c8808967132e3a5c3c68466932f0b744d749838a561f5c2334281833214ac08c85f50a460fb42e5853f0a820c842f482811306138427a84ef1f82265c0f88ba5035e06c420390af02220e0426f8ce5231d265e46491011181260e0cc852b0bea148c1f682dd05ca260c1a48997126724dc8398932932f066429585f50a460fb416786030c2e259c4b287b513fe2e944a94983a30a07640fa83490aaa1cbc396874b1d1231bc12d834106960d6477c87b501811cc62fe89670c2d0a060cc852b023217d429183ed06420b741408925122624344b39084850314ac0cc81190bea148c19085e90502138427a84ef1f82220c5d291728503046417282dd0642066429585f50a460fb439890d90501259e3b6876b0e963a244b38c6e850314ac0cc81f1035e044408081b10bea148c3eb89eb174a27646729051145e40dc2318281050e395a398d1851a3a1cbc398872d0e961dbc7448c6f193a259e8868ef890e314d43d8c4e11f9212f425d81150eff0e9c01845cb864204642fa91590b960d24443896712fe13a43bf46fda18e25922e5c1190bea4564190888713da172a353c48121c10c8637e86a7064209b41a4897d134e2f9489589508dfb1a9c190826d17ca4222353c32104da14d408c82e30bea0664291853f02360454353853506921ec423346a78a6a1f44233c4fd21510c8613685350ada046416e82cf0bea4564233893512de25f430784850ec61bf438c87251db244ec190887c88cf046416782dd0ada09b42fa9159069214d44da89f70c1e281424287630dfa1c643928ed91dd2224c190c18502263dea08dc535097e06cc21290568233046408d90f50642430c3538321091e119c08c853502360d24497898b0c063a7c1c984bb09c244ba190c4670ada046435382db023644fc4388d33216a096c76a8191064217ec4cb898b130616c47948632932f0d2408d48718ada14d41a4896912e624bc24290e309c213b443981130652454a353c11b023243d443886a70ada09b408d811921aa17f44cb916321be12041a490c3125e0b444fdc76320c9265e742899709ca09f44b449978ada2564112857b0b0a44b2438c6a709c209b408c913f0332086c19f90b510e20d6c09d897183e20ca47a646a792e209b408d8119132e458c2fe86170d4e27ea4cbc11b023243524b8c21b22b211f41368119033242d419f834b0ada046c87185a714a921e62728b5485b7086c16d411b8232046c506487783320cfa08dc1191232046c13e8a0e90e3467458484ed11791ece1c9911e8e1713b447643f39f0e282a08dca130233119c08d83f309d213d42778119069225b443c8ee712bd046623383f309de13d4270811b0e1604641a488870f663b9c4b087b7a0d644b23d9c86d0a6a123c25d83931f0e21da08cc46707e613d4274811b02320d244b88ee710fd0fce08d870b08ce0fcc3d987b7069221c47738edb12bd21c61a487a90f5a17f443c86170ed61dd43b78c7b1d121b9c884848b1df218cc2a9855508860ac406a81db2026430c28783f9081e253a3dbc5fd069225b424286448f670fcc877811a87e7046c23383f320e61ade1a485fd0c2e1db43b5874b1d12350c4cb464598f6185a1f9c11b0e16119c08c83f31dce0d2443f90c30f6e))) (q (q (ReplayFast.packedGroup 6 0x245604d8f38917717d418c487180c63622434c52b10a3064c29147d98da61e12079c0f301ea17da233c5fd08cd1f560e5854a8f8f14dc61d47b5812206c23d8c61519a61ea630085ff16c11e8e8358fec8f330d645f6477f803614c40fb84e10c7607e47eb47598b463b3a2e5c5cb1099124e24984e509e6234a39ac4ed11891cc65a0890709ce2da238cc9ab13f11c4638884e509e621ba388c95509da21b2249cb0f09da230a215ccfd09250b6e4b1896f09ce21f20fbc61d003614c40fb85f90c7618c42ce801b0a0a187400d85310bf218ec31881f90ace10ac89b84bb0922123c16d46fd97fa137a2b8c5f5075e06642b846a78bfa18045b546458bfa180c53545d99a8a06ba249c531075211d436a84c1092617643138ead086117662988567034e3ab4219458d84b616322c8c1990a450b6e298862705b516361f685988ae317d48c68522895715b42c9426d87de2b820fbc6db0956006c31d81f904da14c430e90bd14ce184c3b6870f0e4607dc2fa85e10c6216742b890f3090212b4080858c83ef42f40fb90f30902299c3098c7b21e116360fc85310b2112ae30e801b0a6218ec38885e10c620b7416785f50ada07e4136859d0ae2163425586fd0c8a17f435344ab8c7607e42ec83490902103c2b684ab0bfa4382255c4ab136d1c460fb856d003618ec0fc826d0a621b6c2c68711218e19142fe907b09022454871892903ca1cc2388c1f70db6163400d863b03f21764388871904fa0d244d94719869226da388d07b0c060d243ac84ab8c7607e429889d903ca12ac44a847113f117661a48a030bb2281a2c6c56d0b1a258483986fc8db7006c35bc63b03f219661ab8f888b1b0d243da41f7833207dc2c6464592f625fc2ecd06120e1172e69f9190851b11fc76b426d84da178400d85310c3a0a342ce8c6c851b006c298828d03f218ec255c5011fad0a3616e85e1059e17d400d85310c3a07e431d86310956440c2b890ed003607e4298856d051a119c87381890c92176438686e10b6f12b4080859199d206ba2b8c1992312148a255c63b03f214c44f48a2913ee26d42b6847f0c1e176436d81e51dae224a136d0c9003609b425585390ae20bdc83d89510692275a2b8c26d0956006c29c85310c3a2cf456a8b1907de0afc31d850108e616742048d7d0c6112ae255826c8adf268c1128a2c895712ac00d44c98e7241fa255c475057f18ec0fc8531057d09b613685910ae213245b28b01170611fc1cc84ab0e1a1c8428981850b19132600d863b03f214c42b685b70b1a06142b7907b073225f45a484c9140915be5748ae113ae062430385130ade1c94520871106ae411c1b78325116916de5c5907b160d15c600d826d0c7607e429881990ae116461368b13167a2b542b6858d030a066458c818907de3a3c39287270d7e31bc12d8d33148e46544f4458d803618ec0fc85310ae33b048a381b1004233941b9856702ea4512264c47f044a3d1a136d0c903ee0a34264826d12de0d244fb456fa32a0b4439285d90a261b640c29169095909b6303826d0b46268c1a48a2c899307dc17b428d803618ec0fc853116da2d145c5847f08ea159c284890b08e229b485a8a31030a0a34823447188fe183c09091990992061438c81af0e1e3d4a233c6070c12292a190c67d0e090b6e2a684710acd0a36771851285030894517426d844e18cc0c287830b6e0d0a113c607090a35e4319421b816615320fbc199067e0d641ad801b03323b040fb80270a7603020f2c47503c9062624084851625046e29a84bc8207238c2768b4c8037006c4c0801b020626341a48a168207086c2f485f50236062429a810309c2214425d8fc9022a0e9c89c41038206006c4c985fd0c2e1dac744912d230e28620c4c21b059e040c00d899304da089c4ba91ab09020622136c1030036089c00d81030436264c2fe86170bea14ac0cc852305ca1dac3ba8e890dce18dc2aa834b03b20d0476e9185036202dc140411b84360b3c2fa81030036456408d853504da138427484f5097a044c467426d92ea264c14685fd0c2e12143b6876b0e461d2c3b18e8904da39f208dc01b043617d48ac81031326046c4ba82cf23560a3423f81898bfa0622136c5910b1a34da10dc21b0206006c16d8ee704da006c08189930bfa185c3b58e89225a1adc50c42db84360b6c081801b064213a4146432192ea0a3430084850c8a264a146d1ad12d50886274822084370a3410d81030036264c11389750bfa1d648d542e3869225aa146c5430036040c08d81990a560cfc1a589930bfa0a341a4865912d50a364f08d0513e109b627a88750692222a113c4ef2355088627a88ce823742ec08cc4e91615040e8d4801b8036261400d811905ca0b8c2fa811b0a6a088427084bd0976045408183490f461dfa110c1030442006c1a4898b20e6261a110c01b2349046e081826d0036046416e82cf023615b41a48959125e25cc4c58603090227ea08dc103069214ac08c85f50332148c1f6826d0036262c4b38cd28207006c48c8a1304fa465a00dc11905ca0b8c2fa8221003614d408184e1097a12ec0898115023613d41d387992271046e42b877e82070464110801b0206089c08d82dd14ce0d244bc89a10f5a1ea449886170ed61dd474487170dce3fb477c85550aa60d441a980d508860b1434881df129e) (ReplayFast.packedGroup 6 0xf541f0824f00fa09546a48d4719de333c1b683770bf62fa46ab507f84ae094c1758be29fef17e483f880c9a5f0bac865457d857a072c69742e98ad617fc30a8ff70eda0ba439c857ca187224c7c3888ca183080c85ec2a1047142e61298bf29fa73d2c36f482b90563f4c03a50af884a0ec2856c4db1df135ae31685f9070235ac1d8852122ed42a60e18976a14f03447e6417d82f6095c0be4a8d951a27a258fcb1f09ea2302844c893044a23d2472c4ef09e62392842c4ef09e623a2841c07f02021384840c32903e2060a552caa5172541fe2ed85df00ce01ac26f48cf89e6233a83dc105120d41ae021882a8593035c1645069a22e21326c2c5730b4236121c5c5f9071541866668c96a0b709ac1a1498d83a2263282bc0351fe5414e06780d301ae36d2828c1bf0372368a013c02f004e00848aa4f7b9ef63f52701c6110262137a533c5351c05011e0238a66a08f015425d50418b46165281bcf47232140a629a84be9d9f16a43028ecea01b0adc6974ff58c5a06ba7f6cda512152cde5af88fd09ce2cda45dc5e711753f6622490529faf03140394fcb837a03548094fc98a6613023a3c44904060ddc3a34f3d9e7a05440a28e209f7f00d40454fb381da04927cfc4550a4235aa3b4c76903d13e26286840a870b06ec1c24f81868a08aa7bdcfe505853da634881e69ea70df422283b69e9b112c8984d9992420d144a34a4783aa04e23f9c7f3148e3662164c2a505913d1e102827b0b8504fe09f8dda9e5f021414f827b1e293ca6351867096f303545bc498581ee2612781c049022d3be6229838707811bc637883b700261cf600c873c9dbb0e048b54edb8886154a76bc5ad0c653b4e291845507021e648a14ec1819e3f2c0394eb1887e11aa74bc05704651bde27486f6871f17c4291838f22d518de781863690db115420247118e2221cc277886c9caf258c4c484f110f91c4627a84f312b10b6e38882da9c37168c2648f2c8eb7171c3ad8578954b2a941a68a509c13168c74f84ab0822171a701ce81097537f61af836a9b6f1aec3c34dab8b4633b26d2d0670b0a346a6cfc3251b1307c41b54ced8ada1acc35f8ced0af5261e2d1898706e135f684085929af3015c4be4cf5884633d2662c4e5198a3bd269bc7390e1e160417584ae8ca318243288eee9a3f09a400d41c5838a038c7b84d05835618c2505c03701d603340c58a0b00e1323e22084c517b93026222837d0769213e20a8c088d0300dc340482b86ee12a41cf47f3829605146fe47cd84f2022a3ddc199215917ee22482030e8d152629a8c8e899f02e42678d0489ff14d4089910a899f133c27f87d10bce02e405a802917ca15241a285fb0fe513fe26786110bce02e405a802909fe1eec5f28549068a17ec3f647bb899e184427f80b9016a13f45f28549193a0e4c7c385e7017200a41a287eb0bf7101c2c844ff905202e405a87d70f8617ec27f8549193a0e4c7c387c08bf71ee43c68e970ed63a2483e87cc899f184441480b9016a152426787b90fa217ec3eb479b83b235622fdc7bd09de17a42d3834b069a21dc3dd44cf817202d426785490c2217a44148d1f1a6e17ec42787dd102213bc2d3834b069a21dc3f645fb898617ec03380651afa1e6c0c0878f1af213bc6e1882b1c411e6e194878f0f3e13bc80c85a90f3535f62fd81d903e235e63c78d5989de325269bc8291a3e133c2fd806700ca009400e813d09ea045c30b8fd912e5347e05c80b5099e15242f4882900ce019440c8d1f1a6e1e7408284f112e63fe4706836710ed34de033806503e205ea68fc06700ca009400e8117106707c4417c329030120ae06681bb03be1a7c3238f6f00e200140924829905e20a4415908f10650c762f985e506393476169864896f700e47618b7a9a270f7425f4d098172341605a854a99f735640394ceda322087c12d8296998b33143b64ce98c0a344a672c4411f6531861528c60988704fc62147c781361f1a2c8c52b0b212f460eb8bd0811f03240474c9d8a4e33ea63cc0ef1f3d18be02f8f68877718ec68f425f84be0eea21ac05f1fe910ce21a862f08651d1e2c387471f51310e0dd8976984301c4003823897db05147d98eb30e06005c0028c429777020c7584ba59c1a370c0a08e2096c3397471f8df70eaa394207fc5e70bd203fa533c0d901391a66064869893f714ac4fd4a47829604fc6d24a0b9e9e1972500c1f9189927fe24084ae93f7148c29f81d1018127ce1798e22833f07140cf49ed836a06c40788d70936f015408b49b192aa00c24d7d179184126ae27a8acc8223044402c49a39cb2397413f8df6931b075c19f492d8c3624b44c6499f9e16265e227854a931b125c7c0498786963a2a4c2c1cd026d260e0208bba84eb083413a497f839a03dc09a41cf839e067a136cb4904da2d924bec381006124fe1a48345127d25ee1a38345124925e61a28aa092e725cc7048d9f028a380a4bbc0e9024925ce4b58dab0296386a4b5c13f028236da4b3c58f04c50e361c6840492c30c7418c81d3026d086e057821a92bf455c29149558a56127c0cb894fa2d6148a0c4c18921fa2c62380ce211b86397472887011c69195e2fe86571de924ce18e892f81f617da496c2df125910b6028842c925b0b84018464382a2190a495c61109360b842fb49298a6a3a04018810f0979)) (q (ReplayFast.packedGroup 6 0x3f3601684590782059c6e6845d228e13348708d8b1af640fc05381c3037e37746e78dd9078e377c7e686650d4a439c235840f1f32227a873c5c5199237a281fc02d08b20f04266816721c2362c6bd9147098637340739009a07e04927f4c6611fb53dee17990ea9d7f44fc7ed473d8e7a01ca6ddcc510e7b001c11b46958d2a3064103830785e608da0b3c167060e37a415b8dd71bb20af46ee8ddb01ee373c199913f04a63d1c6e943079bb20c1c6ea80f71b9e059c15c8ddd0566375c199913f1e8e44c2128d13f0b0e3fa41284307a2b644fc39e806101ee373c0418d7f1f56059c05f802d060e44246f0473d82ce02fc05880f71b9e35fc0168025014207046ee8be921c20ae46f48d8b1baa0c1c7ec8de0860f136c1e0416781ee059c6f0873d1bc603e48ac416782ce37a40128271060e03048a98dd51afe030c60bd0e11fb2362a39ec0f701f21cf46f08ebf07da09c418380f701f636ea39ec1671bd2454c6ea85870e79059e18381671ac6377239ec02504e20c1c06080c322a637546bf844521c21ccc6c543079ef6059c6ee873d1bb60c1c873473d887a454c6ea806101ee373c0418d7f10b63eac7958fa708b637a439e84531bc2161c882843d076d1cf607b8dcf010635fc21e91531baa018422d8de91f563e9c6f184591bc2161c1be83b682cf059c22d85c102cf009413881670257030c8a3812b0181059e6f480f71b9e07048a98dd500c2020c6bf915b1f563e9c0b384c309b637842c3873d0779059e8ad802d182e37846ed91531baa161c03080f71b9e020c6bf81c11f56191c7d39009148e04f40b391451b1540268a98dd50b0e03dc6e780831afe0704804515b81f203dc22484471bc2378c8accebf1df1454e8899152a2ab093c8798d8aa2a700ac1214f7ba28e04ae2278de4824709c4091812b098613142a58de70abe3dec6e851519bca0bfc0708dd11b1605147ed4d7f9afe37a41528dd89aff116c6bf514f86ce3742037c14503760014037514d88860ac47d5514b819a054403849678556259a21ac4350769451e068913aa28b01c400483b6a2870bcc8184271a27609c40669142a07f3cdc7ed4ef19de209da138c2711baa06dc0ea81d7039637346ee903f1ba109c6138914383963742138c23d04e205140ea8dcca27f033c89dd0e11b1509c66ed824b03ae072c1388dd0a1eb0f2c6f24f7b828a08f611e8d8a84e302ec6ec82139b16377415180cd21ea374c7bd827904f6375c1098270a21703447f94da983a604ea11ec24b1bb5003e0e1805f05e6003c7d582091832005411e400f801e00446d44eb98b8a035c14e82b9056a37546eb910b1ba62efc75c9114925f03e449742159826304421f84411bc6378410a8ef8a26f04d46e65135853e09ec7bd510d80560ae488682429b7736ec2a651319bb609146e9425184a2374a096c1bd05461ba2054c0a921be04b4897c1631bb5437e0b58dda815305a4054477b88a2156c2a540a982c21dec0548de48ef704c40bdc441025f10fc6f08ef91bc504b6098843d182630440c1830d060602a46f28441222102a6098812d025e02a4070817a815304c40978067027a0bbc21e8c131822437c6c5818306120c341818dd52222028c054843d089237a406082b71bae081c3bd8236a257376c1848dd49f8f05947e34d4b8706352a88fc1d5026d446601c911781a201ca88ac27b058d444e1848ddaa2230e246f0510d860a376a801c0852005442e88190fea213161c2248fa718320edc882c0191f51440e06b8f4d855e3f62210c4211e9943fe6c5825184a2376a822cdcd1af6411287ed0e71bb543ce8798dd8a1eb09146ed50f3854a035c7ec90f19baa43b61268ddaa1cf439c6e8864f01ee373c0e090eb86ce3772873c1b91b9e0ca44bf50e184ae376a86fc1671bb5436e2c3837708920ef2741c0910369395e27984f51639085626a84d90429385e71a8db30292385a707ce8314b5262e4d3898b09de25926fdc149029e05446fd42f5819a0bd2388c7111cad227e44f8e0f082a379244fc4170822378a3a2c0d10e8a3ac2445c89f068a222a857c05707613c160628f049f2b01442fc8f94a06b1044758858f0e0a19f41fc4f95870242ba758c4111d6130060688c009f1f0ba45e94f6d9f2a11aa61acd4d086a005c1da417b830630d40bd4dc188fe13942564dbd8bfa21326c8c5052069363e06b8f469b1b0fbc7c785108507363c1418d8d04f63642141c27f050636f26ddc54b0a4a148a6c7cd8f1b760a246e04437887610dc1c983ed1ed943660f881131a4d15c630e85f9033215c40d88761067d435e1728d709973140c65c50d587323bda845c4571ac5420e475846311693fde7fb89e8a0f717e4516907b168141fe68d858b043e08d412c4ff78732275a7b9c5211d4d34be06880cf1a71049e074812691df107c7b985808a27066485a44a5865e144a174cff7210612a483f810521aa34bc08284a509520ba447785fd1a6e422a174c2e9211e23ca697cff7210612a483f810521aa23dc69788fea1ab23d447e856b120e15e439b8e8920fa242a868c075218f113460450c3813622d283fd07f143628b45118a311a4715ac2bc8d230e6d41fe27990c311153fde2fc8ff713c727a44f589e7211e278a7fbd0830bf23fdc45f88c71a5e23027fbc4e11fee18940a7907f17e6) (q (ReplayFast.packedGroup 6 0x37648768dd5054243846c5913f04e2440c0c384411bd204fc6eb82b70182019c6e681970582021c08f42c180ba1ba47d58ff3157e196c60c80071fb6048411b413fa1da37548708d8b1bb2440c6f4813f21da37541038085088243846c58dd9054244fc02e800f04e20b043748fab157e196c60c84c31fb608dc09e82f3026e3732160c44121c2362c6ec90ed1baa0a8489f800f04e2070c6e682c1046e1ac47ab865b18a23f6c004813d026e130c61342c18386373417790fc857709e416342b3853e4452154c45d113e1d141bc91170b42196c36e83f884ef080c01c9117045a1a84331426180721d22128c4db1b99092e1528faa842b11043bc41879bc2375422d8de9220644ea094c3d11bce1164034805d04e237640c383c109b637346bd8ebf0c8e085409480c0842b451c15c82b3057637746eb8de9038602148a6418786fe377c01d83871bc611648a380730e8a17146f482bb030d04a612584e1001e09c46ec8ddb013e04f46bd83090269027e1228dd30cc61b1400782511bba04a46e683090582027c0de8dd08253196c1288ddd048a374c33186c51ec202cc6098c110386027c177830b060204a426184c52221027e06180b1013e090c33c82151bae0bfc2f18dd084a309146e980c3060a19e489a8dd6849744c411ec0390427030c0394209854244fc00782710c8e30647ed8dbb027a35ec177813483cf377c01d90e70e8a378c33186c509c20a8489f8ef909b606746ee90e7059506766e681c32089061e33286a5087e0f1c73f834f0b7a37a2095cdd91bb604ac6e8825704a6362c6e9803907c6379c09f8151186d059e0de81e6825744fc228812b030e375c32d8167203e37520c3d0e11b1601cc01d83d91bbd059e0078f570d0e0bbc3278f7b1b9904ae8708d8b01c6114413882b7201a09840358dcd1bc20f8c6f38d7b098a3f6c2268c09023f31946f140ff89b604da04fc05d0cf240946eb8dd3010a0aa401c8f5c80bf37446c58dd9013e37540c38d8b00be084a04fd00b027d017e15d82bd1baa402c6ee400f805a3f346f080ff1b9e003c21e84450882378c6f28521080a11d4813400f9f9a378404f8de921c2362c0b38dcd1afe017c08f800f0256067455f8197838604fe6648ddc813f003c7e68de1013e37540958d7f182d003e08f809f1baa3f346f081671b9a35fc09f9105032e37a42c3800f1bba0ad46ec8dd71d722efc6f286b10de63af486d8de30a8e377a0cbc11f013e37540b38dcd1afe039c15e82b71bba375c0e182f3170104fe08f809f1baa03fc6e781671b9a35fc07385211bc6021c882813f1bd20af46ee81c3207504fe88280ff1b9e14846f1850d023e027c6ea8fcd1bc2059c6e68d7f0b0e003c1fd8ddd0b1e0ad46eb411fa20a3f346f081671b9a13146f384c3013e3754012811f03763744870840d1b1637a409f8c5d1bca440c6ec413f817e3b2208fc09f1baa3f346f0823d1bba047c15a82bd1bb2375c6f48085040e3ec208fc4c3032e059c6e6811f0242017c6bf8fab0c8e3f6c89d411f847a37747e68de102ce37342628de7098635fc073802504e2047c1048de9033a1dec2068be90c5e374409f825701c908f60b38dcd0986027c6ea805f1afe0bcc08f82091bd206747d58647183240c439e90ff1ba5082608f809f1baa3f346f08d7f0b0e1cec0cbc0ff1b9e009413880871bc61154290821b0181047e07f8dcf04e202fc08f80871bc6048e290854c823f027c6ea81671b9a017c6bf8fab1832047c6f482b70d0e375a08fcfcd1bc235fc2c3823a813f047c1598dd7057637a40428d7f1bb244fc0b38dcd00be0ae46ee81c32026143c0cb8fab1ede02fc07382710246374404f8d4d0e0604fc1258d8a832f03fc6e78fcd1bc21434290871b1bc5048e8708d8b023e0aec6f480ff1b9e3f346f090f3032e3a6c6f2411f82ce37346bf80e7005604ac08f81231bd2067412182ef0412070c8868ddc824709441278d8b1f9a43cc6f0411f84a23f346f0811f22aa37a208fc1671b9a08f408f812102563f346f0805f1afe039c0ce845b058a3acc091423d847a3f346f081671b9a13146f384c304a204ac6bf80e700560ccc13b81bb1ba210348798de8881b116c76443bd88aa3dca199c0ff1b9e00b413880870006378c03884550a4210143328545081e1a946b342778c5e0bbc1214251825603fc6e78fcd1bc2059c6e6805f1afe00941388de518ba113c6e880c1037603846c5814504a2130c2628de70ab615142908de3010e1ba432d915084a33f346f08d7f10e1067607f8dcf005a00ac04280871bae378c22b8277033a103207fc2511bd2116c6ec80ff04a237a413880250b7e030207fd13f04a237a48768dd502ce061407f8dcd037e3f346f08d7f01ce09c405f82bd056e37746eb82f306661a54344818f088214346f2854d1a22126c6154251a1da37540b38dcd037e3f346f08d7f0b0e11241288dd9227e454c17990031bb909460958fcd1bc211248768dd50b0e059c6e681bf0106017c6bf885b20263cac37991531bb209447d48d8b0032001c1de81211eb9454e7e68de10892059c6e681bf1afe020c8768dd50b0e1cea095c02504e204aa8a2c44f0ab61512882d13f1bb11a260b38dcd010606fc6bf805f10b616cc3444213828a084a801c2b51bb2375c89f90029f9b3f3481fc3cd1bc9) (ReplayFast.packedGroup 6 0xb5e16b8ee48d431a8451547339b06185238dc5311dc116de24085b68d433ffc34ac34b0d1318ec7b5468793da0a6a32bc5a90c0a126a317c91f068e006c4e145e39cb637e413f8e5e8bb317645e085b1178d17662d185a9177917565e28bcd0b422f2a2c7ce371c4605146e245898512032478e4585837a169a287cb1509e62362264c56b20fa36dc2c444ad8b46132477b449b8eae171a22bc5330975114e09082fc88a338c470f81451b7d090e15c8242889b16a4181440586ae0b7442443fb868a25220fdc1fb06e504c627083fb09de153c38884e312de101449a813112e110161fd854f09de1c444cc860d080a262a206c1f106e51016277899913220ca403f85a920fa15ac20243fb8a9e258c388895b12ba01fc1fd44058f061e1439c86f920fd0fee38883290ad617fc86590bf043e1dcc12c86bb046a162c2d4898a8783110423543bd80820e7c794808c877313444c243b3945a0d145634389822a12e4899437f88822fb21a7c14d16f10cd60a688fa8667052c505431f89a2291a18dd16f0b0a3bda186c63b1f090c2e2d19190861303ac3404305a22e11047e7404d836201340d7404f80a6013c0d9430388c6171a180c7390d9617542bd42ff86ae42d407b87ee85eb0e642bc42c78c5210ea0a9c61902a61a3c3ba42c18b9e12b2154c5fd0bfe2dfa11dd023047613cc27a8b0884e3112c798425191ca2c7a125c4551d510916313836c8477408c11d8b52847b11d4751423ba04613c45894213842623ac46384e311ad08e60e89032846f2e9411b8dff029e369a11bc1490286366a109c213233a22f2109c4ef1171082e45488ad09de22d2104c5e70bea0c6a0f7c63b195d079e1528742833b0fbc69d8514832715ac3ad409f80d2027a0c3cf3d1c2d047616e811c82f7121463d4179a04214440b5c39307da1f1a0b2c34d05ae04842768656825f0d2c7ff412b868e26f2094c5d902f1047608e8590823f113c0c9854a823b26348ab40ff83ae152a072c59b122902a62678fc080bf01941ef89288023034c125400f80a225f2001cd7f001e03fc06190e11b16000c0088de101520bfc0bd805f1baa13340ce90eb1bb502a600190e101fe0394008816480bf00446f090e10252362a008c00f1b9a03fc870844108920bfc02f8de88007000c8708d8b001e37340088ddb028a453a008c003001e37348708d8b04a2198400886911ba200660dd82f480230d9c6ed40039bb203fc06190e11b1601740078dcd1bba070c0018fab18321ba432d80111baa0bcc6dd4011802243846c580190072374c10580ff0162090a00cc00f1b9a37740e190e11b16017407f80c300061ba432d80a88007003c6e68ddd038603fc06190e11b16000c6e882ff21da3754179819d00320f746ef4003a1c2362c001800f1b9a051461b4011802243c2056c55f077902a68708d8b042603fa04fc20b1a9500460078dcd1bba070c07f80c321c2362c7f882ef001e37346ee81c301fe030c8708d8b1af605146e882ff1bb200646ef83c51bc20b040018011183a314200cc03b032e3fcc32d80111eae08da007c0a9058e376404f8dd5054202a426180ad0cb63d2c7ab800f025608e400c83b8801f02a426180ad0cb63d2c6ec809f1baa0a8487080ff1eae003c6f280e508820ed400c823705de193c6ed40ada1c2362c07f80c3001e09c4056831f026902b68708d8b015203fc06180ad001e304c608861109ae08f40398fdb1ba600ec0978eaf1a96377a04fc00f04e2027c8898134813f04f46ec80ff018643846c58ddb02d609146f38dd3013e3f52054c00f04e204ec895811d1bc2003c138813701fe4384054812b03de0392054cdd9054243846c5811d1bc2003c138813b026e02a407f80c30e6504760078271026e437c0078271027604dc07f80b321c2304c608811d05fe060c186830307110476870845d001e09c409b80ff225e039207fc11f1bc2116410481871bca047c6f0806b21da37546ec90e11b1609c407f8dcd038637746b08be91bae37a42e281e7023a0cd20f3c11f1bc237648768dd5041203fc6e681c31bba09c40358be91bd2061c6f285c51ac2375c150913f04a2198c36291151bb6094c6e940ff83ce061c6f280ff023e37840358dd921da375415090e11b16003c138813b026e0bbc09e82510cb63d5c34382370476375c0038ef90fc203046f18ddf056e0aa46f44251a1c2362c75f8dd883cf09446ee81871bca047c6f090e11b1637648768dd5227e0c042668de71af63f6c1e381e68603047c163c4db1bc10946104811f1bc2070c1284209830e379407f811f1bc201ac6ec90ed1baa0a848708d8b227e09c41048dd7058e377c01d81971fe6198c04386c51bc6114c06082b718c237a2163c11f078e3782104c0ff1bb243b46ea82a121c2362c89f805d010a3eac8708d8b1bb243b46ea81871bca191c0cb8ddf023e37841e28208832f00ec88b4187823e05961e68de0825f003c138813d026a0c0c6ed40ff823e378481f8dd921da3754150913f21c2362c07f812f033a377408f8de100d6110c5f48de8825f047c6f084cd21ea047c09740ff823e3784007827101fe047c6f0800f04e202a426d813a823b0bbc0078271027a047489b413f82ca04da095c5870255047e08f8de51bb243b46ea82a121c2362c89f8fd9025704ac6f4411f8766)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3df2357c01d1ac11a8600e8c688b83007462e45b7803a2fa2060c01d0181133e00e8e8c8063007401844b1803a3a020e2c01d0136349c7f587c7038a06ca250c5d305e9101e3b682e70ec50c161cc86a10b9a173c7a185788593437464b419f89e6067a146c02b0941067e86e908682a71eec2c840b98bea164205bc527071d02d6194836a8153067c0da406b81de04da034c92f026d019e01d830480cb0ddc1cf405b89da054a014c63b03fa0dba00ec02907c6019c0328833005201ac03483d900b602a430a876d0e461c3c05c80b50c7607e41b8834b1ffe02dc00e8025993a153200ec1f900ce0194012801d022e1e3c4b98abe816f14c40fc889f0a721e7c40e88270f2616da035c32303d202a2034c02908ba21744258ecf10c5016e30185ff0fb900a60148025003a02dc03483230f72180c30a876b0eea3a2438b86e700d60ca42708a2b0f1a045c14688290c061e2c033806500b61f5c77786330aaa154c1a98edb05921fca035c06b00ca0fac1c987c11f0e1f0a146c60309c228ac28087bd051a1efa034c06900ca096410f87c121961f0a05bc029016e01a40338065080e0c8c852825906ae087c1a287ea880f0d143ed87e30fba26ac3ef40b7805202dc032806b07d60e4c30186150eda1ce42038ef71e822112203c83b108220d205bc0290c0618543b684e114561dcc329874b0e720f7405b880f102e20441a48d1b0ad61e847c3821f08c21fdc4ac8812816f180c30a876d0ee6194c05b84071fd612c41a487a489630d243d787a7068a26ac3d5440790021fec3fc834513561ff205bc74b0e1e1b2c86e883b106a02dc10f8253213207a408284cf0f2d02de034806504b20ca43cb810521ee12c42e98959106d00a603580650fa202dc194879d107e170442e821f1fc2212c2b5802907d613845158819020a22e47f58804805320fc42587d107263d0439b86af0fca0ea47fc8805017200a442b84071ec63c4c1f788228fcb00a400e84610761170605b83230fca0ca4425860d0fa20b443ce8d1b1a1a1d0423e86cf2132040408288191456046a05bc0b9016e01a4033806504b2087c42e883f1096346c39b8e8913e61f9443185c1101a419a4f9c06900ce42941a58da510c520362d489f319d107a631d8f1e83c707a405081e28f2713cc40b881d211e20423c7c80d0f2613943c747ed8a4e33023f5c7eb21961fb25a9cf570cb6314258fc44107692c4e286818a9083423c42047338bfe168439944cf899e34242818fc08eef1ddc3894b09814201c2563cf370e751dde2b58776957f169c3cf4a478b0e1e8a515c4fd0a0a3422406c4f309da2032514c56b219d289e2d085c68f6b07d43da4a1f80aa45da0fdc32903f5178615a85e0898314d426049598b4224ce49985c681e717e407984b50e7916962d2896909ca256249dc62506e510d61a2893a802730d40098434871b147422a838c85ff180417f4a178a0a14b4260423b9d0212fa109c23b0425127e5dc8bb517623de45ba43a38952010c1d1449d893e12740184a0d9cea171472e423d8b3608f2505c1bb16f127ee2208443087e39e24f2c4430b8a11b24e9c1cb0acd0b0638782c0938718543b6874b0e6609ec2ca49ab8bfe168485f899121961ccc3b98f470ca6035c2e349918bfe36124c5ce8517462da42718b4084c7081c153826292e325c40dc81bf1c2525c67158e1092d741446d781bb1b4125760a4900892b7052471d473589ca1cd24a4c0831e9124ce208859288330e6420c42438622090a48fcb4509e22e9a48aceb50e75239601b80cd029601c245ec085053e3eaa157ce751c7e39cc73682af1ca117562ec85d491730e647bb82f4860b0ddc18248ad828e3652454c22f046200c244fc48f1a01223e27989aa8bdf2e8c2788b408bc317a42f085ef0bea3bc2424c0f91b511fbe1a68f668fc327c41a28a928f932a84199c34514090bfe30185fd149907860dc81e085c30b8417f430783720cca156c2ad060d10ae282842a8d33070434c47c5888a3f9a3d4c44117b904fe0e3813e8ef7084474b4779806a3f5a3adc44b19e9139e0e68f1688e3139c2384757892e27ea3a4c2e112650a1614291408287050c4b547458bfa1ea20f2c52f03c908e629082388e7b014c77941e1818e078239dc1bf1f650aee13f8fbe855f080c7d48c190d821ac43798587055e112410f8235042a39a439d8df7076e0df4738842505751cee1018fa9055e162472e42bb9cba096406b85c50576011a37cc5211d590ade15b8c868d430e6427790608c5f41e430c44c98036166c74a44c78a6a3baa0a9c12102a508ae5148a2b0bfa131c350822b0986150c515862f144e1324514462f911e1be45148a270d4228342758e870eea1b9c3508a0d0aa6117423189d307523fac31746f98d42130c28544c78d4208ac2618543141a28ac3e287c9144e28a427486f7200a40643b587750b5a16a42d787170dce132428389e508fe33146ac84c70aa513263508a0d09d240143ba86e70aa61a8450684e9200a1dac38b90190b5e16a42d686f70f8a1f2423189d319fa279423f8cc51ab2131e2638fcb0de60852115ca17144e08ac50f44618b36026c14d422b8d422834515907d0b5215ac76784c90f061e143c384610e721be43298d1b0af2162c2e4804517ba080c375868b050e08aa350c6a11451) (ReplayFast.packedGroup 6 0x2d3a613c4910fda06844af4c21899e0afa486c6111219307629a90f8813b073c04e8f96974b2e941154c1783f214c47ba4c1385ba0d5c6998ed51219304676e8c9c86071dcc329801b06052fb600d86190ee6194c181c303102d2fa61ab8f8c94570c8c12c482783da37f2411c3dd145504a60238128817702ec780410d821a06ba181c827068a0d2449f8823128a0c0c49c4827845604ac5d18303104d2f86344834b1ffe218a5d2c34917492bce2778af2927b0d1449e4ba5868a25125d1c911068e26e2095c12b12312e6e1a58f0c93df13bc4f7443b88de10ea5c4c0af22792e0646f83ef11692dfe26d83ea96bf2be45ba83ef17612d5621983fd01812a2e5548a7b15660c14545495992b22a225a7c4cf0acd2d2e8588b2e94972d2c525860b14bd2d2e306860f16bd25a68558b2090e72d945cf84e3167921be43984f509d221ba439c87309da25a259ccb4f09da239a428c537093a0ffc6338851034a265c79c4b378262262258ece011b392c4659784f117212c3e3f683dd19b12c361d687ec8fe71fcc7028db102823852486c90d067d2b661f084ba957f0e4c7a04a918ad6162a406c80d09ca13bc5484a818c060b22533cedb203129866c785c88e6b22dc464830511d91cc639a8730948b240c48385a3121528ae1ec8566944b2d042d18b4491fb241c47e8fed11e9283615c8efe93e7257c2a149ef89e623b24a8c951068e29f248fc0bf20711d5e48f890a8bdf17bc48344018a8210043ab49e58732231a4edc047034a0ffc63349c994c218524e0cef1052920fe3258c3e8ce71874344883f001919a60dc81bb0cd23c3c33949bf9206241c73d890a8afb0dcc2be836c82cb2acc5db88f314ae05945ac490d930a0c5a200c4010181052672881491c3d0dbe486836e9363033c15082c30d82191c60c8c20907f0af441f4003806e00d4001449b8b46126a4d5c2030b1242f205fc0bf194d0d960eb80ff017e0d924d4c0e308f526368668614929f2d7427688f6918b124444483810a451c6630085fd0e311ece1a2822a8943128469b458d8ada3a7c2c68f2c8557320c2558c6f05564242324c8c513b613a44ef45798ada15e43d98648869b0d3483848898922253a441c88309de22224bdc97b1aa925f62f0819923091e667f5879901c925ee1f4820092b32ac41648a788607168418149558cf209622c6c21f072616324a1c0bf0b81213e062884e860b13bc182494181ae279215dc0c5057524b606a892c86ff03341bf471b8c761c6a07ac4b501e924be2958cbc8bc300b44aa4337866e1782424c30f10910e2625983888b130a842c44571887e40d2299c5330ae1017e02e8cfa8097012c02f4769819a1da2427c041109d0c260a78308825b034c09647fd8ffa2cda496c44117c11a0622a8d6a8bd7053c340458d8bd616343e3489d925a1394279889c925b226c2768a80925701541d8492999a636ac3b9492789c2159c109491b93ce0d1454547f9868e0d244e24435886a244c1a389ba886b0d2421a453d8c76140438d853d08f21e4c34447d98fb22132110c4b109fd055e29a84fd02ae449c3fc810f074e1e343dc803104d60d0c0d282948207088408148538b46410a094c32903e204a241ec853190620f2486d07703a620ba468cb6b090a2e220f2c63b03fa079239ac735162213cc46a48cf94a613bc52248c589de13944f748c185a228da45fc2a11d8122e61d4843a91533c8c6e08b4a90f313bc2748b0e900b20142778878833722a40cd8522915317d44c64119a176046244fcb9b09ea23fa442cb3909de2e6a3c7ce570f1d1256089850709fe1254079486392f6272241bc837068e21761a2890c90af0d24115484b94aa13bc52447c3906a1f0a35ac6b508392116411882690832074490483f9fde0d9241dc71b085a280241bc9a90692249a41ac34506922502419c1f9003520a6077911e904f24741a3801b1381208e1a483450036250a40bc8171242006c40ec347138920668428b2309ea231240bc349068a006c4a348138c2e1db438786cb211a0bb207ac0f5136d204605880bf08f5203e27784e515b1203654084e91509201659384e9162920061a48a248fb71f6c4678b0a8ffb1ff458684ed11811ff627984e511a11fee23e84fe8aef15dc495478f91c613bc45f4363874e1e3a04ec01f0139046608c8b1c86c30d841b180c08ff3411c25e47f78fee220c27689da8fef139427988848a1f143c3f5c4e509da2322385c70b16aa13d446c470b89d21c2a3f2c1d701811f8e1f685908fbf07641b547dd8fba2d4427688e88fbb13d427488d48fb713b427288be8faf0c8c0f447d180fe044c28390808f8726fc1a3891a8e931d244b047c189d240623dfca0d1ce50eee19483ba838b14dc0e244fb89f6227a3dec09b0a6e06c20f5c25d232105fe0bf81eb082610446f841eb9cca105c6f9417f9bea39bc20a8e66815302a40d940f3830605fc0f5813a803b0074079423b803a08ea3ddc01d209d127600e849c8e7b007439e47b9803a22a22bec01d0af90e2600e83888497007412547af803a3dc2007c01d001d1eae00e8d4a8f4f00746bc4571803a15c23d2c01d14cd1e8600e900c8f3f0074769479d803a26c23abc01d0ead1e6600e897c8f2f00744964793803a1e623c7c01d125111be00e846e8f1b007489c478b803a)) (q (ReplayFast.packedGroup 6 0x21841a28ac9179215b474f8e9121c60e4c1ca839b22522dac4688489127e3c4a094c6190eea1b9c59c8a1280bf009430c876d0e96016c089827906de017c4048ad7148633343018397073a0d1453f85810ada3a44871847d0902120c57587e30555017e30c87750dce254c5a1904d164d016e08980250252016c02f84f509d21f4416488ab1102055c1a2889885931f4427a8cd30ee6194c164834505ca118c8b2911b194d0b9645181570fb90b2627a8891089a223202fc11319a61db402d81290eea1b9c3b587170da21ce42fe805f209a0b243db82e5147a0b443e8815711622b743e081211db20bf426585d3090e17ec2bd42e58592334c3ba86e700b6017c8268345211e29da164ccd300be082e3b58e890415017e0898129094617f402f89d5147e200c3ff834514f62bfc2b68e9f1d22438c022822306f6055c768848915bd017e0898cd30eda016c09487750dce1d2c2fe8a670fa2017c17282ed1d3e0b247ff42ed99a61dac38b86d10bfa298c48082d102ae0bb45b142e5868a334c3b587170da21db439c85fd118228dc45182e5152e0bb637b812106a60d4417e84cb1d96325452380d50de10b968948abf1575017e66987750dce1db402d811302521d2c2fe805f02ae08ac4fa8e9f0dee0b261a5859880bf26cc69589c480b704a429a8cd30eda1ce43b585fd0226009402d84e100be0b24172857905da28e2172c2e50fa2055c46942e5a1360b263e883f280bf14d45298a0f05a215e45ce405b804a04a4669876b1d120b2402d87f9004a04a4164805b05da423c5ca405b99a61dd4347876b0eda1ce42fe8af114a62e742b6805b21c61fec474405b94a60b4441685350ada3a7c2bc8e9121c601141ca84fd04462d44175812100b612240aa80cd00bd0b260128cd30ed63a24507820ba25a08aa094ccd30ed61b443b986530eda17f4089802502520b2427082e509ea13bc19685cf0416459446145cf865207c403f83732102189c0808955043e0c02196c4e11032233c19481f100fe0b441b58b9b105d0b9666987730d761db4172832d111e082c566832903e22444407821f19720404180432d99a61db42508b2105db334c3b986530eda1d2c2fe8e0885cb2bc42508b2285930cb40948113004a0bb416485cf12ca1edc09782e515a2334c3b6870f0d991e6e3b58e8922591b364588f2515c90b960cc852b02a60b941a087b51a3e092a2e7c12f19a61db438785fd0b9e2b4c4598f2515ce1e6c17245cf99a61dd4373876d0e9617f486e8b3b1d3e16662fe8e91043e16643138ffc8b3315b414b825b0b310b26669876d0b9e334c3b58e890bfa1b3416487f9a25a2bba366d12d1641173e57890dd16450cb6094802505da173c19684f509de0d1444d45cf99a61dac74485fd068a2a2c8968958865b2a145394129822609e4012812905db0ca40f8812f06d504a6366832d0455044e01287f9025e0bb429a85cf02263b9c0948c1c8b9f00942e787f98036218a2e7c0250036173a1f9c4e10a6a452424784bb07260fca2e7c5cf025613d43fc886702551fe61a4834510d5173e09585cf06920d1449c8965128d173e0958ba3106e173c695890e8b9f25943fc42ed804a006c17642e5833214ac17242ed85da0ca46c442ed804a173c01289bb004a0bb22e7c93706920dba176c2ed025622a41a383450b9d22a6545846312720d244dc42ed9d9604aa172c33f05ca4612012c68903d20094344834b077607e42988a4d0a7a04bc17f88ef0c2a25f43b6876b0e721b4445482eb1e5a0bb458148a98e1e143c18088a905ce23245248ee5162929361dd868906963ffc4778345149a229a356c67b0d5a06ba2c0c5811605293653f819f151d26ee3888349068e26ea4deca55109613a45f28a4c937726f427789ba92ab0ca403f8955052d270e669876d0e723cb42b687730ca61d2c4a3890f0b4644748208223234e171a420ccd30eda1ce41a4822b0ada3cb442085fd0b46270a460c2d311812bb632e8074927f0fb415544af873212ba437c86f0692452248cc76d0ee61d2c329893290cf13d4433889104fb09f411545998b321044765491395e62b5a488c5fd09de01fc12c8aed046a15ac2d4858a86df284c4f5830513b107f60fe83290c7601fc284836e865b15b482f88ef0c2a3a4c2d1911d0eda1dcc745874b0ca641042e3832d040a469a477c89513d6067c4ec48c599920dc2012c5050a5a18ec1b381d70ace208c2399127004904ae49f812a9113149c462483b8a4e22220abc48f02ad0e2608783888ae30de42b841cf8c7620ea025c3a7009506d60d881b501e2073a0dbc1b70a891b3662e89d48c5f15b46c645d1a1962e522e7c91912220c14489458197420c1459f42ed83f214c41768b3f0ada3cb43668e930e6e04042e787211f7206bc8908b1a85db0e64250862f0b021db427087410c2a1c6c36785d108ba0bb4477810101122802653c4f511f1325e274904c98f714ac4be4a73868a29ca542ccd30eda12841a28a8489431ce42504c6998d63c4238cc13d1dce1c644fc861509d21dd43738b39a09a28ba469cb3909d213d44694c5d941e0c144f34c378b4624ca540c4f512cb118c7654953860a0b243018a5489430e64250493790fe24dc4a9896509e62a0260bc3990b01027660b87930139044604b8110986b113c2b34c2b8a0a) (ReplayFast.packedGroup 6 0xb0a163c0ef07061cf2157c627058d09d600d827485331684676425d88ea22e2120c87d04ba229211fc4d709ba3aba11dc237064240aa11bc43f08221ca2106c03b00e2429c0668e32828725cc6fd820d028605346d1420d9bf622b46cb42099c0e36d40a08e18830f070c7f9417f864607a4025407d8a8601be295895e80970c8c025850b042601bc03e817f04260c8c285825507ce0f545b08bd1055d05fe6a9839b0b060c5c1b5407d849e01ba025c32300de14d402585f9073601e61f48ad880970c8c037853502fe17e403c823f0482091c258820906ae0c4c6b6810f00623d7c03e804b1382069c52e407d8a6a0c8c0ff854300fa276c10681870ba9083672f8e5b1bf2390414f874284130c8c1b588270af505fe2fc807902fe08fc1cd829882ff12c411d83df09790296844887c80df0c8c177820906ba0d7c1ab806f04b205fc109850b1cba370c052806b1ae21c04710802b046d02961918dc31cba0d5c1ae80a51c1a0c5401b82c918a23f94256417f864601bc104835706be132c035831d0a6a15ec52e8543069a01f40d2817f041a061e3a283030c2905fe12c821f069623f40c383dd07a20f8c21e838902fe08bc4a8443da11617542c7439b8bce0e6a037c20906ae0d7c1ae832305de08fc6b684bf0426142c72e8dc31c42029411b806f1c6908de06781a1034e07d47178df70182020c0df8035087a3fcc152829f1cea406c72c40a59b8639740678545046e02947ed866301fe113c22d86c50f7e0b2a25fc20906ae35b411f835f06960c8c2c08a5d099604541408f5f03fe138412482970a860d340d284bf0baa169c43144bf8b1e178c25f458184120d7c265857b83420d342a144cb961e150a104c32306d6160c10488bb062f0c5c4c281c713e50826191836b0482132c10482130a16398472e8dc31c42033c15181c30a8a07d40d08e2f104e03040d38083087a415c6fb45459c42370c17782371c1a35740748efa84131514191836b048a160c26582090492149c0d3829a8a8b0c8c1b581cb06460dac2c184cb041208fc29381a70482091408781a1022a42d40188281074e138421d8bed06dd149e68984bc89970c8c2c1836b130a071c09b80fb13e512fe43e8f0710fd08ce015801f046512b67288e5d0542370c12c80cf058609e47528c771345127e5af849e891307a41094487a106241a037c06f1f35120e7768f22889b1ee414a44318a5a30aa206c5a917650fee5608ee887e73fac072839307da26ba1b2c3a91fd61f1c22e836482d712b40b58d7c877f43143088c12853312f41ef84be841b0a6414d820d17d10ebe27e8281022a0eb481442e5930a257a03ec3a917ca1244172823f062e0d741af846f12be309c0d2807d16a90eae08a8b0c873717c42fa874885cb1fb42488527075e043c01883ff10a2148c43482e5132e10ca1cbd093095d0dee2428c2286df0dbc4918347138d0dbe1a483fa86cb0fb46514363942241744f44353960e0e645a2434d8a4e0d321a8c5230a890d36248895e82f70b740bd432d877e137a17ecfd300c9012e14b829b012e12c40259029034e06941b590b51f19009e135802685db0d5c8244059812e08c403c83ad022a0162164c02b05be08fc4b0428186c61e9205ac09b0a6e349c05a81b0813314dc04c83aa847b14dc69381b101e226dc11e42299f5a1de20cfc87912d104364f791608127436429b809b0362166c11482c880bf06540864025804a017c215802500be0ea40cf81d9004a017c04982fd0eea1b9c3b6874b21b21f1c1f68be51eb2118412d821f18de234c2aa85d0833f009402f83a9004a024c17e876d0f8e0fb469381010e963d64230825b043e31bc180822a812700943bf8093004a07e417e876b1d121db40f8805f17ca1ce4437819f10c63cb442089c305020d3442e409380be009421580928503366442082808127009402f8be5004a1dfc049419f84560d244a2896d12621fbc8774093804a0bf40498ba510c6009429b88411b32168c0cf4093804a1dfc1b2407d80fa024a172c537085e443a05ac0f1136d017e012805f016a0b9429b81f103da166c04d829b1eb2087c118822f05fa1db439c8f2d04560c0408081b305da065468f846f0f310bf666986190c2a180c4de42ed8e723cb41158301068a41d454442e5804a02d404d8537036208a401280b5013614dc2cd82c985360dac19489ec845331ac7ac40b5816a017c00d81f1045204a443188171082270c1a688368453006c5d240b580be006c5d28817016a0d2c8af8862816b017c11480b5025108a602f881700362e9401285370c32067c2d18862833f1db439c8ef707261dcc329874b0956171c1f6845d0862189c1b84093812641ba094c7110692220c27984f513bd017e012853700be026c2cd81f907761a1a02fc02500be044e27084750e35017e0fb8be080b70ca42064025804a044c02d805f025208a40cf891284531f44385912907263e1c44f419f89c2212c30186150eda173c39a84f5033e2c9a094c9d906de284c38c84f51129017e02d811300be128c094880913b2290c4058603068a29fc581856d1d3e3a44871837b044608a4768815709122b8a094c05f004a18643ba86e700b6044c09482c9209a0b2430c87730ca61db43a58a550c062e842b68e9f172e24ca164c6190eda1d2c13c864514d6))) (q (q (ReplayFast.packedGroup 6 0x1ac6f780db1c6200246df801d1c9e33bc6788005006e00e47058e3d041a392c1bf8e1f09ba135c163420d82ce130c0358def01b638c40048dbf0116394406184db1c3e06ec4ae416780d637bc0458e51001236fc06d8e3102a23f7400e8e4f00d637bc0458e51001236fc06d8e3102a2154406186610d2208340b38e46841b02cc10d80ff0a4a3342070c08b1ca200246df806b1bde036c7188151003a393c2a88e45041a199435280e080d700246df808b1ca2007472780af0676392418c813d0292053c64c8e0b1c96136c0354319863202c47228009070636fa19dc319016239140048dbf06760e0e7828279051209fc71e8c871c850cee18c80091b7e022c728801d1c9e02bc6778cf1027a05240a78e0b00d603bc26e84d707061cf41084319803a393c2078413082e393476e8e48856f103c20982b6801300241ea8e4a851700241e48e4a801303646f7808b1ca20074727828b1c92002420784131dba3932004c01d1c9e110406f8e3101b237bc0458e51015e24b438387051f4e3edc8088e0b051a00241da84c3098a387c0ad806a851b036412e8dee8517037c71880d91bde007472780c3082e010449687051f6e0232045c3e9011637bc6df828d1c8a0a2c3bc431589861ea2145c65d1f6e0a2c37f42119c8a38f41088fad011d0a360458def003a393c20b823e829737bc6df8035003a393c22080c303b2052c12381330cd61a7c3838c0f1c920a3423481e1081e104c170ce2d056f3e7c726428d803a393c061854f171209742098e4d0a4238b40dc81de84bb030c0464247898613441bf8e1e81170f4406c80db0266022c11fc3dd1c91022e72280d91b7e00747278e4b018602cc058803b00e2196c33286470d4a022c2e285bd1ca5022e00e8e4f1e961ea426180db1c623914220806301863ac42368e4d0a9e08e471680830372004404541339c6204cc6df422984521bfa0a5c03500da076400e8e4f015e3e9c3238bf9229604f4228814b1ca2382c077806b09861ea41c48e48842336fc88c8e3c81c300747278941011716fc729401d81ba03846f78dbf01162fe400e8e5301c638c410881bd1992391a11ecf05011e09e413f8e3d056e390a108c6610d22022c0718e310186077a045c0e11b7e038c71880af027a0544228814b1ca2382c268806a803b03846df80dd1bde00d40718e310186022c728801d00e204ce09e8451029613444148e0a803b04cc72584491c8a0a940708dbf00ba03746f7808101c638c4061865b003a1ba40dc8e2c8267022c1e58e508117030c07080dd1bde038c7188dbf006a452c099865d1f6e391405882bb0116390c13c8c86803b19747db865b003a392472282a501c236fc02e80dd1bde00d404080e31c62030c108812d0dd2391c0dd8e1f011a1054726852109ce0aec19d8e42842311242238e4b1c9a11dc7cc41338cc61b1472282a50421007672282a501c236fc02e80dd1bde00d404080e31c62030c6778cf10786392c22481331ca2452c32d86631e9604b437486c51c8e06e40dd8e2d1c3e0074108c2c91c79007607b80e101c600740c18c2f130a1844187823f0f55007607b801d0986137426b83b506ea1cf200ec0f701c2038c057901d10920c543d5838304223abc00e851f051904ce1e18e4b0892391415280e11b7e017406e8def006a02040718e31018602bc099823d0e56191c7e888e5027a11440358e0a847b038c71880e1015e33bc67881bd037206ec7238e2d1c3e45146a283b90a36147c5ea815f1d061dec12c413381c638c409981bb03cb134470f41338786392c2248e45054a03846df805d01ba37bc01a808101c638c406180af0e56191c7e888e5027a11440f28e0b02660e220f2ce311b7e11440a587711c1506760fc809b0b3614bc0f2825d047905ae2b6809b086e11740b540bd8496170407240bb8cd219d2037c4ab05c201bc3448319157a09a41a08199017501be2558bc106322af417081ff00de02bc05e819103da1a245cc87bd15fa11ec231824680df12ac5de8689033a17d45e28bc100de0fb4265419d89560c6455e82e1067a0cfc13581950132067457e40998b3611bc04c8798833b12ac18c8abd10ee2df419f8185178a06745e0424786322af425581910682091c33c8a5f0baa395473b82f303aa389a037cbc509562f0418c8abd05c23de45be852b10ee06642fa87b500de14fc06044ab89562eaa265c319157a0b842c88b7d1d562bf425fc46f01c912ae5e08bc5048e297c304834b14460b441708bbd0bb215b442686350f06096c3a58763095611f425f8f5915f912fe1f68319157a0fbc2c88b7c893721343c386530c6a41a4530849a86330d1451142e193320d2451142479446091c1a28abc848f0c8c1ab82470c2242d430e817f005206642a142479a66232c135827905c20b7485a83570c3a0c8c18c85d503fe355c731836d0c4e0dac72f82a303460a6c6fc87ab048e03247358dc505863f9462c43fb89d60fea25ec60d0c0a29b2258cfbb208512b6290886c887b113c3f24389897226da1afc5ff145242fa190c08517e90c76534802514ad03b634e8f4f0d3e3dbc076873b0316130c44342ed86ae0b7448682ec85f318243ec82f88007000c038410d821a1d5a09ac1370f2e04d218bc5f71d5e03f43d3431380c6021c2228faa86070a8480342c98512) (ReplayFast.packedGroup 6 0x42e25c8e49096e12cc20b8def034e38c40d28e2d021601e46df410b8372003c5e140fd9f8a197200ec3d9003a393407e83e3193a150a07ece4906f2128c00784c3224e06b46f78041082a0e7c36f86a31e9619946048bf91c960f3c6df401d803a0f8c728401d803a0f642708c9d22f503e60d38dee81b31cec71640b3898a01968638bf8803b103c00e8e3100ca0ea422b8c9d091e150a032c4a307ca12e46df8e49019a00ec00783cb00e2392c32e868d00c9007620784a3001e0ea4724801d07ca0f2c6df8e4b00760194351866500ee391200ecbe519fa16ea007c01d1c9e003c7188561027a003c718801d1c9e02cc6f780d91b7e03e40a481c71ca2053c7058e4518f203bc0d08e2d01fa391c34c89431c8626a43d08be51ca635c40f38e3c81fb003c71880d91b7e03e4728814f1c1600140a481c7034206a4325801d1c9e0d743d7899f1d3503e600e83e31c9d02ce0078e31034e382c06c8dbf029e394409e81ab0282387c05980f881b300741f38e4e8167003c71881a71c16007472785651ca2053c1f38dbe803b00740078e31027a069c0d58e0b016636fc0a0814f1c3e394406c80f9838e3f1c26880fb05ca150a07acdbf01a2020c6778cf101ea1d847238e450546442a07ac0050eca10bc71e8f8b052239147978e4281b300740078e31034e382c0598dbf029e157c72840b3801e38c40fc801d001e38c40d38e0b034638b407580830166392c1f083e90982394481180c380c60f8412a8e491c7a0ddc02184a90f521bac3468f330c820e8c111810a81670f5400e800f1c6202cc0d38e0a816736fc0a783d11ca102c60bf813880af03bc1c4401d803a39241f08056815f20642f7408b81963db40464057803a39246f780cb001e38c409e8cef19e236fc12c8035222e015c32e8fb7011639440a4814f1c1631e432580f50c221f343c0408b847e00766f7808b1b7e065c00e865c811737bc1f483d51ca23264725401d9f6e260a007c00f1b7e007470f814700cd01ae0788117034a128c6f78069882e0ef200ec00f1b7e0074705814d00cf0fa4728401d801e36fc09e80ef1e0614d488f84d700f1003e0ec806d02a204cc7284005801e3924033801d1c9e001406c8e451bde105c4c186710d4a41547298cc906d500261e98e4a800b003c7248009000a019c718806b1b7e01a45e1400f801e0a2c6df406b837a06ec72388491c3d003e0338e31003a393c0358e1f001e3944045807b898a0dfa007c0671c6201ac70f81bb00da01a402e8009003a393c06183c51c9611040a58e451fba191c45e8e43043201ec04380831c9a38b407e800e80f7002403680671c620f147258e4500ba01ac70f81bb003a393c22080c300d23f7432388bd1c8601ec19b8e4680f701b40338e31078a392c722801d1c9e1104034805d025a196c03d406b80da01a402e80671c620014004801d1c9e030c057884901f2447c09d8e4705be01ac7058183006e0f140388e4b0cb611040a5800f1c8a3934043812c80d7002400280f91092391c88f80671c62057c72881bd003a190c727406980ce001400485f30bd202bc6778cf1027a01a42284067800a00242f985e9016602bc6778cf101be36fc033813d00d23b240a4406780ce392405980b11c8a02bc3508def01be36fc00e8e4f00d6104c72683810e2a00240588279051209fc71e8e43041e015c3c6826e80d72fe432e8fb7006a0972033c0b3016202bc3508def01be36fc00e8e4f181e02bc05880b30d4237bc06f8dbf1c8a001400485f30bd233bc678813d00d205242af806704f20a2413f8e3d04ea390a033c01d1c9e105c1144005803a393c261806b1c92019c0b38dbf214e196c7a58f610f52392c26684db1ca2001470f416780ce01ac724801d1c9e030c06c80df02ce37bc7188e4b099a136c7288e1f0aa2061c33681c38d223fea0c3c01d1306393a033c06701be38c40b38e4b099a136c72881471c3d059e0358e4901b237bc020801d1c9e105c26187a90dd63edc1464067898601ac724801d1c9e36fc0b380671c95059e26684db029101ae00e8e4f00d60386220808b878e392a03dcfdd1b7d01ae00e8e4f00d639441ef8dbf011607d4718406b81c20024270807b1b7e01ac0a88149029e38c4187864b1c1501ee27080090bd217d403d83c909bd01ee00485e90bea0c3c07c84db00f61bf2035c0e10986002400e8e4f1b7e07d4718806b1c3e0c3c26d8e4b19ca1a445bc81b91c5a0ce43ae406b83ea38c40028eb30cc23f72002c1f51c6206ec261801d1c9e030c381800500d5038626180090be617a42fa801d1c9e33bc6788e4701c237bc3ef8e3101be36fc72282a302ce39440c381c1038638b470f84db1c9608345fc865b1e962c7c60483751c9a12b418b840f042108360a781a11c15061e6df80350102030c7f941679c8e1f7c7188e45054603846f780df1b7e00d404080c309a2061c70f40e1803a393c06c80db1b7e38c40de808b0c863942045c4cd048e392a035c55102a20fd48a54009803a393c061808b1ca200246df806b1bde036c718855102a203847248167058e083410d914b1c8e19840de8f68858f33bc6788443088210fc7298e4b1c9a135426c84251f21086e0358def011639440048dbf01b638c40a8801d1c9e1544722820d180217146648e52841b059c26180e11c92)) (q (ReplayFast.packedGroup 6 0x36fc0008e0b007a052c7288017094e01a40838009130619ac3718fa70cce105c040806306ee1ea410a83a10c7a182c11182d51a1901a60008e0b01d203ac70f8e2d02d2134c4c283151c95005e4c1866b0d06032c01e8069002e04220a5c9830cd61a0c06584a911f6005c03441498002382c01e800f17f201dc2078e99095a143402b8e2c8117110420b808a8277109476e40578002382c075865b0cba100c7db8057031504ce0008e0b1c5a36fc062800f000a392460783091c9e394422581258aca11ea02bc0050382391c22a878b00ad03f632e8f330692041a00ec0011c1603ac0078e5101fa23ec00e8dbe824706e4076c00f01da391207ec0011c1606e41a78e4f019a0c2472485470a1a0c1a07cc50d0a8d03b606981de81c3429c800823681b3116409140c782c202c2051c3cf1c9501ee01d914a80f30f6c6df406d87ae394202bce4300ab0aec722401d87b63922000c1e9001e007400080551c92015c036840f084637bc02080771b7e0f941e780491ca2392c70f84c500f202343358f6f0e76409c71640798002003c036840f00ae108c6f780551c92010403b8dbf079e392c1f28e51003a012470f84c50146031c5ee8e310dde068475980d880ef2fe40628c0480db000402b844b000a11ea032c64906c5015e02a8e49003a015c0248dbf0076393400780651bde2fe406284151809019602b80651ca203bc0af801d2305019600e8057009236fc02a8e491c9a0de4000800f079a392c222806d1bde2fe420a80650cb6130c36e83f7089e075480b406d9c9a00041e68e4b088a01547248005003a015c0248dbf0076017404381a7034a38c471680cd229606e432d86e9089e075414e80c080af39340008e1f07c60f341f38e511c9636fc26280551c9200ec007884f1bde069c0d28e311c5a2b1c8a540558002003c1eb83db078639446df8e4b00aa387c26284211c9a01946048def0dde3acc0d280d880ab000421080010786392c1ed8dbf001e393402a81cd034a37bc0328011889e004202ac005003a000407e8e311c5a06e41e18e4b1c9a11141ed8dbf019a003c22781d501820a7443880118986152a000c01d1c9e004472880571c92015400085511c6201e470f8e4f0022394402b8e4900da392c26283e100f636fa036ce4f00ae392400080111ca21544718806d08b203b426187d480db003c221844108be394c7258e45079236fc03b865d1f6e08f407c400180ae3924727801d00da03f470f80e1000103f602a807981de056408b400180da004472880010986131472584590fa9000603680ed1c9600040df807881db072c02b8e491c9e003c00283c908b236fc06880c1053a2eec03c400180223944727800f000203c432d80ed1ab636fa076c05707c23922036c01d1c6203b4024806d1c3d03c67a58f61076a005c09240ed9b7e393c71880571c9203c40768dee81e30354007803517f219743308fb70d2202346b981e1081e0b82076cdbf0022394472781a51c5a06e43214057872600447288e4f003a003c02b8e3101da387c078816d034e06842448def1c5a130c4c18c5b0e7503c602b8e311c9e04cc6df40ed98f201245bf4057872600447288e4f003a154402b8e1f009236fc1f58eb709b6143411d814a809303bc024815b022d015e02b8dbf00db01fc0dd80111ca2393c00e800f1e0603c45bc80ed1c59015e72780111ca2154406a800f214e070c330401181fa015c0b88e3102be387c0dd81731b7e017472780d50a0611040368e2d010604ec7d58e45000a00441518e530b6e391a09dcdbf001e1d9a036cdbf001e08e40e88e4d0ece0014189829d018201ae22d8e53054a391202bce4f003a003c09d8e3101aa015c724806d1b7e0f4c0248e4b06ee3c0c03580ef1c5a25c470f80ed03bd042e48a87a880db003c02b8e4900da38c46078def034a38b40dc810a80af38c40a480571c3d05261ef8dbf01aa003c7f48691003104ee727813b1c920f7c7278dbf01a2003c0d381a11bde38b401a8bf90cb619742018fb7011a35cc2078e4d0712015c0738e1f037e3e240c5413b826604d61f48dbe8267003c0d38c0f1bdd042e0078bc31b7d02de1898f53053a16ac65b8e5280f7003c672807b1d6638c439d8079834238b200ec0791ca2007472784a3016e04d47248c9d0276392c1f581330292042c6f74133898a04cc0ad8e1e8277003c1ea8dbf214e1994352813b046e052e77c8e4c821701e409a8c9d1c9202dc728801d1c9e128c007810b1c960f546df90a70cc21a4c27b813b8aa238c422c8ea6821704d472480791ca2007472784a3001e1ea408586ee826b02dc03c8e51003a393c251800f075212d41d383e1078e36fc72581351bde069c71884ff0aa204cc4664135801e2fe433086650d221a9409a84c51c3e31e4718855103c224b47168413095a393209ac00f17f21984349865b1ec2019427b8e4d0aa238c463c84ad01b2387a05bc0791ca2007472784a3001e33bc261848f17ca04ec72584ff022a043c89483e1074e36fc6728eb30d2613dc2a88e31034e072c0d08def1c5a019439d8e4d1c3e21b405b813482931ea4020841705f904ee1e39128826713144148e1e82171a4c0d384f70aa238c207ec3d11c9501e625c8e49003a393c251800f07a2392c1bb810b00f236fc01d80fd214d01e625b84b300f1) (ReplayFast.packedGroup 6 0x4705803700063934725837d088a003c00a8e4f01a201c432d86651e961b743528f530f8a0fe423585a10a1a3ed47294015801638c42af81cb132d00460008e0b1c3e000c7268e4b088a002c718800f002a393c00e8e49082a37bc02a8dbf03961584008804317ba018e37786f31d661994584897680ab000470580e900063934222800b1c62003c0d183e51c5a39440df84c511f603c433f401d9c3e00547278e4b003a37bc03c80031c9a003c1eb80b31ca1007670f80151c9e000c7268e4b088a002c71880011c16003c0d18e2d037e39141ed8dbf006e033c03684c500e203c432d4015800639340058e31082610446f78e49034606ac7168015002f035c7224015837e392c0058e310006393400a8f6f06260a740e5806b0d4100560df80011c16000c7268e4b088a018c0058e31001e25dc2628e5107be36fc01b80f48017005c0058e510002382c00a8dbf006e452c3308691014e03b200ac0031c9a002c2228e4b087e01a2005c0151c8e06f400b8e510006393404380011c16002c6df8037019a03e403d400b802a391c00e800b01f20282005c0171ca2000c72680011c16002c0318e4b0146393c1e48e490952104402a40a380c6028a050c0151c8e06f40018e4d010e1ba434d80ec80f701747ad914a80d30f3c7274055800639341bc80011c16010c007839f0dca0634084401d81a6391200ac0171ca207640018e4d000200140eb801d089e1abc72180151c920de402a8dbf03060174066807b0cb6191c36e85b71ca60c8438e81b9037614347168e1f09ce03dc1b08bfc80af03ac716405587ce007200ac01d00f20004705803703ae001400e844f0d5e390c00b8e51229619747db801500aa37ba00ac65d1e66196c65480011c1600dc0eb8005089e1abc72180031c9a003c21685b7087a09e47298f55053a259c13280150e9d007600b8e510002382c00780051c9e15442db8e53003a36fc01b8c010b8a391200ec0171ca2393c06a80031c9a0004705801d1c960f84724841100d21044835401d800a16dc72981d70006393422c86af1c8639142e28571003900f638f812d0d79005e1e88e4b000639340008e0b07ba00f400b84c309a230240568e1e807b0f7472480031c9a003c2a7855b1c9e038409a401787c639240018e4d07a2392c1be8445001e393c06a841107d236fc8538c470cb619943238f4b0dba1a9481583f9078214342d08e5308b606dc05b40138d223c9a001c0031bde028400440038026392c0018e31002e0004705803d07a638b46df83070a1a3aea01ec4cd03a20362009c0031c62015c2118e4f01aa0004705803d1c92010c00780630882004c716808301d606e407e86e9058a19fc34b8fe281fb1154002829d0182075c72380f985463912009c45500ae108c7278441000638c406a8429084e005c007800519de33c40e880c1053a18c42ae82390986134470f81bb0025015e22a80a11c9e000c718803d1c92005c0008e0b00ae130c26684d11c96387c2208bdd015b3ad462140578006005c00080ad0ab2015c0d740ad8006000411c81af0a561022050c3e3002d000e00b8005000637bc050844b08460492050ce4f0142005c22a8ec8814300f4724800f015a196c85380a11b7d02b6261803d1c92005c7a587a9099a392a050c4c3000637bc01e8e49002e003c1e98e4b034638b408581e48007005c00183e50011000e0508089002e36fc06284cd1b7e130c01e8e49002e0004705800f1c96000c32d8f4b1ec22f74053897703c902860008017007a382c050800907ca36fc7248043001e01dc2078132814302b400b403d827637bc01e800880a303dc09f403d87ae005a00ec3c91c91005e00b8def003a026c0008e0b1ca2005c6f7801d084a39242548fc900a210d200ecedd1c920e3422a80011c16007471680eb002e37bc728800f19de33c447d867f080600f471881ab081217841c7850d031602840df81c10bd6387c7238dbf17aa18fa01ec0011c16394400e8e2d01d6003c47d86830079014600e80171bde39440008e0b000a03f428e8519020e03e42548e4900a21e7a083c0fd0a32147400e80011c16001401980430f3e392207cc32b0002382c00e8e2d01d6003c07c8e31201e001412580fd0a1a0cac0008e0b003a38b4075818f03820d6472340fd8656115400e8e2d002e37bc72880011c16003c7848e49008612a407c8e3103963ab475d8271081200b47258e4f081e41ac36f86a31e96199464787a9214e387c2618dbf02c204da07cc0eb201e099a00ec0171bde068c718852108aa3c24724801d1c9e394402b840f0df2000470584a900860dd41c3839f1c9601a637187071259015e290917c803b005c6f7852104e1005e0008089002e00747168c4d204d007600b8e310002382c0048e5101d606e401e8683066a0074724869d0a8e3d3c589403d8d3e048a00bce510002382c00780171b7e03145fc803d1c5a0c2402b800901f2392201ec0171b7e003c728803d1c962fe433086930cba1a3432d8f4b0002382c29080090a8e16ec72484c309520ddc5ee903d09f20e8c224835e807b005c6df83870291005e1f3800980d236fc00480011c16005c0758e2d1c9e00f400782b700ed005e0008e0b007a003c0348dbf002e2fe2034c3e10011005e07e87148013393c72489830cd61a0c7d3800f181e)))) (q (q (q (ReplayFast.packedGroup 6 0xe9c0ab81390292096c3dc82968293052c1a280e1142a2644115413f9f860a6a09cc15717ca44a409f810f074e05240d3844d04b604e41a2814b955e2acc4c88ab08293055c3138137123e0dc209fd12909fa0f6438d413b80621e3482d4137826e08bc0614137827604dc7c180c3042e44a41f08a2a827713f45f2848f0c36188c25d840b19be02aa09cc22b143a28544fe912313a104de16f80c2804f009c00d413598a63154318413380360dba096c63b086104ae17a85d3095d04961a280f482270a6c634829481f7121407d40c782260eec0634113822604640128113033e15b403288050692418c1a285a5043e02dc40641138fa2031e0638103018e044c4a781f90c76261c47984ed16b1044e09680c78256044c09288d3004a04cc2768601090a241430a8fff018e05ec4504133845600941a286b7152904ae099812b0ada009408987b7026a27e41a286b7153104d6276860100da238430a8e93090a101a099c12b0f6e1c2a095c7dd0ada04ac270852d0d4e1854749876d0ed61ce42bc82e701c104ae3ed80250fee0d1444e861d02fd044e089850f02561edc398411389c232740998113111206643f084ed111504ce2708c9d072604ac77b86b30ee61ec2095c11309c2124c096812b120a13b45b3412d96ae13b4478412b993a22241c98cd30eda1ce40cc822b068a3d0455c411389c233f40898212824f0d144f84125968e13b446d41239c4a371c0a28e388217186c2a141079b72256c70e40fd820a0e5a07dc4eb0931019e0cc806681f33cb411540f7853e08146ba40f581ea1dac74488a3114e229489688a081eb229c66988a48133334c3b58e89225a01b483280990e7221ec47980251e5a087c1a280b7114502661a382790a9e026203bc03500ed032e0658d7281e30c9420240ed85fe292a070c01d1459022e72b8b108083010404540d980722d4c18140d1868a02b205cca0f0456284450480d10172166c4948a1281ab34ec79d400f8e1e1c8c00740d1803604aa063ccd30eda1c8c25240b99422273c50985fd0456283c05c85a31425030e24783ae817315b430a8919008502de85a8357064609141b581a3053502b60568aaa81670d2c6cf40ad95522a9c3db8aac814f21f4491810512c501f62d184b08027138428285070026241c03e88b509fa23ac46b8903209a1cb474488531215028e3da802d018101f6009850711ea141c27e8505075201b400988eb11ae138403e88df06ca02861a4887c80fb240c2b6890712162914303885319661e0c1f6874b1e261f1c120830a80f701f443e40138a0e004c47984e10a0e13f400988d50c02184c3b6872300f6009485a81851dd2144c46e407b8a0e004c03d407d869201b2009c5050a0e004c47685050a0e004c47384e109fa23343cd90048027141c03e84fd0026236203ec01309c21804049807d0a0e138430987730ca601b428283450b8e117404c88b707523faa04cc06d0692006c435407d8a0e004c03e40938c0245b203ec9050b4223fa009c5fd09c2184c3b58e891dae1dd437384fd0a0e01f43ca87912032155476585af01aa004a03ec4e10bfa184c3b58e890a0e214c83e88f88027161400982c480f7228c03cc34500d901c647188af209a23ca036c88d112a224c847889080d72e04481406986b60dc2033c0b90685018e134809880af168c29b859b02d50156303847f1e7d01462d1849a805b09a41ac8340803b288485f876d002e279c50c8a210ad61ce417a89d50bfe007200bca19002e27540168a0f0f961f3c01282ef00a227d42748601200a1dd43738a2f0f821bdc2aa8ecd1db60ac42c284650dd2216c34d85b31e4e0d5409e832f05b2280c30d804a80a300b45078ee7112213d430c876d0e7244a41c98ef70455010e74f822a805b28643eb8024802f005c517401f86963eba00bccd30eda1d2c39c85fd0456005c50c401d8e961ce411580178b1a24843bf881c802b168c6c0401183e2024a007c48102f1002e2ff898d0b1500260cf8872800b2c945908b230f6e2c9a001c5ff097900060028001078e3922000c0011c1600246df8037001e2bb40008e0b00223944254800f001236fc0018e4d06f200dc0058e310d1a3ccc1cf84151bde068c02b88fa802300246df8005001638c40018e4d001e0f2c1e28e4f1c92429c32d86dd20561434342400987aa001600283e71b7e000470580370022000c7268e4b001e4342002ce4f002e000c72680111c9630243798665001638c400281c70002382c0078cf11aa236fc0b080b1001638c4002800f0002382c0018e4d0022392c60486f30cca35446df80091bde068c71680eb1c9e021c26880c31ca10046261800b1c6200140e38011027e014407d855f00f90046261800b1c620014008801f03e2447a008c0110986002c7188005038e33bc678801503e204e44c2839b00f900560058e31000a071c0008cef19e207cc29885610ac604e409b800907d60e6c0168def0a4e341421783b08023130c0058e31000a071c67880c6800b392c70f8015000a131403340058022387c0018e4d1c9630240008e0b000639341be8445001e001437586ef0cfa3acc1fc81270e7642a41778e2d1c8e16dc6358f54802b387c72580031c9a0004705800f1b7e00dc00a8063181100566df80111c3e392c26184c51ca2002c718855f0396) (ReplayFast.packedGroup 6 0x4a60a7882a811f0f340e683d9037e023c0948cd6811f07341ec81bf03ca033c039865d1f6e17042b08811081e0f3404781e703c230ca0f3c1cd07b206fc09441e5879a07341ec81bf02522ffa0dfc1bf17f601145f141298b821584408840f07c60f640e6812917c6335467080cf00e619747db868d20d6312404681d9834e306a094c5c10ac22044207829d07b2076409481e18ac21d6c0e5844f0c5a17740d185b48253103c1f181cd08ba17e4315829b18622f3c61e8377019e01cc32e868d074204a4037856f166e3b3c1128a30825304a4012832718510766047866f0d8a03220e8c62d0c4a0af40eb8b4f01fd07361298bf30386092400083cd1a4a033c6ab8f4d1a91070e312857c837f00ec01c8cd4823304645a5416d9992355a0b0c16107aa0fa40b68c751a92354c2628084837b140c701410d8bf2094440c908f021904a62fc8128837306e42d885a1176d06e62068bae836f2f9c5ff85871819021e2788086835b14ac2cd809b07fe0e9421c41ab890218da0d4c5a30e9a1e142e540a3833214ac05140c981920b220cfc24d1aa5066e3bb8ec6831f087c230418d8b0e00020c3c0ad05ae2d320c1c0250f8505ee0bd8345135a0b5c4f8417b95662abc7b18ab082f305cc4e44147828e0d520b9c7b10c2a17fc6698173026e20044cd41478b66051a0b9c7d70c3218542ff8cd31109020654784f301e900f6040803c82e302048a6416b81023fca0b4c08116f5059e0408ec282b7020431e415981023eaa0a3c08110b504960408f14810b02146a940ff88b603fa072c035117d03564fe8345153502961a4893c81432e2c50390d316ee028410f8025016e2a8a050c0a10eda0aa430a40a18e723cb45c2408585d2314a03dc62506e101e65198d7080d701b4035807900f612441a280f50b22004c608407b920601e445a890711be3aac4854079920623d42b68907121601ac0368be500261b5446b847d0bda214c0bf8785232a225a035c07b00d601e412d8f5880f301ac04d8537010a0fb461d80b503b2241c47a80e508ba0154475890312160c2c82c855680d7015404283ed090e01ac295807901ea16440cc819b092e00b44cf8cb70a16084c4df4085920e240c042825b00f6015446388eb00da02843a687510dea1b5c1a280f5014a09a447a80d5083222d206ac5370b3611844f6821f03da3a741c9843a814b0154475808918fa430a050c90318de23d2042c06d068a03d447a8d33112e240c2b6890b148a1824659405581420154052839309f63cd448384910109029603680a501aa066409240d5814a015424880a111123cd2052c055120623d42b681f90a62028445a88df00d603540d880890afe107405286fb00061c8473e88d681ab23d4481818501aa428439240d5814201ac28a88de80ab035408088f503f214c405088b51206231c1cc8147011206c40c2805511be27fc771916680ab07e42988147011206c447a80a1116a231c1cc80d50202240c2b6806d0332242c07a82d300aa14e446b414781aa0284011892b11ea22d44638399020207e42a781470bc2460c78181171bda364c0198768828f22d446f806b0d6a27fa06ac90311ea15b40fc8531014222d450081af011206140ac814701aa231c1cc816711be01ac0ad416781ea242c29c80a1116a231c03682d303f214c431d88d708fe181c7a28d1d124e1bec22e841e81ab14c40fc81af030a280404480a10006035446b8167092236420b3c903116a237c0358485083a322474741478a6207e40d781851402022405088b512063ee446f806b02b6231c001814682b70e6466d916682b307e45008089120623d42b680a1116a01b4052834501ea3ee40fb806b09c215fc0e784c113c90286036815908c202820acc07b02b604040ac809b1401056603681250c3a056439b8721116a056c080807b0c76240c29881f9140206bc7dc8293030a237c1c59167118d056e10f863b00da01e407a81590e821b3c0fc86592132225a0acc8f5043e3cb44814147810a241a06ac393142d021e00783f30e5e324a042c8d71206242c45a88df00d60352041c107028e05446d640818102020c30a80810bfe211a041c76d0e9620f4041876d010a02040128838810b0204012874b010e02142cb884281071db43a5815b1906215c3b6874b02b6320c3918083010e1eb40ac85131042145c40a8003103d05663b6815b0e96320c0ac415f826e05fa0adc8391086020404380851902334a0acc7b30fe1055e29581b103960d32040c8590fa602041a58087010a0d143fa835710ca1f9c304906d10bd02063448081104a020c043808510ca145439386bf10be165c42c40818fa6055c42c883110ca006c28987e70c12217c0cc88650106021c04080850b46056483688070696026c0a9834118ca37aa0acc087010202146558c7c82af0d143fa414d8eda1ce407c414b82960d2413e80e0829709e400d827910c5052662f8c4f0b8a318a068c0d1017104e63da802d0801046e3ac85a30b9a35f2061cb1d0411000e09b8139004a44a40378003091e13f408d810f074e0e4c77385d5078e3d0437e87370bd21794355815701861ee454883b3046a087412d90a31a462f2a09cc4fd091e046c5f281490272127a0a4c10f22520eb41d38be5026e22243ce81a5034204fc313837118d6113209cd129021e)) (q (ReplayFast.packedGroup 6 0x307c6618117034a01e43de8272807f019401e8d2f00ba027401f832306ce0c740468279011e33cc15182cb0d82191c3bc8073006e01d2047c2a105961b043238c190efa1de40398007006e01dc6248c5704660bcc3278c40811b34bc16686c10c8e30643be877900e6001c01b807500ee094c62440778c96069c60a82ad185901d660f81a71895014e01b8035007207646244041806a1d4a01fc065007a34bc02e809d04b20004150803f027a197a01fc0e10c5a1894315803f026a00dc1a488be807f17e402981170466069c13c80e5185100f65f9832900ee2f4c01f8bfb00ba02745f382a100c2019460380d70bf2008c01e8c0d088602342078411082e300c5e7886d095a460c0d3850d17b6039c0779051129100f603280750bf200f41e88c0b0e620afc057403d80ca301c04e8be700c2017401f8bfb00ea01dc5e98bff088201046648bcf17ee069c01e8bde811b01d402e809d17ce0a840328c0701ae11ac3f4870880ef17e403a80e100ee41ec0478bf3011a138401f809d20320f441298128811f24240828b4280ef023403b817717e5023603a803f17f617e460584a905d22d0426180c680ef040401f8bfb00ca301c03b8411180602341f590ad02f9023601f810100ca301c03b8bfb0822300c31685030a1208e40d7407780ea01945ef862d0c4a17e403b8bff07a2302c0be856709b6262a03bc07500ca301c04e8be700c2017406b8441078200f43838bf722123324606407580ba019460385c503fe303201fd0b900ca017404e8be70542018460380d70c5a177431285f907ba0f1c6058bff088200fc03a8077098613144938bd7038e02c203bcf951806302c2fc82e918122f4c7d389b7034a069c0ac80ef12d501d6605809d17c62f9c02e80650c5a176c31285f90c56177c14d8bcf0512162438882db0606159c26182ef107e3e3a01fc09d078e01d40db8be717fe161c0328c0707ba09645f1839300ba0a8406b807707da3e546328283179e2fac01f85b904063e4c345808f04c501de1938065180e1104605805d013a2f9c150806101ae300c1be807705d22c7c5e98fa702de0574066815880ef302c31686250bbe130c2628bd702c635140ea845b0ace0d4203ac09d078e2ffc5f38be30406017485e89ab0d622f3c379807480bb019469c8bef1a5e033c33086910cba3edc32d809d19d6023402e8d2500ee01ac0658ccb0072036c69e871b0219036e2fc83dd07a234b4698898306ee30940b380e72305032e1298d2480ef05d40ae816f1a7a31c45058cac80bb019469c8bef1a5e023402e8c25019e19747db8c0f00ee032c696840f0d0234d202ec0651a722fbc04e8ceb1a5e01741948d2480bb02340358c4f006e033c33086910cba3ccc32d8f610c8e017406d8c71202a03a4694810901ba038c39d8c431922068c65640e39a7a17e469284c30a16153c7fd83671959037627282e881b7313c06d89850772130c1748d3c81b73494627840319223fd407580db038e0d9c69481c117e205c468587bb1a810236067865d1f6e04f4692808d189e053c0a08d3d18e20c8c18f408d827a17e401180dd184a00d44c1808d1a5a103c49540dd827a17e48c181a701de32b40a28c70819f17e40cb8d2d0efa1de40398fdb1996309401b813d189e01e4011809b125503365eb81bb17bd031604e8065180e33fc69c8cdd1a5e0984860409d80ca02741268d4e813b093412481e700ca34bc6928ccf050e1df433186c51a4a0b3469285c503fe355a047cf65045901d67ca8f53180501961f1844f011e07340328ce107b20f346b78075033e340a03acd770e8e33246c3406583e6023c0e68065079a0f640df809d019a038c03a862b052e3d2c7ab80dd01ee17e40678c51218203143318cf719ce1b1481e827b0566130c0988561018e262206eccc3177e331a066c0f30cb63d2c7ab80cd1996335c66180dd019e3d3415e8ce2819b033407bcd3119d634b41bb81e4819b43040628cf706ee40f41db84c308920744683409d839a023c0f98065079a0f640df809d049a038c079865b1e9632c406681511a92351c623903d0892130c0e88d5681e7452c6288cac81c7038c3c5409d813a01d632d8c5100e9027615c83d91e96037404e8d151a2e40f41bb84c3076e075c22484cf01fe348206eccd719aa0ddc81e83b7098611242e081d119c502767a5805d040a03dc6988d2d06ee40f40ad84c3098a039c63883111b5101961e6808f039a17e4315809d037a084c08c8065131603cc12c8327004a0d2459b829b052e037415a843c81e70ae412680f30302038c0e480c081e7074c121831100562f6407941bd813a023c66485db0bbe137c0de84c305d2023c2ea8c630cf6355a0dec08f039a177c08681bd0c4a0ca40fd8793141a096204ec1cd011e07cc1ec81bf19921174315847508f2075c3578297087a07d429c809c83eb0a741a580c70c560a5c2ea8d4119c6348413d8ec10cae269a0f9c44f079a0f640e6808f1ac6303409481e7849a2fca062cd31218233e203ac073229601d40628cad029e069c62741e584063e8a0f0ca25167904a65fd8bff17c61d1c5f340c5819e031461240f7819e01cc32e868b0cb632a413d82051f0203da047c07b07c60f340e683d9037e17042b08811081e023c6968d3117de34f40948c4f034e30940628c050ef1) (ReplayFast.packedGroup 6 0x1e40788a5900323b9c0f88b2f0902023c00d8bb9176200645da849f22de1ef43c1818522e901e68d4807717622d6c00c849f177214dc04d8033176a168c7bc822707da061401684be80ef46a403c902f0b36026c0428b91033214cc3de807703e223d203cc085172214ac50d807d03e2024c1a28ab503321644263916b0272046403c4093a05a02142488497023201e45c8407d810a2e4450d806b00fa12440458345012501f60358a1b00fa40b404ec52b0332164401687b5049631ea03ec0851722000c5ad84eb00fa024e03c8ab4811f286c046d0e5010b1f5c52c863b03f209e40ce8bb115f2286c168902f06562ed45dc86090d120d2c42687850da60bec64688f502422d6c29c801916be168c30482f9109a41b43c18785040e0a9c391874b0da63e942c982fb0d72174c34b8d691d1d01f61a28a1a80f7127c03ccbb515f2118c5dc852b03322ec403e8b5b1e160fb408d40778a9e001c29b8075013600640198199005a1ed43de80c106d20ff40a94075810e2cba039c07514b62bec301916d09c213bc27a8b3100e623da03ad17120e6138427784f5159e0264039c48f0a9101961a28a1c802b128c0328137002a2e443db8b92802b00545dc8b5d15f6031c0494015802a127c248811c802b168c3e080c715b6118c00a406580ca004c59885a316621e8c597406580ca2eba034cf3b003101965d482dd176a05cc3b6876b0e963a246a18bb680bb14dc04d80330c3a010419e802700c5015e30e8041174e2d145dc805709c62db4078801080af015c080909c80af18740208b45174e015c39f86d91e46346400c8b6d0a5214fc04d80330145015e2cd8f2d043e02dc4aa40418b3614bc020403f807e27b2029c74b0e7215b461b8ef680a313c40828482800f001c2644049800e0c32020c00718d900fe0038b348073183c229401388562f942a18cfd0a0a00e4009809b0036060c099401397ca00e467e801301da0ea43f6850509c200fc00d804102ae0abc21981a107da0dc41a581330c2e00943b6876b0e961b440bd404199fa14145f2811f0922055c2118c66807f026c2cd83a90fda06b41d5810f027e00c201ec32312f605fa01cc3a9224a2f94215810b02fd002e2b981730ee6194c17789910b42289c39982050016035c01c403b932a267484789a08073097c2e14037820a0b0440940359dea383a011c8af0ebe238a00cc03501aa008c05080250646006409781ee803300d401b80a5003100de011802502e61dd43738037017200e410f8461139a0c144ee80030fa20a148268a028073008c012814d02e500de011802502e61db439c8035006e087c1a28f2d153900de011802502e61dd4373803508c20d140568a71060a2a0c00187d1050a413454f4035800e187401180a1006a334c3b68739006e00946998357064602dc16e8d9f02fe18442bb826905da087c118815f013e045c07c8f2d162e07142508ae4806f008c0508cd30ed63a245b890e916e500d6011803505ba00944ba40358046028400d883319a618ec3b6876b0cb21d2c744802516e2350c5b94023970e00d4502897901420bdc5ba802315d200dc1cc8b1900062d2430387d106562e0c028834b0d122dbc231828500f900de0508b75043e0bdc1998aa1016e2e0c18d8a4e806b00dc5b7863b006a016c0354035806e2dbc5028035068a14f45504035970628145ba802315d200d458c818901f900d601b8b6f140a141401a8978806f2e0c0118ae9170e118c5ba8e1b014100d631d81f90e3601a48254023970e2dd401187c8806707b484a40238efe028402b8b828033245c0a589fc800f001c2fc80330092001c03f802309c200642ed85f90bbe095c1ea824f1aae352426f80348067001c03f8023003217e401984c304ae0f541278d571a9200d60c687fc8067001c01184e104ae0212011c00707d2001c12b8d528033006412b80068033006400385db0bf2177c1ea83e91aa6008c10984c309be02140778f02804701fc00340198386353c692859f000e18b431285f90c560f541f483e11a92159c4e98d531a8e037c0b087bb1a1e00640358c991852069c12a8135199e0a5c13d80a68033001c6a985db0bf2177c3d1850f0fd630fc0248084800f001c1948022800f008c12980330046001c032803d00ba00d42e28d2f0c4a00644628ce2803318b43be86610d2201ec35680370032332465f40379992321201ac62d1976337401c807b0d5a0e1463f4033807a017404e8065006633fc01b8c5f006a069c66e8755187100de02e8065013a00cc67f82a1004600f4697803700e6196c331825308061b1466e80c501b218341b380c91abe30e417881a3193e03ac0e0816902d6062c2ba83f10916308a01acd2f0bf201e40d38279008230e2019c05d000e17140118065007a34bc04e85dd04a6014c039865b0cc63d5c36281ff1a0e338c150820301b20bbc1b380c91aca01dc8a18149190a072c058831f09860ba46c34023800e019402e862506da353c2e2816c800f00fc49d803f01c2019401e8d2f00ba027431285f900660a84191832906e20b2c18e834b0d820b443238c190efa01cc0038037007642f484c860d0d921b4417d8fdf194a311465a802300f202d485740339a5e33fc312832906e200cc03986630d8a31846648d06806717e40198037007600d401c8c4b19ee))) (q (q (ReplayFast.packedGroup 6 0xbfc01587d10206185c3b58e890eda1c8c3658013000a44b452b801715ee2d6484c80690202066402c400d800a000429a8013001a1674024400d8002001436d87d10002004c005800d002a26b400b89d100da180c2318ca0802b0004009800d0016264c1a4898f10ea2a044a6400d80162602002c00b0f86000400580050026000c17f800d0056040c0b286170ed61dd474486d10dce01c400e8015004601943f7904d1475008e0058126803b002c552818714a10036002800100060ca403f8494800b00141dd8001026e002c068801d068a27c40068a1c803b0014000813700162a4c55b800d81661bda002c001026e031c0008137007900060008025003a002c01d878f000a118410f86190eda1dac744800d006e2cc4596912d16550036000803b001623dc471809911e10016005800100761e3c0028173001a008c479400d800a05cc3b58e8900761db4021874b001600043c78025003a00d428982dd00c22cac0068d43165100d60b987750dce002c02240058016000401d878f006a1db4029800511e60184596400580a6002c000803b0f1e00d43ba86e70eda00140308070800b002c000803b0f1e00d43ba86e7000a413456740618e1e0094000801d020a43dc791847d013a0062029c03b001600043c7803500861dd4373804581a229d48268ab280870d1400e403b80560092000c01d068a002c19481f106d60d2c000817306ae1dac55b8ab315623a246de4001804a0ca40f8836b0696297401d813d001600444aa807f049205e40ff80010eea1b9c0218e5f037201da021c02504f2002c15080431c6e36cc0dc89b08087009413c800b01a60b0c361869103c6077c2778585001d00ee012801d00160d141dd800506522cc454381f1165a0dac1a583570dee004458580731655009600e800b216e0074012803b008614f40fe800b21f6002c32a82e28087002c3e1403b803a009400586b71069009600e800b003620d200ec01d0016278450e8025017213bc1058ef4804b002c50e801d0456168c34a8e8a802b002c53a8c971525003e57d904d176d0036005802b172600645db8bb302e61db41a28723156e42d400a81851662459c0078afa8017002c006802500761f440af403b804a01140b9876d0e1e1ce401d812b07320bd460b85cd05d6010a01dc0610076002c02981730ed63a2405b8a7914f644b453f4053807605cc3b68739008a0184391821f1e5a29e485a81851d42014a030c03b008a01840b9876d0e721ecc86a834513b101863d981730ed63a241a2912d00390116022803b15a6018453783451395018656b85fd02e61dbc16e81a915a101160b9876d0e9601840228b3b0ada144c00c8f1b04b634ca022c061008a014e2898018808b018416e832b02e61db43a587230e72002c13c807900a6206c59f856d1dee0fbc78d8045072a096c1558343091a4482029c1730ee6194c3b6908f00a62cca03cc1730eda1ce47968d1b166501860b987730ca6002c48d802b000a01844f59165045501860b987730ca6246c005802b000a0d145479165151100ee030800b213a002c01d802502e601ec3b64061807600940b9876d0016018403c807b8202063c18040798a6e026c0d980638322065404d859b1eb204fc03140618016004c01d802502e61db41a2874b0e7203d403085fd0b1a01e41808105151101e60c7800a80c300ec01281730eda002c1a280f500261d2c39c8a8f01020414160858d1589003e277800e807700940b9876d0e72002c230821f01f1002e005802502e61db401d8061134a1d2c7bf919104b634cc6cc403b80c22674005c0610076018401281730ee6194c00580791f3a171a005c061004a05cc3b687391a36002c01d407980f20d14012832300c205cc3b6874b0e72211403d894b128a3cb41858d8f223901ee1ab8029077d01e60308925211e2472030c34900c201e411585a312ad01e61a4801c80c30d24070802502e61dcc32985c90b8e035c3b683490e961ce411580f903d640da02cc8890fd900fe5348a651d562902006c03f08c2187c006805919be0db2006c00d0c3e095c1b9400d807e188414b8fa108c2187c13c8095040219dc03082a100b202ec1b88f19001a0cc409240598c360d9c8be80aa807f187c02d8255040200fc055861b22fa188c30d861d0026026c7ac909f1ae202a201fc6230c3618741b381b5012216dc006402b83f218ec298819d0d1200fc001850500b2075c38d8c35050211e482586af005600bc66c883b034a113202acbcb23162d9201fc689069607e431d8f51077600fc7ff802514b62cc447b8a1d0c063bf432a80190a722d7201fc1f90c763d4429883bb00f219cc01f8689022602440eb8cc903d21ab40ce854f04f2015403d85e10a7646148c180c10a42050c3f9829d0ab6414c06182c310460f444fd86c10d8e175432386a50246065c23484111b9101ee0f48075077601540fc863b1ea214c403c8673007e1a240898091033a1ab400c807b0f2614f42398189124e020c03e81051462038411589b51fee0c6a041cb3d15aa0784317407d80323c8c64d870d04da3a24238831d14da214c532407b83ae332405f854d0a02208c2ea8a8d0246041c0418e29073a0e146e5407984ae07a203bcfff175901d68178077143602348d48b9100fa01ac00c8079000601d4045807a80fb) (ReplayFast.packedGroup 5 0x150400c406983320062033c52b00310196303837a80c300ac0e7403781c2019401b859b002e0164026800905320182032c017009a00ac05c84631d9d01863c3907c80bf00cc0138853001100961a28024807f15b412d8f1a8003000401f4059800201d202bc00100ad0156000813280a70004035405180020eca027c001014d0136000806e809700041a9404980020dba022c0011fed010e00085d4808300045b4403d800227da01dc00115a900e60008a40806f00044eb403580022b82019c001160900c600089b4805f00044d3402980022f32013c001160d00960008aca804700045d3402180022d1200ec00114f9005e0008a308023000449a400f800225ba006c00116810026000800d0002004458080170032003c0158b9f004608ac004806b178e118c0288b3d000603ec5b2400980b600040f88017001e008c00c862900be00840048185003a2cf460e8097044100760008bcb0c123a8437087890baa18ca004c001003a0d2c007802b173e00445808bc708c618a40f8801700320cfc0d784c7009a17d42f4878d02022cf41b584832166322c1968008803b00040f8862900be0084007802b173e00445808bc708c6005c00c8bcb0456008c16886091dde3ef43c186ed003a06140d884c7009a022459e80090062106c20f81ab07da0e4c2b48390803b000400b8019001e008c00e8bca8043000400b8019001e00ac0118bcb004200bc013813b0696061400ec0552362000c59e40118002003c30e802305de004400e806a80470004532802300d642d40c2822b0656005c00c800f00562e7c5e3802500062cf4028808708c62c02012c001002e00645e38bcb10aa2d9402a83fb044e07740ed85ad0b5e051a011c357002e0c9407880290a85007600080170032003c0208013173e021c59e40178002005c007802b0a5606642898b9f005a1ed4532801d0046025c3268a1f045600cc497811101820454035853f167a3b7c5b24023802e003c01180670b2209ac24e40238002003c00b8199005a14ac3da8bc700562e7c5e5824b0f7a2c042318ecf00dd007629581990f6a00b40278ec5093a164422a824b0f2606c41478340802f0004006401580021dfc03a400f80024322006c7b31585002e0008a6514d2168c536400589220062000c0050c3a0004006802b0006002c1ab8d9f0095002e000800d000600ac005801305fe1f4408186170eea1b9c00a800f17250056000800d000600ac00580130fa2040c17f86170eea1b9c038868f0ed61b447448279003a44b400a8a57002e2e3c5ac82d10242154c01c82eb04ee055200ec00b175e2e348268af4802b002c000800d0006)) (q (ReplayFast.packedGroup 4 0xdc004856d00c60024000860905a2003475585a322de089c3c180350e46000c750803a801b00cc1f78c2300ca120402080030019004602c8013002a1c9c35f80111a65005600981850d520022009c185002a000c009803500be28d4774401585ba06540c2800500b200541ab805c802b0b7401d8ea10e4e1b8435f8789001200cc037830b1a7e18e2003c5370f7a00b43da80bc800b00840348067000a009c04d80070f7a06cc0f8836900260cfc86b8460800b00840338069009a01642078029002a0024021802f03260fb4002804a80430024026802300b200c4013859b00520a6401b87130026008402b8f2500a500c61f7802f80b201342b58029002a010c6be401780d601b406040158052118c011400f8776003a008c03f0011003e01581e90646014c02486890696075c1b38359001e005c0188eef0f061c3c00a812d1842278c790803c801f0124344835903ae0d2c0f4832300a60d24017801105a219440908c21001d00563eb863b00b604040fc8531035e00ac500897f00a6005402381430a02040431d805b03f214c40d7805312fe00ac5008015008e050c2708061009e01640268071020a00f4022819a80e30d244f1401580560054024406f8066168c01340618202285c2828060800b001400cc523003101b629f801880d7) (q (ReplayFast.packedGroup 3 0xd1476780ad08c60072001c051001e006c000c02b00b200242b6800100ce01a4002802d216a1ed400b846700060d2c003801908fa17d431b834304b618d401b82d10015001e001834b001200141f691070099000e004800100ce01a4002833f0bea00641f69101009900060048003000200440028007216a0c72003c03307de01642b68609001a175c1678511067e1b841a587891ddd000e0088006800300440038005002200242d180590ada3aac0098035000600ec240800104b646bc84b801f007100061a0834306960b3c16e86370c120002009ceab090a181c02f87830e961d8c63990408023016400281850022) (ReplayFast.packedGroup 1 0x78055006e00040128001006e003c021804d001215cc87487830e96165412d8f590006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30696 : (runProg 6 (evenMask 217) (s30696,get4 s30696 0) p30696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h90 h96 h100 h111 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s30696 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4542 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z811,(R (R Z5393 u90 90) u117 117),Z811,Z811⟩,⟨Z1908,Z6004,Z1908,Z1908⟩,⟨(R u57 Z3021 57),Z7048,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4788 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u30 Z1081 30),Z5542,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u57 Z2089 57),Z6216,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3413⟩,⟨⟨Z440,(R (R Z4898 u117 117) u120 120),Z440,Z440⟩,⟨Z1369,(R (R Z5748 u117 117) u124 124),Z1369,Z1369⟩,⟨(R u100 Z2273 100),Z6432,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3677⟩,⟨⟨Z597,(R Z5292 u114 114),Z597,Z597⟩,⟨(R u65 Z1692 65),(R (R Z5832 u117 117) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6672,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4635 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z871,(R (R (R Z5409 u90 90) u115 115) u120 120),Z871,Z871⟩,⟨Z1951,Z6052,Z1951,Z1951⟩,⟨(R u126 Z3197 126),(R Z7253 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4822 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R Z5564 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2131,Z6276,Z2131,Z2131⟩,Z3472⟩,⟨⟨Z503,(R (R Z5205 u90 90) u120 120),Z503,Z503⟩,⟨Z1393,(R Z5770 u117 117),Z1393,Z1393⟩,⟨(R u111 Z2336 111),Z6490,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3733⟩,⟨⟨(R u78 Z679 78),(R (R Z5309 u117 117) u127 127),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1735 u36 36),(R (R Z5849 u117 117) u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2826,Z6748,Z2826,Z2826⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4690 u114 114) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),(R Z5462 u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1984 7),Z6102,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3319,(R Z7530 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4863 u115 115),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1198,(R (R Z5581 u117 117) u120 120),Z1198,Z1198⟩,⟨Z2188,Z6348,Z2188,Z2188⟩,Z3547⟩,⟨⟨Z548,(R Z5229 u114 114),Z548,Z548⟩,⟨(R Z1497 u94 94),(R (R Z5786 u120 120) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u111 Z2440 111),(R Z6530 u88 88),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3783⟩,⟨⟨(R u7 Z719 7),(R (R Z5335 u90 90) u115 115),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1817 u115 115),(R (R (R Z5866 u115 115) u120 120) u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z6818 u88 88),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩,(R (R Z4290 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4725 u120 120) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R Z5502 u115 115) u127 127),Z1044,Z1044⟩,⟨Z2038,Z6152,Z2038,Z2038⟩,⟨Z3355,(R Z7737 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z367 71),(R Z4882 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1277 121),(R Z5723 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2242,Z6386,Z2242,Z2242⟩,Z3633⟩,⟨⟨Z577,(R Z5274 u120 120),Z577,Z577⟩,⟨Z1590,(R (R Z5810 u115 115) u127 127),Z1590,Z1590⟩,⟨(R u111 Z2489 111),Z6584,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3833⟩,⟨⟨(R Z780 u14 14),(R (R Z5376 u90 90) u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5972,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u121 Z2953 121),Z6894,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4355 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4549 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z827 1),(R (R Z5397 u90 90) u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6012,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u57 Z3031 57),Z7078,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z247,(R Z4792 u90 90),Z247,Z247⟩,⟨Z1088,(R Z5547 u117 117),Z1088,Z1088⟩,⟨(R u57 Z2099 57),Z6236,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3425⟩,⟨⟨(R Z462 u14 14),(R (R Z4902 u120 120) u127 127),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1375,Z5754,Z1375,Z1375⟩,⟨(R u100 Z2286 100),Z6448,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3694⟩,⟨⟨(R Z620 u14 14),(R Z5296 u124 124),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1700 65),(R (R Z5836 u120 120) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2634 u52 52),Z6700,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4654 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R (R (R Z5413 u90 90) u117 117) u124 124),Z884,Z884⟩,⟨Z1960,(R Z6062 u28 28),Z1960,Z1960⟩,⟨(R u126 Z3202 126),Z7289,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4849,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1143 7),(R Z5569 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z6300,Z2151,Z2151⟩,Z3500⟩,⟨⟨Z518,Z5211,Z518,Z518⟩,⟨(R u96 (R u84 Z1437 84) 96),(R (R Z5774 u114 114) u115 115),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u126 Z2382 126),(R Z6498 u88 88),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3739⟩,⟨⟨(R u78 Z691 78),(R Z5313 u90 90),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u100 Z1749 100),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2830,Z6759,Z2830,Z2830⟩,(R Z4237 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4699 u115 115) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5472 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1996 7),Z6114,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,(R Z7589 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z337 7),(R Z4867 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1206 u32 32),(R (R Z5585 u120 120) u127 127),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R Z2212 u47 47),Z6356,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3563⟩,⟨⟨Z555,(R Z5233 u124 124),Z555,Z555⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5794 u124 124),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R u111 Z2451 111) u127 127),(R Z6542 u28 28),(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,Z3801⟩,⟨⟨(R u71 Z739 71),(R (R Z5339 u90 90) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1848 100),(R (R (R Z5870 u117 117) u120 120) u127 127),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6873,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4769,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R (R Z5506 u120 120) u124 124),Z1051,Z1051⟩,⟨(R Z2052 u36 36),Z6176,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3373,(R Z7744 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z389 1),(R Z4886 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1296,(R Z5730 u124 124),Z1296,Z1296⟩,⟨Z2248,Z6404,Z2248,Z2248⟩,Z3642⟩,⟨⟨Z581,Z5278,Z581,Z581⟩,⟨(R u96 Z1642 96),(R (R Z5814 u120 120) u124 124),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2507,Z6604,Z2507,Z2507⟩,Z3854⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5380 u90 90) u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5980,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u121 Z2957 121),Z6900,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4570 u115 115),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z5401 u90 90) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1925,Z6030,Z1925,Z1925⟩,⟨(R u121 Z3060 121),Z7175,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4796 u90 90) u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1112,Z5552,Z1112,Z1112⟩,⟨(R u121 Z2115 121),(R Z6250 u88 88),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3441⟩,⟨⟨(R u78 Z477 78),(R Z5197 u90 90),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1384,(R Z5758 u120 120),Z1384,Z1384⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z6456 u28 28),(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3710⟩,⟨⟨(R u78 Z628 78),(R (R Z5301 u114 114) u124 124),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1706,(R (R Z5841 u114 114) u124 124),Z1706,Z1706⟩,⟨Z2738,(R Z6720 u88 88),Z2738,Z2738⟩,Z4013⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4667 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z902 84),(R (R (R Z5417 u90 90) u124 124) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1971,Z6070,Z1971,Z1971⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7413 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4855 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1149 7),(R (R Z5573 u114 114) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6310 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3506⟩,⟨⟨Z529,(R Z5218 u117 117),Z529,Z529⟩,⟨(R u30 Z1455 30),(R (R Z5778 u114 114) u127 127),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6506 u88 88),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3760⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5323 u90 90) u117 117),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R Z1763 u114 114),(R (R (R Z5858 u114 114) u117 117) u124 124),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2836,(R Z6782 u88 88),Z2836,Z2836⟩,(R Z4246 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4707 u115 115) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1010 84),(R Z5488 u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2013 71),(R Z6128 u88 88),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3333,(R Z7593 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z341 7),(R Z4871 u115 115),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R Z5713 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2222 111),(R Z6364 u28 28),(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3572⟩,⟨⟨Z564,(R Z5266 u124 124),Z564,Z564⟩,⟨Z1571,(R Z5799 u120 120),Z1571,Z1571⟩,⟨Z2472,(R Z6552 u28 28),Z2472,Z2472⟩,Z3808⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5367 u90 90) u114 114),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5956,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u57 Z2941 57),Z6886,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4776,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5534,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2058,(R Z6190 u88 88),Z2058,Z2058⟩,⟨Z3380,(R Z7755 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4890 u114 114) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1352,(R Z5735 u120 120),Z1352,Z1352⟩,⟨Z2255,(R Z6412 u28 28),Z2255,Z2255⟩,Z3649⟩,⟨⟨Z585,(R Z5284 u127 127),Z585,Z585⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),(R (R Z5823 u114 114) u115 115),(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨(R u57 Z2516 57),Z6628,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3861⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R (R Z5384 u90 90) u114 114),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1882,(R Z5988 u88 88),Z1882,Z1882⟩,⟨(R u121 Z2961 121),(R Z6993 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4582 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R (R Z5405 u90 90) u114 114) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6044,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7197,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z291 78),Z4815,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5558 u127 127),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u121 Z2123 121),Z6264,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3447⟩,⟨⟨Z493,(R Z5201 u90 90),Z493,Z493⟩,⟨Z1389,(R Z5766 u124 124),Z1389,Z1389⟩,⟨(R u111 Z2323 111),Z6468,(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3718⟩,⟨⟨(R u78 Z635 78),(R (R Z5305 u115 115) u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1729,(R (R Z5845 u115 115) u124 124),Z1729,Z1729⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6737 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4679 u114 114) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z5457,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1975,Z6082,Z1975,Z1975⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z7467,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4859,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1172 71),(R (R Z5577 u115 115) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,Z6328,Z2177,Z2177⟩,Z3522⟩,⟨⟨Z544,Z5224,Z544,Z544⟩,⟨Z1485,(R (R Z5782 u115 115) u127 127),Z1485,Z1485⟩,⟨(R u111 Z2428 111),(R Z6514 u88 88),(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3776⟩,⟨⟨(R u7 Z707 7),(R Z5329 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1789 u36 36),(R (R (R Z5862 u114 114) u124 124) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),Z6792,(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127),(R (R (R (R Z2872 u115 115) u117 117) u120 120) u127 127)⟩,(R Z4254 u90 90)⟩⟩,⟨⟨⟨Z87,(R (R Z4715 u117 117) u124 124),Z87,Z87⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z5497 u114 114) u124 124),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6136,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨Z3341,(R Z7648 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z361 71),(R Z4875 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1250 57),Z5718,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u111 Z2232 111),Z6376,(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3611⟩,⟨⟨Z573,Z5270,Z573,Z573⟩,⟨(R u96 Z1581 96),(R (R Z5804 u114 114) u120 120),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u111 Z2481 111),(R Z6568 u28 28),(R u111 Z2481 111),(R u111 Z2481 111)⟩,Z3827⟩,⟨⟨Z758,(R (R Z5372 u90 90) u127 127),Z758,Z758⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5964,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6890 u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4780 u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1076,(R Z5538 u117 117),Z1076,Z1076⟩,⟨(R u100 Z2074 100),Z6200,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3386,Z7822,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4894 u115 115) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1363 u28 28),(R (R Z5741 u114 114) u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2266 u36 36),Z6422,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3670⟩,⟨⟨Z593,(R Z5288 u117 117),Z593,Z593⟩,⟨(R u1 Z1666 1),(R (R Z5828 u115 115) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6652,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3866⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R (R Z5389 u90 90) u127 127),(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨Z1894,Z5996,Z1894,Z1894⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7000 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4530 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4543 u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z5394 u90 90) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1918 u117 117),Z6006,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z3022 57),Z7049,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4789 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5543,Z1082,Z1082⟩,⟨(R u57 Z2093 57),Z6220,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3415⟩,⟨⟨Z450,(R (R Z4899 u117 117) u124 124),Z450,Z450⟩,⟨Z1370,(R (R Z5749 u117 117) u127 127),Z1370,Z1370⟩,⟨(R u100 Z2277 100),Z6434,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3689⟩,⟨⟨Z598,(R Z5293 u115 115),Z598,Z598⟩,⟨(R u65 Z1694 65),(R (R Z5833 u117 117) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,Z6676,Z2626,Z2626⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4642 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z873,(R (R (R Z5410 u90 90) u115 115) u124 124),Z873,Z873⟩,⟨Z1954,Z6056,Z1954,Z1954⟩,⟨(R u126 Z3198 126),(R Z7256 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4823 u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R Z5565 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2136,Z6292,Z2136,Z2136⟩,Z3489⟩,⟨⟨Z514,(R (R Z5206 u90 90) u124 124),Z514,Z514⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5771 u120 120),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2346,Z6492,Z2346,Z2346⟩,Z3735⟩,⟨⟨(R u78 Z680 78),(R (R Z5310 u120 120) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1736 u36 36),(R (R Z5850 u120 120) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2827,Z6749,Z2827,Z2827⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4691 u114 114) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z969 u115 115),(R Z5463 u127 127),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u7 Z1987 7),Z6104,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3320,(R Z7568 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z334,(R Z4864 u117 117),Z334,Z334⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5582 u117 117) u124 124),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2189,Z6350,Z2189,Z2189⟩,Z3548⟩,⟨⟨Z550,(R Z5230 u115 115),Z550,Z550⟩,⟨(R Z1498 u94 94),(R (R Z5787 u120 120) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R u111 Z2448 111) u127 127),(R Z6532 u88 88),(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,Z3784⟩,⟨⟨(R u7 Z722 7),(R (R Z5336 u90 90) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1845 100),(R (R (R Z5867 u115 115) u120 120) u127 127),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2877 u115 115) u117 117) u127 127),(R Z6844 u28 28),(R (R (R Z2877 u115 115) u117 117) u127 127),(R (R (R Z2877 u115 115) u117 117) u127 127)⟩,(R (R Z4294 u90 90) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4730 u124 124) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,(R (R Z5503 u117 117) u120 120),Z1046,Z1046⟩,⟨Z2044,Z6166,Z2044,Z2044⟩,⟨Z3357,(R Z7740 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z369 71),(R Z4883 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1279 121),(R Z5724 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2243,Z6398,Z2243,Z2243⟩,Z3635⟩,⟨⟨Z578,(R Z5275 u124 124),Z578,Z578⟩,⟨Z1591,(R (R Z5811 u117 117) u120 120),Z1591,Z1591⟩,⟨(R u111 Z2490 111),Z6588,(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3835⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R Z5377 u90 90) u115 115),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5974,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R u121 Z2954 121),Z6895,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4358 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4551 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z840 65),(R (R Z5398 u90 90) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6014,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3032 57),(R Z7097 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4793 u90 90) u114 114),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u30 Z1090 30),(R Z5548 u120 120),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u57 Z2100 57),Z6240,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3427⟩,⟨⟨(R Z465 u14 14),(R (R Z4903 u124 124) u127 127),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1376,(R Z5755 u114 114),Z1376,Z1376⟩,⟨(R Z2291 u124 124),(R Z6450 u88 88),(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3696⟩,⟨⟨(R Z621 u14 14),(R Z5297 u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1701 65),(R (R Z5837 u124 124) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u52 52),Z6713,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z3911 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4662 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R (R (R Z5414 u90 90) u117 117) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1962,(R Z6064 u28 28),Z1962,Z1962⟩,⟨(R u126 Z3204 126),Z7294,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4850,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1145 7),(R Z5570 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6304,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3501⟩,⟨⟨Z519,Z5212,Z519,Z519⟩,⟨Z1447,(R (R Z5775 u114 114) u117 117),Z1447,Z1447⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6500 u88 88),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3756⟩,⟨⟨(R u78 Z693 78),(R Z5319 u90 90),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u100 Z1751 100),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2832,Z6760,Z2832,Z2832⟩,(R Z4238 u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4702 u115 115) u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1004 84),(R Z5479 u124 124),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2007 71),Z6118,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3324,(R Z7590 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z338 7),Z4868,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R (R Z5586 u124 124) u127 127),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R Z2214 u47 47),(R Z6358 u88 88),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3564⟩,⟨⟨Z557,(R Z5234 u127 127),Z557,Z557⟩,⟨Z1553,(R Z5795 u127 127),Z1553,Z1553⟩,⟨(R (R u111 Z2452 111) u127 127),(R Z6544 u28 28),(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,Z3803⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5363 u90 90),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u100 Z1849 100),(R (R (R Z5871 u117 117) u124 124) u127 127),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6880,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4301 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4770,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1054,(R (R Z5507 u120 120) u127 127),Z1054,Z1054⟩,⟨(R Z2053 u36 36),Z6180,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3375,(R Z7747 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z392 1),(R Z4887 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1305 30),(R Z5731 u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2249,(R Z6406 u88 88),Z2249,Z2249⟩,Z3644⟩,⟨⟨Z582,(R Z5279 u114 114),Z582,Z582⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R (R Z5815 u120 120) u127 127),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R u57 Z2509 57),Z6608,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3858⟩,⟨⟨(R u78 Z785 78),(R (R Z5381 u90 90) u127 127),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u100 Z1866 100),Z5982,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u121 Z2958 121),Z6931,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4398 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4574 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z5402 u90 90) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z6032,Z1928,Z1928⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7189,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4797 u90 90) u124 124),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1121,(R Z5553 u114 114),Z1121,Z1121⟩,⟨(R u121 Z2117 121),(R Z6252 u88 88),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3443⟩,⟨⟨(R u78 Z479 78),(R Z5198 u90 90),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1385,(R Z5759 u124 124),Z1385,Z1385⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6460,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3712⟩,⟨⟨(R u78 Z629 78),(R (R Z5302 u114 114) u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1712,(R (R Z5842 u114 114) u127 127),Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),Z6723,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4014⟩⟩,⟨⟨⟨Z35,(R Z4670 u127 127),Z35,Z35⟩,⟨(R (R Z915 u90 90) u114 114),Z5423,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1972,Z6074,Z1972,Z1972⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7418,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4856 u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5574 u114 114) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,Z6316,Z2166,Z2166⟩,Z3517⟩,⟨⟨Z535,(R Z5219 u120 120),Z535,Z535⟩,⟨Z1461,(R (R Z5779 u115 115) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2391 126),(R Z6508 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3762⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5324 u90 90) u120 120),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1765,(R (R (R Z5859 u114 114) u117 117) u127 127),Z1765,Z1765⟩,⟨Z2837,(R Z6783 u28 28),Z2837,Z2837⟩,(R Z4249 u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4711 u117 117) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5491 u120 120),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u71 Z2016 71),(R Z6130 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3335,(R Z7596 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z342 7),(R Z4872 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R Z5714 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z6368,Z2224,Z2224⟩,Z3575⟩,⟨⟨(R Z569 u28 28),(R Z5267 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1572,(R Z5800 u124 124),Z1572,Z1572⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6554 u28 28),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3823⟩,⟨⟨(R u71 Z748 71),(R (R Z5369 u90 90) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1853 100),Z5958,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z2945 57),Z6887,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4307 u90 90) u124 124)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4777,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5535,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u100 Z2061 100),(R Z6192 u88 88),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3382,(R Z7759 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4891 u114 114) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,(R Z5737 u127 127),Z1358,Z1358⟩,⟨Z2258,Z6414,Z2258,Z2258⟩,Z3651⟩,⟨⟨Z587,Z5285,Z587,Z587⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),(R (R Z5824 u114 114) u117 117),(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨(R u57 Z2518 57),Z6632,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3862⟩,⟨⟨(R u78 Z797 78),(R (R Z5386 u90 90) u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1885,(R Z5990 u28 28),Z1885,Z1885⟩,⟨(R u121 Z2962 121),(R Z6995 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4414 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4585 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6046,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7198,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u78 Z293 78),Z4816,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5560 u114 114),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u121 Z2125 121),Z6268,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3469⟩,⟨⟨Z496,(R (R Z5202 u90 90) u114 114),Z496,Z496⟩,⟨Z1390,(R Z5767 u127 127),Z1390,Z1390⟩,⟨(R u111 Z2325 111),Z6472,(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3719⟩,⟨⟨Z641,(R (R Z5306 u115 115) u127 127),Z641,Z641⟩,⟨Z1731,(R (R Z5846 u115 115) u127 127),Z1731,Z1731⟩,⟨(R u126 Z2818 126),(R Z6738 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4038 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4682 u114 114) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z942 u20 20),(R Z5458 u114 114),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1976,Z6084,Z1976,Z1976⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7485,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4860,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1174 71),(R (R Z5578 u115 115) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,Z6330,Z2183,Z2183⟩,Z3524⟩,⟨⟨Z545,Z5225,Z545,Z545⟩,⟨Z1487,(R (R Z5783 u117 117) u120 120),Z1487,Z1487⟩,⟨(R u111 Z2429 111),(R Z6516 u88 88),(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3778⟩,⟨⟨(R u7 Z710 7),(R Z5330 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1790 u36 36),(R (R (R Z5863 u115 115) u117 117) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),Z6794,(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u115 115) u117 117) u120 120) u127 127)⟩,(R Z4258 u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z4718 u117 117) u127 127),Z88,Z88⟩,⟨Z1023,(R (R Z5498 u114 114) u127 127),Z1023,Z1023⟩,⟨(R u111 (R u71 Z2023 71) 111),Z6144,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3351,(R Z7651 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z362 71),(R Z4879 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1251 57),(R Z5719 u114 114),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u111 Z2233 111),Z6380,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3613⟩,⟨⟨Z574,(R Z5271 u114 114),Z574,Z574⟩,⟨(R u96 Z1582 96),(R (R Z5805 u114 114) u124 124),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u111 Z2485 111),Z6576,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3828⟩,⟨⟨Z765,(R Z5373 u90 90),Z765,Z765⟩,⟨(R u100 Z1857 100),Z5966,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u121 Z2949 121),(R Z6891 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4346 u114 114)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4781 u120 120),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1077,(R Z5539 u120 120),Z1077,Z1077⟩,⟨(R Z2080 u120 120),Z6208,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3388,Z7845,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4895 u115 115) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1364 u28 28),(R (R Z5742 u114 114) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2269,Z6424,Z2269,Z2269⟩,Z3671⟩,⟨⟨Z594,(R Z5289 u120 120),Z594,Z594⟩,⟨(R u1 Z1668 1),(R (R Z5829 u115 115) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6656,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3868⟩,⟨⟨(R u96 Z801 96),(R Z5390 u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨Z3018,Z7038,Z3018,Z3018⟩,(R Z4534 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4546 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z5395 u90 90) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u69 69),Z6008,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z3029 57),(R Z7071 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4790 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1084 30),Z5544,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u57 Z2095 57),Z6230,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3417⟩,⟨⟨Z456,(R (R Z4900 u117 117) u127 127),Z456,Z456⟩,⟨Z1372,(R (R Z5750 u120 120) u124 124),Z1372,Z1372⟩,⟨(R u100 Z2279 100),Z6436,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3690⟩,⟨⟨Z599,(R Z5294 u117 117),Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z5834 u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2631,Z6688,Z2631,Z2631⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4643 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R (R (R Z5411 u90 90) u115 115) u127 127),Z882,Z882⟩,⟨Z1957,(R Z6058 u88 88),Z1957,Z1957⟩,⟨(R u126 Z3200 126),Z7271,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4824 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1139 7),(R Z5566 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2140,Z6294,Z2140,Z2140⟩,Z3495⟩,⟨⟨Z515,(R (R Z5207 u90 90) u127 127),Z515,Z515⟩,⟨(R u96 Z1426 96),(R Z5772 u124 124),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u126 Z2377 126),(R (R Z6494 u28 28) u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3737⟩,⟨⟨(R u78 Z683 78),(R (R Z5311 u120 120) u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u100 Z1739 100),(R (R Z5851 u120 120) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2828,(R Z6753 u88 88),Z2828,Z2828⟩,(R Z4230 u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4694 u115 115) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z998 84),(R Z5470 u120 120),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1990 7),Z6110,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3321,(R (R Z7578 u28 28) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z335 7),(R Z4865 u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5583 u117 117) u127 127),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2198,Z6352,Z2198,Z2198⟩,Z3550⟩,⟨⟨Z551,(R Z5231 u117 117),Z551,Z551⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5788 u124 124) u127 127),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u111 Z2449 111),(R Z6536 u28 28),(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3787⟩,⟨⟨(R u71 Z733 71),(R (R Z5337 u90 90) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1846 100),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2888,(R Z6847 u28 28),Z2888,Z2888⟩,(R (R Z4297 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4731 u124 124) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1047,(R (R Z5504 u117 117) u124 124),Z1047,Z1047⟩,⟨Z2045,Z6168,Z2045,Z2045⟩,⟨Z3359,(R Z7742 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z386 u88 88),(R Z4884 u115 115),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R u121 Z1280 121),(R Z5728 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2245,Z6400,Z2245,Z2245⟩,Z3637⟩,⟨⟨Z579,(R Z5276 u127 127),Z579,Z579⟩,⟨(R Z1605 u127 127),(R (R Z5812 u117 117) u124 124),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2498,Z6598,Z2498,Z2498⟩,Z3837⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5378 u90 90) u117 117),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u100 Z1862 100),Z5976,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u121 Z2955 121),Z6896,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4362 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4554,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z843 65),(R (R Z5399 u90 90) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6026,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z3033 57),(R Z7133 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4794 u90 90) u115 115),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u30 Z1093 30),(R Z5549 u124 124),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u57 Z2102 57),Z6244,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3428⟩,⟨⟨(R u78 Z467 78),(R Z5193 u90 90),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1377,(R Z5756 u115 115),Z1377,Z1377⟩,⟨Z2295,(R Z6452 u88 88),Z2295,Z2295⟩,Z3707⟩,⟨⟨(R Z623 u14 14),(R (R Z5299 u114 114) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u65 Z1703 65),(R (R Z5839 u114 114) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2731,Z6717,Z2731,Z2731⟩,(R Z3986 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4663 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5415 u90 90) u120 120) u124 124),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1963,Z6066,Z1963,Z1963⟩,⟨(R u126 Z3205 126),(R Z7322 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4852,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1146 7),(R Z5571 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6306 u88 88),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3503⟩,⟨⟨Z522,Z5214,Z522,Z522⟩,⟨(R u30 Z1449 30),(R (R Z5776 u114 114) u120 120),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2386 126),(R Z6502 u88 88),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3758⟩,⟨⟨(R u78 Z696 78),(R (R Z5321 u90 90) u114 114),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u100 Z1753 100),(R (R (R Z5856 u114 114) u115 115) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2833,Z6763,Z2833,Z2833⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4703 u115 115) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5480 u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u71 Z2010 71),Z6124,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3326,(R Z7591 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),Z4869,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5710,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u111 Z2220 111),(R Z6360 u88 88),(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3568⟩,⟨⟨Z559,(R Z5262 u114 114),Z559,Z559⟩,⟨Z1566,(R Z5796 u114 114),Z1566,Z1566⟩,⟨(R (R u111 Z2453 111) u127 127),(R Z6548 u28 28),(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,Z3805⟩,⟨⟨(R u71 Z742 71),(R Z5365 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u57 Z2939 57),Z6884,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4302 u90 90) u120 120)⟩⟩,⟨⟨⟨Z141,Z4774,Z141,Z141⟩,⟨Z1060,(R (R Z5508 u124 124) u127 127),Z1060,Z1060⟩,⟨(R Z2055 u36 36),Z6184,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3376,(R Z7750 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z398 1),(R Z4888 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5733 u115 115),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2252,(R Z6408 u88 88),Z2252,Z2252⟩,Z3645⟩,⟨⟨Z583,(R Z5281 u117 117),Z583,Z583⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),(R (R Z5816 u124 124) u127 127),(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u57 Z2512 57),Z6612,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3859⟩,⟨⟨(R u96 (R u78 Z787 78) 96),(R Z5382 u90 90),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1871,Z5984,Z1871,Z1871⟩,⟨(R u121 Z2959 121),Z6938,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4402 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4575 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5403 u90 90) u114 114) u115 115),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z6034,Z1931,Z1931⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7191 u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4798 u90 90) u127 127),Z289,Z289⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5555 u117 117),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2119 121),(R Z6256 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3445⟩,⟨⟨(R u78 Z484 78),(R Z5199 u90 90),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1386,(R Z5760 u127 127),Z1386,Z1386⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6462,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3713⟩,⟨⟨(R u78 Z631 78),(R (R Z5303 u115 115) u117 117),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1718,(R (R Z5843 u115 115) u117 117),Z1718,Z1718⟩,⟨(R (R Z2741 u54 54) u61 61),Z6731,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4015⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4674 u114 114) u115 115),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5427 u117 117),Z917,Z917⟩,⟨Z1973,Z6076,Z1973,Z1973⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7449 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4857 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1169 71),(R (R Z5575 u114 114) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2171,Z6318,Z2171,Z2171⟩,Z3519⟩,⟨⟨Z540,(R Z5220 u124 124),Z540,Z540⟩,⟨Z1464,(R (R Z5780 u115 115) u120 120),Z1464,Z1464⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z6510 u88 88),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3763⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5325 u90 90) u124 124),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R Z1787 u36 36),(R (R (R Z5860 u114 114) u120 120) u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2842,Z6788,Z2842,Z2842⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4713 u117 117) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5493 u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z6132 u28 28),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨Z3337,Z7626,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z343 7),(R Z4873 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1244 57),(R Z5715 u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u111 Z2226 111),Z6370,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3579⟩,⟨⟨(R Z570 u28 28),Z5268,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1574 u32 32),(R Z5801 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6556 u28 28),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3825⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z5370 u90 90) u120 120),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5960,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u57 Z2946 57),Z6888,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4309 u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4778 u114 114),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5536 u114 114),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u100 Z2067 100),(R Z6194 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3384,(R Z7765 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4892 u114 114) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1361,(R (R Z5739 u114 114) u117 117),Z1361,Z1361⟩,⟨Z2261,Z6416,Z2261,Z2261⟩,Z3661⟩,⟨⟨Z588,(R Z5286 u114 114),Z588,Z588⟩,⟨Z1659,(R (R Z5826 u114 114) u124 124),Z1659,Z1659⟩,⟨(R u57 Z2521 57),Z6636,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3863⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R (R Z5387 u90 90) u120 120),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1888,(R Z5992 u28 28),Z1888,Z1888⟩,⟨(R u121 Z2963 121),(R Z6996 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4415 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4586 u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R (R (R Z5407 u90 90) u114 114) u127 127),Z859,Z859⟩,⟨(R (R Z1949 u46 46) u54 54),Z6048,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7201,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z296 u69 69),Z4817,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1129,(R Z5562 u117 117),Z1129,Z1129⟩,⟨(R u121 Z2126 121),Z6272,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3470⟩,⟨⟨Z499,(R (R Z5203 u90 90) u115 115),Z499,Z499⟩,⟨Z1391,(R Z5768 u114 114),Z1391,Z1391⟩,⟨(R u111 Z2332 111),Z6476,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3722⟩,⟨⟨Z644,(R (R Z5307 u117 117) u120 120),Z644,Z644⟩,⟨Z1732,(R (R Z5847 u117 117) u120 120),Z1732,Z1732⟩,⟨(R (R (R Z2821 u114 114) u117 117) u120 120),Z6743,(R (R (R Z2821 u114 114) u117 117) u120 120),(R (R (R Z2821 u114 114) u117 117) u120 120)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4683 u114 114) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R Z5460 u117 117),Z943,Z943⟩,⟨Z1977,Z6086,Z1977,Z1977⟩,⟨Z3317,(R Z7491 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z331 71),Z4861,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1175 71),(R (R Z5579 u115 115) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z6332,Z2185,Z2185⟩,Z3545⟩,⟨⟨Z546,Z5227,Z546,Z546⟩,⟨(R Z1495 u94 94),(R (R Z5784 u117 117) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u111 Z2432 111),(R Z6518 u88 88),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3780⟩,⟨⟨(R u7 Z713 7),(R Z5333 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,(R (R (R Z5864 u115 115) u117 117) u124 124),Z1791,Z1791⟩,⟨(R (R (R Z2874 u115 115) u117 117) u120 120),(R Z6795 u88 88),(R (R (R Z2874 u115 115) u117 117) u120 120),(R (R (R Z2874 u115 115) u117 117) u120 120)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4722 u120 120) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,(R (R Z5499 u115 115) u117 117),Z1032,Z1032⟩,⟨Z2030,Z6148,Z2030,Z2030⟩,⟨Z3352,(R (R Z7693 u28 28) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z364 71),(R Z4880 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1274 121),(R Z5721 u117 117),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u111 Z2234 111),Z6382,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3620⟩,⟨⟨Z575,(R Z5272 u115 115),Z575,Z575⟩,⟨(R u96 Z1584 96),(R (R Z5806 u114 114) u127 127),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u111 Z2486 111),Z6580,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3829⟩,⟨⟨Z776,(R Z5374 u90 90),Z776,Z776⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5968,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u121 Z2950 121),Z6892,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4350 u115 115)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4782 u124 124),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u30 Z1078 30),(R Z5540 u124 124),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2083,Z6212,Z2083,Z2083⟩,Z3390⟩,⟨⟨(R u65 Z430 65),(R (R Z4896 u115 115) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1365 u28 28),(R (R Z5745 u115 115) u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u100 Z2270 100),Z6428,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3672⟩,⟨⟨Z595,(R Z5290 u124 124),Z595,Z595⟩,⟨(R u1 Z1672 1),(R (R Z5830 u115 115) u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6658,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3875⟩,⟨⟨(R u96 Z803 96),(R (R Z5391 u90 90) u114 114),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1899,Z6000,Z1899,Z1899⟩,⟨(R u57 Z3019 57),(R Z7042 u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4538 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4547 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z823 1),(R (R Z5396 u90 90) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6010,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u57 Z3030 57),Z7077,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4791 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1087 30),(R Z5545 u114 114),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u57 Z2097 57),Z6232,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3422⟩,⟨⟨(R Z461 u14 14),(R (R Z4901 u120 120) u124 124),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1373,(R (R Z5752 u124 124) u127 127),Z1373,Z1373⟩,⟨(R u100 Z2283 100),Z6446,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3691⟩,⟨⟨Z615,(R Z5295 u120 120),Z615,Z615⟩,⟨(R u65 Z1698 65),(R (R Z5835 u120 120) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2632,Z6698,Z2632,Z2632⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4646 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R (R (R Z5412 u90 90) u117 117) u120 120),Z883,Z883⟩,⟨Z1959,(R Z6060 u88 88),Z1959,Z1959⟩,⟨(R u126 Z3201 126),Z7286,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4825 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1141 7),(R Z5568 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2145,Z6296,Z2145,Z2145⟩,Z3498⟩,⟨⟨Z517,Z5208,Z517,Z517⟩,⟨(R u84 Z1428 84),(R Z5773 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2380 126),(R (R Z6496 u28 28) u88 88),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3738⟩,⟨⟨(R u78 Z689 78),(R (R Z5312 u124 124) u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u100 Z1740 100),(R (R Z5852 u124 124) u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2829,(R Z6754 u28 28),Z2829,Z2829⟩,(R Z4234 u115 115)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4695 u115 115) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z999 84),(R Z5471 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1993 7),Z6112,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3322,(R Z7588 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z336 7),(R Z4866 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1205 u20 20),(R (R Z5584 u120 120) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2210 u47 47),Z6354,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3551⟩,⟨⟨Z553,(R Z5232 u120 120),Z553,Z553⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5792 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R u111 Z2450 111) u127 127),(R Z6538 u28 28),(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,Z3789⟩,⟨⟨(R u71 Z736 71),(R (R Z5338 u90 90) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R (R Z5869 u117 117) u120 120) u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6862,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4298 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4768 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1049,(R (R Z5505 u117 117) u127 127),Z1049,Z1049⟩,⟨Z2050,Z6172,Z2050,Z2050⟩,⟨Z3372,(R Z7743 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z387,(R Z4885 u117 117),Z387,Z387⟩,⟨(R u30 Z1293 30),(R Z5729 u120 120),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2246,Z6402,Z2246,Z2246⟩,Z3641⟩,⟨⟨Z580,Z5277,Z580,Z580⟩,⟨(R u96 Z1638 96),(R (R Z5813 u117 117) u127 127),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2506,Z6600,Z2506,Z2506⟩,Z3840⟩,⟨⟨(R Z783 u32 32),(R (R Z5379 u90 90) u120 120),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z5978,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u121 Z2956 121),Z6897,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4363 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4566 u114 114),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z5400 u90 90) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,Z6028,Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z7158,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z270,(R (R Z4795 u90 90) u117 117),Z270,Z270⟩,⟨Z1108,(R Z5550 u127 127),Z1108,Z1108⟩,⟨(R u121 Z2112 121),Z6248,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3437⟩,⟨⟨(R u78 Z473 78),(R Z5194 u90 90),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1379,(R Z5757 u117 117),Z1379,Z1379⟩,⟨Z2313,(R Z6454 u28 28),Z2313,Z2313⟩,Z3708⟩,⟨⟨Z625,(R (R Z5300 u114 114) u120 120),Z625,Z625⟩,⟨(R u65 Z1704 65),(R (R Z5840 u114 114) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,Z6719,Z2735,Z2735⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4666 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5416 u90 90) u120 120) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1969,Z6068,Z1969,Z1969⟩,⟨(R u126 Z3207 126),(R Z7358 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4853 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1148 7),(R (R Z5572 u114 114) u115 115),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6308 u88 88),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3505⟩,⟨⟨Z525,Z5215,Z525,Z525⟩,⟨(R u30 Z1450 30),(R (R Z5777 u114 114) u124 124),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 Z2388 126),(R Z6504 u88 88),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3759⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5322 u90 90) u115 115),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1756,(R (R (R Z5857 u114 114) u117 117) u120 120),Z1756,Z1756⟩,⟨Z2834,Z6764,Z2834,Z2834⟩,(R Z4242 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4706 u115 115) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5486 u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u111 (R u71 Z2012 71) 111),(R Z6126 u88 88),(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z3328,(R Z7592 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),(R Z4870 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R Z5711 u114 114),Z1235,Z1235⟩,⟨(R u111 Z2221 111),(R Z6362 u28 28),(R u111 Z2221 111),(R u111 Z2221 111)⟩,Z3570⟩,⟨⟨Z561,(R Z5264 u117 117),Z561,Z561⟩,⟨Z1569,(R Z5798 u117 117),Z1569,Z1569⟩,⟨Z2454,(R Z6550 u28 28),Z2454,Z2454⟩,Z3806⟩,⟨⟨(R u71 Z745 71),(R Z5366 u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1851 100),Z5954,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z2940 57),Z6885,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4303 u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4775,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1070 u69 69),Z5532,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u100 Z2057 100),Z6188,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3378,(R Z7754 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4889 u114 114) u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z5734 u117 117),Z1341,Z1341⟩,⟨Z2254,(R Z6410 u28 28),Z2254,Z2254⟩,Z3647⟩,⟨⟨Z584,(R Z5283 u124 124),Z584,Z584⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5821 u124 124),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u57 Z2515 57),Z6614,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3860⟩,⟨⟨(R u78 Z795 78),(R Z5383 u90 90),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1879,(R Z5986 u88 88),Z1879,Z1879⟩,⟨(R u121 Z2960 121),(R Z6961 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4406 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4578 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5404 u90 90) u114 114) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1937,Z6036,Z1937,Z1937⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7192 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4811 u124 124),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5556 u120 120),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2121 121),Z6260,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3446⟩,⟨⟨(R Z490 u90 90),(R Z5200 u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1388,(R Z5764 u117 117),Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),Z6466,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3716⟩,⟨⟨(R u78 Z632 78),(R (R Z5304 u115 115) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1720,(R (R Z5844 u115 115) u120 120),Z1720,Z1720⟩,⟨(R (R Z2743 u54 54) u61 61),Z6733,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4026 u114 114)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4678 u114 114) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z938 u20 20),(R Z5428 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1974,Z6080,Z1974,Z1974⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7452 u28 28),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4858 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1171 71),(R (R Z5576 u114 114) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2175,Z6324,Z2175,Z2175⟩,Z3521⟩,⟨⟨Z541,(R Z5221 u127 127),Z541,Z541⟩,⟨Z1484,(R (R Z5781 u115 115) u124 124),Z1484,Z1484⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6512 u88 88),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3775⟩,⟨⟨Z705,(R (R Z5326 u90 90) u127 127),Z705,Z705⟩,⟨(R Z1788 u36 36),(R (R (R Z5861 u114 114) u120 120) u127 127),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2848,Z6789,Z2848,Z2848⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4714 u117 117) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5496 u114 114) u120 120),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2019 71),Z6134,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3339,(R Z7638 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z344 7),(R Z4874 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5716 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2228 111),Z6374,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3610⟩,⟨⟨(R Z571 u28 28),Z5269,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u96 Z1580 96),(R (R Z5803 u114 114) u117 117),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6566 u28 28),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3826⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z5371 u90 90) u124 124),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨(R u100 Z1855 100),Z5962,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u57 Z2947 57),Z6889,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4310 u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4779 u115 115),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5537 u115 115),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u100 Z2069 100),(R Z6196 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3385,Z7790,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4893 u114 114) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1362 u28 28),(R (R Z5740 u114 114) u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2264 u36 36),Z6418,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3663⟩,⟨⟨Z591,(R Z5287 u115 115),Z591,Z591⟩,⟨(R u1 Z1663 1),(R (R Z5827 u114 114) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6638,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,Z3864⟩,⟨⟨(R u78 Z799 78),(R (R Z5388 u90 90) u124 124),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1893,Z5994,Z1893,Z1893⟩,⟨(R u121 Z2964 121),(R Z6997 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4607 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z864,(R (R (R Z5408 u90 90) u115 115) u117 117),Z864,Z864⟩,⟨(R (R Z1950 u46 46) u54 54),Z6050,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z3195 126),(R Z7217 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4820 u114 114),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1132 7),(R Z5563 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2128 121),Z6274,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3471⟩,⟨⟨Z500,(R (R Z5204 u90 90) u117 117),Z500,Z500⟩,⟨Z1392,(R Z5769 u115 115),Z1392,Z1392⟩,⟨(R u111 Z2334 111),Z6480,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3729⟩,⟨⟨(R Z651 u69 69),(R (R Z5308 u117 117) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R Z1734 u36 36),(R (R Z5848 u117 117) u124 124),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2825,Z6744,Z2825,Z2825⟩,(R Z4046 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4686 u114 114) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z945 84),(R Z5461 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1981 7),Z6100,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3318,(R Z7527 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z332 71),(R Z4862 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1177 u88 88),(R (R Z5580 u115 115) u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2187,Z6346,Z2187,Z2187⟩,Z3546⟩,⟨⟨Z547,Z5228,Z547,Z547⟩,⟨(R Z1496 u94 94),(R (R Z5785 u117 117) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u111 Z2438 111),(R Z6520 u88 88),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3782⟩,⟨⟨(R u7 Z716 7),(R (R Z5334 u90 90) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1793 100),(R (R (R Z5865 u115 115) u117 117) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6808 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4278 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4723 u120 120) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R (R Z5501 u115 115) u124 124),Z1038,Z1038⟩,⟨Z2032,Z6150,Z2032,Z2032⟩,⟨Z3353,(R (R Z7696 u28 28) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z365 71),(R Z4881 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R Z5722 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z6384,Z2239,Z2239⟩,Z3632⟩,⟨⟨Z576,(R Z5273 u117 117),Z576,Z576⟩,⟨(R u96 Z1585 96),(R (R Z5809 u115 115) u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u111 Z2487 111),Z6582,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3830⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5375 u90 90),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u100 Z1859 100),Z5970,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u121 Z2952 121),Z6893,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4783 u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z1079,(R Z5541 u127 127),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z6214,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3412⟩,⟨⟨Z436,(R (R Z4897 u115 115) u127 127),Z436,Z436⟩,⟨(R Z1366 u28 28),(R (R Z5747 u117 117) u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2272,Z6430,Z2272,Z2272⟩,Z3675⟩,⟨⟨Z596,(R Z5291 u127 127),Z596,Z596⟩,⟨(R u65 Z1689 65),(R (R Z5831 u115 115) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6660,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3880⟩,⟨⟨(R u96 Z804 96),(R (R Z5392 u90 90) u115 115),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1902,Z6002,Z1902,Z1902⟩,⟨(R u57 Z3020 57),(R Z7043 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4541 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30696 ok30696)
